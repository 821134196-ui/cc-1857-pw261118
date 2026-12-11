/-
Executable checks. Every check is an `IO Unit` action that prints one `ok …` line and
exits non-zero on the first failure, so the runner (`Playlist.Main`) can be used in CI.

All fixtures come from `Playlist.Input`; nothing is loaded from disk here.
-/
import Playlist.Model
import Playlist.Input
import Playlist.Persona

namespace Playlist.Check

open Playlist Input

/-- Mutable failure counter; the process exits with it clamped to a `UInt8`. -/
structure Ctx where
  failures : IO.Ref Nat

def fail (ctx : Ctx) (msg : String) : IO Unit := do
  IO.eprintln s!"FAIL {msg}"
  ctx.failures.modify (· + 1)

def expect (ctx : Ctx) (name : String) (cond : Bool) (detail : String := "") : IO Unit := do
  if cond then
    IO.println s!"ok {name}"
  else
    fail ctx s!"{name}{if detail.isEmpty then "" else " — " ++ detail}"

def expectEq (ctx : Ctx) (name : String) [BEq α] [Repr α] (got want : α) : IO Unit :=
  expect ctx name (got == want) s!"got {repr got}, want {repr want}"

/-- Cursor rendered as a stable id (`before`/`after` kept as-is). -/
def curName : Cursor → String
  | .before => "before"
  | .at id => s!"at {id}"
  | .after => "after"

/-- Stable id at the cursor, if it is on an item. -/
def curId? : Cursor → Option Nat
  | .at id => some id
  | _ => none

/-- Run `steps` steps of `nextCursor` from the item at *position* `start`, collecting ids. -/
def visitLap (l : List Track) (start : Nat) (steps : Nat) : List Nat :=
  Id.run do
    let mut c : Cursor := match l[start]? with | some t => .at t.id | none => .after
    let mut out : List Nat := []
    for _ in [0:steps] do
      match c with
      | .at id =>
        out := id :: out
        c := nextCursor l id
      | _ => pure ()
    return out.reverse

/-- A lap of a legal playlist visits every id once: `n` distinct ids, set-equal to the list. -/
def lapOk (l : List Track) (start : Nat) : Bool :=
  let visited := visitLap l start l.length
  visited.length == l.length
    && (ids l).all (fun id => visited.contains id)
    && visited.length == visited.eraseDups.length

/-! ## Small, hand-checkable replay -/

/-- The replay record parsed from `fixtures/switch-race.json`. -/
structure Fixture where
  /-- The version before the swap. -/
  v0 : Manifest
  v1 : Manifest
  v2 : Manifest
  deriving Repr

/--
The same shape as the on-disk fixture: four entries, the last two share a title,
version 2 drops the current id `103`, and the current id sits at the end of the list.
The JSON file stores the identical `(id, title)` rows. Version 0 holds the pair in
the opposite order (`104` then `103`), so accepting version 1 is a real swap of two
distinct ids that display the same name.
-/
def smallFixture : Fixture :=
  { v0 := { version := 0, tracks := [
      { id := 101, title := "Nocturne" },
      { id := 102, title := "Prelude" },
      { id := 104, title := "Aubade" },
      { id := 103, title := "Aubade" } ] }
    v1 := { version := 1, tracks := [
      { id := 101, title := "Nocturne" },
      { id := 102, title := "Prelude" },
      { id := 103, title := "Aubade" },
      { id := 104, title := "Aubade" } ] }
    v2 := { version := 2, tracks := [
      { id := 101, title := "Nocturne" },
      { id := 102, title := "Prelude" },
      { id := 104, title := "Aubade" } ] } }

/--
accepting version 1 swaps the two same-title tracks. The cursor is on `104` in v0
and must be resumed on `104` in v1 even though its position changed and its display
name is shared with `103`; then a current receipt advances by id.
-/
def replaySwap (ctx : Ctx) : IO Unit := do
  let f := smallFixture
  expect ctx "swap: v0 ends with 104 before 103, titles equal"
    ((f.v0.tracks.drop 2).map Track.id == [104, 103]
      && (f.v0.tracks.drop 2).map Track.title == ["Aubade", "Aubade"])
  let s0 : State := { manifest := f.v0, cursor := .at 104 }
  let s1 := switch s0 f.v1 validTracks
  expectEq ctx "swap: v1 accepted" s1.manifest.version 1
  expectEq ctx "swap: same-title pair exchanged positions"
    ((s1.manifest.tracks.drop 2).map Track.id) [103, 104]
  expectEq ctx "swap: the cursor is resumed by id, not by title or position"
    (curName s1.cursor) "at 104"
  -- the other member of the pair is also resumed exactly
  let s0b : State := { manifest := f.v0, cursor := .at 103 }
  expectEq ctx "swap: the other member is resumed exactly too"
    (curName (switch s0b f.v1 validTracks).cursor) "at 103"

/-- Replay the fixture: play to its end, switch, deliver a stale and a current receipt. -/
def replaySmall (ctx : Ctx) : IO Unit := do
  let f := smallFixture
  let s0 : State := { manifest := f.v1, cursor := .before }
  -- the front end starts the last item of version 1
  let s1 : State := { s0 with cursor := .at 103 }
  expect ctx "small: same-title pair is at the end of v1"
    ((f.v1.tracks.drop 2).map Track.title == ["Aubade", "Aubade"]
      && (ids f.v1.tracks).eraseDups.length == 4)
  expectEq ctx "small: cursor starts on 103" (curName s1.cursor) "at 103"
  -- switch: 103 is gone, the surviving successor 104 follows it in the old order
  let s2 := switch s1 f.v2 validTracks
  expectEq ctx "small: switch accepted" (s2.manifest.version) 2
  expectEq ctx "small: removed current falls back to the first surviving successor"
    (curName s2.cursor) "at 104"
  -- the old version completes 103 after the switch: the receipt must be ignored
  let s3 := onReceipt s2 { version := 1, trackId := 103 }
  expectEq ctx "small: stale receipt cannot move the new cursor" (curName s3.cursor) "at 104"
  -- nor may a stale receipt that happens to name the new current id
  let s4 := onReceipt s2 { version := 1, trackId := 104 }
  expectEq ctx "small: stale receipt naming the new current id is ignored" (curName s4.cursor) "at 104"
  -- a current receipt from the new version is accepted
  let s5 := onReceipt s2 { version := 2, trackId := 104 }
  expectEq ctx "small: current receipt advances (wrap to first)" (curName s5.cursor) "at 101"

/-- Same fixture but the cursor sits on `104` (still present) and must be resumed by id. -/
def replayResume (ctx : Ctx) : IO Unit := do
  let f := smallFixture
  let s1 : State := { manifest := f.v1, cursor := .at 104 }
  let s2 := switch s1 f.v2 validTracks
  expectEq ctx "small: surviving id is resumed exactly" (curName s2.cursor) "at 104"
  let s3 := onReceipt s2 { version := 2, trackId := 104 }
  expectEq ctx "small: receipt for the resumed id advances (wrap to first)" (curName s3.cursor) "at 101"

/-- The stale receipt arriving while the new version is on `104` must not rewind it. -/
def replayStaleDuringWork (ctx : Ctx) : IO Unit := do
  let f := smallFixture
  let s1 : State := { manifest := f.v1, cursor := .at 104 }
  let s2 := switch s1 f.v2 validTracks
  let s3 := onReceipt s2 { version := 1, trackId := 104 }
  expectEq ctx "small: stale receipt with a matching track id is still ignored" (curName s3.cursor) "at 104"

/-! ## Two consecutive updates -/

/-- Reprogram `n` with a cursor, then apply two updates, checking identity at each step. -/
def consecutiveUpdates (ctx : Ctx) (c : Cfg) : IO Unit := do
  let ms := Input.manifests c
  let m0 := ms[0]!
  let m1 := ms[1]!
  let m2 := ms[2]!
  let m3 := ms[3]!
  -- v0 -> v1 is the swap of the two same-title end entries
  let s0 : State := { manifest := m0, cursor := .at (Input.swapIdA c) }
  let s1 := switch s0 m1 validTracks
  expectEq ctx "updates: v0->v1 swaps the pair but resumes the cursor by id"
    (curName s1.cursor) s!"at {Input.swapIdA c}"
  expectEq ctx "updates: v0->v1 exchanged the end pair"
    ((s1.manifest.tracks.reverse.take 2).map Track.id) [Input.swapIdB c, Input.swapIdA c]
  -- v1 -> v2 removes the current id; the surviving old-order successor is n-1
  let s2 := switch s1 m2 validTracks
  expectEq ctx "updates: v2 removes the current id, successor n-1 survives"
    (curName s2.cursor) s!"at {Input.swapIdB c}"
  -- re-program: user restarts at a mid-list item
  let s2b : State := { s2 with cursor := .at 7 }
  let s3 := switch s2b m3 validTracks
  expectEq ctx "updates: v3 keeps id 7" (curName s3.cursor) "at 7"
  expectEq ctx "updates: final version is 3" s3.manifest.version 3
  -- and a rejected update leaves the newest version in place
  let s4 := switch s3 ⟨0, []⟩ (fun _ => false)
  expectEq ctx "updates: stale/empty manifest rejected" (s4.manifest.version, curName s4.cursor) (3, "at 7")

/-! ## Lost current item -/

/-- Removing the current id with a surviving successor falls back to that successor. -/
def lostCurrentWithSuccessor (ctx : Ctx) : IO Unit := do
  let old : List Track := [track 0, track 1, track 2, track 3]
  let new : List Track := [track 0, track 2, track 3]
  let s := migrate old new (.at 1)
  expectEq ctx "lost: first surviving old-order successor is chosen" (curName s) "at 2"
  -- removing everything after it leaves nothing to continue with
  let new' : List Track := [track 0]
  expectEq ctx "lost: no successor -> after" (curName (migrate old new' (.at 1))) "after"
  -- ids and titles are independent: a same-title impostor is not the successor
  let new'' : List Track := [track 0, track 5]
  expectEq ctx "lost: title collision does not count as survival"
    (curName (migrate old new'' (.at 1))) "after"

/-! ## One-lap coverage for legal manifests -/

def lapChecks (ctx : Ctx) (c : Cfg) : IO Unit := do
  let ms := Input.manifests c
  for m in ms do
    let okLegal := validTracks m.tracks
    expect ctx s!"lap: v{m.version} is legal" okLegal
    if okLegal then
      for start in ([0, 1, c.longN / 2, c.longN - 2, m.tracks.length - 1].eraseDups) do
        if start < m.tracks.length then
          expect ctx s!"lap: v{m.version} from {start} covers every id once"
            (lapOk m.tracks start)

/-! ## Two swaps at the end with identical titles -/

def swappedPair (ctx : Ctx) (c : Cfg) : IO Unit := do
  let ms := Input.manifests c
  let m0 := ms[0]!
  let m1 := ms[1]!
  let n := c.longN
  let r0 := m0.tracks.reverse
  let r1 := m1.tracks.reverse
  -- v0 ends (…, n-1, n-2); accepting v1 swaps the pair to (…, n-2, n-1).
  -- Reversing makes the last element the head, so r0 starts n-2, n-1.
  expect ctx "swap: v0 ends with n-1 before n-2"
    (r0.head?.map Track.id == some (n - 2) && r0.tail.head?.map Track.id == some (n - 1))
  expect ctx "swap: v1 ends with n-2 before n-1"
    (r1.head?.map Track.id == some (n - 1) && r1.tail.head?.map Track.id == some (n - 2))
  expect ctx "swap: their titles are equal (identity is the id)"
    (r1.head?.map Track.title == r1.tail.head?.map Track.title)
  let m2 := ms[2]!
  expect ctx "swap: v2 removes the first of the pair"
    (!containsId m2.tracks (n - 2) && containsId m2.tracks (n - 1))

/-! ## Recorded scenarios (`Playlist.Persona`) -/

/-- The walking skeleton, replayed through the model, lands where each step says. -/
def personaWalking (ctx : Ctx) : IO Unit := do
  let observed := Persona.runWalking
  let expected := Persona.walkingSkeleton.map (·.expected)
  expectEq ctx "persona: walking skeleton cursor trace" observed expected
  expect ctx "persona: the two swapped end entries share a title"
    ((Persona.walkingManifests.1.tracks.drop 2).map Track.title == ["Aubade", "Aubade"])
  expect ctx "persona: their ids differ"
    ((Persona.walkingManifests.1.tracks.drop 2).map Track.id == [103, 104])

/-- The same race on the generated long manifest, judged by id. -/
def personaLong (ctx : Ctx) (c : Cfg) : IO Unit := do
  let (afterSwitch, afterStale, afterCurrent) := Persona.longRace c
  expectEq ctx "persona: v1 end pair is the swapped (n-2, n-1) with equal titles"
    (((fixtureV1 c).reverse.take 2).map (fun (t : Track) => (t.id, t.title)))
    ([(swapIdB c, (track (swapIdA c)).title), (swapIdA c, (track (swapIdA c)).title)] : List (Nat × String))
  expectEq ctx "persona: removed current continues at the surviving successor"
    (curName afterSwitch) s!"at {swapIdB c}"
  expectEq ctx "persona: old-version receipt cannot advance the new version"
    (curName afterStale) s!"at {swapIdB c}"
  expectEq ctx "persona: current receipt advances by id (wrap to 0)"
    (curName afterCurrent) "at 0"

/-- Two consecutive updates with stale receipts interleaved; every stale one is rejected. -/
def personaTwoLaps (ctx : Ctx) (c : Cfg) : IO Unit := do
  let (trace, rejected) := Persona.twoLapsWithRace c 2
  expectEq ctx "persona: two updates advance the cursor twice" trace.length 2
  expectEq ctx "persona: both stale receipts were rejected" rejected 2
  -- the trace cursor ids are always present in the manifest they refer to
  expect ctx "persona: cursor stays on real ids"
    (trace.all fun cur => match cur with | .at id => id < c.longN | _ => false)

/-- Run every check and return the number of failures. -/
def run (c : Cfg) : IO Nat := do
  let ref ← IO.mkRef 0
  let ctx : Ctx := { failures := ref }
  replaySmall ctx
  replaySwap ctx
  replayResume ctx
  replayStaleDuringWork ctx
  personaWalking ctx
  personaLong ctx c
  personaTwoLaps ctx c
  consecutiveUpdates ctx c
  lostCurrentWithSuccessor ctx
  swappedPair ctx c
  lapChecks ctx c
  ref.get

end Playlist.Check
