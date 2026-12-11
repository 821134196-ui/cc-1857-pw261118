/-
Recorded walking-skeleton scenarios from `fixtures/` and the formal harness.

Two kinds of records live here:

* `walkingSkeleton` — the hand-written rehearsal of the end-of-playlist switch:
  two entries with the same display name and different ids trade places at the end,
  the next manifest deletes the id the cursor sits on, and the old version's
  completion receipt arrives after the new manifest took effect.
* `twoLapsWithRace` — the deterministic update loop used by the checks: it alternates
  two updates (v1 → v2 → v3), interleaves stale receipts, and records the cursor
  after each step so coverage and identity can both be asserted.
-/
import Playlist.Model
import Playlist.Input

namespace Playlist.Persona

open Playlist Input

/-- One replayed step with the cursor it is expected to end on. -/
structure Step where
  label : String
  version : Nat
  expected : Cursor
  deriving Repr

/--
The end-of-playlist race, by stable id only:

* v1 ends `… 101, 102, 103, 104` where `103`/`104` share the title `"Aubade"`;
  they were swapped into place from v0 by accepting v1;
* the front end parks on `103`;
* v2 removes `103`, so the cursor continues at the surviving successor `104`;
* a receipt for `103` from version 1 arrives last — it must be dropped;
* a receipt for `104` from version 2 then advances to the first item, `101`.
-/
def walkingSkeleton : List Step :=
  [ ⟨"play to the end of v1", 1, .at 103⟩
  , ⟨"switch to v2", 2, .at 104⟩
  , ⟨"stale receipt from v1 for 103", 2, .at 104⟩
  , ⟨"current receipt from v2 for 104", 2, .at 101⟩
  ]

/-- The manifests the walking skeleton runs on (same rows as `fixtures/switch-race.json`). -/
def walkingManifests : Manifest × Manifest :=
  ( { version := 1, tracks := [⟨101, "Nocturne"⟩, ⟨102, "Prelude"⟩, ⟨103, "Aubade"⟩, ⟨104, "Aubade"⟩] }
  , { version := 2, tracks := [⟨101, "Nocturne"⟩, ⟨102, "Prelude"⟩, ⟨104, "Aubade"⟩] } )

/-- Execute the walking skeleton, returning the observed cursor after each step. -/
def runWalking : List Cursor :=
  let (m1, m2) := walkingManifests
  Id.run do
    let mut s : State := { manifest := m1, cursor := .before }
    let mut out : List Cursor := []
    -- play: park on the last item of v1
    s := { s with cursor := .at 103 }
    out := s.cursor :: out
    s := switch s m2 validTracks
    out := s.cursor :: out
    s := onReceipt s { version := 1, trackId := 103 }
    out := s.cursor :: out
    s := onReceipt s { version := 2, trackId := 104 }
    out := s.cursor :: out
    return out.reverse

/-- The same race on the generated long fixture: `n-2` and `n-1` share a title. -/
def longRace (c : Cfg) : Cursor × Cursor × Cursor :=
  let ms := manifests c
  -- start in v0, accept the swap (v1), then the deletion (v2)
  let s0 : State := { manifest := ms[0]!, cursor := .at (swapIdA c) }
  let s1 := switch s0 ms[1]! validTracks
  let s2 := switch s1 ms[2]! validTracks
  let s3 := onReceipt s2 { version := 1, trackId := swapIdA c }
  let s4 := onReceipt s2 { version := 2, trackId := (match s2.cursor with | .at id => id | _ => 0) }
  (s2.cursor, s3.cursor, s4.cursor)

/--
The deterministic two-update loop with interleaved stale receipts.

For each of `rounds` rounds: apply one update (rotate + new version), deliver a stale
receipt for the version just left, then deliver the current receipt. The result is
the cursor trace and the number of stale receipts that were rejected.
-/
def twoLapsWithRace (c : Cfg) (rounds : Nat) : List Cursor × Nat :=
  Id.run do
    let mut s : State := { manifest := { version := 1, tracks := fixtureV1 c }, cursor := .at 0 }
    let mut trace : List Cursor := []
    let mut rejected := 0
    for i in [0:rounds] do
      let prevVersion := s.manifest.version
      let prevCursor := s.cursor
      s := { s with manifest := updateManifest i s.manifest.tracks }
      let beforeStale := s.cursor
      s := onReceipt s { version := prevVersion, trackId := (match prevCursor with | .at id => id | _ => 0) }
      if s.cursor == beforeStale then rejected := rejected + 1
      trace := s.cursor :: trace
      match s.cursor with
      | .at id => s := onReceipt s { version := s.manifest.version, trackId := id }
      | _ => s := { s with cursor := .at 0 }
    return (trace.reverse, rejected)

end Playlist.Persona
