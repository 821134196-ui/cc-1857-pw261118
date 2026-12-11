/-
Replay of the JSON record in `fixtures/switch-race.json`.

The file is read as untrusted input: it is parsed and validated element by element,
and a malformed record is a clean error, not an exception. The `(id, title)` rows in
the file mirror `Check.smallFixture`; the replay asserts migration and receipt
behaviour by stable id, never by title.
-/
import Lean.Data.Json
import Playlist.Model
import Playlist.Check

namespace Playlist.Replay

open Lean Playlist

structure TrackJson where
  id : Nat := 0
  title : String := ""
  deriving FromJson

structure ManifestJson where
  version : Nat := 0
  tracks : Array TrackJson := #[]
  deriving FromJson

structure StepJson where
  step : String := ""
  manifest : Option String := none
  version : Option Nat := none
  trackId : Option Nat := none
  expect : String := ""
  deriving FromJson

structure Fixture where
  description : Option String := none
  v0 : Option ManifestJson := none
  v1 : ManifestJson := {}
  v2 : ManifestJson := {}
  replay : Array StepJson := #[]
  deriving FromJson

def toTracks (ts : Array TrackJson) : List Track :=
  ts.toList.map fun t => { id := t.id, title := t.title }

def toManifest (m : ManifestJson) : Manifest :=
  { version := m.version, tracks := toTracks m.tracks }

/-- Render a cursor for comparison with the fixture's `expect` strings. -/
def render : Cursor → String
  | .before => "before"
  | .at id => s!"at {id}"
  | .after => "after"

/-- State during replay, tagged with a failure count. -/
structure Ctx where
  state : State
  failures : Nat
  applied : Nat
  deriving Repr

/-- Apply one replay step; unknown steps are failures, not exceptions. -/
def step (m1 m2 : Manifest) (c : Ctx) (st : StepJson) : Ctx :=
  match st.step with
  | "play" =>
    -- The fixture's play step names the item to park on in `expect` ("at n").
    match st.manifest with
    | some "v2" => c
    | _ =>
      match st.expect.splitOn " " with
      | ["at", n] =>
        match String.toNat? n with
        | some id => { c with state := { c.state with cursor := .at id }, applied := c.applied + 1 }
        | none => { c with failures := c.failures + 1 }
      | _ => { c with failures := c.failures + 1 }
  | "switch" =>
    let target := match st.manifest with
      | some "v2" => m2
      | _ => m1
    let next := switch c.state target validTracks
    let ok : Bool := match st.expect.splitOn " " with
      | ["at", n] => (match String.toNat? n with | some id => next.cursor == .at id | none => false)
      | ["after"] => next.cursor == .after
      | ["before"] => next.cursor == .before
      | _ => false
    { c with state := next, failures := if ok then c.failures else c.failures + 1, applied := c.applied + 1 }
  | "receipt" =>
    let r : Receipt := { version := st.version.getD 0, trackId := st.trackId.getD 0 }
    let next := onReceipt c.state r
    let ok : Bool := match st.expect.splitOn " " with
      | ["at", n] => (match String.toNat? n with | some id => next.cursor == .at id | none => false)
      | ["after"] => next.cursor == .after
      | ["before"] => next.cursor == .before
      | _ => false
    { c with state := next, failures := if ok then c.failures else c.failures + 1, applied := c.applied + 1 }
  | _ => { c with failures := c.failures + 1 }

def run (path : String) : IO UInt32 := do
  let txt ← IO.FS.readFile path
  match Json.parse txt >>= fromJson? with
  | .error e =>
    IO.eprintln s!"replay: {path}: {e}"
    return 1
  | .ok (f : Fixture) =>
    let m1 := toManifest f.v1
    let m2 := toManifest f.v2
    if !validTracks m1.tracks || !validTracks m2.tracks then
      IO.eprintln "replay: fixture manifest is not legal"
      return 1
    -- The record must describe exactly the case the checks and the proofs use:
    -- v0 -> v1 swaps the two same-title end entries, v2 drops the current id.
    let swappedOk : Bool :=
      f.v0.isSome
        && m1.tracks.length == 4
        && m2.tracks.length == 3
        && (m1.tracks.drop 2).map Track.id == [103, 104]
        && (m1.tracks.drop 2).map Track.title == ["Aubade", "Aubade"]
        && (m2.tracks.drop 2).map Track.id == [104]
        && (m1.tracks.take 2).map Track.title == ["Nocturne", "Prelude"]
        && (m2.tracks.take 1).map Track.id == [101]
    -- The rows are literally the ones `Playlist.Check.smallFixture` uses.
    let matchesCheck : Bool :=
      (match f.v0 with
        | some m => toTracks m.tracks == Check.smallFixture.v0.tracks
        | none => false)
        && m1.tracks == Check.smallFixture.v1.tracks
        && m2.tracks == Check.smallFixture.v2.tracks
    if !swappedOk then
      IO.eprintln "replay: record does not match the same-title swap scenario"
      return 1
    if !matchesCheck then
      IO.eprintln "replay: record rows differ from Playlist.Check.smallFixture"
      return 1
    let initial : Ctx := { state := { manifest := m1, cursor := .before }, failures := 0, applied := 0 }
    let final := f.replay.foldl (step m1 m2) initial
    for st in f.replay do
      IO.println s!"step {st.step} expect {st.expect}"
    IO.println s!"replay: applied {final.applied}/{f.replay.size}, failures {final.failures}, final cursor {render final.state.cursor}"
    return if final.failures == 0 && final.applied == f.replay.size then 0 else 1

end Playlist.Replay
