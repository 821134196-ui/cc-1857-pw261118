/-
Model of manifest migration and playback cursors.

Both the formal theorems (`Playlist.Theorems`) and the executable checks
(`Playlist.Check`, `Playlist.Bench`) import this file, so the specification
and the tests share one definition of the input data.
-/
namespace Playlist

/-- A playlist entry. `id` is the stable catalogue number; `title` is display-only. -/
structure Track where
  id : Nat
  title : String
  deriving Repr, Inhabited, DecidableEq

/-- Equality used by playlist operations: identity is the stable id, never the title. -/
def Track.beq (a b : Track) : Bool := a.id == b.id

@[simp] theorem Track.beq_eq (a b : Track) : a.beq b = true ↔ a.id = b.id := by
  simp [Track.beq, Nat.beq_eq]

/-- Projection to stable ids. -/
def ids (l : List Track) : List Nat := l.map Track.id

/-- A legal playlist is non-empty and has no repeated stable id. -/
def Legal (l : List Track) : Prop := l ≠ [] ∧ (ids l).Nodup

/-- Executable version of `Legal`. -/
def validTracks (ts : List Track) : Bool :=
  !ts.isEmpty && decide (ids ts).Nodup

/-- Playback cursor. `before` and `after` are the two ends of a playlist. -/
inductive Cursor where
  | before
  | at (id : Nat)
  | after
  deriving DecidableEq, Repr, Inhabited

def containsId (l : List Track) (id : Nat) : Bool :=
  l.any (fun t => t.beq ⟨id, ""⟩)

@[simp] theorem containsId_eq_true {l : List Track} {id : Nat} :
    containsId l id = true ↔ ∃ t ∈ l, t.id = id := by
  simp [containsId, Track.beq_eq]

/-- The first track of `old` strictly after `pos` that `keep` accepts. -/
def successor? (keep : Nat → Bool) (old : List Track) (pos : Nat) : Option Nat :=
  (old.drop (pos + 1)).findSome? fun t =>
    if keep t.id then some t.id else none

/--
Cursor migration across a manifest switch, with an explicit survival predicate.

* the stable id still survives: resume exactly that item;
* it does not: take the first surviving successor in the old order;
* no such successor: the cursor is at the end of the new playlist;
* `before`/`after` are preserved.
-/
def migrateWith (keep : Nat → Bool) (old : List Track) (c : Cursor) : Cursor :=
  match c with
  | .before => .before
  | .after => .after
  | .at id =>
    if keep id then .at id
    else
      match old.findIdx? (fun t => t.beq ⟨id, ""⟩) with
      | some pos =>
        match successor? keep old pos with
        | some id' => .at id'
        | none => .after
      | none => .after

/-- Migration against a concrete new manifest (membership tested by stable id). -/
def migrate (old new : List Track) (c : Cursor) : Cursor :=
  migrateWith (fun id => containsId new id) old c

structure Manifest where
  version : Nat
  tracks : List Track
  deriving Repr, Inhabited

structure State where
  manifest : Manifest
  cursor : Cursor
  deriving Repr, Inhabited

/--
Install `m` only when it is newer and passes `valid`. A rejected switch leaves the
currently playing version (manifest and cursor) untouched and usable.
-/
def switch (s : State) (m : Manifest) (valid : List Track → Bool) : State :=
  if m.version ≤ s.manifest.version then s
  else if valid m.tracks then
    { manifest := m, cursor := migrate s.manifest.tracks m.tracks s.cursor }
  else s

/-- The next item in the current manifest, wrapping from the end to the start. -/
def nextCursor (l : List Track) (id : Nat) : Cursor :=
  match l.findIdx? (fun t => t.beq ⟨id, ""⟩) with
  | none => .after
  | some i =>
    match l[i + 1]? with
    | some t => .at t.id
    | none =>
      match l.head? with
      | some t => .at t.id
      | none => .after

/-- A completion receipt from the front end, tagged with the manifest version it saw. -/
structure Receipt where
  version : Nat
  trackId : Nat
  deriving Repr

/-- Accept a receipt only from the active version and only for the current item. -/
def onReceipt (s : State) (r : Receipt) : State :=
  if r.version = s.manifest.version then
    match s.cursor with
    | .at id =>
      if r.trackId = id then { s with cursor := nextCursor s.manifest.tracks id }
      else s
    | _ => s
  else s

/-- One full lap starting at index `start`: the suffix from `start` then the prefix. -/
def lap (l : List Track) (start : Nat) : List Track :=
  l.drop start ++ l.take start

end Playlist
