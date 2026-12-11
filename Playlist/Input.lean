/-
The single input definition shared by the formal development (`Playlist.Theorems`),
the executable checks (`Playlist.Check`), the replay (`Playlist.Replay`) and the
stress benchmark (`Playlist.Bench`).

Long manifests and updates are generated here in a fixed order; no audio files are
read and no random seed is involved. The small replay record in
`fixtures/switch-race.json` describes the same shape as `fixtureV1`/`fixtureV2`.
-/
import Playlist.Model

namespace Playlist.Input

open Playlist

/-- Generation constants. Every consumer refers to these, never to literals. -/
structure Cfg where
  /-- Length of the *long* playlist. -/
  longN : Nat := 20000
  /-- Number of update steps in the stress run. -/
  updates : Nat := 100000
  /-- Number of stale receipts delivered per update in the stress run. -/
  staleReceipts : Nat := 3
  deriving Repr, Inhabited

/-- Canonical configuration (20 000 items, 100 000 updates). -/
def cfg : Cfg := {}

/--
A track. Titles intentionally collide: `2*k` and `2*k+1` share a display name,
so `19998` and `19999` are distinct ids with identical titles. Identity is `id`.
-/
def track (id : Nat) : Track := { id := id, title := "Track/" ++ toString (id / 2) }

/-- The initial order `[0, 1, …, n-1]`. -/
def initial (n : Nat) : List Track := (List.range n).map track

/-- Stable ids of the generated order. -/
theorem ids_initial (n : Nat) : ids (initial n) = List.range n := by
  simp [initial, ids, track, Function.comp_def]

/-- Stable id of the first item of the swapped end pair. -/
def swapIdA (c : Cfg) : Nat := c.longN - 2
/-- Stable id of the second item of the swapped end pair. -/
def swapIdB (c : Cfg) : Nat := c.longN - 1

/--
Version 0: ids `0 … n-3` in order, then the end pair in the **original** order
`n-1` before `n-2` (both share the display name `Track/(n/2-1)`).
Accepting version 1 below swaps exactly these two entries.
-/
def fixtureV0 (c : Cfg) : List Track :=
  initial (c.longN - 2) ++ [track (c.longN - 1), track (c.longN - 2)]

theorem ids_fixtureV0 (c : Cfg) :
    ids (fixtureV0 c) = List.range (c.longN - 2) ++ [c.longN - 1, c.longN - 2] := by
  simp only [fixtureV0, ids, List.map_append, List.map_cons, List.map_nil, track]
  rw [show List.map Track.id (initial (c.longN - 2)) = List.range (c.longN - 2) from ids_initial _]

/--
Version 1: ids `0 … n-3` in order, then the end pair **swapped**: `n-2` before `n-1`
(both share the display name `Track/(n/2-1)`).
-/
def fixtureV1 (c : Cfg) : List Track :=
  initial (c.longN - 2) ++ [track (c.longN - 2), track (c.longN - 1)]

/-- Stable ids of version 1. -/
theorem ids_fixtureV1 (c : Cfg) :
    ids (fixtureV1 c) = List.range (c.longN - 2) ++ [c.longN - 2, c.longN - 1] := by
  simp only [fixtureV1, ids, List.map_append, List.map_cons, List.map_nil, track]
  rw [show List.map Track.id (initial (c.longN - 2)) = List.range (c.longN - 2) from ids_initial _]

/--
Version 2 deletes the *current* stable id `swapIdA` (`n-2`, the first of the swapped
pair). A cursor parked on it has no surviving id; the only entry after it in the old
order is `n-1`, which survives, so migration must continue there.
-/
def fixtureV2 (c : Cfg) : List Track :=
  initial (c.longN - 2) ++ [track (c.longN - 1)]

theorem ids_fixtureV2 (c : Cfg) :
    ids (fixtureV2 c) = List.range (c.longN - 2) ++ [c.longN - 1] := by
  simp only [fixtureV2, ids, List.map_append, List.map_cons, List.map_nil, track]
  rw [show List.map Track.id (initial (c.longN - 2)) = List.range (c.longN - 2) from ids_initial _]

/-- Version 3: a fresh full-length order `0 … n-1` (an unrelated later update). -/
def fixtureV3 (c : Cfg) : List Track := initial c.longN

theorem ids_fixtureV3 (c : Cfg) : ids (fixtureV3 c) = List.range c.longN := by
  simp [fixtureV3, ids_initial]

/-- The first four long manifests, in fixed version order. -/
def manifests (c : Cfg) : List Manifest :=
  [ ⟨0, fixtureV0 c⟩, ⟨1, fixtureV1 c⟩, ⟨2, fixtureV2 c⟩, ⟨3, fixtureV3 c⟩ ]

/--
One deterministic update step: rotate the head to the back and retitle it with the
step number. Stable ids (and therefore legality) are preserved.
-/
def stepTracks (i : Nat) (l : List Track) : List Track :=
  match l with
  | [] => []
  | x :: xs => xs ++ [{ x with title := "gen/" ++ toString (i % 97) }]

/--
The sequence of manifests used by the stress run, generated in fixed order:
each version rotates the previous one and carries an increasing version number.
-/
def updateManifest (i : Nat) (l : List Track) : Manifest :=
  { version := i + 2, tracks := stepTracks i l }

/-- The long fixture is legal: the end pair is distinct and outside the prefix. -/
theorem ids_nodup_range_pair {k a b : Nat} (ha : k ≤ a) (hb : k ≤ b) (hne : a ≠ b) :
    (List.range k ++ [a, b]).Nodup := by
  rw [List.Nodup, List.pairwise_append]
  refine ⟨List.nodup_range, ?_, ?_⟩
  · simp [List.nodup_cons, hne]
  · intro x hx y hy
    simp only [List.mem_range] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> omega

/-- Appending one id outside `range k` keeps the list duplicate-free. -/
theorem nodup_range_single {k a : Nat} (ha : k ≤ a) : (List.range k ++ [a]).Nodup := by
  rw [List.Nodup, List.pairwise_append]
  refine ⟨List.nodup_range, ?_, ?_⟩
  · simp
  · intro x hx y hy
    simp only [List.mem_range] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl
    omega

/-- The generated v1 manifest has no repeated stable id (for a playlist of at least two items). -/
theorem ids_fixtureV1_nodup (c : Cfg) (hc : 2 ≤ c.longN) : (ids (fixtureV1 c)).Nodup := by
  rw [ids_fixtureV1]
  exact ids_nodup_range_pair (k := c.longN - 2) (a := c.longN - 2) (b := c.longN - 1)
    (by omega) (by omega) (by omega)

/-- The generated v2 manifest has no repeated stable id (for a playlist of at least two items). -/
theorem ids_fixtureV2_nodup (c : Cfg) (hc : 2 ≤ c.longN) : (ids (fixtureV2 c)).Nodup := by
  rw [ids_fixtureV2]
  exact nodup_range_single (k := c.longN - 2) (a := c.longN - 1) (by omega)

/-- The generated v3 manifest has no repeated stable id. -/
theorem ids_fixtureV3_nodup (c : Cfg) : (ids (fixtureV3 c)).Nodup := by
  rw [ids_fixtureV3]
  exact List.nodup_range

/-- Every generated manifest is legal (non-empty, unique ids) for the canonical size. -/
theorem fixtureV1_legal (c : Cfg) (hc : 2 ≤ c.longN) : Legal (fixtureV1 c) :=
  ⟨by simp [fixtureV1], ids_fixtureV1_nodup c hc⟩

theorem fixtureV2_legal (c : Cfg) (hc : 2 ≤ c.longN) : Legal (fixtureV2 c) :=
  ⟨by simp [fixtureV2], ids_fixtureV2_nodup c hc⟩

theorem fixtureV3_legal (c : Cfg) (h : 0 < c.longN) : Legal (fixtureV3 c) :=
  ⟨by
    rw [fixtureV3]
    simp only [initial]
    intro hempty
    have hlen : (List.range c.longN).length = 0 := by
      simpa using congrArg List.length hempty
    simp at hlen
    omega,
   ids_fixtureV3_nodup c⟩

/-- Rotation keeps the multiset of stable ids; the order changes but nothing is lost. -/
theorem ids_stepTracks_perm (i : Nat) (l : List Track) :
    (ids (stepTracks i l)).Perm (ids l) := by
  unfold stepTracks
  split
  · exact List.Perm.refl _
  · next x xs =>
    simp only [ids, List.map_append, List.map_cons, List.map_nil]
    exact List.perm_append_comm

/-- An update preserves legality (non-emptiness and uniqueness of ids). -/
theorem legal_stepTracks (i : Nat) {l : List Track} (h : Legal l) : Legal (stepTracks i l) := by
  obtain ⟨hne, hn⟩ := h
  refine ⟨?_, ?_⟩
  · unfold stepTracks
    split
    · exact hne
    · next x xs => simp
  · exact hn.perm (ids_stepTracks_perm i l).symm

end Playlist.Input
