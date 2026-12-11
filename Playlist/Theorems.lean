/-
Machine-checked specification of manifest migration and lap coverage.

Everything here is stated about the definitions in `Playlist.Model`; the
executables check the same definitions on generated data (`Playlist.Input`).
-/
import Playlist.Model
import Playlist.Input
import Init.Data.List.Perm

namespace Playlist

/-! ## Stable-id indexing -/

theorem ids_length (l : List Track) : (ids l).length = l.length := by
  simp [ids]

theorem ids_getElem (l : List Track) (i : Nat) (h : i < l.length) :
    (ids l)[i]'(by simpa [ids] using h) = l[i].id := by
  simp [ids]

/-- In a playlist with unique stable ids, a stable id determines its position. -/
theorem idx_unique {l : List Track} (hn : (ids l).Nodup) {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) (hij : l[i].id = l[j].id) : i = j := by
  apply List.getElem?_inj (xs := ids l) (i := i) (j := j)
  · simpa [ids] using hi
  · exact hn
  · rw [List.getElem?_eq_getElem (by simpa [ids] using hi),
        List.getElem?_eq_getElem (by simpa [ids] using hj)]
    congr 1
    rw [ids_getElem l i hi, ids_getElem l j hj, hij]

/-- The first occurrence of the stable id at a known position is that position. -/
theorem findIdx_at {l : List Track} (hn : (ids l).Nodup) (i : Nat) (hi : i < l.length) :
    l.findIdx? (fun t => t.beq l[i]) = some i := by
  apply (List.findIdx?_eq_some_iff_getElem).2
  refine ⟨hi, ?_, ?_⟩
  · simp [Track.beq]
  · intro j hj hc
    have hbeq : l[j].beq l[i] = true := hc
    rw [Track.beq_eq] at hbeq
    exact Nat.ne_of_lt hj (idx_unique hn (Nat.lt_trans hj hi) hi hbeq)

/-! ## `successor?`: the first survivor after a position -/

/-- `successor?` only returns stable ids that survive in the new manifest. -/
theorem successor?_mem {keep : Nat → Bool} {old : List Track} {pos : Nat} {id' : Nat}
    (h : successor? keep old pos = some id') : keep id' = true := by
  unfold successor? at h
  rw [List.findSome?_eq_some_iff] at h
  obtain ⟨l₁, t, l₂, _, hf, _⟩ := h
  by_cases hc : keep t.id = true
  · simp only [hc, if_pos, Option.some.injEq] at hf
    rw [← hf]; exact hc
  · simp [hc] at hf

/--
Structural form of the fallback: the old tail splits as `l₁ ++ a :: l₂` where `a`
is the first still-valid entry and every entry of `l₁` is gone from `new`.
-/
theorem successor?_split {keep : Nat → Bool} {old : List Track} {pos : Nat} {id' : Nat}
    (h : successor? keep old pos = some id') :
    ∃ l₁ a l₂, old.drop (pos + 1) = l₁ ++ a :: l₂
      ∧ a.id = id'
      ∧ keep id' = true
      ∧ ∀ x ∈ l₁, keep x.id = false := by
  unfold successor? at h
  rw [List.findSome?_eq_some_iff] at h
  obtain ⟨l₁, t, l₂, hs, hf, hprev⟩ := h
  have hc : keep t.id = true := by
    by_cases hc : keep t.id = true
    · exact hc
    · simp [hc] at hf
  have hid' : t.id = id' := by
    simp only [hc, if_pos, Option.some.injEq] at hf
    exact hf
  refine ⟨l₁, t, l₂, hs, hid', ?_, ?_⟩
  · rw [← hid']; exact hc
  · intro x hx
    have hnone := hprev x hx
    by_cases hc : keep x.id = true
    · simp [hc] at hnone
    · rw [Bool.eq_false_iff]
      simpa using hc

/-- `successor?` is `none` exactly when nothing after `pos` survives. -/
theorem successor?_none {keep : Nat → Bool} {old : List Track} {pos : Nat}
    (h : successor? keep old pos = none) :
    ∀ x ∈ old.drop (pos + 1), keep x.id = false := by
  unfold successor? at h
  rw [List.findSome?_eq_none_iff] at h
  intro x hx
  have hnone := h x hx
  by_cases hc : keep x.id = true
  · simp [hc] at hnone
  · rw [Bool.eq_false_iff]
    simpa using hc

theorem containsId_eq_false {l : List Track} {id : Nat} :
    containsId l id = false ↔ ¬ ∃ t ∈ l, t.id = id := by
  simp [containsId, Track.beq_eq]

/-! ## Migration -/

/-- A surviving stable id is resumed exactly. -/
theorem migrate_same_id {old new : List Track} {id : Nat} (h : containsId new id = true) :
    migrate old new (.at id) = .at id := by
  simp [migrate, migrateWith, h]

theorem migrate_before (old new : List Track) : migrate old new .before = .before := rfl

theorem migrate_after (old new : List Track) : migrate old new .after = .after := rfl

/--
If the cursor id is gone, migration either lands after the end or on a stable id
that survives in the new manifest.
-/
theorem migrate_removed {old new : List Track} {id : Nat} (h : containsId new id = false) :
    (∃ s, migrate old new (.at id) = .at s ∧ containsId new s = true)
      ∨ migrate old new (.at id) = .after := by
  simp only [migrate, migrateWith, h, Bool.false_eq_true, if_false]
  split
  · next pos _ =>
    split
    · next s hs => exact Or.inl ⟨s, rfl, successor?_mem hs⟩
    · exact Or.inr rfl
  · exact Or.inr rfl

/-! ## Switching and stale acknowledgements -/

/-- A manifest that is not newer is ignored. -/
theorem switch_stale {s : State} {m : Manifest} {valid : List Track → Bool}
    (h : m.version ≤ s.manifest.version) : switch s m valid = s := by
  simp [switch, h]

/-- A rejected manifest leaves manifest and cursor untouched: the old version stays usable. -/
theorem switch_rejected {s : State} {m : Manifest} {valid : List Track → Bool}
    (hv : ¬ m.version ≤ s.manifest.version) (h : valid m.tracks = false) :
    switch s m valid = s := by
  simp [switch, hv, h]

/-- An accepted manifest migrates the cursor, keeping the old manifest as the on-disk fallback. -/
theorem switch_accepted {s : State} {m : Manifest} {valid : List Track → Bool}
    (hv : ¬ m.version ≤ s.manifest.version) (h : valid m.tracks = true) :
    switch s m valid
      = { manifest := m, cursor := migrate s.manifest.tracks m.tracks s.cursor } := by
  simp [switch, hv, h]

/--
A receipt completed by the old version cannot move the new cursor: version tags
must match before any advancement happens.
-/
theorem onReceipt_stale {s : State} {r : Receipt} (h : ¬ r.version = s.manifest.version) :
    onReceipt s r = s := by
  simp [onReceipt, h]

/-- The receipt must also acknowledge the item the cursor is actually on. -/
theorem onReceipt_wrong_track {s : State} {r : Receipt} {id : Nat}
    (h : s.cursor = .at id) (hr : r.version = s.manifest.version) (hid : ¬ r.trackId = id) :
    onReceipt s r = s := by
  simp only [onReceipt, hr, if_true, h, hid, if_false]

/-- A matching, current receipt advances the cursor to `nextCursor`. -/
theorem onReceipt_current {s : State} {r : Receipt} {id : Nat}
    (h : s.cursor = .at id) (hr : r.version = s.manifest.version) (hid : r.trackId = id) :
    onReceipt s r = { s with cursor := nextCursor s.manifest.tracks id } := by
  simp only [onReceipt, hr, if_true, h, hid, if_true]

/-! ## One lap visits every item exactly once -/

/-- The lap starting at `start` is a permutation of the playlist. -/
theorem lap_perm (l : List Track) (start : Nat) : List.Perm (lap l start) l := by
  have h1 : List.Perm (lap l start) (l.take start ++ l.drop start) := by
    rw [lap]
    exact List.perm_append_comm
  calc
    lap l start = l.drop start ++ l.take start := rfl
    List.Perm (l.drop start ++ l.take start) (l.take start ++ l.drop start) := h1
    List.Perm (l.take start ++ l.drop start) l := List.Perm.of_eq (List.take_append_drop start l)

theorem lap_length (l : List Track) (start : Nat) : (lap l start).length = l.length := by
  rw [lap, List.length_append, List.length_drop, List.length_take]
  omega

theorem lap_mem_iff (l : List Track) (start : Nat) (t : Track) :
    t ∈ lap l start ↔ t ∈ l :=
  (lap_perm l start).mem_iff

theorem lap_ids_mem_iff (l : List Track) (start : Nat) (id : Nat) :
    id ∈ ids (lap l start) ↔ id ∈ ids l := by
  simp only [ids, List.mem_map]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, (lap_mem_iff l start t).1 ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, (lap_mem_iff l start t).2 ht, rfl⟩

/--
**One lap is complete and duplicate-free.** For a legal playlist, a lap that starts
anywhere contains each stable id exactly once: no repeats (`Nodup`), no misses
(same length and same membership as the whole playlist).
-/
theorem lap_complete (l : List Track) (hn : (ids l).Nodup) (start : Nat) :
    (ids (lap l start)).Nodup
      ∧ (lap l start).length = l.length
      ∧ ∀ id, id ∈ ids (lap l start) ↔ id ∈ ids l := by
  refine ⟨?_, lap_length l start, lap_ids_mem_iff l start⟩
  exact hn.perm ((lap_perm l start).map Track.id).symm

/-! ## `nextCursor` agreement with the stable-id lap -/

theorem nextCursor_eq_none {l : List Track} {id : Nat}
    (h : l.findIdx? (fun t => t.beq ⟨id, ""⟩) = none) : nextCursor l id = .after := by
  simp [nextCursor, h]

theorem nextCursor_eq_some_of_lt {l : List Track} {id i : Nat}
    (h : l.findIdx? (fun t => t.beq ⟨id, ""⟩) = some i) (hi : i + 1 < l.length) :
    nextCursor l id = .at l[i + 1].id := by
  simp [nextCursor, h, hi]

theorem nextCursor_eq_some_of_last {l : List Track} {id i : Nat}
    (h : l.findIdx? (fun t => t.beq ⟨id, ""⟩) = some i) (hi : ¬ i + 1 < l.length) :
    nextCursor l id
      = match l.head? with
        | some t => .at t.id
        | none => .after := by
  have hnone : l[i + 1]? = none := by
    rw [List.getElem?_eq_none_iff]
    omega
  simp only [nextCursor, h]
  split
  · next t ht => exact absurd ht (by simp [hnone])
  · exact rfl

/-- In a legal playlist the cursor never falls off the end. -/
theorem nextCursor_legal {l : List Track} (hl : Legal l) {id i : Nat}
    (h : l.findIdx? (fun t => t.beq ⟨id, ""⟩) = some i) :
    ∃ j, nextCursor l id = .at j ∧ containsId l j = true := by
  obtain ⟨hne, -⟩ := hl
  by_cases hi : i + 1 < l.length
  · rw [nextCursor_eq_some_of_lt h hi]
    refine ⟨_, rfl, ?_⟩
    rw [containsId_eq_true]
    exact ⟨l[i + 1], List.getElem_mem hi, rfl⟩
  · rw [nextCursor_eq_some_of_last h hi]
    split
    · next t ht =>
      refine ⟨t.id, rfl, ?_⟩
      rw [containsId_eq_true]
      refine ⟨t, ?_, rfl⟩
      rw [List.head?_eq_some_iff] at ht
      obtain ⟨ys, rfl⟩ := ht
      exact List.mem_cons_self ..
    · next ht =>
      rw [List.head?_eq_none_iff] at ht
      exact absurd ht hne

end Playlist
