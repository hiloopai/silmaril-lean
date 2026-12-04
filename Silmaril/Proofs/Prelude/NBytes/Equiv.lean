module

public import Silmaril.Prelude.NBytes.Equiv.Defs
import Silmaril.Prelude.NBytes.Thms
import Silmaril.Prelude.NTree.Thms
import Init.Data.List.Lemmas
import Init.Omega

/-! Proof helpers for `Silmaril.NBytes.Equiv`.  Imported (non-publicly) by
    `Silmaril.Prelude.NBytes.Equiv.Thms`. -/

public section
namespace Silmaril.Proofs.Prelude.NBytes.Equiv

open Silmaril Silmaril.NBytes Silmaril.NTree

-- ---------------------------------------------------------------------------
-- Range: every byte from `leafBytes` and `toList` is < 256
-- ---------------------------------------------------------------------------

/-- Every element of `leafBytes (len, val)` is a byte (< 256). -/
theorem leafBytes_lt (len val b : Nat) (hb : b ∈ NBytes.leafBytes (len, val)) : b < 256 := by
  induction len generalizing val with
  | zero =>
    -- leafBytes (0, _) = [] so membership is vacuously false
    simp [NBytes.leafBytes] at hb
  | succ n ih =>
    -- Coerce through the definitional unfolding; Lean reduces leafBytes (n+1, val)
    -- = val % 256 :: leafBytes (n, val/256) by iota reduction, no simp needed.
    have hcons : b ∈ val % 256 :: NBytes.leafBytes (n, val / 256) := hb
    simp only [List.mem_cons] at hcons
    rcases hcons with rfl | hcons
    · exact Nat.mod_lt _ (by omega)
    · exact ih (val / 256) hcons

/-- Every element of `toList t` is a byte (< 256).

    Proved by mutual recursion on `NTree (Nat × Nat)` and its child list.
    `termination_by sizeOf` follows the pattern in `Silmaril.Proofs.Prelude.NTree.Basic`. -/
mutual
  private theorem toList_lt_tree (t : NBytes) (b : Nat) (hb : b ∈ NBytes.toList t) : b < 256 := by
    cases t with
    | leaf p =>
      obtain ⟨len, val⟩ := p
      -- NBytes.toList (leaf p) = leafBytes (len, val) by definitional equality
      have hb' : b ∈ NBytes.leafBytes (len, val) := hb
      exact leafBytes_lt len val b hb'
    | branch cs csz tot =>
      -- NBytes.toList (branch cs csz tot) = toListChildren leafBytes cs definitionally
      have hb' : b ∈ NTree.toListChildren NBytes.leafBytes cs := hb
      exact toList_lt_children cs b hb'
  termination_by sizeOf t

  private theorem toList_lt_children (cs : List NBytes) (b : Nat)
      (hb : b ∈ NTree.toListChildren NBytes.leafBytes cs) : b < 256 := by
    cases cs with
    | nil =>
      simp only [NTree.toListChildren_nil_eq, List.not_mem_nil] at hb
    | cons c rest =>
      simp only [NTree.toListChildren_cons_eq, List.mem_append] at hb
      rcases hb with hc | hrest
      · exact toList_lt_tree c b hc
      · exact toList_lt_children rest b hrest
  termination_by sizeOf cs
end

/-- Public wrapper: every element of `NBytes.toList t` is < 256. -/
theorem toList_lt (t : NBytes) (b : Nat) (hb : b ∈ t.toList) : b < 256 :=
  toList_lt_tree t b hb

-- ---------------------------------------------------------------------------
-- Auxiliary: list of bytes reduced modulo 256
-- ---------------------------------------------------------------------------

/-- If every element of `bs` is < 256, then `bs.map (· % 256) = bs`. -/
private theorem map_mod256_eq_id (bs : List Nat) (h : ∀ b ∈ bs, b < 256) :
    bs.map (· % 256) = bs := by
  -- Revert h so the IH includes it as a parameter
  revert h
  induction bs with
  | nil => intro _; rfl
  | cons b rest ih =>
    intro h
    have hb    : b % 256 = b := Nat.mod_eq_of_lt (h b (List.mem_cons_self _ _))
    have hrest : ∀ b' ∈ rest, b' < 256 :=
      fun b' hb' => h b' (List.mem_cons_of_mem _ hb')
    simp only [List.map_cons, hb, ih hrest]

-- ---------------------------------------------------------------------------
-- Sum of a list of ones
-- ---------------------------------------------------------------------------

/-- `(List.replicate n 1).sum = n`. -/
private theorem replicate_one_sum (n : Nat) : (List.replicate n 1).sum = n := by
  induction n with
  | zero => simp [List.replicate]
  | succ k ih => simp only [List.replicate_succ, List.sum_cons, ih]; omega

-- ---------------------------------------------------------------------------
-- toListChildren of a mapped list of single-byte leaves
-- ---------------------------------------------------------------------------

/-- Expanding bytes as single-byte leaves then re-collecting yields `bs.map (· % 256)`. -/
theorem toListChildren_map_singleLeaf (bs : List Nat) :
    NTree.toListChildren NBytes.leafBytes (bs.map (fun b => NTree.leaf (1, b))) =
    bs.map (· % 256) := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    -- leafBytes (1, b) = [b % 256] by definitional evaluation
    have hleaf : NBytes.leafBytes (1, b) = [b % 256] := rfl
    simp only [List.map_cons, NTree.toListChildren_cons_eq, NTree.toList_leaf_eq, hleaf,
               List.singleton_append]
    rw [ih]

-- ---------------------------------------------------------------------------
-- Main normal-form lemmas
-- ---------------------------------------------------------------------------

/-- `normalize t` is always well-formed. -/
theorem normalize_wf (t : NBytes) : (NBytes.normalize t).wf = true := by
  unfold NBytes.normalize
  rw [NBytes.wf_branch]
  refine ⟨?_, ?_, ?_⟩
  · simp [List.length_map, List.length_replicate]
  · exact replicate_one_sum _
  · generalize t.toList = bs
    induction bs with
    | nil => rfl
    | cons b rest ih =>
      simp only [List.map_cons, List.length_cons, List.replicate_succ, NTree.wfChildren_cons]
      exact ⟨rfl, rfl, ih⟩

/-- `toList (normalize t) = (toList t).map (· % 256)`.

    Holds by definitional reduction: `normalize t` is a flat branch, `toList` unfolds to
    `toListChildren leafBytes`, and each single-byte leaf contributes `[b % 256]`. -/
theorem normalize_toList_map (t : NBytes) :
    (NBytes.normalize t).toList = t.toList.map (· % 256) :=
  toListChildren_map_singleLeaf t.toList

/-- `toList (normalize t) = toList t` (bytes in `toList t` are already in [0, 255]). -/
theorem normalize_toList_eq (t : NBytes) : (NBytes.normalize t).toList = t.toList :=
  (normalize_toList_map t).trans (map_mod256_eq_id _ (fun b hb => toList_lt t b hb))

/-- `normalize a = normalize b ↔ a.toList = b.toList`.

    The ← direction is immediate from the definition (normalize only reads `toList`).
    The → direction uses `normalize_toList_eq` to cancel normalize on both sides. -/
theorem normalize_eq_iff (a b : NBytes) :
    NBytes.normalize a = NBytes.normalize b ↔ a.toList = b.toList := by
  constructor
  · intro h
    have := congrArg NBytes.toList h
    rwa [normalize_toList_eq, normalize_toList_eq] at this
  · intro h
    unfold NBytes.normalize
    rw [h]

end Silmaril.Proofs.Prelude.NBytes.Equiv
