module

public import Silmaril.SSA.Krishnaswami.Tree.Action.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Tree/Fs.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Trees with a finite support

* `FsTree`: the trees with a finite support.  They are a nominal set, so a tree can be a
  result, or a part of the state of a loop.
* `Tree.fs`: a tree as one of them; `⊥` if it has no finite support.  `Tree.fs_val`, `Tree.smul_fs`.
-/

@[expose] public section

universe u

namespace SSA

open Nom

/-- The trees with a finite support. -/
def FsTree (𝔸 : Type*) (S : ActSig.{u}) [∀ k, MulAction (FinPerm 𝔸) (S.Arg k)]
    [∀ k, MulAction (FinPerm 𝔸) (S.Ret k)] (X : Type u) [MulAction (FinPerm 𝔸) X] : Type u :=
  {t : Tree S.R X // ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) t}

section Fs

variable {𝔸 : Type*} {S : ActSig.{u}} [∀ k, MulAction (FinPerm 𝔸) (S.Arg k)]
  [∀ k, MulAction (FinPerm 𝔸) (S.Ret k)] {X : Type u} [MulAction (FinPerm 𝔸) X]

instance : Nominal 𝔸 (FsTree 𝔸 S X) where
  smul π t := ⟨π • t.1, by
    obtain ⟨s, hs⟩ := t.2
    exact ⟨s.map π.toEmbedding, by rw [Finset.coe_map]; exact hs.smul π⟩⟩
  one_smul t := Subtype.ext (one_smul _ t.1)
  mul_smul π σ t := Subtype.ext (mul_smul π σ t.1)
  exists_supports t := by
    obtain ⟨s, hs⟩ := t.2
    exact ⟨s, fun π hπ => Subtype.ext (hs π hπ)⟩

theorem FsTree.smul_val (π : FinPerm 𝔸) (t : FsTree 𝔸 S X) : (π • t).1 = π • t.1 := rfl

open Classical in
variable (𝔸) in
/-- A tree as a tree with a finite support. -/
noncomputable def Tree.fs (t : Tree S.R X) : FsTree 𝔸 S X :=
  ⟨if ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) t then t else ⊥, by
    split_ifs with h
    · exact h
    · exact ⟨∅, fun π _ => Tree.smul_bot π⟩⟩

theorem Tree.fs_val {t : Tree S.R X} {s : Finset 𝔸} (h : Supports (↑s : Set 𝔸) t) :
    (Tree.fs 𝔸 t).1 = t :=
  ite_eq_left ⟨s, h⟩

theorem Tree.fs_val_of_not {t : Tree S.R X} (h : ¬ ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) t) :
    (Tree.fs 𝔸 t).1 = ⊥ :=
  ite_eq_right h

end Fs

end SSA
