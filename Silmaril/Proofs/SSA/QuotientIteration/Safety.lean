module

public import Silmaril.SSA.QuotientIteration.Defs
import Silmaril.SSA.Krishnaswami.Thread.SafeDNames.Thms

public section

namespace Silmaril.SSA.QuotientIteration.Proofs

open _root_.SSA Nom SepAlg PoolBisim
open scoped ProdAlg

universe u

variable {𝔸 W F : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 F]
    {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    {M : Machine 𝔸 S W} {sem : F → Set (Part 𝔸 W F)}
    {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable (H : Hypotheses M sem)

include H in
theorem safe_at {m : FsTree 𝔸 (thrSigF 𝔸 F S) X} (hs : Safe M sem m)
    {D : Finset 𝔸} (known : Supports (↑D : Set 𝔸) m.val) (p : Part 𝔸 W F) :
    Pool.SafeRet M sem D m.val p := by
  obtain ⟨s, h⟩ := hs
  have larger : Pool.SafeRet M sem (D ∪ s) m.val emp :=
    h.weaken Finset.subset_union_right (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
  have small := larger.forget_names (Q₀ := Set.univ) (S₀ := ∅) H.equivariant H.w1 H.formulas
    (supports_set fun _ _ _ _ => trivial) (supports_set fun _ _ _ no => no.elim)
    known (by simp [supp_emp])
  have atEmp : Pool.SafeRet M sem D m.val emp :=
    small.conseq (fun _ _ _ => trivial) (fun _ _ h => h.1)
  exact (atEmp.frame (join_comm (join_emp p))).conseq (fun _ _ _ => trivial)
    (fun _ _ h => by obtain ⟨_, _, no⟩ := h)

theorem safe_ret (x : X) : Safe M sem (FsTree.ret x) := by
  obtain ⟨D, known⟩ := (FsTree.ret (𝔸 := 𝔸) (S := thrSigF 𝔸 F S) x).2
  exact ⟨D, Machine.safeD_ret known trivial⟩

include H in
theorem safe_bind {m : FsTree 𝔸 (thrSigF 𝔸 F S) X}
    {f : X → FsTree 𝔸 (thrSigF 𝔸 F S) Y}
    (hm : Safe M sem m) (hf : FsTree.Adm f) (hs : ∀ x, Safe M sem (f x)) :
    Safe M sem (FsTree.bind m f) := by
  rw [Safe, FsTree.bind_val m hf]
  obtain ⟨D, known⟩ := m.2
  obtain ⟨s, suppF⟩ := hf
  refine ⟨D ∪ s, Machine.SafeD.bind suppF Finset.subset_union_right
    (safe_at H hm (known.mono (by simp)) emp) ?_⟩
  intro G x p hg hx _
  exact safe_at H (hs x)
    (suppF.apply_of (Finset.subset_union_right.trans hg) (Tree.supports_ret_iff.mp hx)) p

theorem post_univ {A B P : Type u} : (Set.univ : Set ((A ⊕ B) × P)) ⊆ sumPost Set.univ Set.univ := by
  rintro ⟨y | x, p⟩ _ <;> trivial

include H in
theorem safe_dagger {f : X → FsTree 𝔸 (thrSigF 𝔸 F S) (Y ⊕ X)}
    (hf : FsTree.Adm f) (hs : ∀ x, Safe M sem (f x)) (x : X) :
    Safe M sem (FsTree.dagger f x) := by
  rw [Safe, FsTree.dagger_val hf]
  obtain ⟨s, suppF⟩ := hf
  obtain ⟨D, known⟩ := (FsTree.ret (𝔸 := 𝔸) (S := thrSigF 𝔸 F S) x).2
  refine ⟨D ∪ s, Machine.SafeD.dagger (J := fun _ => Set.univ) suppF ?_
    Finset.subset_union_right (known.mono (by simp)) trivial⟩
  intro G z p hg hz _
  exact (safe_at H (hs z) (suppF.apply_of hg (Tree.supports_ret_iff.mp hz)) p).conseq
    (fun _ => post_univ) (fun _ => subset_rfl)

end Silmaril.SSA.QuotientIteration.Proofs
