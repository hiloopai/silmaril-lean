module

public import Silmaril.Proofs.SSA.LocalDivergence.Runs.Uniformity
public import Silmaril.Proofs.SSA.LocalDivergence.Runs.Batch

/-!
# Extract a separating observer of two inputs to the same source loop

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.15,
row 5 and the plan at `153324c3c2e422a8ec4db99276edf78bd1c7926d`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.Ref.RunLimit

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 B W} {T : ThrModel I.toInterpretation N}
  {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 𝔸 W) (hl : ∀ a, I.mach.LocalAct a)
  {Q : Set (Y × Part 𝔸 W T.Fml)} {J : Set (X × Part 𝔸 W T.Fml)}
  {J' : Set (Z × Part 𝔸 W T.Fml)} {sc D : Finset 𝔸}
  {c : X → T.Tr (Y ⊕ X)} {c' : Z → T.Tr (Y ⊕ Z)} {τ : X → Z}
  {x : X} {p : Part 𝔸 W T.Fml}

namespace Proofs
open Pool.UniformSwap.Contact

variable (hf : Pool.RunLimit.FiniteOutcomes I.Mt) (h : Square (EqSemRuns.pool T he hi hw hl) Q J J' sc c c' τ)
  (no : ¬ SourceTest T J sc c τ)

include hf h in
/-- Isolate the witness for this particular ordered pair of names. -/
theorem compare_swap {i j : 𝔸} (sub : sc ∪ supp x ⊆ D) (add : j ∈ D)
    (mem : (x, p) ∈ Machine.namesPost (admitted T J) D) (ok : PrivateSwap sc τ x p i j)
    (same : ¬ SwapWitness T J sc c τ D x p i j) :
    LeRet I.Mt T.sem D (Tree.dagger c x) (Tree.dagger c (FinPerm.swap i j • x)) p := by
  obtain ⟨eq, other, sy, _⟩ := swap_data (restrict_square he hi hw hl h) sub add mem ok
  obtain ⟨base, sx⟩ := Finset.union_subset_iff.mp sub
  have ax := Machine.supports_ret_of_supp (S := thrSigF 𝔸 T.Fml I.sig) sx
  have ay := Machine.supports_ret_of_supp (S := thrSigF 𝔸 T.Fml I.sig) sy
  have back := reverse he hi hw hl h base ay other
  rw [eq] at back
  apply complete he hi hw hl h base ax mem hf back
  intro test
  apply same
  refine ⟨sub, add, ⟨mem.1.1, mem.2⟩, ok, sy, ⟨other.1.1, other.2⟩, eq, ?_, test,
    batch_test he hi hw hl h.left sub (reverse he hi hw hl h base ax mem).valid' test⟩
  intro n
  have a := batches he hi hw hl h base ax mem n
  have b := batches he hi hw hl h base ay other n
  rw [eq] at b
  exact ⟨a.1.trans b.2, b.1.trans a.2⟩

include hf h no in
private theorem swaps : SwapInvariant I.Mt T.sem (admitted T J) sc c τ := by
  intro D x p i j sub add mem ok
  refine ⟨compare_swap he hi hw hl hf h sub add mem ok (fun w => no ⟨_, _, _, _, _, w⟩), ?_⟩
  obtain ⟨_, my, sy, inv⟩ := swap_data (restrict_square he hi hw hl h) sub add mem ok
  have iy := sub (Finset.mem_union_right _ (Finset.mem_sdiff.mp ok.1).1)
  have cmp := compare_swap he hi hw hl hf h (Finset.union_subset (Finset.subset_union_left.trans sub) sy)
    iy my inv (fun w => no ⟨_, _, _, _, _, w⟩)
  have exchange : FinPerm.swap j i = (FinPerm.swap i j)⁻¹ := by
    rw [FinPerm.swap_inv]
    apply FinPerm.ext
    intro k
    change Equiv.swap j i k = Equiv.swap i j k
    rw [Equiv.swap_comm]
  rwa [exchange, inv_smul_smul] at cmp

/-- Use the original return post and the order on runs. The
separating test is extracted at this very entry. -/
theorem alternative (hf : Pool.RunLimit.FiniteOutcomes I.Mt)
    (h : Square (EqSemRuns.pool T he hi hw hl) Q J J' sc c c' τ)
    (base : sc ⊆ D) (arg : Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X)) (mem : (x, p) ∈ Machine.namesPost J D) :
    (EqSemRuns.pool T he hi hw hl).Rel (Machine.namesPost Q) (fun _ => ∅) D
      (Tree.dagger c x) (Tree.dagger c' (τ x)) p ∨
    MarkTest T D (Tree.dagger c x) (Tree.dagger c' (τ x)) p ∧
      SourceTest T J sc c τ ∧ Recurs I.Mt T.sem J sc c τ := by
  have image := supports_ret_image h.map base arg
  by_cases st : HasStart I.sig Y T.sem D p
  swap
  · have s := supports_dagger_of h.left base arg
    have t := supports_dagger_of h.right base image
    exact .inl ⟨ValidRuns.of_not_hasStart st s, ValidRuns.of_not_hasStart st t,
      LeR.of_not_hasStart st s t, LeR.of_not_hasStart st t s⟩
  have S := restrict_square he hi hw hl h
  have H := S.toUnifHypR
  have e : (x, p) ∈ Machine.namesPost (admitted T J) D := ⟨⟨mem.1, st.cast.any⟩, mem.2⟩
  by_cases test : MarkTest T D (Tree.dagger c x) (Tree.dagger c' (τ x)) p
  · right
    refine ⟨test, ?_⟩
    obtain ⟨E, _, U, q, t, L, o, sub, start, fits, yes, fail⟩ := test
    have names := (Finset.union_subset base (Machine.supported_ret_subset arg)).trans sub
    constructor
    · by_contra no
      exact fail (infs_of_swapInvariant S (swaps he hi hw hl hf h no) names e.1 start fits yes)
    by_contra no
    have clean : ¬ Recurs I.Mt T.sem (admitted T J) sc c τ := fun bad => no (bad.mono (fun _ r => r.1))
    exact fail (infs_of_not_recurs S clean names e.1 start fits yes)
  left
  have left := ValidRuns.dagger hw H.hM H.hE H.hI T.sem_smul
    (fun _ _ sub => monotone_namesPost Q sub) h.left h.valid base arg mem
  have right := ValidRuns.dagger hw H.hM H.hE H.hI T.sem_smul
    (fun _ _ sub => monotone_namesPost Q sub) h.right h.valid' base image
    ⟨h.transport x p mem.1 st.cast.any, mem.2⟩
  have back := reverse he hi hw hl h base arg e
  exact ⟨left, right, complete he hi hw hl h base arg e hf (LeR.refl back.valid) test, back⟩

theorem obstruction (hf : Pool.RunLimit.FiniteOutcomes I.Mt)
    (bad : ¬ (EqSemRuns.pool T he hi hw hl).Unif) : MarkedObstruction (EqSemRuns.pool T he hi hw hl) := by
  by_contra no
  apply bad
  intro X Y Z nX nY nZ Q J J' sc c c' τ hQ hJ hJ' hc hc' hτ tr _ v v' eq D x p base arg mem
  let h : Square (EqSemRuns.pool T he hi hw hl) Q J J' sc c c' τ := ⟨hQ, hJ, hJ', hc, hc', hτ, tr, v, v', eq⟩
  rcases alternative he hi hw hl hf h base arg mem with done | ⟨test, src, recurs⟩
  · exact done
  exact (no ⟨X, Y, Z, nX, nY, nZ, Q, J, J', sc, c, c', τ, h, src, recurs,
    D, x, p, Finset.union_subset base (Machine.supported_ret_subset arg), mem, test⟩).elim

end Proofs
end SSA.Designated.Ref.RunLimit
