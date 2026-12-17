module

public import Silmaril.SSA.LocalDivergence.Runs.Uniformity.Defs
public import Silmaril.SSA.LocalDivergence.Runs.Tree.Thms

/-!
# Extract a separating observer for the unrestricted semantic square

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

/-- Restrict the invariant just where a run can start. -/
private abbrev admitted (T : ThrModel I.toInterpretation N) (J : Set (X × Part 𝔸 W T.Fml)) :=
  {u | u ∈ J ∧ HasStart I.sig X T.sem ∅ u.2}

include he hi hw hl in
private theorem restrict_post {u : T.Tr (Y ⊕ X)}
    (v : ValidRuns I.Mt T.sem (fun V => sumPost (Machine.namesPost Q V) (Machine.namesPost J V))
      (fun _ => ∅) D u p) :
    ValidRuns I.Mt T.sem (fun V => sumPost Set.univ (Machine.namesPost (admitted T J) V))
      (fun _ => ∅) D u p := by
  have keep := v.hasStart hw (Model.mt_persAct hl hw) (Model.mt_equivariant he)
    (Model.mt_noInvent hi hw) T.sem_smul
    (fun _ _ h => monotone_sumPost (monotone_namesPost Q) (monotone_namesPost J) h)
  refine keep.conseq ?_ (fun _ => subset_rfl)
  rintro U ⟨a | b, r⟩ ⟨val, start⟩
  · trivial
  exact ⟨⟨val.1, start.cast⟩, val.2⟩

private theorem restrict_square (h : Square (EqSemRuns.pool T he hi hw hl) Q J J' sc c c' τ) :
    RunSquare I.Mt T.sem (admitted T J) (Machine.namesPost (admitted T J')) sc c c' τ where
  hW := hw
  hM := Model.mt_persAct hl hw
  hE := Model.mt_equivariant he
  hI := Model.mt_noInvent hi hw
  hsem := T.sem_smul
  hJ := fun _ _ sub => monotone_namesPost _ sub
  hJ' := fun _ _ sub => monotone_namesPost _ sub
  hcs := h.left
  hcs' := h.right
  hτs := h.map
  hc := fun V a r base arg e => restrict_post he hi hw hl (h.valid V a r base arg ⟨e.1.1, e.2⟩)
  hc' := fun V b r base arg e => restrict_post he hi hw hl (h.valid' V b r base arg ⟨e.1.1, e.2⟩)
  hτJ := fun _ a r e => ⟨⟨h.transport a r e.1.1 e.1.2.cast, e.1.2.cast⟩, e.2⟩
  stable := by
    rintro π fix a r ⟨e, fit⟩
    refine ⟨?_, fit.smul T.sem_smul π⟩
    rw [← h.leftSupp π fix]
    exact Set.smul_mem_smul_set e
  round := fun V a r base arg e => (h.commutes V a r base arg ⟨e.1.1, e.2⟩).2.2.1

/-- Use the original return post and the order on runs. The
separating test is extracted at this very entry. -/
theorem alternative (hf : Pool.RunLimit.FiniteOutcomes I.Mt)
    (h : Square (EqSemRuns.pool T he hi hw hl) Q J J' sc c c' τ)
    (base : sc ⊆ D) (arg : Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X)) (mem : (x, p) ∈ Machine.namesPost J D) :
    (EqSemRuns.pool T he hi hw hl).Rel (Machine.namesPost Q) (fun _ => ∅) D
      (Tree.dagger c x) (Tree.dagger c' (τ x)) p ∨
    MarkTest T D (Tree.dagger c x) (Tree.dagger c' (τ x)) p ∧ Recurs I.Mt T.sem J sc c τ := by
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
    by_contra no
    have clean : ¬ Recurs I.Mt T.sem (admitted T J) sc c τ := fun bad => no (bad.mono (fun _ r => r.1))
    obtain ⟨E, _, U, q, t, L, o, sub, start, fits, yes, fail⟩ := test
    exact fail (infs_of_not_recurs S clean ((Finset.union_subset base (Machine.supported_ret_subset arg)).trans sub)
      e.1 start fits yes)
  left
  have left := ValidRuns.dagger hw H.hM H.hE H.hI T.sem_smul
    (fun _ _ sub => monotone_namesPost Q sub) h.left h.valid base arg mem
  have right := ValidRuns.dagger hw H.hM H.hE H.hI T.sem_smul
    (fun _ _ sub => monotone_namesPost Q sub) h.right h.valid' base image
    ⟨h.transport x p mem.1 st.cast.any, mem.2⟩
  have reverse := LeRet.unif'_runs H (fun V a r b s u => (h.commutes V a r b s ⟨u.1.1, u.2⟩).2.2.2) base arg e
  have fin := showsFin_unif_runs H S.round base arg e
  refine ⟨left, right, ⟨reverse.valid', reverse.valid, ⟨fin.ends, fin.covers, ?_, ?_⟩, ?_⟩, reverse⟩
  · intro E _ U q t L o sub start _ fits z yes
    exact Pool.RunLimit.divAt H S.round hf (base.trans sub) (arg.mono (Finset.coe_subset.mpr sub))
      (H.hJ D U sub e) start fits yes
  · intro E act U q t L o sub start _ fits yes
    by_contra fail
    exact test ⟨E, act, U, q, t, L, o, sub, start, fits, yes, fail⟩
  · intro E _ U q t L o sub start sp fits z stuck
    obtain ⟨n, cut⟩ := stuck_cut (fun a => Tree.dagger c' (τ a)) stuck
    exact (LeRet.unif_cutOff_runs H S.round n base arg e).stuck E U q t L o sub start sp
      (fits_one_iff.mp fits) z cut

theorem obstruction (hf : Pool.RunLimit.FiniteOutcomes I.Mt)
    (bad : ¬ (EqSemRuns.pool T he hi hw hl).Unif) : MarkedObstruction (EqSemRuns.pool T he hi hw hl) := by
  by_contra no
  apply bad
  intro X Y Z nX nY nZ Q J J' sc c c' τ hQ hJ hJ' hc hc' hτ tr _ v v' eq D x p base arg mem
  let h : Square (EqSemRuns.pool T he hi hw hl) Q J J' sc c c' τ := ⟨hQ, hJ, hJ', hc, hc', hτ, tr, v, v', eq⟩
  rcases alternative he hi hw hl hf h base arg mem with done | ⟨test, recurs⟩
  · exact done
  exact (no ⟨X, Y, Z, nX, nY, nZ, Q, J, J', sc, c, c', τ, h, recurs,
    D, x, p, Finset.union_subset base (Machine.supported_ret_subset arg), mem, test⟩).elim

end Proofs
end SSA.Designated.Ref.RunLimit
