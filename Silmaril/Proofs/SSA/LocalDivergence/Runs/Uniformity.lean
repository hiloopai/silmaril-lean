module

public import Silmaril.SSA.LocalDivergence.Runs.Uniformity.Defs
public import Silmaril.SSA.LocalDivergence.Runs.Tree.Thms

/-!
# Transport the four observations other than infinitely many marks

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
abbrev admitted (T : ThrModel I.toInterpretation N) (J : Set (X × Part 𝔸 W T.Fml)) :=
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

theorem restrict_square (h : Square (EqSemRuns.pool T he hi hw hl) Q J J' sc c c' τ) :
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

variable (h : Square (EqSemRuns.pool T he hi hw hl) Q J J' sc c c' τ)
  (base : sc ⊆ D) (arg : Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X))
  (mem : (x, p) ∈ Machine.namesPost (admitted T J) D)

include h base arg mem in
theorem reverse : LeRet I.Mt T.sem D (Tree.dagger c' (τ x)) (Tree.dagger c x) p :=
  LeRet.unif'_runs (restrict_square he hi hw hl h).toUnifHypR
    (fun V a r b s u => (h.commutes V a r b s ⟨u.1.1, u.2⟩).2.2.2) base arg mem

include h base arg mem in
theorem batches (n : ℕ) :
    EquivRet I.Mt T.sem D (Tree.bind (Tree.rounds c n x) (Tree.rmap τ)) (Tree.rounds c' n (τ x)) p :=
  let S := restrict_square he hi hw hl h
  ⟨LeRet.rounds_unif_runs S.toUnifHypR S.round n base arg mem,
    LeRet.rounds_unif'_runs S.toUnifHypR
      (fun V a r b s u => (h.commutes V a r b s ⟨u.1.1, u.2⟩).2.2.2) n base arg mem⟩

include h base arg mem in
/-- Transport four observations through any further comparison.
Use absence of a separating test only for infinitely many marks. -/
theorem complete (hf : Pool.RunLimit.FiniteOutcomes I.Mt) {v : T.Tr Y}
    (last : LeRet I.Mt T.sem D (Tree.dagger c' (τ x)) v p) (no : ¬ MarkTest T D (Tree.dagger c x) v p) :
    LeRet I.Mt T.sem D (Tree.dagger c x) v p := by
  let S := restrict_square he hi hw hl h
  let H := S.toUnifHypR
  have fin := showsFin_unif_runs H S.round base arg mem
  refine ⟨H.valid_dagger base arg mem, last.valid', ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro E _ U q t L o sub start sp fit w z yes
    exact last.shows.ends E U q t L o sub start sp (fits_one_iff.mp fit) w z
      (fin.ends E U q t L o sub start sp fit w z yes)
  · intro E _ U q t L o sub start sp fit z yes
    exact last.shows.covers E U q t L o sub start sp (fits_one_iff.mp fit) z
      (fin.covers E U q t L o sub start sp fit z yes)
  · intro E _ U q t L o sub start sp fit z yes
    exact last.shows.divAt E U q t L o sub start sp (fits_one_iff.mp fit) z
      (Pool.RunLimit.divAt H S.round hf (base.trans sub) (arg.mono (Finset.coe_subset.mpr sub))
        (H.hJ D U sub mem) start fit yes)
  · intro E act U q t L o sub start _ fit yes
    by_contra fail
    exact no ⟨E, act, U, q, t, L, o, sub, start, fit, yes, fail⟩
  · intro E _ U q t L o sub start sp fit z stuck
    obtain ⟨n, cut⟩ := stuck_cut (fun a => Tree.dagger c' (τ a)) stuck
    exact last.stuck E U q t L o sub start sp (fits_one_iff.mp fit) z
      ((LeRet.unif_cutOff_runs H S.round n base arg mem).stuck E U q t L o sub start sp
        (fits_one_iff.mp fit) z cut)

end Proofs
end SSA.Designated.Ref.RunLimit
