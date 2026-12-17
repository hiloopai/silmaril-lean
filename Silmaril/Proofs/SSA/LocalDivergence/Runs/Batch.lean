module

public import Silmaril.SSA.LocalDivergence.Runs.Uniformity.Defs

/-!
# One separating observer for every finite batch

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

include he hi hw hl in
/-- Hand a returned input to the same resumption context independently
of the batch length. No step of this resumption counts as a mark. -/
theorem batch_test {y : X} (body : FunSupports (↑sc : Set 𝔸) c) (bound : sc ∪ supp x ⊆ D)
    (valid : ValidRuns I.Mt T.sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger c x) p)
    (test : MarkTest T D (Tree.dagger c x) (Tree.dagger c y) p) : BatchTest T D c x y p := by
  obtain ⟨E, _, U, q, t, L, o, sub, st, fit, inf, fail⟩ := test
  let σ := Cfg.one L t (Tree.dagger c x) p o
  let W₀ : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml) := fun _ => Set.univ
  obtain ⟨base, sx⟩ := Finset.union_subset_iff.mp (bound.trans sub)
  have arg := Machine.supports_ret_of_supp (S := thrSigF 𝔸 T.Fml I.sig) sx
  have k := st.known (valid.sup.mono (Finset.coe_subset.mpr sub))
  have s := (valid.valid hw sub st (stopOk_empty _) fit).sound
  have bd : BdrySound I.Mt T.sem E W₀ W₀ sc c id id t U U σ q x x p :=
    ⟨Finset.Subset.refl _, base, FMap.val_single_self _ _, k, s, rfl, trivial, trivial, arg, arg⟩
  obtain ⟨g, side⟩ := split_sideD16 bd.thr fit
  let R := E.resume I.Mt T.sem (Tree.go c) fun _ => False
  have hp := Model.mt_persAct hl hw
  have named : R.Named U := st.env.resume hw hp (Model.mt_equivariant he) (Model.mt_noInvent hi hw)
    T.sem_smul body.resume base (fun _ _ _ h => h)
  let peer := (σ.sansD16 t, g, q)
  refine ⟨R, inferInstance, U, peer, t, σ.toTbl, σ.tok.val t, sub, bd.start_of named (bd.sup_state side), ?_⟩
  intro n
  let u := Tree.rounds c n x
  refine ⟨split_fitsD16 bd.thr fit side u, ?_, ?_⟩
  · have br := bd.brelR side n
    have rel := br.frel (I := Sound I.Mt T.sem E) rfl s
    have yes := (resume_split_sound hw).inf rel inf
    exact inf_resume_iff.mpr (Sys3.inf_apart_false_iff.mpr yes)
  intro other
  apply fail
  have br := split_brelD16 (d := Tree.go c) bd.thr fit side (Finset.Subset.refl U) bd.ids (Tree.rounds c n y)
  rw [← Tree.dagger_rounds, Cfg.setThr_oneD16] at br
  exact (resume_merge hw hp).inf br (Sys3.inf_apart_false_iff.mp (inf_resume_iff.mp other))

theorem incomparable {y : X} (test : BatchTest T D c x y p) (n m : ℕ) :
    ¬ LeRet I.Mt T.sem D (Tree.rounds c n x) (Tree.rounds c m y) p := by
  intro le
  obtain ⟨E, _, U, q, t, L, o, sub, st, all⟩ := test
  exact (all m).2.2 (le.shows.infs E U q t L o sub st (stopOk_empty _) (all n).1 (all n).2.1)

theorem unequal {y : X} (test : BatchTest T D c x y p) (n m : ℕ) :
    Tree.rounds c n x ≠ Tree.rounds c m y := by
  obtain ⟨_, _, _, _, _, _, _, _, _, all⟩ := test
  exact fun eq => (all m).2.2 (eq ▸ (all n).2.1)

end Proofs
end SSA.Designated.Ref.RunLimit
