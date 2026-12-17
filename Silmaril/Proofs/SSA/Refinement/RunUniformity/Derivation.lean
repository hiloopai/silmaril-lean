module

public import Silmaril.SSA.Refinement.RunUniformity.Derivation.Defs
import Silmaril.Proofs.SSA.Refinement.RunUniformity.Other

/-!
# The remaining condition for all revised SC derivations

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6, refinement §4.14
and ghost code, “`fix-unif` and `fix-sim` on the order on runs”, revision
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.RunOrder.SC.Std

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)
open _root_.SSA.Designated _root_.SSA.Designated.SC _root_.SSA.Designated.SC.Std
open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.RunUniformity
open Nom Pool SepAlg
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {R : Bool → CRuleD16 → Prop}

namespace Proofs

variable (x : OuterSquare A R)

private theorem reduce (sq : UniformDer.Square (poolEq A) x.K x.M x.M' x.t x.t' x.h) :
    let u := CTm.fix x.s x.t
    let v := x.h.ssubst (.fix x.s x.t')
    (CEqLab (poolEq A) x.L u v x.M ↔ Transfers x.M u v) ∧
      (¬ CEqLab (poolEq A) x.L u v x.M ↔ DelayFailure x.M u v x.h) := by
  have ds := validLabel_of_der x.ds.toCDer
  have dt := validLabel_of_der x.dt.toCDer
  have dt' := validLabel_of_der x.dt'.toCDer
  have dh := validLabel_of_der x.dh.toCDer
  have old := forget_square equivariantD16 noInventD16 Heap.w1 localActD16 sq
  have e := feedback_iff_pool equivariantD16 noInventD16 Heap.w1 localActD16 x.pure ds dt dt' dh sq
  exact ⟨e.trans (feedback_iff_budgets equivariantD16 noInventD16 Heap.w1 localActD16 x.pure ds dt dt' dh old
      (finiteBranching _) (finiteBranching _)),
    (not_congr e).trans (feedback_failure_iff_delay equivariantD16 noInventD16 Heap.w1 localActD16
      x.pure ds dt dt' dh old (finiteBranching _) (finiteBranching _))⟩

private theorem checked (ok : ∀ x : OuterSquare A R, UniformDer.Square (poolEq A) x.K x.M x.M' x.t x.t' x.h →
    Transfers x.M (.fix x.s x.t) (x.h.ssubst (.fix x.s x.t'))) : Sound A R := by
  intro j d
  refine RunOrder.Ref.CDerOn.induction_step (motive := fun j => j.Sem (fun _ => poolEq A) (effSem A))
    (fun c j hc s => ?_) d
  have der := (s.mono (fun _ p => p.1)).toOn hc
  by_cases hu : c = .fixUnif
  · subst c
    cases s with
    | @fixUnif b Γ ξ l k m m' L K M M' s h t t' pure ds dt dt' dh premise =>
      cases b with
      | false => exact CEq.sound_std_inner (j := .lab _ _ _ _) der
      | true =>
        let a : OuterSquare A R :=
          ⟨Γ, ξ, l, k, m, m', L, K, M, M', s, h, t, t', hc, pure, ds.1, dt.1, dt'.1, dh.1, premise.1⟩
        exact (reduce a premise.2).1.mpr (ok a premise.2)
  · have v := der.toCDer.valid equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid
      (EffGens.std equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (eff A) (eff_actValid A))
      (teqEq A) sat_teqEq_inner keepsEff_teqEq detSound_teqEq unif_teqEq
    have sat : ∀ b, (poolEq A).SatRun (effSem A) (eff A) (ax A) b := by
      rintro (_ | _)
      · exact sat_poolEq_inner_proved
      · exact sat_poolEq_proved
    exact RunOrder.Ref.RunUniformity.Proofs.other (poolEq A) equivariantD16 noInventD16 Heap.w1 localActD16
      specs_valid sat detSoundR_std (EqSem.poolR_unifN (thr A) equivariantD16 noInventD16 Heap.w1 localActD16)
      hu v (s.mono (fun _ p => p.2))

theorem sound_iff_budgets :
    Sound A R ↔ ∀ x : OuterSquare A R, Transfers x.M (.fix x.s x.t) (x.h.ssubst (.fix x.s x.t')) := by
  constructor
  · intro sound x
    exact (reduce x (sound _ x.premise)).1.mp (sound _ (.fixUnif x.enabled x.pure x.ds x.dt x.dt' x.dh x.premise))
  · exact fun h => checked (fun x _ => h x)

theorem unsound_iff_delay :
    ¬ Sound A R ↔ ∃ x : OuterSquare A R, UniformDer.Square (poolEq A) x.K x.M x.M' x.t x.t' x.h ∧
      DelayFailure x.M (.fix x.s x.t) (x.h.ssubst (.fix x.s x.t')) x.h := by
  constructor
  · intro bad
    by_contra no
    apply bad
    apply checked
    intro x sq
    obtain ⟨budget, delay⟩ := reduce x sq
    apply budget.mp
    by_contra fail
    exact no ⟨x, sq, delay.mp fail⟩
  · rintro ⟨x, sq, witness⟩ sound
    exact (reduce x sq).2.mpr witness (sound _ (.fixUnif x.enabled x.pure x.ds x.dt x.dt' x.dh x.premise))

end Proofs

end SSA.RunOrder.SC.Std
