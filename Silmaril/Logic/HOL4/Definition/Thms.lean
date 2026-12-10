module

public import Silmaril.Logic.HOL4.Definition.Defs
import Silmaril.Proofs.Logic.HOL4.Definition

@[expose] public section

/-! # Unique model expansion and semantic conservativity -/

namespace Silmaril.Logic.HOL4.Definition

variable {O : TypeOps} {S : Signature O} (d : Definition S)

@[simp] theorem reduct_expand (M : Model S) : (d.expand M).reduct d.inclusion = M :=
  Proofs.Logic.HOL4.reduct_expand d M

theorem equation_iff (N : Model d.target) (σ : Fin d.scheme.params → Ty O 0) :
    (d.equation σ).closed N = true ↔
    N.value d.key d.scheme d.declared σ = d.meaning (N.reduct d.inclusion) σ :=
  Proofs.Logic.HOL4.equation_iff d N σ

/-- A verified native implementation interprets the lowered constant whenever
the kernel model satisfies the defining equation at that instance. -/
theorem eval_native (impl : d.Native) (agrees : impl = d.meaning)
    (K : KernelModel O) (σ : Fin d.scheme.params → Ty O 0)
    (holds : (kernelRoom O).Sat (.mk K) (d.equation σ).lower)
    {Γ : List (Ty O 0)} (ν : @HOL.FreeEnv _ K.families.toHOL) (ρ : Env K.families Γ) :
    @HOL.Eval _ _ K.families.toHOL K.terms _ (context Γ) ν ρ (d.ref σ).lower.tm
      (d.scheme.type.subst σ).lower (impl ((K.restrict d.target).reduct d.inclusion) σ) := by
  subst impl
  apply ((d.ref σ).eval_lower_iff K ν ρ _).2
  exact (d.equation_iff _ σ).1 ((sat_lower K _).1 holds)

theorem expand_models (M : Model S) (σ : Fin d.scheme.params → Ty O 0) :
    (d.equation σ).closed (d.expand M) = true :=
  Proofs.Logic.HOL4.expand_models d M σ

/-- Every model satisfying the instances is the canonical expansion of its reduct. -/
theorem expand_reduct (N : Model d.target) (h : ∀ σ, (d.equation σ).closed N = true) :
    d.expand (N.reduct d.inclusion) = N :=
  Proofs.Logic.HOL4.expand_reduct d N h

/-- Reflection as well as preservation, for arbitrary assertions in the old language. -/
theorem conservative (E : Set (Sentence S)) (p : Sentence S) :
    (room d.target).Entails (d.presentation E).axioms (p.map d.inclusion) ↔
      (room S).Entails E p :=
  Proofs.Logic.HOL4.conservative d E p

end Silmaril.Logic.HOL4.Definition
