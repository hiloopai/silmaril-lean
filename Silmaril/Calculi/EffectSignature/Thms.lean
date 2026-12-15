module

public import Silmaril.Calculi.EffectSignature.Defs
import Silmaril.Proofs.Calculi.EffectSignature.Representation

public section

namespace Silmaril.Calculi.EffectSignature

open SSABridge Isotope.LambdaSSA
open Isotope (Value)

variable {B Φ : Type} [types : HasTy Φ (Ty B)] {Γ : List (Ty B)} {A : Ty B}

/-- Represent every typed single-exit native region after the effectful opcode
injection. The native observation includes returns, faults and divergence. -/
theorem represents {r : Region Φ} (h : r.HasType Γ [A]) :
    ∃ a : Code types Γ A, Region.Obs.{0,0,0} (toRegion a) (r.mapInstr (inject types)) :=
  Proofs.represents h

/-- One intrinsic term works for every instruction relation, including
stateful and nondeterministic relations. -/
theorem term {x : Tm Φ} (h : x.HasType Γ A) :
    ∃ a : Code types Γ A, ∀ {α σ : Type}
      (instr : Φ → Value α → σ → Value α → σ → Prop) (env : Semantics.Env α) s v s',
      Eval types instr env a s v s' ↔ Semantics.Tm.Eval instr env x s v s' :=
  Proofs.term h

end Silmaril.Calculi.EffectSignature
