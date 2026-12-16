module

public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.OpSpec.Defs
import Silmaril.Proofs.SSA.KrishnaswamiOpSpecs.Conc.OpSpec

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/OpSpec.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W}

namespace OpSpec

variable {T : ThrModel I 𝒩} {f : S.EOp} (sp : OpSpec T f) {Γ : Ctx S}

variable {sp}

/-- The exchange is about the value of the argument, where the frame has a part. -/
theorem Exch.congrOn {a : sp.AnnIn Γ} {v v' : Tm S .pure Γ (S.esrc f)} {e : Tm S .pure Γ sp.G}
    {F : CAssn T Γ} {F' : CAssn T (S.etrg f :: Γ)} (h : Exch a v e F F')
    (hv : ∀ γ, (F.sat γ).Nonempty → I.val v γ = I.val v' γ) : Exch a v' e F F' :=
  Exch.proof_congrOn h hv

end OpSpec

namespace Spec

variable {T : ThrModel I 𝒩} {f : S.EOp} (sp : Spec I f) {Γ : Ctx S}

/-- At the lift of an action the exchange says that the frame gives the rest.  The two differ by
the unit law of `∗`, which is not here: the statement is of the sets. -/
theorem lift_exch_iff (a : (sp.lift T).AnnIn Γ) (v : Tm S .pure Γ (S.esrc f))
    (e : Tm S .pure Γ sp.G) (F : CAssn T Γ) (F' : CAssn T (S.etrg f :: Γ)) :
    OpSpec.Exch a v e F F' ↔ F.wk.Entails F' :=
  proof_lift_exch_iff sp a v e F F'

end Spec

@[simp] theorem Specs.lift_sp {T : ThrModel I 𝒩} (Sg : Specs I) (f : S.EOp) :
    (Sg.lift (T := T)).sp f = (Sg.sp f).lift T := rfl

@[simp] theorem Specs.lift_fresh {T : ThrModel I 𝒩} (Sg : Specs I) (f : S.EOp) :
    (Sg.lift (T := T)).fresh f = Sg.fresh f := rfl

end Ref

end SSA.Designated
