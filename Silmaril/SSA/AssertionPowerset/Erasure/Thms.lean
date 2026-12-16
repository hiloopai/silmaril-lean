module

public import Silmaril.SSA.AssertionPowerset.Erasure.Defs
import Silmaril.Proofs.SSA.AssertionPowerset.Erasure.Laws

@[expose] public section

namespace Silmaril.SSA.AssertionPowerset.Spec

universe u
variable {H : Type u} [SSA.SepAlg H] {S : SSA.Sig} (C : Spec H S)
    {Γ : SSA.Ctx S} {L : S.LTy} {P : S.CTy}

theorem restore_forget (γ : C.Env Γ) : C.restore (C.forget γ) = γ :=
  Proofs.restore_forget C γ

theorem forget_restore (γ : C.impl.ctx Γ) : C.forget (C.restore γ) = γ :=
  Proofs.forget_restore C γ

theorem value {Γ : SSA.Ctx S} {A : S.Ty} (v : SSA.Tm S .pure Γ A) (γ : C.Env Γ) :
    C.interp.interpP v γ = C.impl.interpP v (C.forget γ) :=
  Proofs.value C v γ

/-- (S1, §6.4) Executing the term does not consult the contracts. -/
theorem run_eq_erased (t : SSA.LTm S Γ L P) (γ : C.Env Γ) (x : C.Arg P) :
    C.run t γ x = C.erased t γ x :=
  Proofs.run_eq_erased C t γ x

end Silmaril.SSA.AssertionPowerset.Spec
