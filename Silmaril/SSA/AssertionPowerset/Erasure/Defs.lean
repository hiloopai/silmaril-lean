module

public import Silmaril.SSA.AssertionPowerset.Refinement.Thms

/-! # Erasure to the original powerset interpretation (§6.4) -/

@[expose] public section

namespace Silmaril.SSA.AssertionPowerset.Spec

universe u
variable {H : Type u} [SSA.SepAlg H] {S : SSA.Sig} (C : Spec H S)
    {Γ : SSA.Ctx S} {L : S.LTy} {P : S.CTy}

/-- Context objects of different interpretations are only propositionally
equal. This change of representation leaves every variable untouched. -/
def forget : {Γ : SSA.Ctx S} → C.Env Γ → C.impl.ctx Γ
  | [], γ => γ
  | _ :: _, γ => (forget γ.1, γ.2)

def restore : {Γ : SSA.Ctx S} → C.impl.ctx Γ → C.Env Γ
  | [], γ => γ
  | _ :: _, γ => (restore γ.1, γ.2)

def applyImpl : (P : S.CTy) → C.impl.LSem (C.impl.ctx Γ) (C.Exit L) P →
    C.impl.ctx Γ → C.Arg P → Beh H (C.Exit L)
  | .reg, r, γ, _ => r γ
  | .lab _, t, γ, x => t (γ, x)

noncomputable abbrev erased (t : SSA.LTm S Γ L P) (γ : C.Env Γ) (x : C.Arg P) :=
  C.applyImpl P (C.impl.interpL t) (C.forget γ) x

end Silmaril.SSA.AssertionPowerset.Spec
