module

public import Silmaril.SSA.FreydInstitution.Equations

public section
namespace Silmaril.Proofs.SSA.FreydInstitution

open _root_.SSA Silmaril.SSA.CalculusInstitution
open Silmaril.SSA.FreydInstitution

variable {S T : Sig}

private theorem cast_equation {Γ Δ : Ctx T} {A B : T.Ty}
    (i : Γ = Δ) (j : A = B) (x y : Tm T .imp Γ A) :
    quoteDirect ⟨(Δ,B), cast (congrArg₂ (Tm T .imp) i j) x,
      cast (congrArg₂ (Tm T .imp) i j) y⟩ = quoteDirect ⟨(Γ,A),x,y⟩ := by
  cases i
  cases j
  rfl

theorem forget_natural (f : SigMap S T) (e : Equation encoded S) :
    forget (encodedMap f e) = directMap f (forget e) := by
  rcases e with ⟨⟨Γ,L,P⟩, a, b⟩
  induction a, b using Quotient.inductionOn₂ with
  | _ x y => exact cast_equation (map_ext f Γ P) (f.erase L).symm (f.tm x) (f.tm y)

theorem C_D_iff (e : Equation labelQ S) :
    C (D e) = e ↔ ∃ A, e.judgment.2 = (.arr A, .reg) := by
  constructor
  · intro h
    exact ⟨(D e).judgment.2, (congrArg (fun x => x.judgment.2) h).symm⟩
  · rcases e with ⟨⟨Γ,L,P⟩, a, b⟩
    rintro ⟨A,g⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj g
    exact (equations S).symm_apply_apply ⟨(Γ,.arr A,.reg),a,b⟩

theorem D_not_injective (S : Sig) : ¬ Function.Injective (D (S := S)) := by
  let L : S.LTy := .prod (.arr .unit) (.arr .unit)
  let a : Code [] L .reg := .inl .unit
  let e := (equations S).symm ⟨([],L,.reg),⟦a⟧,⟦a⟧⟩
  intro inj
  obtain ⟨_, h⟩ := (C_D_iff e).mp (inj (D_C (D e)))
  have impossible := (Prod.mk.inj h).1
  change LTy.prod _ _ = LTy.arr _ at impossible
  cases impossible

end Silmaril.Proofs.SSA.FreydInstitution
