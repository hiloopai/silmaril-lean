module

public import Silmaril.SSA.HeapTypicality.Terms.Thms
import Silmaril.Proofs.SSA.HeapTypicality.Transfer
import Silmaril.Proofs.SSA.HeapTypicality.Graph

/-! The remaining obligations for the fixed-class sequential C1. -/

public section

namespace SSA.HeapTypicality.Proofs

open Ref SSA.Std Terms Silmaril.SSA.AssertionCompleteness

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}

private theorem stdPost (L : LTyR (model N) Γ l) : post N (distinguished N) L = L := by
  induction L with
  | top | arr => rfl
  | prod L M h k => exact congrArg₂ LTyR.prod h k

theorem criterion (I : Class N) :
    (language N).C1 (distinguished N) (specs N) (effects N) ↔
      ∀ {Γ l} (L : LTyR (model N) Γ l) (P : Assn (model N) Γ),
        (∀ r, TypReg L (realize (model N) r) P → ∃ t : Region L P, t.term = r) ∧
          Function.Injective (interpret (L := L) (P := P) I) := by
  constructor
  · intro c Γ l L P
    have der (r s : Reg sig Γ l) (h : EqReg L (realize (model N) r) (realize (model N) s) P) :
        Der (specs N) (effects N) (.eqReg L (realize (model N) r) (realize (model N) s) P) := by
      have eq : (language N).Valid (distinguished N) L r s P := by
        change EqReg (post N (distinguished N) L) _ _ _
        rwa [stdPost]
      have d := c L r s P (typical L r s P eq)
      change Der _ _ (.eqReg (post N (distinguished N) L) _ _ _) at d
      rwa [stdPost] at d
    refine ⟨fun r ht => ⟨⟨r, der r r (eqReg_iff.mpr ⟨ht, ht, fun _ _ _ _ _ _ => rfl⟩)⟩, rfl⟩, ?_⟩
    intro r s
    induction r using Quotient.inductionOn with | _ r =>
    induction s using Quotient.inductionOn with | _ s =>
    intro he
    rw [uniform I (distinguished N), uniform I (distinguished N)] at he
    apply Quotient.sound
    refine der _ _ ⟨(sound r.cert).1, (sound s.cert).1, fun γ w hw g z hj => ?_⟩
    exact congrArg (fun f : Observation l P => f γ w hw g z hj) he
  · intro h Γ l L r s P he
    have eq := he (distinguished N)
    let L' : LTyR (model N) Γ l := (language N).post (distinguished N) L
    let P' : Assn (model N) Γ := (language N).pre (distinguished N) P
    obtain ⟨repr, inj⟩ := h L' P'
    obtain ⟨x, rfl⟩ := repr r eq.1.typ
    obtain ⟨y, rfl⟩ := repr s eq.2.1.typ
    suffices e : Quotient.mk' x = Quotient.mk' y from Quotient.exact e
    apply inj
    rw [uniform I (distinguished N), uniform I (distinguished N)]
    funext γ w hw g z hj
    exact eq.2.2 γ w hw g z hj

end SSA.HeapTypicality.Proofs
