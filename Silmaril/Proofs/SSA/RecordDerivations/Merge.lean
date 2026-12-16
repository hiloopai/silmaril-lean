module

public import Silmaril.Proofs.SSA.RecordDerivations.Forms

@[expose] public section
namespace SSA.RecordDerivations.Proofs
open SSA.Std Ref BasePreservation.Escape BaseStructure RecordSaturation
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k j : sig.LTy}
    {L K : LTyR (model N) Γ l} {M V W : LTyR (model N) Γ k}
    {t u : RTm (model N) Γ l (.lab k)}

private theorem anywhere {h : Anywhere t u} (d : Holds L t u M) (e : Holds K t u V) :
    Holds (L.meet K) t u (M.meet V) :=
  let a := both d e
  h a.1 a.2

private theorem reg {A : sig.Ty} {r s : RTm (model N) (A :: Γ) l .reg}
    {P : Assn (model N) (A :: Γ)} (h : Includes K L) (d : Proven (.eqReg L.wk r s P)) :
    Proven (.eqReg K.wk r s P) := by
  have b : Includes (K.wk (A := A)) L.wk := by
    intro γ x
    rw [LTyR.at_wk, LTyR.at_wk]
    exact h _ _
  exact (d.narrowEq (sub b)).effEq (LTyR.set_set ..)

private theorem lambdas {A : sig.Ty} {r s : RTm (model N) (A :: Γ) l .reg}
    {P Q : Assn (model N) (A :: Γ)} {φ ψ : Fx}
    (a : Proven (.eqReg L.wk r s P)) (b : Proven (.eqReg K.wk r s Q)) :
    Holds (L.meet K) (.lam r) (.lam s)
      ((LTyR.arr A P φ).meet (.arr A Q ψ)) :=
  .congLam (.orEq (reg (left L K) a) (reg (right L K) b))

/-- Match constructors by the endpoints, not by the choices of interfaces or
structural rules. The recursive hypothesis combines even unrelated stoups. -/
theorem Form.join (d : Form L t u M) (e : Form K t u V) :
    Holds (L.meet K) t u (M.meet V) := by
  induction d with
  | any h g => exact anywhere (h := h) g e.eqn
  | lam a b =>
    cases e with
    | any h g => exact anywhere (h := h) b.eqn g
    | lam f c => exact b.combine c (lambdas a f)
  | fst _ b ih =>
    cases e with
    | any h g => exact anywhere (h := h) b.eqn g
    | fst f c => exact b.combine c (Der.congFst (ih f))
  | snd _ b ih =>
    cases e with
    | any h g => exact anywhere (h := h) b.eqn g
    | snd f c => exact b.combine c (Der.congSnd (ih f))
  | pair _ _ b ih ik =>
    cases e with
    | any h g => exact anywhere (h := h) b.eqn g
    | pair f g c => exact b.combine c (Der.congPair (ih f) (ik g))
  | slet _ _ b ih ik =>
    cases e with
    | any h g => exact anywhere (h := h) b.eqn g
    | slet f g c => exact b.combine c (Der.congSletLab (ih f) (ik g))
  | fix _ _ b ih ik =>
    cases e with
    | any h g => exact anywhere (h := h) b.eqn g
    | fix f g c => exact b.combine c (Der.congFix (ih f) (ik g))

end SSA.RecordDerivations.Proofs
