module

public import Silmaril.SSA.MLIRSSA.CF.Blocks.Defs

public section

namespace Silmaril.Proofs.MLIRSSA.CF

open Silmaril.MLIRSSA.CF
open MLIR.Arith (Width Env Var)
open MLIR.Pure (Operands OpSignature Eval i1)
open MLIR.CF (Frame Edge Terminator Block)
open CategoryTheory

variable {O : OpSignature} {Γ A R : List Width} {D : List (List Width)}

theorem fields_payload : {A : List Width} → (vs : Env A) → fields A (payload vs) = vs
  | [], .nil => rfl
  | [_], .cons _ .nil => rfl
  | _ :: _ :: _, .cons x xs => congrArg (Env.cons x) (fields_payload xs)

theorem payload_fields : (A : List Width) → (p : Payload A) → payload (fields A p) = p
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: _ :: _, (x, xs) => congrArg (Prod.mk x) (payload_fields _ xs)

theorem read_reply (ev : Eval O) :
    {D : List (List Width)} → (r : Reply D R) → readReply ev R D (reply ev r) = r
  | [], .inl ⟨l, _⟩ => nomatch l
  | [], .inr vs => congrArg Sum.inr (fields_payload vs)
  | _ :: _, .inl ⟨.head, vs⟩ =>
      congrArg (fun v => Sum.inl (Frame.mk Label.head v)) (fields_payload vs)
  | A :: _, .inl ⟨.tail l, vs⟩ => congrArg (liftReply A) (read_reply ev (.inl ⟨l, vs⟩))
  | A :: _, .inr vs => congrArg (liftReply A) (read_reply ev (.inr vs))

theorem reply_read (ev : Eval O) :
    (D : List (List Width)) → (y : (interp ev).ty (SSA.lty (targets O D R)).erase) →
      reply ev (readReply ev R D y) = y
  | [], .inl e => nomatch e
  | [], .inr p => congrArg Sum.inr (payload_fields _ p)
  | _ :: _, .inr p => congrArg Sum.inr (payload_fields _ p)
  | A :: D, .inl t => by
    have h (z : Reply D R) : reply ev (liftReply A z) = Sum.inl (reply ev z) := by
      cases z <;> rfl
    exact (h _).trans (congrArg Sum.inl (reply_read ev D t))

section

variable {S : SSA.Sig} (I : SSA.Interp S SSA.TypeModel.rel.{0})
  {X J : SSA.Ctx S} {L : S.LTy} {T U : S.Ty}

theorem project (l : SSA.Var J T) (t : SSA.Lbl S X L (SSA.lty J)) (d : I.ctx X) (v : I.ty T) :
    I.interpL (SSA.LTm.proj l t) (d, v) = I.interpL t (d, tag I l v) := by
  induction l with
  | z => rfl
  | s l ih => exact ih (.fst t) v

theorem br (l : SSA.Var J T) (v : SSA.Tm S .pure X T) (d : I.ctx X) :
    I.interpL (SSA.Rgn.br l v).tr d = {tag I l (I.interpP v d)} :=
  project I l .stoup d (I.interpP v d)

theorem letPure (t : SSA.Tm S .pure X T) (r : SSA.Rgn S (T :: X) J) (d : I.ctx X) :
    I.interpL (SSA.Rgn.let_ t r).tr d = I.interpL r.tr (d, I.interpP t d) := by
  rw [SSA.Rgn.tr, I.interpL_C, I.interp_pure]
  exact congrFun (SSA.TypeModel.Rel.pure_bind _ _) d

theorem casePure (t : SSA.Tm S .pure X (.sum T U)) (l : SSA.Rgn S (T :: X) J)
    (r : SSA.Rgn S (U :: X) J) (d : I.ctx X) :
    I.interpL (SSA.Rgn.case t l r).tr d =
      Sum.elim (fun a => I.interpL l.tr (d, a)) (fun b => I.interpL r.tr (d, b))
        (I.interpP t d) := by
  rw [SSA.Rgn.tr, I.interpL_C, I.interp_pure, SSA.Interp.interpL, I.interpL_ren, I.interpL_ren]
  simp only [I.ren_lift, I.ren_wk]
  rw [SSA.TypeModel.rel.pure_bind, SSA.Interp.interpP]
  rfl

end

variable (ev : Eval O) {X : SSA.Ctx (vocab O)} {ρ : Refs O Γ X}
  {e : Env Γ} {d : (interp ev).ctx X}

theorem agree_weaken {T : (vocab O).Ty} (h : Agrees ev ρ e d) (v : (interp ev).ty T) :
    Agrees ev (weaken (B := T) ρ) e (d, v) :=
  fun x => h x

theorem agree_extend {w : Width} (h : Agrees ev ρ e d) (v : Word w) :
    Agrees ev (extend ρ) (.cons v e) (d, v) := by
  intro _ x
  cases x with
  | here => rfl
  | there x => exact h x

theorem args_eval (h : Agrees ev ρ e d) :
    {A : List Width} → (vs : Operands Γ A) →
      (interp ev).interpP (args ρ vs).tm d = payload (vs.eval e)
  | [], .nil => rfl
  | [_], .cons x .nil => by
    simp only [args, SSA.Ord.Val.tm]
    erw [SSA.Interp.interpP]
    exact h x
  | _ :: _ :: _, .cons x xs => by
    simp only [args, SSA.Ord.Val.tm]
    erw [SSA.Interp.interpP]
    erw [SSA.Interp.interpP]
    exact congrArg₂ Prod.mk (h x) (args_eval h xs)

theorem jump_eval (h : Agrees ev ρ e d) (q : Edge (Label D) Γ) :
    (interp ev).interpL (jump (R := R) ρ q).rgn.tr d = {reply ev (.inl (q.eval e))} := by
  unfold jump
  rw [SSA.Ord.Tmr.rgn, br, args_eval ev h]
  rfl

theorem pop_eval (p : (vocab O).POp) (vs : SSA.Ord.Val (vocab O) X ((vocab O).psrc p))
    {Y J : SSA.Ctx (vocab O)} (next : SSA.Ord.Blk (vocab O) ((vocab O).ptrg p :: X) Y J)
    (d : (interp ev).ctx X) :
    (interp ev).interpL (SSA.Ord.Blk.pop p vs next).rgn.tr d =
      (interp ev).interpL next.rgn.tr (d, (interp ev).pop p ((interp ev).interpP vs.tm d)) := by
  have he := letPure (interp ev) (.pop p vs.tm) next.rgn d
  rw [SSA.Interp.interpP] at he
  exact he

theorem terminate_eval (h : Agrees ev ρ e d) (t : Terminator (Label D) R Γ) :
    (interp ev).interpL (terminate ρ t).2.rgn.tr d = {reply ev (t.eval e)} := by
  cases t with
  | br q => exact jump_eval ev h q
  | ret vs =>
    exact (br (interp ev) (finish O D R) (args ρ vs).tm d).trans
      (congrArg (fun y => {tag (interp ev) (finish O D R) y}) (args_eval ev h vs))
  | condBr x l r =>
    simp only [terminate]
    rw [pop_eval]
    let b : PUnit ⊕ PUnit := if (e.get x).getLsbD 0 then .inl .unit else .inr .unit
    have hb : (interp ev).pop Prim.test ((interp ev).interpP (SSA.Ord.Val.var (ρ x)).tm d) = b := by
      erw [SSA.Ord.Val.tm, SSA.Interp.interpP]
      exact congrArg (fun y : Word i1 => if y.getLsbD 0 then Sum.inl PUnit.unit else Sum.inr PUnit.unit)
        (h x)
    erw [hb]
    let refs : Refs O Γ (.unit :: .sum .unit .unit :: X) := weaken (weaken ρ)
    change (interp ev).interpL
      (SSA.Rgn.case (ε := .pure) (.var .z) (jump (R := R) refs l).rgn (jump refs r).rgn).tr (d, b) = _
    erw [casePure, SSA.Interp.interpP]
    change Sum.elim _ _ b = _
    have h' : Agrees ev refs e ((d, b), PUnit.unit) :=
      agree_weaken ev (T := .unit) (agree_weaken ev (T := .sum .unit .unit) h b) .unit
    cases he : (e.get x).getLsbD 0 <;> simp only [b, Terminator.eval, he, Bool.false_eq_true,
      ↓reduceIte, Sum.elim_inl, Sum.elim_inr] at *
    · exact jump_eval ev h' r
    · exact jump_eval ev h' l

theorem lower_eval (h : Agrees ev ρ e d) (b : Block O (Label D) Γ R) :
    (interp ev).interpL (lower ρ b).2.rgn.tr d = {reply ev (execute ev b e)} := by
  induction b generalizing X with
  | terminator t => exact terminate_eval ev h t
  | letOp p vs rest ih =>
    simp only [lower]
    rw [pop_eval, args_eval ev h]
    have hp : (interp ev).pop (Prim.op p) (payload (vs.eval e)) = ev p (vs.eval e) :=
      congrArg (ev p) (fields_payload (vs.eval e))
    erw [hp]
    exact ih (agree_extend ev h _)

end Silmaril.Proofs.MLIRSSA.CF
