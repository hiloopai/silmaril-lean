module

public import Silmaril.Proofs.SSA.RegionExchange.Paths

@[expose] public section

namespace Silmaril.SSA.RegionExchange.Proofs

open _root_.SSA AssertionPowerset AssertionPowerset.Spec SSA.SepAlg
universe u
variable {H : Type u} [SepAlg H] {S : Sig} {C : Spec H S} {G : C.Schemas}
    {Γ Δ : Ctx S} {L M N : S.LTy} {P : S.CTy} {A B : S.Ty}
    {γ : C.Env Γ} {x : C.Arg P} {U V : Set H}
    {Q : Post H (C.Exit L)} {K : Post H (C.Exit M)}

def call (f : S.EOp) (v : Tm S .pure Γ (S.esrc f)) : Reg S Γ (.arr (S.etrg f)) :=
  .op f v (.app .stoup (.var .z))

def atom (C : Spec H S) (f : S.EOp) (a : C.impl.ty (S.esrc f)) : Code C (.arr (S.etrg f)) :=
  atC (Γ := [S.esrc f]) (call f (.var .z)) (.unit, a) .unit

theorem at_call (f : S.EOp) (v : Tm S .pure Γ (S.esrc f)) (γ : C.Env Γ) :
    atC (call f v) γ .unit = atom C f (C.interp.interpP v γ) := by
  let σ : Subst [] Γ := fun _ x => nomatch x
  have h := step (C := C) (.subst (P := .reg) (γ := γ) (x := .unit) (σ.cons v) (call f (.var .z)))
  rw [Interp.subst_cons] at h
  simp only [call, LTm.subst, Tm.subst, Subst.cons, Subst.lift, Tm.up_pure] at h
  exact h

theorem at_lab {t s : LTm S Γ L P} (e : LEqv t s) (γ : C.Env Γ) (x : C.Arg P) :
    atC t γ x = atC s γ x := by
  apply cls_eq.mpr
  rintro G U Q (h | h)
  · exact .conseq (lift_lab e γ x Q) (der_need h) le_rfl
  · exact .symm (.conseq (lift_lab e.symm γ x Q) (der_need h) le_rfl)

theorem at_op (f : S.EOp) (v : Tm S .pure Γ (S.esrc f)) (r : Reg S (S.etrg f :: Γ) L)
    (γ : C.Env Γ) :
    atC (.op f v r) γ .unit = bind (atom C f (C.interp.interpP v γ)) (atC (.lam r) γ) := by
  rw [← at_call, ← at_sub]
  apply at_lab
  apply LEqv.symm
  unfold call
  simp only [LTm.ssubst, LTm.wk, LTm.ren]
  refine .op_congr f (.refl v) ?_
  have h := LEqv.arr_beta (r.wk₁ (C := S.etrg f)) (.var .z)
  rw [LTm.wk₁_subst₁_var] at h
  exact h

theorem at_lambda (r : Reg S (A :: Γ) L) (γ : C.Env Γ) :
    atC (.lam r) γ = fun x => atC (C := C) r (γ, x) .unit := funext (at_lam r γ)

theorem atom_typed (f : S.EOp) (a : C.impl.ty (S.esrc f)) (e : (C.contract f a).Ghost)
    (F : Set H) : TypedAt (atom C f a) (star ((C.contract f a).pre e) F)
      (fun x => star ((C.contract f a).post e x) F) := by
  unfold atom call
  let v : Tm S .pure [S.esrc f] (S.esrc f) := .var .z
  let δ : C.Env [S.esrc f] := (.unit, a)
  have val : C.interp.interpP v δ = a := by simp only [v, Interp.interpP, Interp.var]; rfl
  have d (e : (C.contract f (C.interp.interpP v δ)).Ghost) :
      C.Der false (call f v) δ .unit (star ((C.contract f _).pre e) F)
        (fun x => star ((C.contract f _).post e x) F) := by
    refine .op e F (fun x => .app ?_)
    simp only [Interp.interpP, Interp.var]
    exact Der.stoup (C := C) (L := .arr (S.etrg f)) (Q := fun x => star ((C.contract f _).post e x) F)
  rw [val] at d
  exact typed_cls.mpr (d e)

def pairCode (C : Spec H S) (A B : S.Ty) (b : C.Exit (.arr B)) (a : C.Exit (.arr A)) :
    Code C (.arr (.prod A B)) := pureC (a, b)

theorem pair_binary (C : Spec H S) (A B : S.Ty) :
    Binary (B := B) (M := .arr A) (pairCode C A B) := by
  refine ⟨[], .lam (.app .stoup (.pair (.var .z) (.var (.s .z)))), .unit, ?_⟩
  funext b a
  rw [at_lam, at_app, at_id]
  simp only [Interp.interpP, Interp.var]
  rfl

variable {k : C.Exit (.arr B) → C.Exit (.arr A) → Code C L}

theorem Binary.split (hk : Binary k) : Label (M := .arr (.prod A B)) (fun z => k z.2 z.1) := by
  obtain ⟨Γ, t, γ, ht⟩ := hk.swap
  refine ⟨Γ, .lam (.letpair (.var .z) (.app t.wk₁.wk (.var .z))), γ, ?_⟩
  funext z
  obtain ⟨a, b⟩ := z
  rw [at_lam]
  refine (step (.letpair _ _)).trans ?_
  simp only [Interp.interpP, Interp.var]
  change atC (C := C) (.app (t.wk₁ (C := .prod A B)).wk (.var .z))
    (((γ, (a, b)), a), b) .unit = k b a
  rw [at_app, at_wk, LTm.wk₁, at_ren, Interp.ren_lift, Interp.ren_wk]
  simp only [Interp.interpP, Interp.var]
  exact congrFun (congrFun ht a) b

variable (C) (f g : S.EOp) (a : C.impl.ty (S.esrc f)) (b : C.impl.ty (S.esrc g))

theorem at_calls : atC (C := C) (calls f g) ((.unit, a), b) .unit =
    bind (atom C f a) (fun x => bind (atom C g b) (fun y => pairCode C (S.etrg f) (S.etrg g) y x)) := by
  simp only [calls, at_op, at_lambda, at_app, at_id, Interp.interpP, Interp.var]
  rfl

theorem at_reversed : atC (C := C) (reversed f g) ((.unit, a), b) .unit =
    bind (atom C g b) (fun y => bind (atom C f a) (pairCode C (S.etrg f) (S.etrg g) y)) := by
  simp only [reversed, at_op, at_lambda, at_app, at_id, Interp.interpP, Interp.var]
  rfl

end Silmaril.SSA.RegionExchange.Proofs
