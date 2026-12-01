module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.PureBind.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Bind

/-! # Proofs for a bound Boolean pure result -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PureBindExample.ExampleProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)

theorem isOn_pure : IsPure (false : Bool) PbOp.isOn := rfl
theorem ping_eff : ¬ IsPure (false : Bool) PbOp.ping := fun h => by cases h
theorem send_eff : ¬ IsPure (false : Bool) PbOp.send := fun h => by cases h
theorem keep_eff : ¬ IsPure (false : Bool) PbOp.keep := fun h => by cases h

theorem pureSum : PureSum (α := Unit) (Φ := PbOp) false := by
  intro f hf
  cases f with
  | isOn => exact (⟨True.intro, True.intro⟩ : SumTy boolTy)
  | ping => cases hf
  | send => cases hf
  | keep => cases hf

/-- `x, b`. -/
abbrev cB : BoundCtx (Ty Unit) 2 := oneAtom.snoc boolTy
/-- `x, p` with `p : unit`. -/
abbrev cP : BoundCtx (Ty Unit) 2 := oneAtom.snoc .unit

section Typing

variable {n : Nat} {Γ : BoundCtx (Ty Unit) n}

theorem keepTyped (i : Fin n) (h : Γ.get i = .base ()) : HasType PbOp Γ₀ Γ (keepT i) .unit :=
  .let₁ (ControlLeavesProofs.reqTyped PbOp.keep (.var i () h)) .unit

/-- `body v t` is typed when `x` is the slot before the bound one. -/
theorem body_typed {Γ : BoundCtx (Ty Unit) 2} (hx : Γ.get 1 = .base ()) {v : Tm Empty PbOp 3}
    {t : Tm Empty PbOp 4} (hv : HasType PbOp Γ₀ (Γ.snoc (.base ())) v boolTy)
    (ht : HasType PbOp Γ₀ ((Γ.snoc (.base ())).snoc .unit) t boolTy) :
    HasType PbOp Γ₀ Γ (body v t) .unit :=
  .let₁ (ControlLeavesProofs.reqTyped PbOp.ping (.var 1 () hx))
    (.let₁ (.op hv) (.case ht (keepTyped (Γ := ((Γ.snoc (.base ())).snoc .unit).snoc .unit) 2 rfl) .unit))

theorem isOn_typed {Γ : BoundCtx (Ty Unit) n} (i : Fin n) (h : Γ.get i = .base ()) :
    HasType PbOp Γ₀ Γ (.op .isOn (.bv i)) boolTy :=
  (opDerivation isOn_trg (Symbol.var i () h).derivation).toHasType

theorem kp_typed : HasType PbOp Γ₀ cB (body (.bv 1) (.op .isOn (.bv 3))) .unit :=
  body_typed rfl .bv (isOn_typed 3 rfl)
theorem kb_typed : HasType PbOp Γ₀ cB (body (.bv 1) (.bv 2)) .unit :=
  body_typed rfl .bv .bv
theorem kc_typed : HasType PbOp Γ₀ cB (body (.inl .unit) (.op .isOn (.bv 3))) .unit :=
  body_typed rfl (.inl .unit) (isOn_typed 3 rfl)

end Typing

section Witness

theorem keepSrc {n : Nat} {Γ : BoundCtx (Ty Unit) n} (i : Fin n) (hi : Γ.get i = .base ()) :
    ShapeSrc (false : Bool) Γ .unit (keepT i) :=
  .req PbOp.keep (.var i () hi) keep_eff .unit (fun sh => by
    cases sh
    exact .ret .unit .unit (by unfold ProdCalls; trivial))

theorem atom_open_id {n : Nat} {Γ : BoundCtx (Ty Unit) n} (a : Unit) (k : Tm Empty PbOp (n + 1)) :
    (Shape.atom a).open Γ k = k := by
  unfold Shape.open
  exact (Tm.bsubst_congr (fun i => Fin.cases rfl (fun _ => rfl) i) k).trans (Tm.bsubst_id k)

/-- `r ← ping(x); s ← send(v); case isOn(x) of inl _ ⇒ keep(r) | inr _ ⇒ ()`
over `x`, for the constant Boolean `v = inj ()`. -/
theorem opened_src (inj : Tm Empty PbOp 2 → Tm Empty PbOp 2)
    (v : Symbol (oneAtom.snoc (.base ())) boolTy) (hv : (v.term : Tm Empty PbOp 2) = inj .unit) :
    ShapeSrc (false : Bool) oneAtom .unit
      (.let₁ (.op .ping (.bv 0)) (.let₁ (.op .send (inj .unit)) (.case (.op .isOn (.bv 2)) (keepT 2) .unit))) := by
  have hk : HasType PbOp Γ₀ (oneAtom.snoc (.base ()))
      (.let₁ (.op .send (inj .unit)) (.case (.op .isOn (.bv 2)) (keepT 2) .unit)) .unit := by
    rw [← hv]
    exact .let₁ (ControlLeavesProofs.reqTyped PbOp.send v)
      (.case (isOn_typed 2 rfl) (keepTyped (Γ := (((oneAtom.snoc (.base ())).snoc .unit).snoc .unit)) 2 rfl) .unit)
  refine .req PbOp.ping (Symbol.var 0 () rfl : Symbol oneAtom (.base ())) ping_eff hk (fun sh => ?_)
  cases sh
  show ShapeSrc false (oneAtom.snoc (.base ())) .unit ((Shape.atom () : Shape (Ty.base ())).open oneAtom
    (.let₁ (.op .send (inj .unit)) (.case (.op .isOn (.bv 2)) (keepT 2) .unit)))
  rw [atom_open_id, ← hv]
  refine .req PbOp.send v send_eff
    (.case (isOn_typed 2 rfl) (keepTyped (Γ := (((oneAtom.snoc (.base ())).snoc .unit).snoc .unit)) 2 rfl) .unit)
    (fun sh => ?_)
  cases sh
  exact .case PbOp.isOn (Symbol.var 1 () rfl : Symbol (oneAtom.snoc (.base ())) (.base ())) isOn_trg isOn_pure
    (keepSrc 1 rfl) (.ret .unit .unit trivial)

/-- **The program is in the source fragment.** `b = isOn(x)` is bound by
`ShapeSrc.pureBind`; at each Boolean shape the continuation sends the
constant and calls `isOn(x)` again. -/
theorem prog_src : ShapeSrc (false : Bool) oneAtom .unit prog := by
  refine .pureBind PbOp.isOn (Symbol.var 0 () rfl : Symbol oneAtom (.base ())) isOn_trg isOn_pure trivial trivial
    kp_typed (fun sh => ?_)
  cases sh with
  | inl s =>
    cases s
    exact opened_src Tm.inl (Symbol.inl Symbol.unit) rfl
  | inr s =>
    cases s
    exact opened_src Tm.inr (Symbol.inr Symbol.unit) rfl

end Witness

section Native

/-- The inspected continuation with the Boolean read as the hole `h`: over
`x, p, h`. -/
abbrev holeL (inj : Tm Empty PbOp 4 → Tm Empty PbOp 4) : Tm Empty PbOp 3 :=
  .let₁ (.op .ping (.bv 2)) (.let₁ (.op .send (inj (.bv 2))) (.case (.bv 2) (keepT 2) .unit))

/-- **Correlation with the bound value.** Calling `isOn(x)` again after
`ping(x)` and `send(b)` is natively testing `b`: both programs are a `case`
on `isOn(x)` by sum eta, and in each branch the repeated pure key reads the
branch's known injection (`collapse_hole_left`, `collapse_hole_right`). -/
theorem prog_progB : Equiv false Γ₀ oneAtom prog progB .unit := by
  have ho := isOn_typed (Γ := oneAtom) 0 rfl
  have pe' : Pure (false : Bool) (.op PbOp.isOn (.bv 0) : Tm Empty PbOp 1) := .op isOn_pure .bv
  have tL : HasType PbOp Γ₀ (cP.snoc boolTy) (holeL Tm.inl) .unit :=
    .let₁ (ControlLeavesProofs.reqTyped PbOp.ping (Symbol.var 2 () rfl : Symbol (cP.snoc boolTy) (.base ())))
      (.let₁ (.op (.inl .bv)) (.case .bv
        (keepTyped (Γ := (((cP.snoc boolTy).snoc (.base ())).snoc .unit).snoc .unit) 2 rfl) .unit))
  have tR : HasType PbOp Γ₀ (cP.snoc boolTy) (holeL Tm.inr) .unit :=
    .let₁ (ControlLeavesProofs.reqTyped PbOp.ping (Symbol.var 2 () rfl : Symbol (cP.snoc boolTy) (.base ())))
      (.let₁ (.op (.inr .bv)) (.case .bv
        (keepTyped (Γ := (((cP.snoc boolTy).snoc (.base ())).snoc .unit).snoc .unit) 2 rfl) .unit))
  have tRp : HasType PbOp Γ₀ cP ((holeL Tm.inr).instantiate ((Tm.op PbOp.isOn (.bv 0)).rename Fin.succ)) .unit :=
    tR.instantiate (isOn_typed 1 rfl)
  have tLb : HasType PbOp Γ₀ cP ((holeL Tm.inl).instantiate (.inl (.bv 0))) .unit :=
    tL.instantiate (.inl .bv)
  have E1 := ClosureProofs.sum_eta (pe := (false : Bool)) PbOp.isOn
    (Symbol.var 0 () rfl : Symbol oneAtom (.base ())) isOn_trg kp_typed
  have E2 := AdaptiveMixedProofs.collapse_hole_left pe' ho tL tRp
  have E3 := AdaptiveMixedProofs.collapse_hole_right pe' ho tLb tR
  have E4 := ClosureProofs.sum_eta (pe := (false : Bool)) PbOp.isOn
    (Symbol.var 0 () rfl : Symbol oneAtom (.base ())) isOn_trg kb_typed
  exact E1.trans (E2.trans (E3.trans E4.symm))

end Native

section Runs

abbrev cx : CVal Unit PbOp (.base ()) := (Code.input 0 : Code PbOp)

noncomputable def env : BoundEnv (CVal Unit PbOp) oneAtom := BoundEnv.snoc (fun i => i.elim0) cx

theorem env_separated : Separated env := by
  intro i j _ _ _ _ _
  exact Subsingleton.elim i j

/-- `x, b` read as `input 0, inr ()`. -/
noncomputable def env2 : BoundEnv (CVal Unit PbOp) cB := env.snoc (Sum.inr ())

/-- `isOn(input 0) = inr ()`. -/
noncomputable def ch : Choice Unit PbOp :=
  SumPayloadProofs.pinChoice SumPayloadProofs.leftChoice PbOp.isOn (Code.input 0) (Sum.inr ())

theorem ch_total : ChoiceTotal false ch :=
  AdaptiveSumProofs.pin_total (fun g hg _ => SumPayloadProofs.leftChoice_total pureSum g hg) _ _ _

private theorem pending_arg_inj {X : Type} {f : PbOp}
    {x y : CVal Unit PbOp (instrSrc (τ := Ty Unit) f)}
    {k l : CVal Unit PbOp (instrTrg (τ := Ty Unit) f) → CObs Unit PbOp X}
    (h : (pending f x >>= k) = (pending f y >>= l)) : x = y := by
  have mine := (MixedProofs.request_log_one (k := k) (r := .error ⟨f, x⟩)).mpr rfl
  rw [h, MixedProofs.request_log_one] at mine
  exact eq_of_heq (CCall.mk.inj (Except.error.inj mine)).2

/-- An effectful request whose argument runs to a value. -/
theorem mrun_req_val {n : Nat} {Γ : BoundCtx (Ty Unit) n} {g : PbOp} (hg : ¬ IsPure (false : Bool) g)
    {a : Tm Empty PbOp n} (da : Derivation PbOp Γ₀ Γ a (instrSrc (τ := Ty Unit) g)) {k : Tm Empty PbOp (n + 1)}
    (dk : Derivation PbOp Γ₀ (Γ.snoc (instrTrg (τ := Ty Unit) g)) k .unit) (ρ : BoundEnv (CVal Unit PbOp) Γ)
    (v : CVal Unit PbOp (instrSrc (τ := Ty Unit) g)) (hv : mrun (choiceModel false ch) da ρ = pure v) :
    mrun (choiceModel false ch) (.let₁ (.op (f := g) da) dk) ρ =
      (pending g v >>= fun y => mrun (choiceModel false ch) dk (ρ.snoc y)) := by
  change ((mrun _ da ρ >>= (choiceModel false ch).eval g) >>= _) = _
  rw [hv]
  erw [pure_bind]
  rw [SumPayloadProofs.eval_choice_effectful hg]
  rfl

/-- The pinned pure call runs to its pinned answer. -/
theorem mrun_isOn {k : Tm Empty PbOp 2} (dk : Derivation PbOp Γ₀ cB k .unit) :
    mrun (choiceModel false ch)
      (.let₁ (.op (f := PbOp.isOn) (Symbol.var 0 () rfl : Symbol oneAtom (.base ())).derivation) dk) env =
      mrun (choiceModel false ch) dk env2 := by
  have hx : (choiceModel false ch).eval PbOp.isOn
      ((Free.ofSymbol (Φ := PbOp) (pe := false) (Symbol.var 0 () rfl : Symbol oneAtom (.base ()))).eval env) =
        pure (Sum.inr () : CVal Unit PbOp (instrTrg (τ := Ty Unit) PbOp.isOn)) :=
    SumPayloadProofs.eval_choice_sum isOn_pure id _ (SumPayloadProofs.pinChoice_self _ _ _ _)
  change ((mrun _ (Symbol.var 0 () rfl : Symbol oneAtom (.base ())).derivation env >>=
    (choiceModel false ch).eval PbOp.isOn) >>= _) = _
  rw [SumPayloadProofs.mrun_symbol (pe := (false : Bool))]
  erw [pure_bind]
  erw [hx]
  erw [pure_bind]
  rfl

/-- `s ← send(v); case t of inl _ ⇒ keep(r) | inr _ ⇒ ()`. -/
noncomputable def restD {v : Tm Empty PbOp 3} {t : Tm Empty PbOp 4}
    (dv : Derivation PbOp Γ₀ (cB.snoc (.base ())) v boolTy)
    (dt : Derivation PbOp Γ₀ ((cB.snoc (.base ())).snoc .unit) t boolTy) :
    Derivation PbOp Γ₀ (cB.snoc (.base ())) (.let₁ (.op .send v) (.case t (keepT 2) .unit)) .unit :=
  .let₁ (.op (f := PbOp.send) dv) (.case dt
    (Classical.choice (Derivation.ofHasType (keepTyped (Γ := ((cB.snoc (.base ())).snoc .unit).snoc .unit) 2 rfl)))
    .unit)

/-- The continuation, with its two requests first. -/
noncomputable def bodyD {v : Tm Empty PbOp 3} {t : Tm Empty PbOp 4}
    (dv : Derivation PbOp Γ₀ (cB.snoc (.base ())) v boolTy)
    (dt : Derivation PbOp Γ₀ ((cB.snoc (.base ())).snoc .unit) t boolTy) :
    Derivation PbOp Γ₀ cB (body v t) .unit :=
  .let₁ (.op (f := PbOp.ping) (Symbol.var 1 () rfl : Symbol cB (.base ())).derivation) (restD dv dt)

/-- **The bound Boolean is observed as a request argument.** Sending `b`
differs from sending `inl ()` where `isOn(x) = inr ()`: after `ping(x)` is
cancelled, `send` receives `inr ()` and `inl ()`. -/
theorem prog_progC (d₁ : Derivation PbOp Γ₀ oneAtom prog .unit) (d₂ : Derivation PbOp Γ₀ oneAtom progC .unit) :
    ¬ ValidAt false d₁ d₂ := by
  intro h
  have run := SumPayloadProofs.mrun_of_validAt (M := choiceModel false ch)
    (SumPayloadProofs.choice_pure ch_total) h env
  let dt : Derivation PbOp Γ₀ ((cB.snoc (.base ())).snoc .unit) (.op .isOn (.bv 3)) boolTy :=
    opDerivation isOn_trg (Symbol.var 3 () rfl : Symbol ((cB.snoc (.base ())).snoc .unit) (.base ())).derivation
  let D₁ : Derivation PbOp Γ₀ oneAtom prog .unit :=
    .let₁ (.op (f := PbOp.isOn) (Symbol.var 0 () rfl : Symbol oneAtom (.base ())).derivation)
      (bodyD (.bv (ι := 1)) dt)
  let D₂ : Derivation PbOp Γ₀ oneAtom progC .unit :=
    .let₁ (.op (f := PbOp.isOn) (Symbol.var 0 () rfl : Symbol oneAtom (.base ())).derivation)
      (bodyD (.inl .unit) dt)
  have run' := (ShapeTreeProofs.runs_eq D₁ d₁ ch ch_total env env_separated).trans
    (run.trans (ShapeTreeProofs.runs_eq d₂ D₂ ch ch_total env env_separated))
  have e₁ := mrun_isOn (bodyD (.bv (ι := 1)) dt)
  have e₂ := mrun_isOn (bodyD (.inl .unit) dt)
  have p₁ := ReplyQueryProofs.mrun_request (pe := (false : Bool)) (ch := ch) ping_eff
    (Symbol.var 1 () rfl : Symbol cB (.base ())) (restD (.bv (ι := 1)) dt) env2
  have p₂ := ReplyQueryProofs.mrun_request (pe := (false : Bool)) (ch := ch) ping_eff
    (Symbol.var 1 () rfl : Symbol cB (.base ())) (restD (.inl .unit) dt) env2
  have c := ReplyQueryProofs.pending_cancel (p₁.symm.trans (e₁.symm.trans (run'.trans (e₂.trans p₂))))
    (Code.input 1 : CVal Unit PbOp (.base ()))
  have s₁ := mrun_req_val send_eff (.bv (ι := 1)) (.case dt
      (Classical.choice (Derivation.ofHasType (keepTyped (Γ := ((cB.snoc (.base ())).snoc .unit).snoc .unit) 2 rfl)))
      .unit) (env2.snoc (Code.input 1 : CVal Unit PbOp (.base ()))) (Sum.inr ()) rfl
  have s₂ := mrun_req_val send_eff (.inl .unit) (.case dt
      (Classical.choice (Derivation.ofHasType (keepTyped (Γ := ((cB.snoc (.base ())).snoc .unit).snoc .unit) 2 rfl)))
      .unit) (env2.snoc (Code.input 1 : CVal Unit PbOp (.base ()))) (Sum.inl ())
      (by simp [mrun, Derivation.denote]; rfl)
  exact Sum.inr_ne_inl (pending_arg_inj (s₁.symm.trans (c.trans s₂)))

end Runs

/-- **Completeness for the bound Boolean program.** -/
theorem complete {u : Tm Empty PbOp 1} (hu : ShapeSrc (false : Bool) oneAtom .unit u)
    (d₁ : Derivation PbOp Γ₀ oneAtom prog .unit) (d₂ : Derivation PbOp Γ₀ oneAtom u .unit) :
    AbortEquiv false Γ₀ oneAtom prog u .unit ↔ ValidAt false d₁ d₂ :=
  ShapeTreeProofs.src_iff pureSum d₁ d₂ prog_src hu

section Reuse

theorem reuseHole_typed : HasType PbOp Γ₀ (cB.snoc boolTy) reuseHole .unit :=
  .let₁ (ControlLeavesProofs.reqTyped PbOp.ping (Symbol.var 2 () rfl : Symbol (cB.snoc boolTy) (.base ())))
    (.let₁ (.op .bv) (.case (isOn_typed 4 rfl)
      (keepTyped (Γ := ((((cB.snoc boolTy).snoc (.base ())).snoc .unit).snoc .unit)) 2 rfl) .unit))

/-- **A repeated call is in the fragment.** `progR` sends `isOn(x)` again
after `ping(x)`; `ShapeSrc.pureReuse` reads it as `b`. -/
theorem progR_src : ShapeSrc (false : Bool) oneAtom .unit progR :=
  .pureReuse PbOp.isOn (Symbol.var 0 () rfl : Symbol oneAtom (.base ())) isOn_pure reuseHole_typed prog_src

/-- **The repeated call is the bound value.** -/
theorem progR_prog : Equiv false Γ₀ oneAtom progR prog .unit :=
  ShapeTreeProofs.pure_reuse PbOp.isOn (Symbol.var 0 () rfl : Symbol oneAtom (.base ())) isOn_pure reuseHole_typed

theorem progR_typed : HasType PbOp Γ₀ oneAtom progR .unit :=
  .let₁ (isOn_typed 0 rfl) (body_typed rfl (isOn_typed 2 rfl) (isOn_typed 3 rfl))

/-- **Sending the repeated call differs from sending `inl ()`.** -/
theorem progR_progC (d₁ : Derivation PbOp Γ₀ oneAtom progR .unit)
    (d₂ : Derivation PbOp Γ₀ oneAtom progC .unit) : ¬ ValidAt false d₁ d₂ := fun h =>
  let dP : Derivation PbOp Γ₀ oneAtom prog .unit :=
    Classical.choice (Derivation.ofHasType (.let₁ (isOn_typed 0 rfl) kp_typed))
  prog_progC dP d₂ (Bool.BoolProofs.validAt_trans
    (validAt_of_abortEquiv dP d₁ (.equiv progR_prog.symm)) h)

theorem completeR {u : Tm Empty PbOp 1} (hu : ShapeSrc (false : Bool) oneAtom .unit u)
    (d₁ : Derivation PbOp Γ₀ oneAtom progR .unit) (d₂ : Derivation PbOp Γ₀ oneAtom u .unit) :
    AbortEquiv false Γ₀ oneAtom progR u .unit ↔ ValidAt false d₁ d₂ :=
  ShapeTreeProofs.src_iff pureSum d₁ d₂ progR_src hu

end Reuse

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PureBindExample.ExampleProofs
