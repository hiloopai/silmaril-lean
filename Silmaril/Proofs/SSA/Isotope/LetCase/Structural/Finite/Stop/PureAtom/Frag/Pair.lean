module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Pair.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag

/-! # Proofs for a request with a product reply -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Pair.PairProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open SumPayloadProofs (pinChoice leftChoice)

theorem fetch_eff : ¬ IsPure (false : Bool) PrOp.fetch := fun h => by cases h
theorem send_eff : ¬ IsPure (false : Bool) PrOp.send := fun h => by cases h

theorem pureSum : PureSum (α := Unit) (Φ := PrOp) false := by
  intro f hf
  cases f with
  | look => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | fetch => cases hf
  | send => cases hf

section Syntax

theorem frag_send {n : Nat} {Γ : BoundCtx (Ty Unit) n} (j : Fin n) (hj : Γ.get j = .base ()) :
    Frag (false : Bool) Γ (sendT j) :=
  .req PrOp.send (.var j () hj) send_eff (.ret .unit trivial)

theorem frag_body (i j : Fin 4) (hi : (pc.snoc (.base ())).get i = .base ())
    (hj : (pc.snoc .unit).get j = .base ()) : Frag (false : Bool) pc (body i j) :=
  .case PrOp.look (.var 1 () rfl : Symbol pc (.base ())) look_trg rfl (frag_send i hi) (frag_send j hj)

/-- `t` is in the fragment by `pairReq`. -/
theorem frag_t : Frag (false : Bool) oneAtom t :=
  .pairReq PrOp.fetch (.var 0 () rfl : Symbol oneAtom (.base ())) fetch_trg fetch_eff (frag_body 1 2 rfl rfl)

/-- `tSplit` is in the fragment by `reqSplit`. -/
theorem frag_tSplit : Frag (false : Bool) oneAtom tSplit :=
  .reqSplit PrOp.fetch (.var 0 () rfl : Symbol oneAtom (.base ())) fetch_trg fetch_eff
    (frag_body 1 2 rfl rfl)

theorem frag_tSwap : Frag (false : Bool) oneAtom tSwap :=
  .pairReq PrOp.fetch (.var 0 () rfl : Symbol oneAtom (.base ())) fetch_trg fetch_eff (frag_body 2 2 rfl rfl)

/-- The bound computation is a pair request followed by a case returning a
component. -/
theorem comp_bound : Comp (false : Bool) oneAtom (.base ()) bound :=
  .pairReq PrOp.fetch (.var 0 () rfl : Symbol oneAtom (.base ())) fetch_trg fetch_eff
    (.case PrOp.look (.var 1 () rfl : Symbol pc (.base ())) look_trg rfl
      (.ret (.var 1 () rfl : Symbol (pc.snoc (.base ())) (.base ())))
      (.ret (.var 2 () rfl : Symbol (pc.snoc .unit) (.base ()))))

theorem frag_tBind : Frag (false : Bool) oneAtom tBind := .bind comp_bound (frag_send 0 rfl)

theorem frag_retPair : Frag (false : Bool) oneAtom retPair :=
  .pairReq PrOp.fetch (.var 0 () rfl : Symbol oneAtom (.base ())) fetch_trg fetch_eff
    (.ret (.pair .bv .bv) ⟨trivial, trivial⟩)

theorem frag_retWhole : Frag (false : Bool) oneAtom retWhole :=
  .req PrOp.fetch (.var 0 () rfl : Symbol oneAtom (.base ())) fetch_eff (.ret .bv trivial)

end Syntax

section Native

/-- **Another spelling.** Binding the reply whole and destructuring it is
the pair request (`bindPair`). -/
theorem split_equal : Equiv false Γ₀ oneAtom t tSplit .unit :=
  Equiv.bindPair dFetch.toHasType (dBody 1 2 rfl rfl).toHasType

private theorem hSend {n : Nat} {Γ : BoundCtx (Ty Unit) n} (j : Fin n) (hj : Γ.get j = .base ()) :
    HasType PrOp Γ₀ Γ (sendT j) .unit :=
  (Derivation.let₁ (.op (f := PrOp.send) (varDerivation (Φ := PrOp) (Δ := Γ) j hj))
    (.unit : Derivation PrOp Γ₀ _ _ _)).toHasType

/-- **The bound spelling.** The pair request is pulled out of the bound
computation (`bindLetPair`), then the case (`bindLetCase`), and each
returned component is substituted by beta. -/
theorem bind_equal : Equiv false Γ₀ oneAtom tBind t .unit := by
  have hF := dFetch.toHasType
  have hL : HasType PrOp Γ₀ pc (.op .look (.bv 1)) (.coprod (.base ()) .unit) :=
    (opDerivation look_trg (varDerivation (Φ := PrOp) (Δ := pc) 1 rfl)).toHasType
  have hl : HasType PrOp Γ₀ (pc.snoc (.base ())) (.bv 1) (.base ()) :=
    (varDerivation (Φ := PrOp) (Δ := pc.snoc (.base ())) 1 rfl).toHasType
  have hr : HasType PrOp Γ₀ (pc.snoc .unit) (.bv 2) (.base ()) :=
    (varDerivation (Φ := PrOp) (Δ := pc.snoc .unit) 2 rfl).toHasType
  have hK : HasType PrOp Γ₀ pc (.case (.op .look (.bv 1)) (.bv 1) (.bv 2)) (.base ()) := .case hL hl hr
  have E1 := Equiv.bindLetPair (pureEff := false) hF hK (hSend (Γ := oneAtom.snoc (.base ())) 0 rfl)
  have E2 := Equiv.bindLetCase (pureEff := false) hL hl hr (hSend (Γ := pc.snoc (.base ())) 0 rfl)
  have El := Equiv.letBeta (pureEff := false) .bv hl (hSend (Γ := (pc.snoc (.base ())).snoc (.base ())) 0 rfl)
  have Er := Equiv.letBeta (pureEff := false) .bv hr (hSend (Γ := (pc.snoc .unit).snoc (.base ())) 0 rfl)
  exact E1.trans (Equiv.let₂ (.refl hF) (E2.trans (Equiv.case (.refl hL) El Er)))

/-- **Destructuring and rebuilding the reply is returning it whole**
(`letEta`, `pairEta`). -/
theorem whole_equal : Equiv false Γ₀ oneAtom retWhole retPair pairTy :=
  (Equiv.letEta dFetch.toHasType).trans (Equiv.pairEta dFetch.toHasType).symm

end Native

section Runs

abbrev five : CVal Unit PrOp (.base ()) := (Code.input 5 : Code PrOp)
abbrev seven : CVal Unit PrOp (.base ()) := (Code.input 7 : Code PrOp)
abbrev nine : CVal Unit PrOp (.base ()) := (Code.input 9 : Code PrOp)

/-- `look(input 5) = inl (input 9)`. -/
noncomputable def ch : Choice Unit PrOp := pinChoice leftChoice PrOp.look (Code.input 5) (Sum.inl nine)

theorem ch_total : ChoiceTotal false ch :=
  AdaptiveSumProofs.pin_total (fun g hg _ => SumPayloadProofs.leftChoice_total pureSum g hg) _ _ _

noncomputable def env : BoundEnv (CVal Unit PrOp) oneAtom :=
  BoundEnv.snoc (fun i => i.elim0) (Code.input 0 : CVal Unit PrOp (.base ()))

/-- The reply `(input 5, input 7)`: `a = input 5`, `b = input 7`. -/
noncomputable def env₂ : BoundEnv (CVal Unit PrOp) pc := (env.snoc five).snoc seven

theorem look_a : (choiceModel false ch).eval PrOp.look
    ((Free.ofSymbol (Φ := PrOp) (pe := false) (.var 1 () rfl : Symbol pc (.base ()))).eval env₂) =
      pure (cast (congrArg (CVal Unit PrOp) look_trg.symm) (Sum.inl nine)) :=
  SumPayloadProofs.eval_choice_sum rfl id _ (SumPayloadProofs.pinChoice_self _ _ _ _)

private theorem pending_arg_inj {X : Type} {f : PrOp}
    {x y : CVal Unit PrOp (instrSrc (τ := Ty Unit) f)}
    {k l : CVal Unit PrOp (instrTrg (τ := Ty Unit) f) → CObs Unit PrOp X}
    (h : (pending f x >>= k) = (pending f y >>= l)) : x = y := by
  have mine := (MixedProofs.request_log_one (k := k) (r := .error ⟨f, x⟩)).mpr rfl
  rw [h, MixedProofs.request_log_one] at mine
  exact eq_of_heq (CCall.mk.inj (Except.error.inj mine)).2

/-- At the reply, `look(a)` answers `inl`, and slot `i` is sent. -/
private theorem run_body (i : Fin 4) (hi : (pc.snoc (.base ())).get i = .base ()) :
    mrun (choiceModel false ch) (dBody i 2 hi rfl) env₂ =
      (pending PrOp.send ((Free.ofSymbol (Φ := PrOp) (pe := false)
        (.var i () hi : Symbol (pc.snoc (.base ())) (.base ()))).eval (env₂.snoc nine)) >>= fun y =>
          mrun (choiceModel false ch)
            (Derivation.unit (Φ := PrOp) (Γ := Γ₀) (β := (pc.snoc (.base ())).snoc .unit))
            ((env₂.snoc nine).snoc y)) :=
  (SumPayloadProofs.mrun_query_inl look_trg _ _ _ env₂ look_a).trans
    (ReplyQueryProofs.mrun_request send_eff (.var i () hi) _ _)

/-- Both programs first send `fetch(x)`, then run their body at the two
components of the reply. -/
private theorem run_t (i : Fin 4) (hi : (pc.snoc (.base ())).get i = .base ()) :
    mrun (choiceModel false ch) (.let₂ dFetch (dBody i 2 hi rfl)) env =
      (pending PrOp.fetch ((Free.ofSymbol (Φ := PrOp) (pe := false)
        (.var 0 () rfl : Symbol oneAtom (.base ()))).eval env) >>= fun y =>
          mrun (choiceModel false ch) (dBody i 2 hi rfl)
            ((env.snoc (cast (congrArg (CVal Unit PrOp) fetch_trg) y).1).snoc
              (cast (congrArg (CVal Unit PrOp) fetch_trg) y).2)) :=
  ControlTreeProofs.mrun_pair fetch_eff (.var 0 () rfl : Symbol oneAtom (.base ())) fetch_trg
    (dBody i 2 hi rfl) env

/-- **The two payloads are observed separately.** Sending the first
component instead of the second separates: in the run where `fetch` replies
`(input 5, input 7)` and `look(input 5)` answers `inl`, one program sends
`input 7` and the other `input 5`. -/
theorem swap_separates : ¬ ValidAt false dT dSwap := by
  intro h
  have run₀ := SumPayloadProofs.mrun_of_validAt (M := choiceModel false ch)
    (SumPayloadProofs.choice_pure ch_total) h env
  have heads := (run_t 1 rfl).symm.trans (run₀.trans (run_t 2 rfl))
  have hy := ReplyQueryProofs.pending_cancel heads ((five, seven) : CVal Unit PrOp pairTy)
  have run := (run_body 1 rfl).symm.trans (hy.trans (run_body 2 rfl))
  have codes : (Code.input 7 : Code PrOp) = Code.input 5 := pending_arg_inj run
  cases codes

theorem swap_separates_native : ¬ AbortEquiv false Γ₀ oneAtom t tSwap .unit :=
  fun hab => swap_separates (validAt_of_abortEquiv dT dSwap hab)

end Runs

/-- **Completeness on the syntax.** -/
theorem complete_t {u : Tm Empty PrOp 1} (du : Derivation PrOp Γ₀ oneAtom u .unit)
    (hu : Frag (false : Bool) oneAtom u) :
    AbortEquiv false Γ₀ oneAtom t u .unit ↔ ValidAt false dT du :=
  FragProofs.frag_iff pureSum dT du frag_t hu

theorem complete_ret {u : Tm Empty PrOp 1} (du : Derivation PrOp Γ₀ oneAtom u pairTy)
    (hu : Frag (false : Bool) oneAtom u) :
    AbortEquiv false Γ₀ oneAtom retWhole u pairTy ↔ ValidAt false dRetWhole du :=
  FragProofs.frag_iff pureSum dRetWhole du frag_retWhole hu

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Pair.PairProofs
