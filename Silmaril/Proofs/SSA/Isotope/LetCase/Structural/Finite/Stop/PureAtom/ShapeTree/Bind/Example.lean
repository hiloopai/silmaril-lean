module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Bind.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Bind

/-! # Proofs for a let-bound computation with a nested reply -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeBindExample.ExampleProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open ClosureProofs (PCtx)

theorem look_pure : IsPure (false : Bool) BdOp.look := rfl
theorem fetch_eff : ¬ IsPure (false : Bool) BdOp.fetch := fun h => by cases h
theorem keep_eff : ¬ IsPure (false : Bool) BdOp.keep := fun h => by cases h

theorem pureSum : PureSum (α := Unit) (Φ := BdOp) false := by
  intro f hf
  cases f with
  | look => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | fetch => cases hf
  | keep => cases hf

/-- `x, y`. -/
abbrev cxy : BoundCtx (Ty Unit) 2 := oneAtom.snoc (.base ())
/-- `x, y, b, a`. -/
abbrev cAB : BoundCtx (Ty Unit) 4 := (cxy.snoc (.base ())).snoc (.base ())

abbrev shAB : Shape replyTy := .inl (.pair (.atom ()) (.atom ()))
abbrev shC : Shape replyTy := .inr (.atom ())
abbrev shL : Shape valTy := .inl (.atom ())
abbrev shR : Shape valTy := .inr (.atom ())

theorem reply_cases {M : Shape replyTy → Prop} (hAB : M shAB) (hC : M shC) : ∀ s, M s := by
  intro s
  cases s with
  | inl s =>
    cases s with
    | pair s₁ s₂ =>
      cases s₁
      cases s₂
      exact hAB
  | inr s =>
    cases s
    exact hC

theorem val_cases {M : Shape valTy → Prop} (hL : M shL) (hR : M shR) : ∀ s, M s := by
  intro s
  cases s with
  | inl s =>
    cases s
    exact hL
  | inr s =>
    cases s
    exact hR

section Openings

theorem m_AB : shAB.open cxy (inspect (.inl (.bv 0)) (.inr (.bv 0))) =
    (.case (.inl (.pair (.bv 0) (.bv 1))) (.let₂ (.bv 0) (.inl (.bv 0))) (.inr (.bv 0)) : Tm Empty BdOp 4) := rfl
theorem m_C : shC.open cxy (inspect (.inl (.bv 0)) (.inr (.bv 0))) =
    (.case (.inr (.bv 0)) (.let₂ (.bv 0) (.inl (.bv 0))) (.inr (.bv 0)) : Tm Empty BdOp 3) := rfl
theorem k_L : shL.open oneAtom k = (.case (.inl (.bv 0)) (keepT 0) (testKeep 0) : Tm Empty BdOp 2) := rfl
theorem k_R : shR.open oneAtom k = (.case (.inr (.bv 0)) (keepT 0) (testKeep 0) : Tm Empty BdOp 2) := rfl
theorem inl_AB : shAB.open cxy (inspect (keepT 0) (testKeep 0)) =
    (.case (.inl (.pair (.bv 0) (.bv 1))) (.let₂ (.bv 0) (keepT 0)) (testKeep 0) : Tm Empty BdOp 4) := rfl
theorem chg_AB : shAB.open cxy (inspect (keepT 1) (testKeep 0)) =
    (.case (.inl (.pair (.bv 0) (.bv 1))) (.let₂ (.bv 0) (keepT 1)) (testKeep 0) : Tm Empty BdOp 4) := rfl

end Openings

section Typing

variable {n : Nat} {Γ : BoundCtx (Ty Unit) n}

theorem keepTyped (i : Fin n) (h : Γ.get i = .base ()) : HasType BdOp Γ₀ Γ (keepT i) .unit :=
  .let₁ (ControlLeavesProofs.reqTyped BdOp.keep (.var i () h)) .unit

theorem testTyped (w : Fin n) (h : Γ.get w = .base ()) : HasType BdOp Γ₀ Γ (testKeep w) .unit :=
  .case (opDerivation look_trg (Symbol.var w () h).derivation).toHasType (keepTyped w.succ h) .unit

/-- `x, y, r`, `x, y, r, p`, `x, y, r, p, a, b`, `x, y, r, c`, `x, u`. -/
abbrev cR : BoundCtx (Ty Unit) 3 := cxy.snoc replyTy
abbrev cP : BoundCtx (Ty Unit) 4 := cR.snoc (.product (.base ()) (.base ()))
abbrev cPab : BoundCtx (Ty Unit) 6 := (cP.snoc (.base ())).snoc (.base ())
abbrev cRc : BoundCtx (Ty Unit) 4 := cR.snoc (.base ())
abbrev cU : BoundCtx (Ty Unit) 2 := oneAtom.snoc .unit

theorem inspect_typed : HasType BdOp Γ₀ cR (inspect (.inl (.bv 0)) (.inr (.bv 0))) valTy :=
  .case .bv (.let₂ .bv (.inl .bv)) (.inr .bv)

/-- `k`, read over any context. -/
abbrev kAt (n : Nat) : Tm Empty BdOp (n + 1) := .case (.bv 0) (keepT 0) (testKeep 0)

theorem k_typed_gen {n : Nat} {Γ : BoundCtx (Ty Unit) n} : HasType BdOp Γ₀ (Γ.snoc valTy) (kAt n) .unit :=
  .case .bv (keepTyped (Γ := (Γ.snoc valTy).snoc (.base ())) 0 rfl)
    (testTyped (Γ := (Γ.snoc valTy).snoc (.base ())) 0 rfl)

theorem k_typed : HasType BdOp Γ₀ (oneAtom.snoc valTy) k .unit := k_typed_gen

theorem look_typed : HasType BdOp Γ₀ oneAtom (.op .look (.bv 0)) (.coprod (.base ()) .unit) :=
  (opDerivation look_trg (Symbol.var 0 () rfl : Symbol oneAtom (.base ())).derivation).toHasType

theorem fetch_typed : HasType BdOp Γ₀ cxy (.op .fetch (.bv 0)) replyTy :=
  ControlLeavesProofs.reqTyped BdOp.fetch (Symbol.var 0 () rfl : Symbol cxy (.base ()))

end Typing

section Witness

variable {n : Nat} {Γ : BoundCtx (Ty Unit) n}

theorem keepSrc (i : Fin n) (hi : Γ.get i = .base ()) : ShapeSrc (false : Bool) Γ .unit (keepT i) :=
  .req BdOp.keep (.var i () hi) keep_eff .unit (fun sh => by
    cases sh
    exact .ret .unit .unit (by unfold ProdCalls; trivial))

/-- The bound computation returns `inl b` at the reply `inl (a, b)`,
`inr c` at `inr c`, and `inr x` when `look(x)` answers `inr`. -/
theorem m_comp : ShapeComp (false : Bool) oneAtom valTy m := by
  show ShapeComp false oneAtom valTy (outer (inspect (.inl (.bv 0)) (.inr (.bv 0))) (.inr (.bv 1)))
  refine .case BdOp.look (Symbol.var 0 () rfl : Symbol oneAtom (.base ())) look_trg look_pure
    (.req BdOp.fetch (Symbol.var 0 () rfl : Symbol cxy (.base ())) fetch_eff inspect_typed (reply_cases ?_ ?_))
    (.ret (Symbol.inr (Symbol.var 1 () rfl : Symbol cU (.base ())) : Symbol cU valTy))
  · change ShapeComp false cAB valTy (shAB.open cxy (inspect (.inl (.bv 0)) (.inr (.bv 0))))
    rw [m_AB]
    refine .caseInl (A₁ := .product (.base ()) (.base ())) (B₁ := .base ()) (.pair .bv .bv)
      (.let₂ .bv (.inl .bv)) (.inr .bv) ?_
    refine .beta (A₁ := .product (.base ()) (.base ())) (.pair .bv .bv) (.pair .bv .bv)
      (.let₂ .bv (.inl .bv)) ?_
    refine .pairLet (A₁ := .base ()) (B₁ := .base ()) (.bv : HasType BdOp Γ₀ cAB (.bv 0) (.base ()))
      (.bv : HasType BdOp Γ₀ cAB (.bv 1) (.base ())) (.inl .bv) ?_
    refine .beta (A₁ := .base ()) .bv (.bv : HasType BdOp Γ₀ cAB (.bv 0) (.base ())) (.let₁ .bv (.inl .bv)) ?_
    refine .beta (A₁ := .base ()) .bv (.bv : HasType BdOp Γ₀ cAB (.bv 1) (.base ())) (.inl .bv) ?_
    exact .ret (Symbol.inl (Symbol.var 1 () rfl : Symbol cAB (.base ())) : Symbol cAB valTy)
  · change ShapeComp false (cxy.snoc (.base ())) valTy (shC.open cxy (inspect (.inl (.bv 0)) (.inr (.bv 0))))
    rw [m_C]
    refine .caseInr (A₁ := .product (.base ()) (.base ())) (B₁ := .base ())
      (.bv : HasType BdOp Γ₀ (cxy.snoc (.base ())) (.bv 0) (.base ())) (.let₂ .bv (.inl .bv)) (.inr .bv) ?_
    refine .beta (A₁ := .base ()) .bv (.bv : HasType BdOp Γ₀ (cxy.snoc (.base ())) (.bv 0) (.base ()))
      (.inr .bv) ?_
    exact .ret (Symbol.inr (Symbol.var 0 () rfl : Symbol (cxy.snoc (.base ())) (.base ())) :
      Symbol (cxy.snoc (.base ())) valTy)

/-- The continuation at each shape of the bound value. -/
theorem k_opens : ∀ sh : Shape valTy, ShapeSrc (false : Bool) (sh.extend oneAtom).2 .unit (sh.open oneAtom k) := by
  refine val_cases ?_ ?_
  · change ShapeSrc false cxy .unit (shL.open oneAtom k)
    rw [k_L]
    refine .caseInl (A := .base ()) (B := .base ()) (.bv : HasType BdOp Γ₀ cxy (.bv 0) (.base ()))
      (keepTyped (Γ := cxy.snoc (.base ())) 0 rfl) (testTyped (Γ := cxy.snoc (.base ())) 0 rfl) ?_
    refine .beta (A := .base ()) .bv (.bv : HasType BdOp Γ₀ cxy (.bv 0) (.base ()))
      (keepTyped (Γ := cxy.snoc (.base ())) 0 rfl) ?_
    exact keepSrc (Γ := cxy) 0 rfl
  · change ShapeSrc false cxy .unit (shR.open oneAtom k)
    rw [k_R]
    refine .caseInr (A := .base ()) (B := .base ()) (.bv : HasType BdOp Γ₀ cxy (.bv 0) (.base ()))
      (keepTyped (Γ := cxy.snoc (.base ())) 0 rfl) (testTyped (Γ := cxy.snoc (.base ())) 0 rfl) ?_
    refine .beta (A := .base ()) .bv (.bv : HasType BdOp Γ₀ cxy (.bv 0) (.base ()))
      (testTyped (Γ := cxy.snoc (.base ())) 0 rfl) ?_
    exact .case BdOp.look (Symbol.var 0 () rfl : Symbol cxy (.base ())) look_trg look_pure
      (keepSrc (Γ := cxy.snoc (.base ())) 1 rfl) (.ret .unit .unit (by unfold ProdCalls; trivial))

/-- **The let-bound program is in the source fragment.** -/
theorem prog_src : ShapeSrc (false : Bool) oneAtom .unit prog := .bind m_comp k_typed k_opens

end Witness

section Native

/-- **The inlined spelling.** `let z = m in k` is natively `k` written out at
each return of `m`: `bindLetCase` and `bindLet` move the `let` past the test
and the request, `bindLetCase`/`bindLetPair` past the reply's inspection,
and `letBeta`/`caseBeta` reduce `k` at the built injections. -/
theorem prog_inlined : Equiv false Γ₀ oneAtom prog inlined .unit := by
  show Equiv false Γ₀ oneAtom (.let₁ (outer (inspect (.inl (.bv 0)) (.inr (.bv 0))) (.inr (.bv 1))) k)
    (outer (inspect (keepT 0) (testKeep 0)) (testKeep 1)) .unit
  have bR : HasType BdOp Γ₀ cR (.bv 0) replyTy := .bv
  have bP : HasType BdOp Γ₀ cP (.bv 0) (.product (.base ()) (.base ())) := .bv
  have iP : HasType BdOp Γ₀ cPab (.inl (.bv 0)) valTy := .inl .bv
  refine (Equiv.bindLetCase look_typed (.let₁ fetch_typed inspect_typed)
    (.inr .bv : HasType BdOp Γ₀ cU (.inr (.bv 1)) valTy) k_typed).trans ?_
  refine Equiv.case (.refl look_typed) ?_ ?_
  · refine (Equiv.bindLet fetch_typed inspect_typed (k_typed_gen (Γ := cxy))).trans ?_
    refine Equiv.let₁ (.refl fetch_typed) ?_
    refine (Equiv.bindLetCase bR (.let₂ bP iP : HasType BdOp Γ₀ cP (.let₂ (.bv 0) (.inl (.bv 0))) valTy)
      (.inr .bv : HasType BdOp Γ₀ cRc (.inr (.bv 0)) valTy) (k_typed_gen (Γ := cR))).trans ?_
    refine Equiv.case (.refl bR) ?_ ?_
    · refine (Equiv.bindLetPair bP iP (k_typed_gen (Γ := cP))).trans ?_
      refine Equiv.let₂ (.refl bP) ?_
      refine (Equiv.letBeta (.inl .bv) iP (k_typed_gen (Γ := cPab))).trans ?_
      refine (Equiv.caseBetaL (.bv : HasType BdOp Γ₀ cPab (.bv 0) (.base ()))
        (keepTyped (Γ := cPab.snoc (.base ())) 0 rfl) (testTyped (Γ := cPab.snoc (.base ())) 0 rfl)).trans ?_
      exact Equiv.letBeta .bv (.bv : HasType BdOp Γ₀ cPab (.bv 0) (.base ()))
        (keepTyped (Γ := cPab.snoc (.base ())) 0 rfl)
    · refine (Equiv.letBeta (.inr .bv) (.inr .bv : HasType BdOp Γ₀ cRc (.inr (.bv 0)) valTy)
        (k_typed_gen (Γ := cRc))).trans ?_
      refine (Equiv.caseBetaR (.bv : HasType BdOp Γ₀ cRc (.bv 0) (.base ()))
        (keepTyped (Γ := cRc.snoc (.base ())) 0 rfl) (testTyped (Γ := cRc.snoc (.base ())) 0 rfl)).trans ?_
      exact Equiv.letBeta .bv (.bv : HasType BdOp Γ₀ cRc (.bv 0) (.base ()))
        (testTyped (Γ := cRc.snoc (.base ())) 0 rfl)
  · refine (Equiv.letBeta (.inr .bv) (.inr .bv : HasType BdOp Γ₀ cU (.inr (.bv 1)) valTy)
      (k_typed_gen (Γ := cU))).trans ?_
    refine (Equiv.caseBetaR (.bv : HasType BdOp Γ₀ cU (.bv 1) (.base ()))
      (keepTyped (Γ := cU.snoc (.base ())) 0 rfl) (testTyped (Γ := cU.snoc (.base ())) 0 rfl)).trans ?_
    exact Equiv.letBeta .bv (.bv : HasType BdOp Γ₀ cU (.bv 1) (.base ()))
      (testTyped (Γ := cU.snoc (.base ())) 0 rfl)

end Native

theorem comp_typed' {n : Nat} {Γ : BoundCtx (Ty Unit) n} {A : Ty Unit} {t : Tm Empty BdOp n}
    (h : ShapeComp (false : Bool) Γ A t) : HasType BdOp Γ₀ Γ t A := ShapeTreeProofs.comp_typed h

section Runs

theorem body_typed (i : Fin 6) (hi : cPab.get i = .base ()) :
    HasType BdOp Γ₀ cR (inspect (keepT i) (testKeep 0)) .unit :=
  .case .bv (.let₂ .bv (keepTyped i hi)) (testTyped (Γ := cRc) 0 rfl)

/-- At the reply `inl (a, b)`, the inspection reduces to its `keep`. -/
theorem red_I : Equiv false Γ₀ cAB (shAB.open cxy (inspect (keepT 0) (testKeep 0))) (keepT 1) .unit := by
  rw [inl_AB]
  have hp : HasType BdOp Γ₀ cAB (.pair (.bv 0) (.bv 1)) (.product (.base ()) (.base ())) := .pair .bv .bv
  refine (Equiv.caseBetaL hp (.let₂ .bv (keepTyped (Γ := ((cAB.snoc (.product (.base ()) (.base ()))).snoc
    (.base ())).snoc (.base ())) 0 rfl)) (testTyped (Γ := cAB.snoc (.base ())) 0 rfl)).trans ?_
  refine (Equiv.letBeta (.pair .bv .bv) hp (.let₂ .bv (keepTyped (Γ := ((cAB.snoc (.product (.base ())
    (.base ()))).snoc (.base ())).snoc (.base ())) 0 rfl))).trans ?_
  refine (Equiv.pairBeta (.bv : HasType BdOp Γ₀ cAB (.bv 0) (.base ())) (.bv : HasType BdOp Γ₀ cAB (.bv 1) (.base ()))
    (keepTyped (Γ := (cAB.snoc (.base ())).snoc (.base ())) 0 rfl)).trans ?_
  refine (Equiv.letBeta .bv (.bv : HasType BdOp Γ₀ cAB (.bv 0) (.base ()))
    (.let₁ (.bv : HasType BdOp Γ₀ (cAB.snoc (.base ())) (.bv 2) (.base ()))
      (keepTyped (Γ := (cAB.snoc (.base ())).snoc (.base ())) 0 rfl) :
        HasType BdOp Γ₀ (cAB.snoc (.base ())) (.let₁ (Tm.lift (.bv 1)) (keepT 0)) .unit)).trans ?_
  exact Equiv.letBeta .bv (.bv : HasType BdOp Γ₀ cAB (.bv 1) (.base ())) (keepTyped (Γ := cAB.snoc (.base ())) 0 rfl)

theorem red_C : Equiv false Γ₀ cAB (shAB.open cxy (inspect (keepT 1) (testKeep 0))) (keepT 0) .unit := by
  rw [chg_AB]
  have hp : HasType BdOp Γ₀ cAB (.pair (.bv 0) (.bv 1)) (.product (.base ()) (.base ())) := .pair .bv .bv
  refine (Equiv.caseBetaL hp (.let₂ .bv (keepTyped (Γ := ((cAB.snoc (.product (.base ()) (.base ()))).snoc
    (.base ())).snoc (.base ())) 1 rfl)) (testTyped (Γ := cAB.snoc (.base ())) 0 rfl)).trans ?_
  refine (Equiv.letBeta (.pair .bv .bv) hp (.let₂ .bv (keepTyped (Γ := ((cAB.snoc (.product (.base ())
    (.base ()))).snoc (.base ())).snoc (.base ())) 1 rfl))).trans ?_
  refine (Equiv.pairBeta (.bv : HasType BdOp Γ₀ cAB (.bv 0) (.base ())) (.bv : HasType BdOp Γ₀ cAB (.bv 1) (.base ()))
    (keepTyped (Γ := (cAB.snoc (.base ())).snoc (.base ())) 1 rfl)).trans ?_
  refine (Equiv.letBeta .bv (.bv : HasType BdOp Γ₀ cAB (.bv 0) (.base ()))
    (.let₁ (.bv : HasType BdOp Γ₀ (cAB.snoc (.base ())) (.bv 2) (.base ()))
      (keepTyped (Γ := (cAB.snoc (.base ())).snoc (.base ())) 1 rfl) :
        HasType BdOp Γ₀ (cAB.snoc (.base ())) (.let₁ (Tm.lift (.bv 1)) (keepT 1)) .unit)).trans ?_
  exact Equiv.letBeta .bv (.bv : HasType BdOp Γ₀ cAB (.bv 1) (.base ())) (keepTyped (Γ := cAB.snoc (.base ())) 1 rfl)

abbrev ci (k : Nat) : CVal Unit BdOp (.base ()) := (Code.input k : Code BdOp)

/-- `x, y, b, a` read as `input 0, 1, 2, 3`: the reply is `inl (input 3, input 2)`. -/
noncomputable def envAB : BoundEnv (CVal Unit BdOp) cAB :=
  (((BoundEnv.snoc (fun i => i.elim0) (ci 0) : BoundEnv (CVal Unit BdOp) oneAtom).snoc (ci 1)).snoc
    (ci 2)).snoc (ci 3)

theorem envAB_separated : Separated envAB := by
  intro i j a b hi hj h
  have hh : HEq (envAB i) (envAB j) := (cast_heq _ _).symm.trans ((heq_of_eq h).trans (cast_heq _ _))
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso; exact absurd (Code.input.inj (eq_of_heq hh)) (by decide))

private theorem pending_arg_inj {X : Type} {f : BdOp}
    {x y : CVal Unit BdOp (instrSrc (τ := Ty Unit) f)}
    {k l : CVal Unit BdOp (instrTrg (τ := Ty Unit) f) → CObs Unit BdOp X}
    (h : (pending f x >>= k) = (pending f y >>= l)) : x = y := by
  have mine := (MixedProofs.request_log_one (k := k) (r := .error ⟨f, x⟩)).mpr rfl
  rw [h, MixedProofs.request_log_one] at mine
  exact eq_of_heq (CCall.mk.inj (Except.error.inj mine)).2

/-- `keep(i); ()` with its request first. -/
def keepD {n : Nat} {Γ : BoundCtx (Ty Unit) n} (i : Fin n) (h : Γ.get i = .base ()) :
    Derivation BdOp Γ₀ Γ (keepT i) .unit :=
  .let₁ (.op (f := BdOp.keep) (Symbol.var i () h).derivation) (Derivation.unit (Φ := BdOp) (Γ := Γ₀) (β := Γ.snoc .unit))

/-- **A changed nested component separates.** Keeping `a` instead of `b`
differs: closed runs descend through the pin `look(x) = inl y`
(`PCtx.desc`), `fetch(y)` is cancelled at the reply `inl (a, b)`
(`shape_cancel`), and the two `keep` requests carry different atoms. -/
theorem changed_separates_inlined (d₁ : Derivation BdOp Γ₀ oneAtom inlined .unit)
    (d₂ : Derivation BdOp Γ₀ oneAtom changed .unit) : ¬ ValidAt false d₁ d₂ := by
  intro h
  let dR : Derivation BdOp Γ₀ cU (testKeep 1) .unit :=
    Classical.choice (Derivation.ofHasType (testTyped (Γ := cU) 1 rfl))
  let c : PCtx BdOp oneAtom .unit cxy :=
    PCtx.root.left BdOp.look (Symbol.var 0 () rfl : Symbol oneAtom (.base ())) look_trg (testKeep 1) dR
  have hc : c.OK (false : Bool) := ⟨look_pure, trivial⟩
  have hd : SumTreeProofs.Distinct c.path := ⟨List.not_mem_nil, trivial⟩
  let dI : Derivation BdOp Γ₀ cR (inspect (keepT 0) (testKeep 0)) .unit :=
    Classical.choice (Derivation.ofHasType (body_typed 0 rfl))
  let dC : Derivation BdOp Γ₀ cR (inspect (keepT 1) (testKeep 0)) .unit :=
    Classical.choice (Derivation.ofHasType (body_typed 1 rfl))
  let e₁ : Derivation BdOp Γ₀ cxy (.let₁ (.op .fetch (.bv 0)) (inspect (keepT 0) (testKeep 0))) .unit :=
    .let₁ (.op (f := BdOp.fetch) (Symbol.var 0 () rfl : Symbol cxy (.base ())).derivation) dI
  let e₂ : Derivation BdOp Γ₀ cxy (.let₁ (.op .fetch (.bv 0)) (inspect (keepT 1) (testKeep 0))) .unit :=
    .let₁ (.op (f := BdOp.fetch) (Symbol.var 0 () rfl : Symbol cxy (.base ())).derivation) dC
  have H := PCtx.desc c hc e₁ e₂ (fun ch htot ρ sep =>
    (ShapeTreeProofs.runs_eq (c.fillD e₁) d₁ ch htot ρ sep).trans
      ((SumPayloadProofs.mrun_of_validAt (SumPayloadProofs.choice_pure htot) h ρ).trans
        (ShapeTreeProofs.runs_eq d₂ (c.fillD e₂) ch htot ρ sep)))
  have psep := MixedProofs.separated_pull _ (Shape.weaken_injective shAB cxy) envAB_separated
  obtain ⟨ch, htot, hcp, -⟩ := SumTreeProofs.build c.path hd _ (ClosureProofs.left_total pureSum) _ psep
  have run := H ch htot _ psep hcp
  let dot : Derivation BdOp Γ₀ cAB (shAB.open cxy (inspect (keepT 0) (testKeep 0))) .unit :=
    Classical.choice (Derivation.ofHasType (shAB.open_typed dI.toHasType))
  let dou : Derivation BdOp Γ₀ cAB (shAB.open cxy (inspect (keepT 1) (testKeep 0))) .unit :=
    Classical.choice (Derivation.ofHasType (shAB.open_typed dC.toHasType))
  have hcan := ShapeReplyProofs.shape_cancel htot fetch_eff (Symbol.var 0 () rfl : Symbol cxy (.base ()))
    dI dC shAB dot dou envAB envAB_separated run
  have e1 := ReplyQueryProofs.choiceRuns_of_abortEquiv (keepD 1 rfl) dot (.equiv red_I.symm) ch htot envAB
    envAB_separated
  have e2 := ReplyQueryProofs.choiceRuns_of_abortEquiv dou (keepD 0 rfl) (.equiv red_C) ch htot envAB
    envAB_separated
  have r₁ := ReplyQueryProofs.mrun_request (ch := ch) keep_eff (Symbol.var 1 () rfl : Symbol cAB (.base ()))
    (Derivation.unit (Φ := BdOp) (Γ := Γ₀) (β := cAB.snoc .unit)) envAB
  have r₂ := ReplyQueryProofs.mrun_request (ch := ch) keep_eff (Symbol.var 0 () rfl : Symbol cAB (.base ()))
    (Derivation.unit (Φ := BdOp) (Γ := Γ₀) (β := cAB.snoc .unit)) envAB
  have values : ci 2 = ci 3 := pending_arg_inj (r₁.symm.trans (e1.trans (hcan.trans (e2.trans r₂))))
  exact absurd (Code.input.inj values) (by decide)

theorem inlined_typed : HasType BdOp Γ₀ oneAtom inlined .unit :=
  .case look_typed (.let₁ fetch_typed (body_typed 0 rfl)) (testTyped (Γ := cU) 1 rfl)

theorem changed_typed : HasType BdOp Γ₀ oneAtom changed .unit :=
  .case look_typed (.let₁ fetch_typed (body_typed 1 rfl)) (testTyped (Γ := cU) 1 rfl)

theorem typed_prog : HasType BdOp Γ₀ oneAtom prog .unit := .let₁ (comp_typed' m_comp) k_typed

/-- The let-bound program separates from the changed one. -/
theorem changed_separates (d₁ : Derivation BdOp Γ₀ oneAtom prog .unit)
    (d₂ : Derivation BdOp Γ₀ oneAtom changed .unit) : ¬ ValidAt false d₁ d₂ := fun h =>
  let dI : Derivation BdOp Γ₀ oneAtom inlined .unit := Classical.choice (Derivation.ofHasType inlined_typed)
  changed_separates_inlined dI d₂ (Bool.BoolProofs.validAt_trans
    (validAt_of_abortEquiv dI d₁ (.equiv prog_inlined.symm)) h)

end Runs

/-- **Completeness for the let-bound program.** -/
theorem complete {u : Tm Empty BdOp 1} (hu : ShapeSrc (false : Bool) oneAtom .unit u)
    (d₁ : Derivation BdOp Γ₀ oneAtom prog .unit) (d₂ : Derivation BdOp Γ₀ oneAtom u .unit) :
    AbortEquiv false Γ₀ oneAtom prog u .unit ↔ ValidAt false d₁ d₂ :=
  ShapeTreeProofs.src_iff pureSum d₁ d₂ prog_src hu

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeBindExample.ExampleProofs
