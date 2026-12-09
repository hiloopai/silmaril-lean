module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Pure.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Roots
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Lift

/-! # Derivation-directed completeness for ANF programs

`aprog_iff`: at an atomic context, two independently given programs with
`AProg` witnesses (one structural witness per program node, none indexed by
shapes) are repaired-equivalent exactly when valid. The witnesses cover
requests with any reply type, pure tests with any payload types, pure binds
and product destructurings, all over pure argument expressions built from
variables, unit and nested declared-pure calls (product-generated results
become application nodes, sum results become tests). Compilation enumerates
every shape itself (`ANFProofs.compile`) and is natively equal to the
compiled tree's program; completeness then follows from `DispTree.disp_iff`.

`PExpr.of_typed` builds the expression witness from an ordinary typing
derivation and purity, so argument positions need no witness at all, and
`PExpr.pure_iff` is completeness for any two typed pure terms.

Requirement: every declared-pure primitive returns an inhabited type
(`PureInhabited`: its result has a shape). Results may contain avoidable
`empty`, e.g. `(atom × empty) + atom`; sum-generated results are inhabited
(`PureSum.inhabited`), and uninhabited pure results are excluded. A
product-generated result is lowered to its canonical value; any other result,
e.g. `atom × (atom + unit)`, is bound and dispatched by the shape of the whole
value (`DispTree.ptest`), and a later query of the same call reads the whole
pinned shape symbol.
`EExpr.eff_iff` covers requests nested in call arguments, `let` bound terms,
`let₂`/`case` scrutinees and `case` branches, from ordinary typings, each
former sequenced by its own core law (`bindOp`, `bindLet`, `bindPair`,
`bindCase`), at every bound context: compound input slots (products, sums,
`empty`) are opened at their shapes by induction on their number
(`ANFProofs.eff_reflect_count`), and a slot without shapes leaves nothing to
compare.

Constructor arguments need no premise either (`EExpr.typed_iff`, for any two
typed terms): they are sequenced out by laws already present. Natively,
`(a, b) ≡ let x = a in let y = b in (x, y)` (`pair_seq`: `pairEta` read
backwards, then `pairBeta`, which has no purity premise) and
`inl a ≡ let x = a in inl x` (`inl_seq`, `inr_seq`: `caseEta` read
backwards, then `caseBetaL`/`caseBetaR`); `abort a ≡ let x = a in abort x`
is the repaired empty-sequencing rule (`abort_seq`). `ctorLift` applies
these everywhere, and its result satisfies `CtorPure`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AProg

open LocallyNameless (AbortEquiv Derivation HasType Pure Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {d : Nat}
  {Δ : BoundCtx (Ty α) d} {C : Ty α}

/-- **Derivation-directed completeness for ANF programs.** -/
theorem aprog_iff (hpi : PureInhabited (α := α) (Φ := Φ) pe)
    (hΔ : Atomic Δ) {t u : Tm Empty Φ d} (e₁ : Derivation Φ Γ₀ Δ t C) (e₂ : Derivation Φ Γ₀ Δ u C)
    (ht : AProg pe Δ C t) (hu : AProg pe Δ C u) :
    AbortEquiv pe Γ₀ Δ t u C ↔ ValidAt pe e₁ e₂ :=
  ANFProofs.aprog_iff hpi hΔ e₁ e₂ ht hu

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AProg

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PExpr

open LocallyNameless (AbortEquiv Derivation HasType Pure Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {d : Nat}
  {Δ : BoundCtx (Ty α) d} {C : Ty α}

/-- **Every typed pure term has a structural witness**, built from its
ordinary typing derivation. -/
theorem of_typed {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} {e : Tm Empty Φ n}
    (h : HasType Φ Γ₀ Γ e A) (hp : Pure pe e) : PExpr pe Γ A e :=
  ANFProofs.PExpr.of_typed h hp

/-- **Completeness for pure terms from ordinary typings**: nested sum-valued
and product-valued pure calls, pairs, injections, `let`, `let₂`, `case` and
`abort`, compared without any shape witness. -/
theorem pure_iff (hpi : PureInhabited (α := α) (Φ := Φ) pe)
    (hΔ : Atomic Δ) {t u : Tm Empty Φ d} (e₁ : Derivation Φ Γ₀ Δ t C) (e₂ : Derivation Φ Γ₀ Δ u C)
    (ht : Pure pe t) (hu : Pure pe u) :
    AbortEquiv pe Γ₀ Δ t u C ↔ ValidAt pe e₁ e₂ :=
  ANFProofs.aprog_iff hpi hΔ e₁ e₂ (.ret (ANFProofs.PExpr.of_typed e₁.toHasType ht))
    (.ret (ANFProofs.PExpr.of_typed e₂.toHasType hu))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PExpr

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.EExpr

open LocallyNameless (AbortEquiv Derivation Equiv HasType Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {d : Nat}
  {Δ : BoundCtx (Ty α) d} {C : Ty α}

/-- **Every typed term whose constructor arguments are pure has an effect
witness**, built from its ordinary typing derivation. -/
theorem of_typed {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} {e : Tm Empty Φ n}
    (h : HasType Φ Γ₀ Γ e A) (hc : CtorPure pe e) : EExpr pe Γ A e :=
  ANFProofs.EExpr.of_typed h hc

/-- **Completeness from ordinary typings with requests**: requests nested in
call arguments, `let` bound terms, `let₂` and `case` scrutinees and `case`
branches, with pure constructor arguments (`CtorPure`), at every bound
context: input slots may be products, sums or `empty`. -/
theorem eff_iff (hpi : PureInhabited (α := α) (Φ := Φ) pe)
    {t u : Tm Empty Φ d} (e₁ : Derivation Φ Γ₀ Δ t C) (e₂ : Derivation Φ Γ₀ Δ u C)
    (ht : CtorPure pe t) (hu : CtorPure pe u) :
    AbortEquiv pe Γ₀ Δ t u C ↔ ValidAt pe e₁ e₂ :=
  ANFProofs.eff_iff_ctx hpi e₁ e₂ ht hu

/-- A pair sequences its components left to right, natively. -/
theorem pair_seq {n : Nat} {Γ : BoundCtx (Ty α) n} {A B : Ty α} {a b : Tm Empty Φ n}
    (ha : HasType Φ Γ₀ Γ a A) (hb : HasType Φ Γ₀ Γ b B) :
    Equiv pe Γ₀ Γ (.pair a b) (.let₁ a (.let₁ b.lift (.pair (.bv 1) (.bv 0)))) (.product A B) :=
  ANFProofs.pair_seq ha hb

/-- A left injection sequences its argument, natively. -/
theorem inl_seq {n : Nat} {Γ : BoundCtx (Ty α) n} {A B : Ty α} {a : Tm Empty Φ n}
    (ha : HasType Φ Γ₀ Γ a A) : Equiv pe Γ₀ Γ (.inl a) (.let₁ a (.inl (.bv 0))) (.coprod A B) :=
  ANFProofs.inl_seq ha

/-- A right injection sequences its argument, natively. -/
theorem inr_seq {n : Nat} {Γ : BoundCtx (Ty α) n} {A B : Ty α} {b : Tm Empty Φ n}
    (hb : HasType Φ Γ₀ Γ b B) : Equiv pe Γ₀ Γ (.inr b) (.let₁ b (.inr (.bv 0))) (.coprod A B) :=
  ANFProofs.inr_seq hb

/-- `abort` sequences its argument, by the repaired empty-sequencing rule. -/
theorem abort_seq {n : Nat} {Γ : BoundCtx (Ty α) n} {a : Tm Empty Φ n}
    (ha : HasType Φ Γ₀ Γ a .empty) : AbortEquiv pe Γ₀ Γ (.abort a) (.let₁ a (.abort (.bv 0))) C :=
  ANFProofs.abort_seq ha

/-- Every typed term is repaired-equivalent to its constructor lifting. -/
theorem ctorLift_equiv {n : Nat} {Γ : BoundCtx (Ty α) n} {t : Tm Empty Φ n}
    (h : HasType Φ Γ₀ Γ t C) : AbortEquiv pe Γ₀ Γ t (ctorLift t) C :=
  ANFProofs.ctorLift_equiv h

theorem ctorPure_ctorLift {n : Nat} (t : Tm Empty Φ n) : CtorPure pe (ctorLift t) :=
  ANFProofs.ctorPure_ctorLift t

/-- **Completeness from ordinary typings**, for any two typed terms at any
bound context: requests may occur anywhere, including constructor and
`abort` arguments. -/
theorem typed_iff (hpi : PureInhabited (α := α) (Φ := Φ) pe)
    {t u : Tm Empty Φ d} (e₁ : Derivation Φ Γ₀ Δ t C) (e₂ : Derivation Φ Γ₀ Δ u C) :
    AbortEquiv pe Γ₀ Δ t u C ↔ ValidAt pe e₁ e₂ :=
  ANFProofs.typed_iff hpi e₁ e₂

/-- **Reflection of equal runs**: two typed terms whose runs agree in every
admissible choice model at every separated environment are repaired-equal.
`ValidAt` gives such runs (`SumPayload.mrun_of_validAt`); so does any
semantics in which every admissible choice model is a model. -/
theorem abortEquiv_of_choiceRuns (hpi : PureInhabited (α := α) (Φ := Φ) pe)
    {t u : Tm Empty Φ d} (e₁ : Derivation Φ Γ₀ Δ t C) (e₂ : Derivation Φ Γ₀ Δ u C)
    (h : ChoiceRuns pe e₁ e₂) : AbortEquiv pe Γ₀ Δ t u C :=
  ANFProofs.abortEquiv_of_choiceRuns hpi e₁ e₂ h

/-- `CtorPure` is stable under substitution of pure terms (in particular
under renaming and shape opening). -/
theorem _root_.Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.CtorPure.bsubst
    {n m : Nat} {t : Tm Empty Φ n} (h : CtorPure pe t) {σ : Fin n → Tm Empty Φ m}
    (hσ : ∀ i, LocallyNameless.Pure pe (σ i)) : CtorPure pe (t.bsubst σ) :=
  ANFProofs.CtorPure.bsubst h hσ

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.EExpr
