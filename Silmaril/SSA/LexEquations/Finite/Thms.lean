module

public import Silmaril.SSA.LexEquations.Finite.Defs
import Silmaril.Proofs.SSA.LexEquations.Finite

/-! # Exhaustive input cases and unextended reflection -/

public section

namespace SSA.LexEquations

open Tm

variable {S : Sig} {Γ Δ L : Ctx S} {A B C : S.Ty}

/-- Every context over an empty set of base types admits constructor cases. -/
theorem FiniteCtx.of_no_atoms [IsEmpty S.Base] (Γ : Ctx S) : FiniteCtx Γ :=
  Proofs.finite_ctx Γ

/-- Replace an input of unit type with its constructor. -/
theorem RegionEq.expand_unit {r : Rgn S (.unit :: Γ) L} (hr : IsPaper r) :
    RegionEq r ((r.subst₁ .unit).ren Ren.wk) :=
  Proofs.region_unit hr

/-- Destructure a product input and reconstruct it beneath the binder. -/
theorem RegionEq.expand_pair {r : Rgn S (.prod A B :: Γ) L} (hr : IsPaper r) :
    RegionEq r (.letpair (.var (ε := .pure) .z) ((r.subst Subst.pair).ren Ren.wk.lift.lift)) :=
  Proofs.region_pair hr

/-- Split a coproduct input into the two tagged cases. -/
theorem RegionEq.expand_sum {r : Rgn S (.sum A B :: Γ) L} (hr : IsPaper r) :
    RegionEq r (.case (.var (ε := .pure) .z)
      ((r.subst (Subst.wk.cons (.inl (.var .z)))).ren Ren.wk.lift)
      ((r.subst (Subst.wk.cons (.inr (.var .z)))).ren Ren.wk.lift)) :=
  Proofs.region_sum hr

/-- Closing substitutions suffice for arbitrary paper regions over these inputs. -/
theorem RegionEq.of_closed (hc : FiniteCtx Γ) {r s : Rgn S Γ L} (hr : IsPaper r) (hs : IsPaper s)
    (test : ∀ σ : Subst Γ [], RegionEq (r.subst σ) (s.subst σ)) : RegionEq r s :=
  Proofs.region_ext hc hr hs test

/-- Substitution of values preserves the pure tree grammar. -/
theorem PureTree.subst {r : Rgn S Γ L} (h : PureTree r) (σ : Subst Γ Δ) : PureTree (r.subst σ) :=
  Proofs.tree_subst h σ

/-- Unextended reflection for pure trees over finite inputs, with arbitrary exits. -/
theorem PureTree.inherited_iff [IsEmpty S.POp] (hc : FiniteCtx Γ) {r s : Rgn S Γ L}
    (hr : PureTree r) (hs : PureTree s) : Rgn.Eqv r s ↔ RegionEq r s :=
  Proofs.finite_tree_iff hc hr hs

variable {F : Fragment}

/-- Expand a unit input at the same derivation bound. -/
theorem ExprEq.expand_unit {a : Tm S .imp (.unit :: Γ) C} (ha : F.fits a) :
    ExprEq F a (a.subst₁ .unit).wk :=
  Proofs.expr_unit ha

/-- Expand a product input at the same derivation bound. -/
theorem ExprEq.expand_pair {a : Tm S .imp (.prod A B :: Γ) C} (ha : F.fits a) :
    ExprEq F a (letpair (var .z) ((a.subst Subst.pair).ren Ren.wk.lift.lift)) :=
  Proofs.expr_pair ha

/-- Expand a coproduct input at the same derivation bound. -/
theorem ExprEq.expand_sum {a : Tm S .imp (.sum A B :: Γ) C} (ha : F.fits a) :
    ExprEq F a (case (var .z) (a.substTop (inl (var .z))).wk₁
      (a.substTop (inr (var .z))).wk₁) :=
  Proofs.expr_sum ha

/-- Closing substitutions suffice in each expression fragment. -/
theorem ExprEq.of_closed (hc : FiniteCtx Γ) {a b : Tm S .imp Γ A} (ha : F.fits a) (hb : F.fits b)
    (test : ∀ σ : Subst Γ [], ExprEq F (a.subst σ) (b.subst σ)) : ExprEq F a b :=
  Proofs.expr_ext hc ha hb test

/-- Full λ_iter equality on pure expressions reflects into bottom-bound paper proofs. -/
theorem finite_value_iff [IsEmpty S.POp] (hc : FiniteCtx Γ) {v w : Tm S .pure Γ A} :
    Eqv v.up w.up ↔ ValueEq v w :=
  Proofs.finite_value_iff hc

end SSA.LexEquations
