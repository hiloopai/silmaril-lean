module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Preorder.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Preorder.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PreorderExample

/-! # Regression: a chain, an incomparable primitive and a cycle

Six primitives `unit → unit + unit` with the chain `a ≤ b ≤ c`, an incomparable
`d`, and the cycle `e ≤ f ≤ e`. At a bound `x : unit`:
- **chain**: `a(x) ⊑ b(x)` and `b(x) ⊑ c(x)` compose to `a(x) ⊑ c(x)`
  (`chain_trans`), which is also valid in the ordered strong Elgot class. The
  reverse `c(x) ⊑ a(x)` is not derivable (`chain_not_back`);
- **incomparable**: neither `a(x) ⊑ d(x)` nor `d(x) ⊑ a(x)` is derivable;
- **cycle**: `e(x) ⊑ f(x)` and `f(x) ⊑ e(x)` both hold, although `e ≠ f`;
- **two requests** (closed): `let y = a() in b() ⊑ let y = c() in c()` is
  derivable and valid. The reverse is neither, because the right program may
  leave `c` pending and `c ≰ a`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PreorderExample

open LocallyNameless (Refinement)
open Reply (Γ₀)
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open Ordered.Preorder (preTheory)
open scoped LetSeq.StraightLine.Structural

local notation "U" => (Silmaril.unit : Ty Empty)
local notation "C2" => Silmaril.coprod (Silmaril.unit : Ty Empty) Silmaril.unit
local notation "Q" => Ordered.caseTheory (preTheory (K := Unit) (P := fun _ => Lvl)
  (src := fun _ => U) (trg := fun _ => C2))
local notation "Ref" => Refinement false Γ₀ Q (BoundCtx.nil.snoc U)

/-- `l₁(x) ⊑ l₂(x)` exactly when `l₁ ≤ l₂`. -/
theorem opIff (l₁ l₂ : Lvl) :
    Ref (.op (prim l₁) (.bv 0)) (.op (prim l₂) (.bv 0)) C2 ↔ l₁ ≤ l₂ :=
  op_refines_iff (K := Unit) (P := fun _ => Lvl) (src := fun _ => U) (trg := fun _ => C2) (k := ())
    (PUnit.unit : Val Empty U)

theorem chain_trans : Ref (.op (prim .a) (.bv 0)) (.op (prim .c) (.bv 0)) C2 :=
  ((opIff _ _).2 (show Lvl.leb .a .b = true by decide)).trans
    ((opIff _ _).2 (show Lvl.leb .b .c = true by decide))

theorem chain_valid :
    OrderedLocallySmallValidity false (Ordered.embedTheory (preTheory (K := Unit) (P := fun _ => Lvl)
      (src := fun _ => U) (trg := fun _ => C2)))
      (Morphism.CaseIter.derivation (dOp .a)) (Morphism.CaseIter.derivation (dOp .c)) :=
  (refinement_iff_valid_pre (dOp .a) (dOp .c)).1 chain_trans

theorem chain_not_back : ¬ Ref (.op (prim .c) (.bv 0)) (.op (prim .a) (.bv 0)) C2 :=
  fun h => absurd (show Lvl.leb .c .a = true from (opIff _ _).1 h)
    (by decide)

theorem incomparable_ad : ¬ Ref (.op (prim .a) (.bv 0)) (.op (prim .d) (.bv 0)) C2 :=
  fun h => absurd (show Lvl.leb .a .d = true from (opIff _ _).1 h)
    (by decide)

theorem incomparable_da : ¬ Ref (.op (prim .d) (.bv 0)) (.op (prim .a) (.bv 0)) C2 :=
  fun h => absurd (show Lvl.leb .d .a = true from (opIff _ _).1 h)
    (by decide)

theorem cycle :
    Ref (.op (prim .e) (.bv 0)) (.op (prim .f) (.bv 0)) C2 ∧
      Ref (.op (prim .f) (.bv 0)) (.op (prim .e) (.bv 0)) C2 ∧ Lvl.e ≠ Lvl.f :=
  ⟨(opIff _ _).2 (show Lvl.leb .e .f = true by decide),
    (opIff _ _).2 (show Lvl.leb .f .e = true by decide), by decide⟩

theorem two :
    Refinement false Γ₀ Q .nil
      (.let₁ (.op (prim .a) .unit) (.op (prim .b) .unit))
      (.let₁ (.op (prim .c) .unit) (.op (prim .c) .unit)) C2 :=
  two_proof

theorem two_valid :
    OrderedLocallySmallValidity false (Ordered.embedTheory (preTheory (K := Unit) (P := fun _ => Lvl)
      (src := fun _ => U) (trg := fun _ => C2)))
      (Morphism.CaseIter.derivation (dTwo .a .b)) (Morphism.CaseIter.derivation (dTwo .c .c)) :=
  (refinement_iff_valid_pre (dTwo .a .b) (dTwo .c .c)).1 two

theorem two_not :
    ¬ Refinement false Γ₀ Q .nil
      (.let₁ (.op (prim .c) .unit) (.op (prim .c) .unit))
      (.let₁ (.op (prim .a) .unit) (.op (prim .b) .unit)) C2 :=
  two_not_proof

theorem two_not_valid :
    ¬ OrderedLocallySmallValidity false (Ordered.embedTheory (preTheory (K := Unit) (P := fun _ => Lvl)
      (src := fun _ => U) (trg := fun _ => C2)))
      (Morphism.CaseIter.derivation (dTwo .c .c)) (Morphism.CaseIter.derivation (dTwo .a .b)) :=
  fun h => two_not ((refinement_iff_valid_pre (dTwo .c .c) (dTwo .a .b)).2 h)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PreorderExample
