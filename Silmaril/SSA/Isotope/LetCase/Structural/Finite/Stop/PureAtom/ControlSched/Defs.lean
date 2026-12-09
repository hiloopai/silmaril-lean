module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlSpine.Defs

/-! # Shared control trees with each program's own scheduled terminal spines

A `SchedLeaf` is a terminal spine of requests with its own schedule of fixed
pure query blocks (`Sched`) and a body.
- Block keys are over the leaf context and the replies available at their
  position. They may use case payloads and replies, never earlier block
  answers.
- The two programs' spines and schedules are independent.

- `sp.path P` extends a tree path across the replies of a spine. Each request
  adds an unpinned `req` step.
- `L.OK pe`: the spine is effectful, every block query is declared pure and
  non-product, and the body is pure and product-calling.
- `L.Avoids P`: every block query, weakened to the end of the spine, differs
  from the weakened path keys. The same admissible choice then serves both
  the prefix cases and the terminal queries.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (Derivation Pure Tm)
open Reply (Γ₀)

variable {α Φ : Type} [HasTy Φ (Ty α)]

/-- The path extended across the replies of a spine. -/
def Spine.path : {n : Nat} → {Δ : BoundCtx (Ty α) n} → TreePath Φ Δ → (sp : Spine Φ Δ) →
    TreePath Φ sp.finalCtx
  | _, _, P, .done => P
  | _, _, P, .step _ _ rest => rest.path (P.req _)

/-- A terminal spine with its own query schedule and a body. -/
structure SchedLeaf (Φ : Type) [HasTy Φ (Ty α)] {n : Nat} (Γ : BoundCtx (Ty α) n) (C : Ty α) where
  sp : Spine Φ Γ
  sch : Sched Φ sp
  body : Tm Empty Φ (sch.bodySize n)
  deriv : Derivation Φ Γ₀ (sch.bodyCtx Γ (.id Γ)) body C

namespace SchedLeaf

variable {n : Nat} {Γ : BoundCtx (Ty α) n} {C : Ty α}

def term (L : SchedLeaf Φ Γ C) : Tm Empty Φ n := L.sch.term Γ (.id Γ) L.body

def derivation (L : SchedLeaf Φ Γ C) : Derivation Φ Γ₀ Γ L.term C :=
  L.sch.derivation Γ (.id Γ) L.deriv

variable {ε : Type} [HasEff Φ ε]

/-- Effectful spine, pure non-product block queries, pure product-calling
body. -/
def OK (pe : ε) (L : SchedLeaf Φ Γ C) : Prop :=
  L.sp.Effectful pe ∧ (∀ x ∈ L.sch.allQueries, IsPure pe x.op ∧ ¬ ProdTy (instrTrg (τ := Ty α) x.op)) ∧
    Pure pe L.body ∧ ProdCalls (α := α) pe L.body

/-- Block queries avoid the path keys, weakened to the end of the spine. -/
def Avoids (L : SchedLeaf Φ Γ C) (P : TreePath Φ Γ) : Prop :=
  ∀ x ∈ L.sch.allQueries, x ∉ (L.sp.path P).keys

end SchedLeaf

namespace ControlTree

/-- One scheduled leaf for every leaf of the tree. -/
def SchedFill : {n : Nat} → {Δ : BoundCtx (Ty α) n} → ControlTree Φ Δ → Ty α → Type
  | _, Δ, .leaf, C => SchedLeaf Φ Δ C
  | _, _, .node _ _ _ l r, C => l.SchedFill C × r.SchedFill C
  | _, _, .req _ _ t, C => t.SchedFill C
  | _, _, .pair _ _ _ t, C => t.SchedFill C
  | _, _, .sum _ _ _ l r, C => l.SchedFill C × r.SchedFill C

def schedTerm : {n : Nat} → {Δ : BoundCtx (Ty α) n} → (T : ControlTree Φ Δ) → {C : Ty α} →
    T.SchedFill C → Tm Empty Φ n
  | _, _, .leaf, _, F => F.term
  | _, _, .node f arg _ l r, _, F => .case (.op f arg.term) (l.schedTerm F.1) (r.schedTerm F.2)
  | _, _, .req g a t, _, F => .let₁ (.op g a.term) (t.schedTerm F)
  | _, _, .pair g a _ t, _, F => .let₂ (.op g a.term) (t.schedTerm F)
  | _, _, .sum g a _ l r, _, F => .case (.op g a.term) (l.schedTerm F.1) (r.schedTerm F.2)

def schedDerivation : {n : Nat} → {Δ : BoundCtx (Ty α) n} → (T : ControlTree Φ Δ) →
    {C : Ty α} → (F : T.SchedFill C) → Derivation Φ Γ₀ Δ (T.schedTerm F) C
  | _, _, .leaf, _, F => F.derivation
  | _, _, .node _ arg htrg l r, _, F =>
      .case (opDerivation htrg arg.derivation) (l.schedDerivation F.1) (r.schedDerivation F.2)
  | _, _, .req g a t, _, F => .let₁ (.op (f := g) a.derivation) (t.schedDerivation F)
  | _, _, .pair _ a htrg t, _, F => .let₂ (opDerivation htrg a.derivation) (t.schedDerivation F)
  | _, _, .sum _ a htrg l r, _, F =>
      .case (opDerivation htrg a.derivation) (l.schedDerivation F.1) (r.schedDerivation F.2)

variable {ε : Type} [HasEff Φ ε]

/-- Every scheduled leaf is `OK` and avoids its path keys. -/
def SchedOK (pe : ε) : {n : Nat} → {Δ : BoundCtx (Ty α) n} → TreePath Φ Δ →
    (T : ControlTree Φ Δ) → {C : Ty α} → T.SchedFill C → Prop
  | _, _, P, .leaf, _, F => F.OK pe ∧ F.Avoids P
  | _, _, P, .node f arg htrg l r, _, F =>
      l.SchedOK pe (P.left f arg htrg) F.1 ∧ r.SchedOK pe (P.right f arg htrg) F.2
  | _, _, P, .req _ _ t, _, F => t.SchedOK pe (P.req _) F
  | _, _, P, .pair _ _ (A := A) (B := B) _ t, _, F => t.SchedOK pe ((P.req A).req B) F
  | _, _, P, .sum _ _ (A := A) (B := B) _ l r, _, F =>
      l.SchedOK pe (P.req A) F.1 ∧ r.SchedOK pe (P.req B) F.2

end ControlTree

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
