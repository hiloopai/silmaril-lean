module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProd.Defs

/-! # One pure discriminator `d : unit → unit + unit` beside `PreProd`

`DSig G gsrc gtrg K P src trg` is `PreProd.PrSig` with one extra primitive key
`none`, the discriminator `d : unit → unit + unit`. Its fibre is `Unit`. The
original effectful primitives have keys `some k`. Two purity tests coexist on
this signature:
- **`DEff.pure`**, the test of interest: the product-tree generators and `d`
  are pure, and only the original primitives are effectful. A model of the
  ordered strong Elgot class interprets `d` as one value map, so `d()` is one
  value: it cannot answer differently at two calls;
- `false` at `PrSig`'s own `Bool` test: only the generators are pure. There `d`
  is an effectful request, and `PreProd`'s readback applies.

Elimination of `d` into a bound slot:
- `dSeq t` sequences the argument of each `d` call: `d(a)` becomes
  `let _ = a in d()`. The argument runs once and is not dropped;
- `dAbs k t` inserts a Boolean slot at position `k` and replaces each `d`
  call `d(a)` by `let _ = a in x`, where `x` reads the slot. The result is
  `d`-free (`DFree`). Instantiating the slot with `d()` gives `dSeq t` back.

`discTheory`: `op (prim (some k) p) t ⊑ op (prim (some k) q) t` for `p ≤ q`.
No axiom mentions a pure generator or `d`.

`tagModel b` is `PreProd.ocodeModel` with `d` answering `inl ()` (`b = true`)
or `inr ()` (`b = false`) at once, as a constant.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreDisc

open LocallyNameless (Derivation Tm TypedRelation)
open Reply (Γ₀)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreProd (PrSig PTy)

variable {α : Type} {K : Type}

/-- Fibres: `Unit` for the discriminator, `P k` for `some k`. -/
def DP (P : K → Type) : Option K → Type
  | none => Unit
  | some k => P k

instance instPreorderDP {P : K → Type} [∀ k, Preorder (P k)] : ∀ k, Preorder (DP P k)
  | none => inferInstanceAs (Preorder Unit)
  | some k => inferInstanceAs (Preorder (P k))

/-- Sources: `unit` for the discriminator. -/
def dsrc (src : K → Ty α) : Option K → Ty α
  | none => .unit
  | some k => src k

/-- Targets: `unit + unit` for the discriminator. -/
def dtrg (trg : K → Ty α) : Option K → Ty α
  | none => .coprod .unit .unit
  | some k => trg k

/-- `PreProd.PrSig` with the discriminator key `none`. -/
abbrev DSig (G : Type) (gsrc : G → Ty α) (gtrg : G → PTy α) (K : Type) (P : K → Type)
    (src trg : K → Ty α) : Type :=
  PrSig G gsrc gtrg (Option K) (DP P) (dsrc src) (dtrg trg)

variable {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type} {src trg : K → Ty α}

local notation "Σ'" => DSig G gsrc gtrg K P src trg

/-- The discriminator `d : unit → unit + unit`. -/
@[match_pattern] abbrev DSig.disc : DSig G gsrc gtrg K P src trg := PrSig.prim none ()

/-- The original effectful primitive `p : src k → trg k`. -/
@[match_pattern] abbrev DSig.eprim (k : K) (p : P k) : DSig G gsrc gtrg K P src trg :=
  PrSig.prim (some k) p

/-- The purity tags of the discriminator test. -/
inductive DEff where
  | pure
  | eff
  deriving DecidableEq

instance : Bot DEff := ⟨.pure⟩

/-- At `DEff.pure` the generators and the discriminator are pure. -/
instance : HasEff (DSig G gsrc gtrg K P src trg) DEff where
  eff
    | .gen _ => .pure
    | .prim none _ => .pure
    | .prim (some _) _ => .eff

/-- Is the primitive the discriminator? -/
def isDisc : Σ' → Bool
  | .prim none _ => true
  | _ => false

/-- `d()`. -/
abbrev dCall {n : Nat} : Tm Empty Σ' n := .op DSig.disc .unit

/-- A call, with a discriminator call `d(a)` sequenced as `let _ = a in d()`. -/
def seqOp {n : Nat} : Σ' → Tm Empty Σ' n → Tm Empty Σ' n
  | .prim none _, a => .let₁ a dCall
  | f, a => .op f a

/-- Sequence the argument of every discriminator call. -/
def dSeq : {n : Nat} → Tm Empty Σ' n → Tm Empty Σ' n
  | _, .fv x => .fv x
  | _, .bv i => .bv i
  | _, .op f a => seqOp f (dSeq a)
  | _, .let₁ a b => .let₁ (dSeq a) (dSeq b)
  | _, .unit => .unit
  | _, .pair a b => .pair (dSeq a) (dSeq b)
  | _, .let₂ a b => .let₂ (dSeq a) (dSeq b)
  | _, .inl a => .inl (dSeq a)
  | _, .inr a => .inr (dSeq a)
  | _, .case e l r => .case (dSeq e) (dSeq l) (dSeq r)
  | _, .abort a => .abort (dSeq a)

/-- A call, with a discriminator call `d(a)` read from the slot `k` as
`let _ = a in x`. -/
def absOp {m : Nat} (k : Fin (m + 1)) : Σ' → Tm Empty Σ' (m + 1) → Tm Empty Σ' (m + 1)
  | .prim none _, a => .let₁ a (.bv k.succ)
  | f, a => .op f a

/-- Insert a Boolean slot at position `k` and read every discriminator call
from it. -/
def dAbs : {m : Nat} → Fin (m + 1) → Tm Empty Σ' m → Tm Empty Σ' (m + 1)
  | _, _, .fv x => .fv x
  | _, k, .bv i => .bv (k.succAbove i)
  | _, k, .op f a => absOp k f (dAbs k a)
  | _, k, .let₁ a b => .let₁ (dAbs k a) (dAbs k.succ b)
  | _, _, .unit => .unit
  | _, k, .pair a b => .pair (dAbs k a) (dAbs k b)
  | _, k, .let₂ a b => .let₂ (dAbs k a) (dAbs k.succ.succ b)
  | _, k, .inl a => .inl (dAbs k a)
  | _, k, .inr a => .inr (dAbs k a)
  | _, k, .case e l r => .case (dAbs k e) (dAbs k.succ l) (dAbs k.succ r)
  | _, k, .abort a => .abort (dAbs k a)

/-- The term calls no discriminator. -/
def DFree : {n : Nat} → Tm Empty Σ' n → Prop
  | _, .fv _ => True
  | _, .bv _ => True
  | _, .unit => True
  | _, .op f a => isDisc f = false ∧ DFree a
  | _, .let₁ a b => DFree a ∧ DFree b
  | _, .pair a b => DFree a ∧ DFree b
  | _, .let₂ a b => DFree a ∧ DFree b
  | _, .inl a => DFree a
  | _, .inr a => DFree a
  | _, .case e l r => DFree e ∧ DFree l ∧ DFree r
  | _, .abort a => DFree a

/-- The Boolean literal of a tag: `inl ()` for `true`, `inr ()` for `false`. -/
def tagVal (b : Bool) : CVal α Σ' (.coprod .unit .unit) :=
  if b then Sum.inl PUnit.unit else Sum.inr PUnit.unit

variable [∀ k, Preorder (P k)]

/-- The original primitive axioms. -/
def discTheory : TypedRelation Empty Σ' (Ty α) :=
  fun {n} _ a b _ => ∃ (k : K) (p q : P k) (t : Tm Empty Σ' n), p ≤ q ∧
    a = .op (DSig.eprim k p) t ∧ b = .op (DSig.eprim k q) t

/-- `PreProd.ocodeModel` with `d` answering the constant tag `b`. -/
def tagModel (b : Bool) : Isotope.Semantics.InstructionModel (CVal α Σ') Σ' (CObs α Σ') where
  eval
    | .prim none _, _ => pure (tagVal b)
    | f, x => Isotope.Semantics.InstructionModel.eval PreProd.ocodeModel f x

/-- Run an exact derivation in the tag model. -/
def trun (b : Bool) {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ β t A) (ρ : Isotope.Semantics.BoundEnv (CVal α Σ') β) :
    CObs α Σ' (CVal α Σ' A) :=
  d.denote (CVal α Σ') (tagModel b) (fun x => x.elim) ρ

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreDisc
