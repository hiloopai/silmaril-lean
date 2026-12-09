module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProd.Defs

/-! # A pure Boolean discriminator on Booleans, by a truth table

`TSig G gsrc gtrg K P src trg` is `PreProd.PrSig` with one extra primitive key
`none`, the discriminator `d : B → B`, where `B = unit + unit`. Its fibre is
`Unit`. The original effectful primitives have keys `some k`.
- At **`TEff.pure`**, the test of interest, the product-tree generators and `d`
  are pure. A model of the ordered strong Elgot class interprets `d` as one
  value map, so `d` is a fixed truth table: equal inputs give equal tags, and
  distinct inputs may give different tags;
- at `PrSig`'s own `Bool` test, `d` is an effectful request and `PreProd`'s
  readback applies.

**The table.** `table = (d(inl ()), d(inr ()))`, one entry per canonical input.
Elimination into one table slot `x : B × B`:
- `tSeq t` evaluates each call argument once and dispatches it to its entry:
  `d(a)` becomes `let y = a in case y of inl _ => fst table | inr _ => snd table`;
- `tAbs k t` inserts the slot at position `k` and reads it in the same place:
  `let y = a in case y of inl _ => fst x | inr _ => snd x`. The result calls
  no `d` (`TFree`). Instantiating the slot with `table` gives `tSeq t` back.

`tableTheory`: `op (prim (some k) p) t ⊑ op (prim (some k) q) t` for `p ≤ q`.
No axiom mentions `d` or a generator.

`tableModel tt` is `PreProd.ocodeModel` with `d` answering from the fixed truth
table `tt`: `tt.1` at `inl ()`, `tt.2` at `inr ()`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTable

open LocallyNameless (Derivation Tm TypedRelation)
open Reply (Γ₀)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreProd (PrSig PTy)

variable {α : Type} {K : Type}

/-- The Boolean type `unit + unit`. -/
abbrev BTy : Ty α := .coprod .unit .unit

/-- The table type `B × B`. -/
abbrev TabTy : Ty α := .product BTy BTy

/-- Fibres: `Unit` for the discriminator, `P k` for `some k`. -/
def TP (P : K → Type) : Option K → Type
  | none => Unit
  | some k => P k

instance instPreorderTP {P : K → Type} [∀ k, Preorder (P k)] : ∀ k, Preorder (TP P k)
  | none => inferInstanceAs (Preorder Unit)
  | some k => inferInstanceAs (Preorder (P k))

/-- Sources: `B` for the discriminator. -/
def tsrc (src : K → Ty α) : Option K → Ty α
  | none => BTy
  | some k => src k

/-- Targets: `B` for the discriminator. -/
def ttrg (trg : K → Ty α) : Option K → Ty α
  | none => BTy
  | some k => trg k

/-- `PreProd.PrSig` with the discriminator key `none`. -/
abbrev TSig (G : Type) (gsrc : G → Ty α) (gtrg : G → PTy α) (K : Type) (P : K → Type)
    (src trg : K → Ty α) : Type :=
  PrSig G gsrc gtrg (Option K) (TP P) (tsrc src) (ttrg trg)

variable {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type} {src trg : K → Ty α}

local notation "Σ'" => TSig G gsrc gtrg K P src trg

/-- The discriminator `d : B → B`. -/
@[match_pattern] abbrev TSig.disc : TSig G gsrc gtrg K P src trg := PrSig.prim none ()

/-- The original effectful primitive `p : src k → trg k`. -/
@[match_pattern] abbrev TSig.eprim (k : K) (p : P k) : TSig G gsrc gtrg K P src trg :=
  PrSig.prim (some k) p

/-- The purity tags of the table test. -/
inductive TEff where
  | pure
  | eff
  deriving DecidableEq

instance : Bot TEff := ⟨.pure⟩

/-- At `TEff.pure` the generators and the discriminator are pure. -/
instance : HasEff (TSig G gsrc gtrg K P src trg) TEff where
  eff
    | .gen _ => .pure
    | .prim none _ => .pure
    | .prim (some _) _ => .eff

/-- Is the primitive the discriminator? -/
def isDisc : Σ' → Bool
  | .prim none _ => true
  | _ => false

/-- `d(inl ())`. -/
abbrev dL {n : Nat} : Tm Empty Σ' n := .op TSig.disc (.inl .unit)

/-- `d(inr ())`. -/
abbrev dR {n : Nat} : Tm Empty Σ' n := .op TSig.disc (.inr .unit)

/-- The truth table `(d(inl ()), d(inr ()))`. -/
abbrev table {n : Nat} : Tm Empty Σ' n := .pair dL dR

/-- Dispatch a Boolean (`bv 0`) to the entries of a table term `x`. -/
abbrev dispatch {n : Nat} (x : Tm Empty Σ' (n + 2)) : Tm Empty Σ' (n + 1) :=
  .case (.bv 0) (.let₂ x (.bv 1)) (.let₂ x (.bv 0))

/-- A call, with a discriminator call `d(a)` dispatched to the table. -/
def seqOp {n : Nat} : Σ' → Tm Empty Σ' n → Tm Empty Σ' n
  | .prim none _, a => .let₁ a (dispatch table)
  | f, a => .op f a

/-- Dispatch every discriminator call to the table. -/
def tSeq : {n : Nat} → Tm Empty Σ' n → Tm Empty Σ' n
  | _, .fv x => .fv x
  | _, .bv i => .bv i
  | _, .op f a => seqOp f (tSeq a)
  | _, .let₁ a b => .let₁ (tSeq a) (tSeq b)
  | _, .unit => .unit
  | _, .pair a b => .pair (tSeq a) (tSeq b)
  | _, .let₂ a b => .let₂ (tSeq a) (tSeq b)
  | _, .inl a => .inl (tSeq a)
  | _, .inr a => .inr (tSeq a)
  | _, .case e l r => .case (tSeq e) (tSeq l) (tSeq r)
  | _, .abort a => .abort (tSeq a)

/-- A call, with a discriminator call `d(a)` dispatched to the table slot `k`. -/
def absOp {m : Nat} (k : Fin (m + 1)) : Σ' → Tm Empty Σ' (m + 1) → Tm Empty Σ' (m + 1)
  | .prim none _, a => .let₁ a (dispatch (.bv k.succ.succ))
  | f, a => .op f a

/-- Insert a table slot at position `k` and dispatch every discriminator call
to it. -/
def tAbs : {m : Nat} → Fin (m + 1) → Tm Empty Σ' m → Tm Empty Σ' (m + 1)
  | _, _, .fv x => .fv x
  | _, k, .bv i => .bv (k.succAbove i)
  | _, k, .op f a => absOp k f (tAbs k a)
  | _, k, .let₁ a b => .let₁ (tAbs k a) (tAbs k.succ b)
  | _, _, .unit => .unit
  | _, k, .pair a b => .pair (tAbs k a) (tAbs k b)
  | _, k, .let₂ a b => .let₂ (tAbs k a) (tAbs k.succ.succ b)
  | _, k, .inl a => .inl (tAbs k a)
  | _, k, .inr a => .inr (tAbs k a)
  | _, k, .case e l r => .case (tAbs k e) (tAbs k.succ l) (tAbs k.succ r)
  | _, k, .abort a => .abort (tAbs k a)

/-- The term calls no discriminator. -/
def TFree : {n : Nat} → Tm Empty Σ' n → Prop
  | _, .fv _ => True
  | _, .bv _ => True
  | _, .unit => True
  | _, .op f a => isDisc f = false ∧ TFree a
  | _, .let₁ a b => TFree a ∧ TFree b
  | _, .pair a b => TFree a ∧ TFree b
  | _, .let₂ a b => TFree a ∧ TFree b
  | _, .inl a => TFree a
  | _, .inr a => TFree a
  | _, .case e l r => TFree e ∧ TFree l ∧ TFree r
  | _, .abort a => TFree a

/-- The Boolean literal of a tag: `inl ()` for `true`, `inr ()` for `false`. -/
def tagVal (b : Bool) : CVal α Σ' BTy :=
  if b then Sum.inl PUnit.unit else Sum.inr PUnit.unit

/-- The truth table `tt` as a value of the table slot. -/
def tabVal (tt : Bool × Bool) : CVal α Σ' TabTy := (tagVal tt.1, tagVal tt.2)

/-- The truth table `tt` as a function on Booleans. -/
def tableFun (tt : Bool × Bool) : CVal α Σ' BTy → CVal α Σ' BTy
  | Sum.inl _ => tagVal tt.1
  | Sum.inr _ => tagVal tt.2

variable [∀ k, Preorder (P k)]

/-- The original primitive axioms. -/
def tableTheory : TypedRelation Empty Σ' (Ty α) :=
  fun {n} _ a b _ => ∃ (k : K) (p q : P k) (t : Tm Empty Σ' n), p ≤ q ∧
    a = .op (TSig.eprim k p) t ∧ b = .op (TSig.eprim k q) t

/-- `PreProd.ocodeModel` with `d` answering from the truth table `tt`. -/
def tableModel (tt : Bool × Bool) :
    Isotope.Semantics.InstructionModel (CVal α Σ') Σ' (CObs α Σ') where
  eval
    | .prim none _, x => pure (tableFun tt x)
    | f, x => Isotope.Semantics.InstructionModel.eval PreProd.ocodeModel f x

/-- Run an exact derivation in the truth-table model. -/
def trun (tt : Bool × Bool) {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ β t A) (ρ : Isotope.Semantics.BoundEnv (CVal α Σ') β) :
    CObs α Σ' (CVal α Σ' A) :=
  d.denote (CVal α Σ') (tableModel tt) (fun x => x.elim) ρ

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTable
