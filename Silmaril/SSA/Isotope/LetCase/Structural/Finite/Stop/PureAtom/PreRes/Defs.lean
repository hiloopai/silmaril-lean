module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreEnum.Defs

/-! # A finite family of pure generators from enumerations to arbitrary types

The family is indexed by the canonical values of an enumeration tree `J`.
Generator `j : J.Idx` has type `din j → dout j`:
- its input `din j` is a finite enumeration (`PreEnum.ETy`);
- its result `dout j : Ty α` is any type: atoms, unit, products and sums, with
  sums carrying non-unit payloads.

`RSig G gsrc gtrg K P src trg J din dout` is `PreProd.PrSig` with keys
`K ⊕ J.Idx`. Key `inr j` is the generator `fam j` (fibre `Unit`); keys `inl k`
are the original effectful primitives.
- At **`REff.pure`** the product-tree generators and every `fam j` are pure. A
  model of the ordered strong Elgot class interprets each `fam j` as a value
  map;
- at `PrSig`'s own `Bool` test, every `fam j` is an effectful request and
  `PreProd`'s readback applies.

**The family table** is #8223's: `famTable = tableTm J (fun j => table_j)`, with
`table_j = tableTm (din j) (fun p => fam j (lit p))`. Its type `famTy` is the
dependent product over `J` of the typed tables `tabTyOf (dout j) (din j)`, one
entry of type `dout j` per canonical input. Lookup and elimination are #8223's
(`rSeq`, `rAbs`), and they never enumerate the values of `dout j`.

**Tables of actual values.** `ResTables α Φ J din dout` assigns to each generator
and each canonical input an arbitrary value of `dout j` in the code carrier
`CVal α Φ`. These are not just literals or closed definable values; atom leaves
may be any codes. `resModel tt` is `PreProd.ocodeModel` with `fam j` answering
`tt j` at the canonical value of its input.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreRes

open LocallyNameless (Derivation Tm TypedRelation)
open Reply (Γ₀)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreProd (PrSig PTy)
open PreEnum (ETy tableTm proj look)
open PreEnum.ETy

variable {α : Type}

/-- A dependent product over the canonical values of an enumeration. -/
def depTy : (A : ETy) → (A.Idx → Ty α) → Ty α
  | .one, T => T .here
  | .sum A B, T => .product (depTy A (fun p => T (.inl p))) (depTy B (fun p => T (.inr p)))

/-- A table value over `A`, from entries `f : In.Idx → O` and an embedding
`e : A.Idx → In.Idx`. -/
def tabValV {D : α → Type} {In : ETy} {O : Ty α} (f : In.Idx → Ty.denote D O) :
    {A : ETy} → (A.Idx → In.Idx) → Ty.denote D (tabTyOf O A)
  | .one, e => f (e .here)
  | .sum _ _, e => (tabValV f (fun p => e (.inl p)), tabValV f (fun p => e (.inr p)))

variable {K : Type} {J : ETy} {din : J.Idx → ETy} {dout : J.Idx → Ty α}

/-- Fibres: `P k` for `inl k`, `Unit` for the generators. -/
def RP (J : ETy) (P : K → Type) : K ⊕ J.Idx → Type
  | .inl k => P k
  | .inr _ => Unit

instance instPreorderRP {P : K → Type} [∀ k, Preorder (P k)] : ∀ k, Preorder (RP J P k)
  | .inl k => inferInstanceAs (Preorder (P k))
  | .inr _ => inferInstanceAs (Preorder Unit)

/-- Sources: `din j` for the generator `j`. -/
def rsrc (din : J.Idx → ETy) (src : K → Ty α) : K ⊕ J.Idx → Ty α
  | .inl k => src k
  | .inr j => (din j).ty

/-- Targets: `dout j` for the generator `j`. -/
def rtrg (dout : J.Idx → Ty α) (trg : K → Ty α) : K ⊕ J.Idx → Ty α
  | .inl k => trg k
  | .inr j => dout j

/-- `PreProd.PrSig` with one generator key per `j : J.Idx`. -/
abbrev RSig (G : Type) (gsrc : G → Ty α) (gtrg : G → PTy α) (K : Type) (P : K → Type)
    (src trg : K → Ty α) (J : ETy) (din : J.Idx → ETy) (dout : J.Idx → Ty α) : Type :=
  PrSig G gsrc gtrg (K ⊕ J.Idx) (RP J P) (rsrc din src) (rtrg dout trg)

variable {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type} {src trg : K → Ty α}

local notation "Σ'" => RSig G gsrc gtrg K P src trg J din dout

/-- The family generator `j : din j → dout j`. -/
@[match_pattern] abbrev RSig.fam (j : J.Idx) : RSig G gsrc gtrg K P src trg J din dout :=
  PrSig.prim (.inr j) ()

/-- The original effectful primitive `p : src k → trg k`. -/
@[match_pattern] abbrev RSig.eprim (k : K) (p : P k) : RSig G gsrc gtrg K P src trg J din dout :=
  PrSig.prim (.inl k) p

/-- The purity tags of the family test. -/
inductive REff where
  | pure
  | eff
  deriving DecidableEq

instance : Bot REff := ⟨.pure⟩

/-- At `REff.pure` the product generators and the family generators are pure. -/
instance : HasEff (RSig G gsrc gtrg K P src trg J din dout) REff where
  eff
    | .gen _ => .pure
    | .prim (.inr _) _ => .pure
    | .prim (.inl _) _ => .eff

/-- Is the primitive a family generator? -/
def isFam : Σ' → Bool
  | .prim (.inr _) _ => true
  | _ => false

/-- The type of the family table. -/
abbrev famTy : Ty α := depTy J (fun j => tabTyOf (dout j) (din j))

/-- The table of the generator `j`. -/
abbrev tableOf {n : Nat} (j : J.Idx) : Tm Empty Σ' n :=
  tableTm (din j) (fun p => .op (RSig.fam j) (lit p))

/-- The family table. -/
abbrev famTable {n : Nat} : Tm Empty Σ' n := tableTm J (fun j => tableOf j)

/-- A call, with a call `fam j (a)` looked up in the family table. -/
def seqOp {n : Nat} : Σ' → Tm Empty Σ' n → Tm Empty Σ' n
  | .prim (.inr j) _, a => .let₁ a (look (din j) (proj j famTable))
  | f, a => .op f a

/-- Look up every family call in the family table. -/
def rSeq : {n : Nat} → Tm Empty Σ' n → Tm Empty Σ' n
  | _, .fv x => .fv x
  | _, .bv i => .bv i
  | _, .op f a => seqOp f (rSeq a)
  | _, .let₁ a b => .let₁ (rSeq a) (rSeq b)
  | _, .unit => .unit
  | _, .pair a b => .pair (rSeq a) (rSeq b)
  | _, .let₂ a b => .let₂ (rSeq a) (rSeq b)
  | _, .inl a => .inl (rSeq a)
  | _, .inr a => .inr (rSeq a)
  | _, .case e l r => .case (rSeq e) (rSeq l) (rSeq r)
  | _, .abort a => .abort (rSeq a)

/-- A call, with a call `fam j (a)` looked up in the slot `k`. -/
def absOp {m : Nat} (k : Fin (m + 1)) : Σ' → Tm Empty Σ' (m + 1) → Tm Empty Σ' (m + 1)
  | .prim (.inr j) _, a => .let₁ a (look (din j) (proj j (.bv k.succ)))
  | f, a => .op f a

/-- Insert the family slot at position `k` and look up every family call in it. -/
def rAbs : {m : Nat} → Fin (m + 1) → Tm Empty Σ' m → Tm Empty Σ' (m + 1)
  | _, _, .fv x => .fv x
  | _, k, .bv i => .bv (k.succAbove i)
  | _, k, .op f a => absOp k f (rAbs k a)
  | _, k, .let₁ a b => .let₁ (rAbs k a) (rAbs k.succ b)
  | _, _, .unit => .unit
  | _, k, .pair a b => .pair (rAbs k a) (rAbs k b)
  | _, k, .let₂ a b => .let₂ (rAbs k a) (rAbs k.succ.succ b)
  | _, k, .inl a => .inl (rAbs k a)
  | _, k, .inr a => .inr (rAbs k a)
  | _, k, .case e l r => .case (rAbs k e) (rAbs k.succ l) (rAbs k.succ r)
  | _, k, .abort a => .abort (rAbs k a)

/-- The term calls no family generator. -/
def RFree : {n : Nat} → Tm Empty Σ' n → Prop
  | _, .fv _ => True
  | _, .bv _ => True
  | _, .unit => True
  | _, .op f a => isFam f = false ∧ RFree a
  | _, .let₁ a b => RFree a ∧ RFree b
  | _, .pair a b => RFree a ∧ RFree b
  | _, .let₂ a b => RFree a ∧ RFree b
  | _, .inl a => RFree a
  | _, .inr a => RFree a
  | _, .case e l r => RFree e ∧ RFree l ∧ RFree r
  | _, .abort a => RFree a

/-- Independent tables of actual values, one per generator: each canonical input
gets an arbitrary value of the result type in the code carrier. -/
abbrev ResTables (α Φ : Type) (J : ETy) (din : J.Idx → ETy) (dout : J.Idx → Ty α) : Type :=
  (j : J.Idx) → (din j).Idx → CVal α Φ (dout j)

/-- The family table value of independent value tables. -/
def famVal (tt : ResTables α Σ' J din dout) : {A : ETy} → (e : A.Idx → J.Idx) →
    CVal α Σ' (depTy A (fun q => tabTyOf (dout (e q)) (din (e q))))
  | .one, e => tabValV (tt (e .here)) id
  | .sum _ _, e => (famVal tt (fun q => e (.inl q)), famVal tt (fun q => e (.inr q)))

variable [∀ k, Preorder (P k)]

/-- The original primitive axioms. -/
def resTheory : TypedRelation Empty Σ' (Ty α) :=
  fun {n} _ a b _ => ∃ (k : K) (p q : P k) (t : Tm Empty Σ' n), p ≤ q ∧
    a = .op (RSig.eprim k p) t ∧ b = .op (RSig.eprim k q) t

/-- `PreProd.ocodeModel` with each `fam j` answering from its value table `tt j`. -/
def resModel (tt : ResTables α Σ' J din dout) :
    Isotope.Semantics.InstructionModel (CVal α Σ') Σ' (CObs α Σ') where
  eval
    | .prim (.inr j) _, x => pure (tt j ((din j).toIdx x))
    | f, x => Isotope.Semantics.InstructionModel.eval PreProd.ocodeModel f x

/-- Run an exact derivation in the family model. -/
def rrun (tt : ResTables α Σ' J din dout) {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty Σ' n}
    {A : Ty α} (d : Derivation Σ' Γ₀ β t A) (ρ : Isotope.Semantics.BoundEnv (CVal α Σ') β) :
    CObs α Σ' (CVal α Σ' A) :=
  d.denote (CVal α Σ') (resModel tt) (fun x => x.elim) ρ

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreRes
