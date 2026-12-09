module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProd.Defs

/-! # A pure generator between finite enumerations, by a typed truth table

An **enumeration tree** `E : ETy` is a nonempty finite sum tree of `unit`. Its
type is `E.ty`, and its canonical values are the indices `E.Idx`, with literal
terms `ETy.lit p`.

`ESig G gsrc gtrg K P src trg In Out` is `PreProd.PrSig` with one extra
primitive key `none`, the pure generator `d : In.ty → Out.ty`. Its fibre is
`Unit`. The original effectful primitives have keys `some k`.
- At **`EEff.pure`**, the test of interest, the product-tree generators and `d`
  are pure. A model of the ordered strong Elgot class interprets `d` as one
  value map, so `d` is a fixed truth table `In.Idx → Out.Idx`;
- at `PrSig`'s own `Bool` test, `d` is an effectful request and `PreProd`'s
  readback applies.

**The typed table.** `tabTy Out In` is a product tree over `In` with one entry
of type `Out.ty` per canonical input. `table = tableTm In (fun p => d(lit p))`.
`look A x` reads the entry of the table `x` selected by the input in slot `0`.
It cases on the input and projects the table, one level of the tree at a time.
- `eSeq t` evaluates each call argument once and looks it up:
  `d(a)` becomes `let y = a in look In table`;
- `eAbs k t` inserts the table slot at position `k` and looks it up there:
  `let y = a in look In x`. The result calls no `d` (`EFree`). Instantiating the
  slot with `table` gives `eSeq t` back.

`enumTheory`: `op (prim (some k) p) t ⊑ op (prim (some k) q) t` for `p ≤ q`.
No axiom mentions `d` or a generator.

`enumModel tt` is `PreProd.ocodeModel` with `d` answering from the truth table
`tt : In.Idx → Out.Idx`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreEnum

open LocallyNameless (Derivation Tm TypedRelation)
open Reply (Γ₀)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreProd (PrSig PTy)

/-- Nonempty finite sum trees of `unit`. -/
inductive ETy : Type where
  | one
  | sum (A B : ETy)

namespace ETy

variable {α : Type}

/-- The LetCase type of an enumeration. -/
def ty : ETy → Ty α
  | one => .unit
  | sum A B => .coprod A.ty B.ty

/-- Canonical values: paths to a leaf. -/
inductive Idx : ETy → Type where
  | here : Idx one
  | inl {A B : ETy} : Idx A → Idx (sum A B)
  | inr {A B : ETy} : Idx B → Idx (sum A B)

/-- The literal term of a canonical value. -/
def lit {Φ : Type} {n : Nat} : {A : ETy} → A.Idx → Tm Empty Φ n
  | _, .here => .unit
  | _, .inl p => .inl (lit p)
  | _, .inr p => .inr (lit p)

/-- The derivation of a literal. -/
def litDerivation {Φ : Type} [HasTy Φ (Ty α)] {n : Nat} {Δ : BoundCtx (Ty α) n} :
    {A : ETy} → (p : A.Idx) → Derivation Φ Γ₀ Δ (lit p) (A.ty (α := α))
  | _, .here => .unit
  | _, .inl p => .inl (litDerivation p)
  | _, .inr p => .inr (litDerivation p)

/-- The canonical value of a semantic value. -/
def toIdx {D : α → Type} : (A : ETy) → Ty.denote D (A.ty (α := α)) → A.Idx
  | one, _ => .here
  | sum A _, Sum.inl x => .inl (toIdx A x)
  | sum _ B, Sum.inr y => .inr (toIdx B y)

/-- The semantic value of a canonical value. -/
def val {D : α → Type} : {A : ETy} → A.Idx → Ty.denote D (A.ty (α := α))
  | _, .here => PUnit.unit
  | _, .inl p => Sum.inl (val p)
  | _, .inr p => Sum.inr (val p)

/-- The table type over an enumeration: one entry of type `O` per canonical
value. `O` is any type. -/
def tabTyOf (O : Ty α) : ETy → Ty α
  | one => O
  | sum A B => .product (tabTyOf O A) (tabTyOf O B)

/-- The table type over `In` with entries in the enumeration `Out`. -/
abbrev tabTy (Out : ETy) (A : ETy) : Ty α := tabTyOf Out.ty A

end ETy

open ETy

/-- The first component of a pair term. -/
abbrev fstT {Φ : Type} {n : Nat} (y : Tm Empty Φ n) : Tm Empty Φ n := .let₂ y (.bv 1)

/-- The second component of a pair term. -/
abbrev sndT {Φ : Type} {n : Nat} (y : Tm Empty Φ n) : Tm Empty Φ n := .let₂ y (.bv 0)

/-- A table term from one entry per canonical input. -/
def tableTm {Φ : Type} {n : Nat} : (A : ETy) → (A.Idx → Tm Empty Φ n) → Tm Empty Φ n
  | .one, f => f .here
  | .sum A B, f => .pair (tableTm A (fun p => f (.inl p))) (tableTm B (fun p => f (.inr p)))

/-- The entry of a table term at a canonical input. -/
def proj {Φ : Type} {n : Nat} : {A : ETy} → A.Idx → Tm Empty Φ n → Tm Empty Φ n
  | _, .here, y => y
  | _, .inl p, y => proj p (fstT y)
  | _, .inr p, y => proj p (sndT y)

/-- Look up the entry of the table `x` selected by the input in slot `0`. -/
def look {Φ : Type} : {n : Nat} → ETy → Tm Empty Φ (n + 1) → Tm Empty Φ (n + 1)
  | _, .one, x => x
  | _, .sum A B, x => .case (.bv 0) (look A (fstT x.lift)) (look B (sndT x.lift))

variable {α : Type} {K : Type}

/-- Fibres: `Unit` for the discriminator, `P k` for `some k`. -/
def EP (P : K → Type) : Option K → Type
  | none => Unit
  | some k => P k

instance instPreorderEP {P : K → Type} [∀ k, Preorder (P k)] : ∀ k, Preorder (EP P k)
  | none => inferInstanceAs (Preorder Unit)
  | some k => inferInstanceAs (Preorder (P k))

/-- Sources: `In.ty` for the discriminator. -/
def esrc (In : ETy) (src : K → Ty α) : Option K → Ty α
  | none => In.ty
  | some k => src k

/-- Targets: `Out.ty` for the discriminator. -/
def etrg (Out : ETy) (trg : K → Ty α) : Option K → Ty α
  | none => Out.ty
  | some k => trg k

/-- `PreProd.PrSig` with the enumeration generator key `none`. -/
abbrev ESig (G : Type) (gsrc : G → Ty α) (gtrg : G → PTy α) (K : Type) (P : K → Type)
    (src trg : K → Ty α) (In Out : ETy) : Type :=
  PrSig G gsrc gtrg (Option K) (EP P) (esrc In src) (etrg Out trg)

variable {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type} {src trg : K → Ty α}
  {In Out : ETy}

local notation "Σ'" => ESig G gsrc gtrg K P src trg In Out

/-- The enumeration generator `d : In.ty → Out.ty`. -/
@[match_pattern] abbrev ESig.disc : ESig G gsrc gtrg K P src trg In Out := PrSig.prim none ()

/-- The original effectful primitive `p : src k → trg k`. -/
@[match_pattern] abbrev ESig.eprim (k : K) (p : P k) : ESig G gsrc gtrg K P src trg In Out :=
  PrSig.prim (some k) p

/-- The purity tags of the enumeration test. -/
inductive EEff where
  | pure
  | eff
  deriving DecidableEq

instance : Bot EEff := ⟨.pure⟩

/-- At `EEff.pure` the generators and `d` are pure. -/
instance : HasEff (ESig G gsrc gtrg K P src trg In Out) EEff where
  eff
    | .gen _ => .pure
    | .prim none _ => .pure
    | .prim (some _) _ => .eff

/-- Is the primitive the enumeration generator? -/
def isDisc : Σ' → Bool
  | .prim none _ => true
  | _ => false

/-- The table `(d(lit p))_p`. -/
abbrev table {n : Nat} : Tm Empty Σ' n := tableTm In (fun p => .op ESig.disc (lit p))

/-- A call, with a call `d(a)` looked up in the table. -/
def seqOp {n : Nat} : Σ' → Tm Empty Σ' n → Tm Empty Σ' n
  | .prim none _, a => .let₁ a (look In table)
  | f, a => .op f a

/-- Look up every call of `d` in the table. -/
def eSeq : {n : Nat} → Tm Empty Σ' n → Tm Empty Σ' n
  | _, .fv x => .fv x
  | _, .bv i => .bv i
  | _, .op f a => seqOp f (eSeq a)
  | _, .let₁ a b => .let₁ (eSeq a) (eSeq b)
  | _, .unit => .unit
  | _, .pair a b => .pair (eSeq a) (eSeq b)
  | _, .let₂ a b => .let₂ (eSeq a) (eSeq b)
  | _, .inl a => .inl (eSeq a)
  | _, .inr a => .inr (eSeq a)
  | _, .case e l r => .case (eSeq e) (eSeq l) (eSeq r)
  | _, .abort a => .abort (eSeq a)

/-- A call, with a call `d(a)` looked up in the table slot `k`. -/
def absOp {m : Nat} (k : Fin (m + 1)) : Σ' → Tm Empty Σ' (m + 1) → Tm Empty Σ' (m + 1)
  | .prim none _, a => .let₁ a (look In (.bv k.succ))
  | f, a => .op f a

/-- Insert a table slot at position `k` and look up every call of `d` in it. -/
def eAbs : {m : Nat} → Fin (m + 1) → Tm Empty Σ' m → Tm Empty Σ' (m + 1)
  | _, _, .fv x => .fv x
  | _, k, .bv i => .bv (k.succAbove i)
  | _, k, .op f a => absOp k f (eAbs k a)
  | _, k, .let₁ a b => .let₁ (eAbs k a) (eAbs k.succ b)
  | _, _, .unit => .unit
  | _, k, .pair a b => .pair (eAbs k a) (eAbs k b)
  | _, k, .let₂ a b => .let₂ (eAbs k a) (eAbs k.succ.succ b)
  | _, k, .inl a => .inl (eAbs k a)
  | _, k, .inr a => .inr (eAbs k a)
  | _, k, .case e l r => .case (eAbs k e) (eAbs k.succ l) (eAbs k.succ r)
  | _, k, .abort a => .abort (eAbs k a)

/-- The term calls no `d`. -/
def EFree : {n : Nat} → Tm Empty Σ' n → Prop
  | _, .fv _ => True
  | _, .bv _ => True
  | _, .unit => True
  | _, .op f a => isDisc f = false ∧ EFree a
  | _, .let₁ a b => EFree a ∧ EFree b
  | _, .pair a b => EFree a ∧ EFree b
  | _, .let₂ a b => EFree a ∧ EFree b
  | _, .inl a => EFree a
  | _, .inr a => EFree a
  | _, .case e l r => EFree e ∧ EFree l ∧ EFree r
  | _, .abort a => EFree a

/-- The truth table `tt` as a value of the table slot. -/
def tabVal (tt : In.Idx → Out.Idx) : {A : ETy} → (A.Idx → In.Idx) →
    CVal α Σ' (tabTy Out A)
  | .one, e => val (tt (e .here))
  | .sum _ _, e => (tabVal tt (fun p => e (.inl p)), tabVal tt (fun p => e (.inr p)))

variable [∀ k, Preorder (P k)]

/-- The original primitive axioms. -/
def enumTheory : TypedRelation Empty Σ' (Ty α) :=
  fun {n} _ a b _ => ∃ (k : K) (p q : P k) (t : Tm Empty Σ' n), p ≤ q ∧
    a = .op (ESig.eprim k p) t ∧ b = .op (ESig.eprim k q) t

/-- `PreProd.ocodeModel` with `d` answering from the truth table `tt`. -/
def enumModel (tt : In.Idx → Out.Idx) :
    Isotope.Semantics.InstructionModel (CVal α Σ') Σ' (CObs α Σ') where
  eval
    | .prim none _, x => pure (val (tt (In.toIdx x)))
    | f, x => Isotope.Semantics.InstructionModel.eval PreProd.ocodeModel f x

/-- Run an exact derivation in the truth-table model. -/
def erun (tt : In.Idx → Out.Idx) {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ β t A) (ρ : Isotope.Semantics.BoundEnv (CVal α Σ') β) :
    CObs α Σ' (CVal α Σ' A) :=
  d.denote (CVal α Σ') (enumModel tt) (fun x => x.elim) ρ

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreEnum
