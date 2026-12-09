module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreEnum.Defs

/-! # A finite family of pure generators between finite enumerations

The family is indexed by the canonical values of an enumeration tree `J`.
Generator `j : J.Idx` has type `din j → dout j`, where `din j` and `dout j` are
enumeration trees (`PreEnum.ETy`). Different generators may share input and
result types.

`FSig G gsrc gtrg K P src trg J din dout` is `PreProd.PrSig` with keys
`K ⊕ J.Idx`. Key `inr j` is the generator `fam j` (fibre `Unit`); keys `inl k`
are the original effectful primitives.
- At **`FEff.pure`**, the test of interest, the product-tree generators and every
  `fam j` are pure. A model of the ordered strong Elgot class interprets each
  `fam j` as a value map: a fixed truth table, chosen independently per `j`;
- at `PrSig`'s own `Bool` test, every `fam j` is an effectful request and
  `PreProd`'s readback applies.

**The family table.** `famTable = tableTm J (fun j => table_j)`, where
`table_j = tableTm (din j) (fun p => fam j (lit p))`. Its type `famTy` is the
dependent product over `J` of the per-generator table types. One slot holds it:
- `fSeq t` evaluates each call argument once and looks it up:
  `fam j (a)` becomes `let y = a in look (din j) (proj j famTable)`;
- `fAbs k t` inserts the slot at position `k` and looks calls up there:
  `let y = a in look (din j) (proj j x)`. The result calls no `fam j`
  (`FFree`). Instantiating the slot with `famTable` gives `fSeq t` back.

`famTheory`: `op (prim (inl k) p) t ⊑ op (prim (inl k) q) t` for `p ≤ q`.

`famModel tt` is `PreProd.ocodeModel` with each `fam j` answering from its own
truth table `tt j`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFam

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

/-- A table value over `A`, from a truth table `tt : In.Idx → Out.Idx` and an
embedding `e : A.Idx → In.Idx`. -/
def tabValOf {D : α → Type} {In Out : ETy} (tt : In.Idx → Out.Idx) :
    {A : ETy} → (A.Idx → In.Idx) → Ty.denote D (tabTy (α := α) Out A)
  | .one, e => val (tt (e .here))
  | .sum _ _, e => (tabValOf tt (fun p => e (.inl p)), tabValOf tt (fun p => e (.inr p)))

variable {K : Type} {J : ETy} {din dout : J.Idx → ETy}

/-- Fibres: `P k` for `inl k`, `Unit` for the generators. -/
def FP (J : ETy) (P : K → Type) : K ⊕ J.Idx → Type
  | .inl k => P k
  | .inr _ => Unit

instance instPreorderFP {P : K → Type} [∀ k, Preorder (P k)] : ∀ k, Preorder (FP J P k)
  | .inl k => inferInstanceAs (Preorder (P k))
  | .inr _ => inferInstanceAs (Preorder Unit)

/-- Sources: `din j` for the generator `j`. -/
def fsrc (din : J.Idx → ETy) (src : K → Ty α) : K ⊕ J.Idx → Ty α
  | .inl k => src k
  | .inr j => (din j).ty

/-- Targets: `dout j` for the generator `j`. -/
def ftrg (dout : J.Idx → ETy) (trg : K → Ty α) : K ⊕ J.Idx → Ty α
  | .inl k => trg k
  | .inr j => (dout j).ty

/-- `PreProd.PrSig` with one generator key per `j : J.Idx`. -/
abbrev FSig (G : Type) (gsrc : G → Ty α) (gtrg : G → PTy α) (K : Type) (P : K → Type)
    (src trg : K → Ty α) (J : ETy) (din dout : J.Idx → ETy) : Type :=
  PrSig G gsrc gtrg (K ⊕ J.Idx) (FP J P) (fsrc din src) (ftrg dout trg)

variable {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type} {src trg : K → Ty α}

local notation "Σ'" => FSig G gsrc gtrg K P src trg J din dout

/-- The family generator `j : din j → dout j`. -/
@[match_pattern] abbrev FSig.fam (j : J.Idx) : FSig G gsrc gtrg K P src trg J din dout :=
  PrSig.prim (.inr j) ()

/-- The original effectful primitive `p : src k → trg k`. -/
@[match_pattern] abbrev FSig.eprim (k : K) (p : P k) : FSig G gsrc gtrg K P src trg J din dout :=
  PrSig.prim (.inl k) p

/-- The purity tags of the family test. -/
inductive FEff where
  | pure
  | eff
  deriving DecidableEq

instance : Bot FEff := ⟨.pure⟩

/-- At `FEff.pure` the product generators and the family generators are pure. -/
instance : HasEff (FSig G gsrc gtrg K P src trg J din dout) FEff where
  eff
    | .gen _ => .pure
    | .prim (.inr _) _ => .pure
    | .prim (.inl _) _ => .eff

/-- Is the primitive a family generator? -/
def isFam : Σ' → Bool
  | .prim (.inr _) _ => true
  | _ => false

/-- The type of the family table. -/
abbrev famTy : Ty α := depTy J (fun j => tabTy (α := α) (dout j) (din j))

/-- The table of the generator `j`. -/
abbrev tableOf {n : Nat} (j : J.Idx) : Tm Empty Σ' n :=
  tableTm (din j) (fun p => .op (FSig.fam j) (lit p))

/-- The family table. -/
abbrev famTable {n : Nat} : Tm Empty Σ' n := tableTm J (fun j => tableOf j)

/-- A call, with a call `fam j (a)` looked up in the family table. -/
def seqOp {n : Nat} : Σ' → Tm Empty Σ' n → Tm Empty Σ' n
  | .prim (.inr j) _, a => .let₁ a (look (din j) (proj j famTable))
  | f, a => .op f a

/-- Look up every family call in the family table. -/
def fSeq : {n : Nat} → Tm Empty Σ' n → Tm Empty Σ' n
  | _, .fv x => .fv x
  | _, .bv i => .bv i
  | _, .op f a => seqOp f (fSeq a)
  | _, .let₁ a b => .let₁ (fSeq a) (fSeq b)
  | _, .unit => .unit
  | _, .pair a b => .pair (fSeq a) (fSeq b)
  | _, .let₂ a b => .let₂ (fSeq a) (fSeq b)
  | _, .inl a => .inl (fSeq a)
  | _, .inr a => .inr (fSeq a)
  | _, .case e l r => .case (fSeq e) (fSeq l) (fSeq r)
  | _, .abort a => .abort (fSeq a)

/-- A call, with a call `fam j (a)` looked up in the slot `k`. -/
def absOp {m : Nat} (k : Fin (m + 1)) : Σ' → Tm Empty Σ' (m + 1) → Tm Empty Σ' (m + 1)
  | .prim (.inr j) _, a => .let₁ a (look (din j) (proj j (.bv k.succ)))
  | f, a => .op f a

/-- Insert the family slot at position `k` and look up every family call in it. -/
def fAbs : {m : Nat} → Fin (m + 1) → Tm Empty Σ' m → Tm Empty Σ' (m + 1)
  | _, _, .fv x => .fv x
  | _, k, .bv i => .bv (k.succAbove i)
  | _, k, .op f a => absOp k f (fAbs k a)
  | _, k, .let₁ a b => .let₁ (fAbs k a) (fAbs k.succ b)
  | _, _, .unit => .unit
  | _, k, .pair a b => .pair (fAbs k a) (fAbs k b)
  | _, k, .let₂ a b => .let₂ (fAbs k a) (fAbs k.succ.succ b)
  | _, k, .inl a => .inl (fAbs k a)
  | _, k, .inr a => .inr (fAbs k a)
  | _, k, .case e l r => .case (fAbs k e) (fAbs k.succ l) (fAbs k.succ r)
  | _, k, .abort a => .abort (fAbs k a)

/-- The term calls no family generator. -/
def FFree : {n : Nat} → Tm Empty Σ' n → Prop
  | _, .fv _ => True
  | _, .bv _ => True
  | _, .unit => True
  | _, .op f a => isFam f = false ∧ FFree a
  | _, .let₁ a b => FFree a ∧ FFree b
  | _, .pair a b => FFree a ∧ FFree b
  | _, .let₂ a b => FFree a ∧ FFree b
  | _, .inl a => FFree a
  | _, .inr a => FFree a
  | _, .case e l r => FFree e ∧ FFree l ∧ FFree r
  | _, .abort a => FFree a

/-- Independent truth tables, one per generator. -/
abbrev FamTables (J : ETy) (din dout : J.Idx → ETy) : Type :=
  (j : J.Idx) → (din j).Idx → (dout j).Idx

/-- The family table value of independent truth tables. -/
def famVal (tt : FamTables J din dout) : {A : ETy} → (e : A.Idx → J.Idx) →
    CVal α Σ' (depTy A (fun q => tabTy (α := α) (dout (e q)) (din (e q))))
  | .one, e => tabValOf (tt (e .here)) id
  | .sum _ _, e => (famVal tt (fun q => e (.inl q)), famVal tt (fun q => e (.inr q)))

variable [∀ k, Preorder (P k)]

/-- The original primitive axioms. -/
def famTheory : TypedRelation Empty Σ' (Ty α) :=
  fun {n} _ a b _ => ∃ (k : K) (p q : P k) (t : Tm Empty Σ' n), p ≤ q ∧
    a = .op (FSig.eprim k p) t ∧ b = .op (FSig.eprim k q) t

/-- `PreProd.ocodeModel` with each `fam j` answering from its truth table `tt j`. -/
def famModel (tt : FamTables J din dout) :
    Isotope.Semantics.InstructionModel (CVal α Σ') Σ' (CObs α Σ') where
  eval
    | .prim (.inr j) _, x => pure (val (tt j ((din j).toIdx x)))
    | f, x => Isotope.Semantics.InstructionModel.eval PreProd.ocodeModel f x

/-- Run an exact derivation in the family model. -/
def frun (tt : FamTables J din dout) {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty Σ' n}
    {A : Ty α} (d : Derivation Σ' Γ₀ β t A) (ρ : Isotope.Semantics.BoundEnv (CVal α Σ') β) :
    CObs α Σ' (CVal α Σ' A) :=
  d.denote (CVal α Σ') (famModel tt) (fun x => x.elim) ρ

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFam
