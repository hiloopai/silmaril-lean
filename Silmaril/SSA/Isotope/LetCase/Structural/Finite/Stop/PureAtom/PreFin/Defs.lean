module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreRes.Defs

/-! # Pure generators on finite inputs built from unit, sums and products

A **finite input type** `F : FTy` is built from `unit`, binary sums and binary
products, with no atoms and no empty type. Its LetCase type is `F.ty`, its
canonical values are `F.Idx`, and their literal terms are `FTy.lit`.

**Curried tables.** A table over `F` has one entry of type `O` per canonical
value (`FTy.tabTyOf O F`):
- over a sum it is a pair of tables;
- over a product `A × B` it is a table over `A` whose entries are tables over `B`.

`FTy.look F x` reads the entry of the table `x` selected by the input in slot `0`:
- over `unit`, the table itself;
- over a sum, a `case` on the input and a projection of the table;
- over a product `(a, b)`, one `let₂` on the input, then the lookup of `a` in `x`,
  then the lookup of `b` in the resulting table.
Every step binds a pure value once.

`FinSig G gsrc gtrg K P src trg J din dout` is `PreRes`'s signature with inputs
`din j : FTy`. The family index `J` stays an enumeration (`PreEnum.ETy`), and
results `dout j : Ty α` are arbitrary. At **`FinEff.pure`** the product-tree
generators and every `fam j` are pure. The family table, its slot, `finSeq`,
`finAbs`, the value tables `FinTables`, `finModel` and `finrun` follow `PreRes`,
with the curried lookup on the inputs.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFin

open LocallyNameless (Derivation Tm TypedRelation)
open Reply (Γ₀)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreProd (PrSig PTy)
open PreEnum (ETy fstT sndT)
open PreRes (depTy)

/-- Finite input types: unit, sums and products. -/
inductive FTy : Type where
  | one
  | sum (A B : FTy)
  | prod (A B : FTy)

namespace FTy

variable {α : Type}

/-- The LetCase type of a finite input type. -/
def ty : FTy → Ty α
  | one => .unit
  | sum A B => .coprod A.ty B.ty
  | prod A B => .product A.ty B.ty

/-- Canonical values. -/
inductive Idx : FTy → Type where
  | here : Idx one
  | inl {A B : FTy} : Idx A → Idx (sum A B)
  | inr {A B : FTy} : Idx B → Idx (sum A B)
  | pair {A B : FTy} : Idx A → Idx B → Idx (prod A B)

/-- The literal term of a canonical value. -/
def lit {Φ : Type} {n : Nat} : {A : FTy} → A.Idx → Tm Empty Φ n
  | _, .here => .unit
  | _, .inl p => .inl (lit p)
  | _, .inr p => .inr (lit p)
  | _, .pair p q => .pair (lit p) (lit q)

/-- The derivation of a literal. -/
def litDerivation {Φ : Type} [HasTy Φ (Ty α)] {n : Nat} {Δ : BoundCtx (Ty α) n} :
    {A : FTy} → (p : A.Idx) → Derivation Φ Γ₀ Δ (lit p) (A.ty (α := α))
  | _, .here => .unit
  | _, .inl p => .inl (litDerivation p)
  | _, .inr p => .inr (litDerivation p)
  | _, .pair p q => .pair (litDerivation p) (litDerivation q)

/-- The canonical value of a semantic value. -/
def toIdx {D : α → Type} : (A : FTy) → Ty.denote D (A.ty (α := α)) → A.Idx
  | one, _ => .here
  | sum A _, Sum.inl x => .inl (toIdx A x)
  | sum _ B, Sum.inr y => .inr (toIdx B y)
  | prod A B, (x, y) => .pair (toIdx A x) (toIdx B y)

/-- The semantic value of a canonical value. -/
def val {D : α → Type} : {A : FTy} → A.Idx → Ty.denote D (A.ty (α := α))
  | _, .here => PUnit.unit
  | _, .inl p => Sum.inl (val p)
  | _, .inr p => Sum.inr (val p)
  | _, .pair p q => (val p, val q)

/-- The curried table type: one entry of type `O` per canonical value. -/
def tabTyOf (O : Ty α) : FTy → Ty α
  | one => O
  | sum A B => .product (tabTyOf O A) (tabTyOf O B)
  | prod A B => tabTyOf (tabTyOf O B) A

/-- A curried table term from one entry per canonical value. -/
def tableTm {Φ : Type} {n : Nat} : (A : FTy) → (A.Idx → Tm Empty Φ n) → Tm Empty Φ n
  | one, f => f .here
  | sum A B, f => .pair (tableTm A (fun p => f (.inl p))) (tableTm B (fun p => f (.inr p)))
  | prod A B, f => tableTm A (fun p => tableTm B (fun q => f (.pair p q)))

/-- The entry of a table term at a canonical value. -/
def proj {Φ : Type} {n : Nat} : {A : FTy} → A.Idx → Tm Empty Φ n → Tm Empty Φ n
  | _, .here, y => y
  | _, .inl p, y => proj p (fstT y)
  | _, .inr p, y => proj p (sndT y)
  | _, .pair p q, y => proj q (proj p y)

/-- Look up the entry of the table `x` selected by the input in slot `0`. -/
def look {Φ : Type} : {n : Nat} → FTy → Tm Empty Φ (n + 1) → Tm Empty Φ (n + 1)
  | _, one, x => x
  | _, sum A B, x => .case (.bv 0) (look A (fstT x.lift)) (look B (sndT x.lift))
  | _, prod A B, x => .let₂ (.bv 0)
      (.let₁ (.let₁ (.bv 1) (look A x.lift.lift.lift)) (.let₁ (.bv 1) (look B (.bv 1))))

end FTy

open FTy

variable {α : Type} {K : Type} {J : ETy} {din : J.Idx → FTy} {dout : J.Idx → Ty α}

/-- Fibres: `P k` for `inl k`, `Unit` for the generators. -/
def FinP (J : ETy) (P : K → Type) : K ⊕ J.Idx → Type
  | .inl k => P k
  | .inr _ => Unit

instance instPreorderFinP {P : K → Type} [∀ k, Preorder (P k)] : ∀ k, Preorder (FinP J P k)
  | .inl k => inferInstanceAs (Preorder (P k))
  | .inr _ => inferInstanceAs (Preorder Unit)

/-- Sources: `din j` for the generator `j`. -/
def finsrc (din : J.Idx → FTy) (src : K → Ty α) : K ⊕ J.Idx → Ty α
  | .inl k => src k
  | .inr j => (din j).ty

/-- Targets: `dout j` for the generator `j`. -/
def fintrg (dout : J.Idx → Ty α) (trg : K → Ty α) : K ⊕ J.Idx → Ty α
  | .inl k => trg k
  | .inr j => dout j

/-- `PreProd.PrSig` with one generator key per `j : J.Idx`, on finite inputs. -/
abbrev FinSig (G : Type) (gsrc : G → Ty α) (gtrg : G → PTy α) (K : Type) (P : K → Type)
    (src trg : K → Ty α) (J : ETy) (din : J.Idx → FTy) (dout : J.Idx → Ty α) : Type :=
  PrSig G gsrc gtrg (K ⊕ J.Idx) (FinP J P) (finsrc din src) (fintrg dout trg)

variable {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type} {src trg : K → Ty α}

local notation "Σ'" => FinSig G gsrc gtrg K P src trg J din dout

/-- The family generator `j : din j → dout j`. -/
@[match_pattern] abbrev FinSig.fam (j : J.Idx) : FinSig G gsrc gtrg K P src trg J din dout :=
  PrSig.prim (.inr j) ()

/-- The original effectful primitive `p : src k → trg k`. -/
@[match_pattern] abbrev FinSig.eprim (k : K) (p : P k) : FinSig G gsrc gtrg K P src trg J din dout :=
  PrSig.prim (.inl k) p

/-- The purity tags of the finite-input test. -/
inductive FinEff where
  | pure
  | eff
  deriving DecidableEq

instance : Bot FinEff := ⟨.pure⟩

/-- At `FinEff.pure` the product generators and the family generators are pure. -/
instance : HasEff (FinSig G gsrc gtrg K P src trg J din dout) FinEff where
  eff
    | .gen _ => .pure
    | .prim (.inr _) _ => .pure
    | .prim (.inl _) _ => .eff

/-- Is the primitive a family generator? -/
def isFam : Σ' → Bool
  | .prim (.inr _) _ => true
  | _ => false

/-- The type of the family table. -/
abbrev famTy : Ty α := depTy J (fun j => FTy.tabTyOf (dout j) (din j))

/-- The table of the generator `j`. -/
abbrev tableOf {n : Nat} (j : J.Idx) : Tm Empty Σ' n :=
  FTy.tableTm (din j) (fun p => .op (FinSig.fam j) (FTy.lit p))

/-- The family table. -/
abbrev famTable {n : Nat} : Tm Empty Σ' n := PreEnum.tableTm J (fun j => tableOf j)

/-- A call, with a call `fam j (a)` looked up in the family table. -/
def seqOp {n : Nat} : Σ' → Tm Empty Σ' n → Tm Empty Σ' n
  | .prim (.inr j) _, a => .let₁ a (FTy.look (din j) (PreEnum.proj j famTable))
  | f, a => .op f a

/-- Look up every family call in the family table. -/
def finSeq : {n : Nat} → Tm Empty Σ' n → Tm Empty Σ' n
  | _, .fv x => .fv x
  | _, .bv i => .bv i
  | _, .op f a => seqOp f (finSeq a)
  | _, .let₁ a b => .let₁ (finSeq a) (finSeq b)
  | _, .unit => .unit
  | _, .pair a b => .pair (finSeq a) (finSeq b)
  | _, .let₂ a b => .let₂ (finSeq a) (finSeq b)
  | _, .inl a => .inl (finSeq a)
  | _, .inr a => .inr (finSeq a)
  | _, .case e l r => .case (finSeq e) (finSeq l) (finSeq r)
  | _, .abort a => .abort (finSeq a)

/-- A call, with a call `fam j (a)` looked up in the slot `k`. -/
def absOp {m : Nat} (k : Fin (m + 1)) : Σ' → Tm Empty Σ' (m + 1) → Tm Empty Σ' (m + 1)
  | .prim (.inr j) _, a => .let₁ a (FTy.look (din j) (PreEnum.proj j (.bv k.succ)))
  | f, a => .op f a

/-- Insert the family slot at position `k` and look up every family call in it. -/
def finAbs : {m : Nat} → Fin (m + 1) → Tm Empty Σ' m → Tm Empty Σ' (m + 1)
  | _, _, .fv x => .fv x
  | _, k, .bv i => .bv (k.succAbove i)
  | _, k, .op f a => absOp k f (finAbs k a)
  | _, k, .let₁ a b => .let₁ (finAbs k a) (finAbs k.succ b)
  | _, _, .unit => .unit
  | _, k, .pair a b => .pair (finAbs k a) (finAbs k b)
  | _, k, .let₂ a b => .let₂ (finAbs k a) (finAbs k.succ.succ b)
  | _, k, .inl a => .inl (finAbs k a)
  | _, k, .inr a => .inr (finAbs k a)
  | _, k, .case e l r => .case (finAbs k e) (finAbs k.succ l) (finAbs k.succ r)
  | _, k, .abort a => .abort (finAbs k a)

/-- The term calls no family generator. -/
def FinFree : {n : Nat} → Tm Empty Σ' n → Prop
  | _, .fv _ => True
  | _, .bv _ => True
  | _, .unit => True
  | _, .op f a => isFam f = false ∧ FinFree a
  | _, .let₁ a b => FinFree a ∧ FinFree b
  | _, .pair a b => FinFree a ∧ FinFree b
  | _, .let₂ a b => FinFree a ∧ FinFree b
  | _, .inl a => FinFree a
  | _, .inr a => FinFree a
  | _, .case e l r => FinFree e ∧ FinFree l ∧ FinFree r
  | _, .abort a => FinFree a

/-- Independent tables of actual values, one per generator. -/
abbrev FinTables (α Φ : Type) (J : ETy) (din : J.Idx → FTy) (dout : J.Idx → Ty α) : Type :=
  (j : J.Idx) → (din j).Idx → CVal α Φ (dout j)

/-- A curried table value over `A`, from entries `f` and an embedding `e`. -/
def tabValF {D : α → Type} {In : FTy} {O : Ty α} (f : In.Idx → Ty.denote D O) :
    {A : FTy} → (A.Idx → In.Idx) → Ty.denote D (FTy.tabTyOf O A)
  | .one, e => f (e .here)
  | .sum _ _, e => (tabValF f (fun p => e (.inl p)), tabValF f (fun p => e (.inr p)))
  | .prod A B, e => tabValF (In := A) (O := FTy.tabTyOf O B)
      (fun p => tabValF f (A := B) (fun q => e (.pair p q))) (A := A) id

/-- The family table value of independent value tables. -/
def famVal (tt : FinTables α Σ' J din dout) : {A : ETy} → (e : A.Idx → J.Idx) →
    CVal α Σ' (depTy A (fun q => FTy.tabTyOf (dout (e q)) (din (e q))))
  | .one, e => tabValF (tt (e .here)) id
  | .sum _ _, e => (famVal tt (fun q => e (.inl q)), famVal tt (fun q => e (.inr q)))

variable [∀ k, Preorder (P k)]

/-- The original primitive axioms. -/
def finTheory : TypedRelation Empty Σ' (Ty α) :=
  fun {n} _ a b _ => ∃ (k : K) (p q : P k) (t : Tm Empty Σ' n), p ≤ q ∧
    a = .op (FinSig.eprim k p) t ∧ b = .op (FinSig.eprim k q) t

/-- `PreProd.ocodeModel` with each `fam j` answering from its value table `tt j`. -/
def finModel (tt : FinTables α Σ' J din dout) :
    Isotope.Semantics.InstructionModel (CVal α Σ') Σ' (CObs α Σ') where
  eval
    | .prim (.inr j) _, x => pure (tt j ((din j).toIdx x))
    | f, x => Isotope.Semantics.InstructionModel.eval PreProd.ocodeModel f x

/-- Run an exact derivation in the finite-input model. -/
def finrun (tt : FinTables α Σ' J din dout) {n : Nat} {β : BoundCtx (Ty α) n}
    {t : Tm Empty Σ' n} {A : Ty α} (d : Derivation Σ' Γ₀ β t A)
    (ρ : Isotope.Semantics.BoundEnv (CVal α Σ') β) : CObs α Σ' (CVal α Σ' A) :=
  d.denote (CVal α Σ') (finModel tt) (fun x => x.elim) ρ

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFin
