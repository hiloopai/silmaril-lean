module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFin.Defs

/-! # A pure test on atoms

`TSig G gsrc gtrg K P src trg a₀` is `PreProd`'s signature with one more
primitive, the **pure test** `test : a₀ → unit + unit`. Its input is an atom, so
it has infinitely many inputs, and its result is a sum. The other primitives
are `PreProd`'s: product-tree pure generators and effectful primitives
`prim k p : src k → trg k` with a `Preorder` on each fibre `P k`. At
**`TEff.pure`** the generators and the test are pure, and the effectful
primitives are not.

**Models.** A test model `testModel δ` is `PreProd.ocodeModel` with the test
answering from an arbitrary function `δ : Code → Bool` on the atom codes:
`test(x) = inl ()` exactly when `δ x`. Equal codes get equal answers, wherever
the test is called.

**Tests on context atoms.** Fix a list `S` of slots of the input context. The
table `dTable S` is the tuple of the tests `test(x_j)` for `j ∈ S`, of type
`tabFTy S.length` (one bit per slot). `dAbs S k t` inserts a slot `k` for the
table and replaces each call `test(x_j)` on an input slot `j ∈ S` by the
projection of the table at the position of `j`. This works at any binder
depth: `x_j` is `bv (k + j)` under `k` binders. `TArgs S t` says this leaves no
test call: every test in `t` is applied directly to an input slot in `S`,
possibly below binders and possibly repeatedly.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest

open LocallyNameless (Derivation Tm TypedRelation)
open Reply (Γ₀)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreProd (PrSig PTy)
open PreEnum (fstT sndT)
open PreFin (FTy)

variable {α : Type} {K : Type}

/-- Fibres: `P k` for `inl k`, `Unit` for the test. -/
def TP (P : K → Type) : K ⊕ Unit → Type
  | .inl k => P k
  | .inr _ => Unit

instance instPreorderTP {P : K → Type} [∀ k, Preorder (P k)] : ∀ k, Preorder (TP P k)
  | .inl k => inferInstanceAs (Preorder (P k))
  | .inr _ => inferInstanceAs (Preorder Unit)

/-- Sources: the atom sort `a₀` for the test. -/
def tsrc (a₀ : α) (src : K → Ty α) : K ⊕ Unit → Ty α
  | .inl k => src k
  | .inr _ => .base a₀

/-- Targets: `unit + unit` for the test. -/
def ttrg (trg : K → Ty α) : K ⊕ Unit → Ty α
  | .inl k => trg k
  | .inr _ => .coprod .unit .unit

/-- `PreProd.PrSig` with one more key, the test `a₀ → unit + unit`. -/
abbrev TSig (G : Type) (gsrc : G → Ty α) (gtrg : G → PTy α) (K : Type) (P : K → Type)
    (src trg : K → Ty α) (a₀ : α) : Type :=
  PrSig G gsrc gtrg (K ⊕ Unit) (TP P) (tsrc a₀ src) (ttrg trg)

variable {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type} {src trg : K → Ty α}
  {a₀ : α}

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀

/-- The pure test `a₀ → unit + unit`. -/
@[match_pattern] abbrev TSig.test : TSig G gsrc gtrg K P src trg a₀ := PrSig.prim (.inr ()) ()

/-- The original effectful primitive `p : src k → trg k`. -/
@[match_pattern] abbrev TSig.eprim (k : K) (p : P k) : TSig G gsrc gtrg K P src trg a₀ :=
  PrSig.prim (.inl k) p

/-- The purity tags of the test signature. -/
inductive TEff where
  | pure
  | eff
  deriving DecidableEq

instance : Bot TEff := ⟨.pure⟩

/-- At `TEff.pure` the product generators and the test are pure. -/
instance : HasEff (TSig G gsrc gtrg K P src trg a₀) TEff where
  eff
    | .gen _ => .pure
    | .prim (.inr _) _ => .pure
    | .prim (.inl _) _ => .eff

/-- Is the primitive the test? -/
def isTest : Σ' → Bool
  | .prim (.inr _) _ => true
  | _ => false

/-- `l` bits, `(unit + unit) × (… × unit)`. -/
def tabFTy : Nat → FTy
  | 0 => .one
  | l + 1 => .prod (.sum .one .one) (tabFTy l)

/-- The `k`-th bit of a table. -/
def posProj {Φ : Type} {n : Nat} : Nat → Tm Empty Φ n → Tm Empty Φ n
  | 0, y => fstT y
  | k + 1, y => posProj k (sndT y)

/-- The tuple of the tests of the slots `S`. -/
def dTable {n : Nat} : List (Fin n) → Tm Empty Σ' n
  | [] => .unit
  | j :: S => .pair (.op TSig.test (.bv j)) (dTable S)

/-- A call, with a test on an input slot `j ∈ S` read from the table slot `k`. -/
def testOp (S : List Nat) {m : Nat} (k : Fin (m + 1)) :
    Σ' → Tm Empty Σ' m → Tm Empty Σ' (m + 1) → Tm Empty Σ' (m + 1)
  | .prim (.inr _) _, .bv i, a' =>
    if k.val ≤ i.val ∧ i.val - k.val ∈ S then posProj (S.idxOf (i.val - k.val)) (.bv k) else
      .op TSig.test a'
  | f, _, a' => .op f a'

/-- Insert the table slot at position `k` and read every test on an input slot
of `S` from it. -/
def dAbs (S : List Nat) : {m : Nat} → Fin (m + 1) → Tm Empty Σ' m → Tm Empty Σ' (m + 1)
  | _, _, .fv x => .fv x
  | _, k, .bv i => .bv (k.succAbove i)
  | _, k, .op f a => testOp S k f a (dAbs S k a)
  | _, k, .let₁ a b => .let₁ (dAbs S k a) (dAbs S k.succ b)
  | _, _, .unit => .unit
  | _, k, .pair a b => .pair (dAbs S k a) (dAbs S k b)
  | _, k, .let₂ a b => .let₂ (dAbs S k a) (dAbs S k.succ.succ b)
  | _, k, .inl a => .inl (dAbs S k a)
  | _, k, .inr a => .inr (dAbs S k a)
  | _, k, .case e l r => .case (dAbs S k e) (dAbs S k.succ l) (dAbs S k.succ r)
  | _, k, .abort a => .abort (dAbs S k a)

/-- The term calls no test. -/
def TFree : {n : Nat} → Tm Empty Σ' n → Prop
  | _, .fv _ => True
  | _, .bv _ => True
  | _, .unit => True
  | _, .op f a => isTest f = false ∧ TFree a
  | _, .let₁ a b => TFree a ∧ TFree b
  | _, .pair a b => TFree a ∧ TFree b
  | _, .let₂ a b => TFree a ∧ TFree b
  | _, .inl a => TFree a
  | _, .inr a => TFree a
  | _, .case e l r => TFree e ∧ TFree l ∧ TFree r
  | _, .abort a => TFree a

/-- Every test in `t` is applied directly to an input slot in `S`, at any
binder depth. -/
def TArgs {n : Nat} (S : List (Fin n)) (t : Tm Empty Σ' n) : Prop :=
  TFree (dAbs (S.map Fin.val) 0 t)

section Tables

variable {n : Nat} {Δ : BoundCtx (Ty α) n}

/-- The derivation of the test table. -/
def dTableDer : (S : List (Fin n)) → (∀ j ∈ S, Δ.get j = .base a₀) →
    Derivation Σ' Γ₀ Δ (dTable S) (tabFTy S.length).ty
  | [], _ => .unit
  | j :: S, hS => .pair (.op (f := (TSig.test : Σ')) (varDerivation j (hS j List.mem_cons_self)))
      (dTableDer S (fun i hi => hS i (List.mem_cons_of_mem j hi)))

/-- Is a bit `inl`? -/
def isInl : (FTy.sum .one .one).Idx → Bool
  | .inl _ => true
  | .inr _ => false

/-- The bit of a table literal at the input slot `k`: the first position of `k`
in `S`, or `false` if `k` is not in `S`. -/
def bitAt : (S : List (Fin n)) → (tabFTy S.length).Idx → Nat → Bool
  | [], _, _ => false
  | j :: S, .pair b q, k => if k = j.val then isInl b else bitAt S q k

/-- **A finite table of answers on distinct input codes extends to a model**: the
test model reading the bit of each input code `input k` from `p`, and
answering `false` on every other code. -/
def realize (S : List (Fin n)) (p : (tabFTy S.length).Idx) : Code Σ' → Bool
  | .input k => bitAt S p k
  | _ => false

end Tables

variable [∀ k, Preorder (P k)]

/-- The original primitive axioms. No axiom mentions the test. -/
def tTheory : TypedRelation Empty Σ' (Ty α) :=
  fun {n} _ a b _ => ∃ (k : K) (p q : P k) (t : Tm Empty Σ' n), p ≤ q ∧
    a = .op (TSig.eprim k p) t ∧ b = .op (TSig.eprim k q) t

/-- `PreProd.ocodeModel` with the test answering `inl ()` exactly at the codes
where `δ` holds. -/
def testModel (δ : Code Σ' → Bool) :
    Isotope.Semantics.InstructionModel (CVal α Σ') Σ' (CObs α Σ') where
  eval
    | .prim (.inr _) _, x =>
      pure (if δ x then (Sum.inl PUnit.unit : CVal α Σ' (.coprod .unit .unit))
        else Sum.inr PUnit.unit)
    | f, x => Isotope.Semantics.InstructionModel.eval PreProd.ocodeModel f x

/-- Run an exact derivation in the test model `δ`. -/
def trun (δ : Code Σ' → Bool) {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ β t A) (ρ : Isotope.Semantics.BoundEnv (CVal α Σ') β) :
    CObs α Σ' (CVal α Σ' A) :=
  d.denote (CVal α Σ') (testModel δ) (fun x => x.elim) ρ

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest
