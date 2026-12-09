module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Observe.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Observe.Defs
public import Silmaril.SSA.Isotope.Bridge.RegionIter.Order.Complete.Defs

/-! # Native label-lowering refinement of mutable RTL tables

**The primitive order.** `le : F → F → Bool` orders request labels. A
related pair has the same argument and reply types (`LabelSig`). Read
`le f g` as "a call to `f` refines a call to `g`".

**The native judgment** (`RTLRefines le P Q`). This is a lockstep check on
the mutable source, made of one primitive rule and congruences:
- a request `x := f(a)` may refine `x := g(a)` when `le f g`, with the
  **same** operand `a` and the same destination register `x`;
- everything else must be literally equal: values, injections, aborts,
  binders, branches, jump labels and payloads, block labels and formals,
  and the entry.

A changed register operand is therefore rejected. The judgment mentions no
semantics: it is not defined as any validity.

**Ordered observations** (`ObsLe le S T`). A one-way order on weak
observation sets. Every observation of `S` is matched by one of `T` with:
- the same returned value;
- the same number of completed exchanges, each with the same argument and
  reply and a label related by `le`;
- for a pending stop, the same argument and a related label.

**A label-lowering simulation** (`LowerSim le S`). A relation on raw
interaction trees. Related trees either return the same value, or make
requests with the same argument and related labels and continue related.

**The compiled primitive theory** (`labelRel le`). It relates `f(a)` to
`g(a)` for `le f g`, on LetIter terms. Ordered compiled validity
(`OrderedRegionValidity pe (labelRel le)`) asks `denoteRegion` to be ordered
in every ordered model in which these primitive steps are ordered.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LetCase.Structural.Finite.Stop.PureAtom (CVal CCall CEvent)
open Silmaril.Isotope.Semantics (encodeValue)

universe w

section Judgment

variable {V K : Type w} {F : Type} [DecidableEq V] [DecidableEq K]

/-- The primitive rule on operands: a request label may be lowered, with
the same operand. Every other operand must be equal. -/
def opLe (le : F → F → Bool) : Op V F → Op V F → Bool
  | .val a, .val b => decide (a = b)
  | .app f a, .app g b => le f g && decide (a = b)
  | .inl a, .inl b => decide (a = b)
  | .inr a, .inr b => decide (a = b)
  | .abort a, .abort b => decide (a = b)
  | _, _ => false

/-- Congruence on terminators. -/
def termLe (le : F → F → Bool) : CFG.Term V K F → CFG.Term V K F → Bool
  | .br k a, .br k' a' => decide (k = k') && decide (a = a')
  | .case o x t y u, .case o' x' t' y' u' =>
      opLe le o o' && decide (x = x') && termLe le t t' && decide (y = y') && termLe le u u'
  | _, _ => false

/-- Congruence on bodies: the same writes and binders, in the same order. -/
def bodyLe (le : F → F → Bool) : CFG.Body V K F → CFG.Body V K F → Bool
  | .let1 x o b, .let1 x' o' b' => decide (x = x') && opLe le o o' && bodyLe le b b'
  | .let2 x y o b, .let2 x' y' o' b' => decide (x = x') && decide (y = y') && opLe le o o' && bodyLe le b b'
  | .term t, .term t' => termLe le t t'
  | _, _ => false

/-- Congruence on block tables: the same labels and formals, in order. -/
def blocksLe (le : F → F → Bool) : List (K × CFG.Block V K F) → List (K × CFG.Block V K F) → Bool
  | [], [] => true
  | (k, b) :: bs, (k', b') :: bs' =>
      decide (k = k') && decide (b.param = b'.param) && bodyLe le b.body b'.body && blocksLe le bs bs'
  | _, _ => false

/-- **The native refinement judgment.** -/
def RTLRefines (le : F → F → Bool) (P Q : CFG V K F) : Bool :=
  bodyLe le P.entry Q.entry && blocksLe le P.blocks Q.blocks

/-- Related label pairs: the labels of a table that refines another, read
together. -/
abbrev LePair (le : F → F → Bool) : Type := {p : F × F // le p.1 p.2 = true}

/-- The refining label of a pair. -/
abbrev LePair.lo {le : F → F → Bool} (x : LePair le) : F := x.1.1

/-- The refined label of a pair. -/
abbrev LePair.hi {le : F → F → Bool} (x : LePair le) : F := x.1.2

end Judgment

section Order

open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RTree RAtom)
open LambdaSSA.Semantics.Interaction (Event)
open Silmaril.Elgot.ITree (Tree vis)

variable {α F : Type} [HasTy F (Ty α)]

/-- Related labels have the same argument and reply types. -/
def LabelSig (le : F → F → Bool) : Prop :=
  ∀ f g, le f g = true → instrSrc (τ := Ty α) f = instrSrc g ∧ instrTrg (τ := Ty α) f = instrTrg g

/-- A pending stop refines another: a related label and the same argument. -/
def CallLe (le : F → F → Bool) (c c' : CCall α F) : Prop :=
  le c.generator c'.generator = true ∧
    encodeValue _ (instrSrc (τ := Ty α) c.generator) c.argument =
      encodeValue _ (instrSrc (τ := Ty α) c'.generator) c'.argument

/-- A completed exchange refines another: a related label, the same argument
and the same reply. -/
def EventLe (le : F → F → Bool) (e e' : CEvent α F) : Prop :=
  le e.generator e'.generator = true ∧
    encodeValue _ (instrSrc (τ := Ty α) e.generator) e.argument =
      encodeValue _ (instrSrc (τ := Ty α) e'.generator) e'.argument ∧
    encodeValue _ (instrTrg (τ := Ty α) e.generator) e.reply =
      encodeValue _ (instrTrg (τ := Ty α) e'.generator) e'.reply

/-- Results refine: the same value, or related pending stops. -/
def ResultLe (le : F → F → Bool) {A : Ty α} : Except (CCall α F) (CVal α F A) → Except (CCall α F) (CVal α F A) → Prop
  | .ok v, .ok v' => v = v'
  | .error c, .error c' => CallLe le c c'
  | _, _ => False

/-- **The one-way order on weak observation sets.** -/
def ObsLe (le : F → F → Bool) {A : Ty α} (S T : Set (Except (CCall α F) (CVal α F A) × FreeMonoid (CEvent α F))) :
    Prop :=
  ∀ o ∈ S, ∃ o' ∈ T, ResultLe le o.1 o'.1 ∧ List.Forall₂ (EventLe le) (FreeMonoid.toList o.2) (FreeMonoid.toList o'.2)

/-- **A label-lowering simulation on raw trees**: related trees return the
same value, or make requests with the same argument and related labels and
continue related. -/
def LowerSim (le : F → F → Bool) (S : RTree α F → RTree α F → Prop) : Prop :=
  (∀ t t' (x : _root_.Silmaril.Isotope.Value (RAtom α F)), S t t' →
    t = (pure x : Tree (Event F (RAtom α F)) _) → t' = pure x) ∧
  (∀ t t' (f : F) x k, S t t' → t = vis (Event.call f x) k →
    ∃ (g : F) (k' : _root_.Silmaril.Isotope.Value (RAtom α F) → RTree α F),
      le f g = true ∧ t' = vis (Event.call g x) k' ∧ ∀ y, S (k y) (k' y))

/-- **The compiled primitive theory**: `f(a) ⊑ g(a)` for `le f g`. -/
def labelRel (le : F → F → Bool) : LetIter.LocallyNameless.TypedRelation Empty F (Ty α) :=
  fun _ x y _ => ∃ f g a, le f g = true ∧ x = .op f a ∧ y = .op g a

end Order

end Silmaril.Isotope.Bridge.NamedFlat
