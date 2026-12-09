module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Set.Defs
public import Mathlib.Logic.Equiv.Defs

/-!
# Pomsets: definitions

A reusable API for strict partially ordered multisets (pomsets), following the
presentation of Kavanagh and Brookes, *A Denotational Semantics for SPARC TSO*
(arXiv:1711.00931v4, LMCS 15(2), 2019), §2.1 and §3.2.

A pomset `(P, <, Φ)` over a label set `L` is a strict poset of action occurrences
together with a labelling `Φ : P → L` (Def. 2.1). The paper identifies pomsets up
to label-preserving order isomorphism; here pomsets are concrete structures and
the identification is the explicit relation `Pomset.Iso`. Every composition below
is stated on concrete carriers (`Sum`, `Subtype`), and `Thms.lean` proves the
algebraic laws up to `Iso`.

The paper's sequential composition `P₀;P₁` is `P₀` when `P₀` is infinite and the
concatenation otherwise (§3.2). `Pomset.seq` implements exactly that case split by
keeping the right-hand events only when `P₀` has a finite carrier; `Pomset.concat`
is the unconditional concatenation used on finite left operands.

Carriers are arbitrary types in a single universe; nothing here assumes
finiteness. Finiteness appears only where the paper states it: the finite height
property (`FiniteHeight`) and the infinite case of `seq`.
-/

@[expose] public section

namespace Silmaril.Semantics

universe u v w

/-- A strict partially ordered multiset over labels `L` (Kavanagh–Brookes, Def. 2.1):
a carrier of action occurrences, a strict partial order on it and a labelling. -/
structure Pomset (L : Type v) : Type (max (u + 1) v) where
  /-- Action occurrences. -/
  E : Type u
  /-- The strict order `<_P`. -/
  lt : E → E → Prop
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trans : ∀ {a b c}, lt a b → lt b c → lt a c
  /-- The labelling `Φ_P`. -/
  label : E → L

namespace Pomset

variable {L : Type v} {L' : Type w}

/-- The reflexive closure `≤_P`. -/
def le (P : Pomset.{u} L) (a b : P.E) : Prop := a = b ∨ P.lt a b

/-- `a ∥_P b`: incomparable under `≤_P`. -/
def Incomparable (P : Pomset.{u} L) (a b : P.E) : Prop := ¬ P.le a b ∧ ¬ P.le b a

/-- Strict predecessors of `b`. -/
def below (P : Pomset.{u} L) (b : P.E) : Set P.E := {a | P.lt a b}

/-- The lower closure `⌊b⌋_P = {a | a <_P b} ∪ {b}`. -/
def lowerClosure (P : Pomset.{u} L) (b : P.E) : Set P.E := {a | P.le a b}

/-- The (locally) finite height property: each event has finitely many predecessors. -/
def FiniteHeight (P : Pomset.{u} L) : Prop := ∀ b, Finite (P.below b)

/-- A pomset is linear when its order is total. -/
def IsLinear (P : Pomset.{u} L) : Prop := ∀ a b, P.le a b ∨ P.lt b a

/-- Label-preserving order isomorphism; the paper identifies isomorphic pomsets. -/
structure Iso (P : Pomset.{u} L) (Q : Pomset.{w} L) where
  toEquiv : P.E ≃ Q.E
  lt_iff : ∀ a b, Q.lt (toEquiv a) (toEquiv b) ↔ P.lt a b
  label_eq : ∀ a, Q.label (toEquiv a) = P.label a

/-- The empty pomset `∅`. -/
def empty : Pomset.{u} L where
  E := PEmpty
  lt _ _ := False
  lt_irrefl _ h := h
  lt_trans h _ := h
  label a := a.elim

instance : IsEmpty (empty.{u} (L := L)).E := inferInstanceAs (IsEmpty PEmpty)

/-- The one-event pomset `{l}`. -/
def single (l : L) : Pomset.{u} L where
  E := PUnit
  lt _ _ := False
  lt_irrefl _ h := h
  lt_trans h _ := h
  label _ := l

/-- Order of the disjoint union: no cross edges. -/
def parLt (P Q : Pomset.{u} L) : P.E ⊕ Q.E → P.E ⊕ Q.E → Prop
  | .inl a, .inl b => P.lt a b
  | .inr a, .inr b => Q.lt a b
  | _, _ => False

/-- Order of the concatenation: every left event precedes every right event. -/
def concatLt (P Q : Pomset.{u} L) : P.E ⊕ Q.E → P.E ⊕ Q.E → Prop
  | .inl a, .inl b => P.lt a b
  | .inr a, .inr b => Q.lt a b
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False

/-- Parallel composition `P ∥ Q` (§3.2): disjoint union of orders. -/
def par (P Q : Pomset.{u} L) : Pomset.{u} L where
  E := P.E ⊕ Q.E
  lt := parLt P Q
  lt_irrefl a := by cases a <;> simp [parLt, P.lt_irrefl, Q.lt_irrefl]
  lt_trans {a b c} := by
    cases a <;> cases b <;> cases c <;> simp [parLt] <;> first | exact P.lt_trans | exact Q.lt_trans
  label := Sum.elim P.label Q.label

/-- Concatenation: `(P ∪ Q, <_P ∪ <_Q ∪ P × Q, Φ_P ∪ Φ_Q)`. -/
def concat (P Q : Pomset.{u} L) : Pomset.{u} L where
  E := P.E ⊕ Q.E
  lt := concatLt P Q
  lt_irrefl a := by cases a <;> simp [concatLt, P.lt_irrefl, Q.lt_irrefl]
  lt_trans {a b c} := by
    cases a <;> cases b <;> cases c <;> simp [concatLt] <;> first | exact P.lt_trans | exact Q.lt_trans
  label := Sum.elim P.label Q.label

/-- Order of an ω-indexed concatenation `Q 0; Q 1; …`. -/
def omegaLt (Q : ℕ → Pomset.{u} L) : (Σ n, (Q n).E) → (Σ n, (Q n).E) → Prop
  | ⟨n, a⟩, ⟨m, b⟩ => n < m ∨ ∃ h : n = m, (Q m).lt (h ▸ a) b

/-- The sub-pomset on the events satisfying `S`, with the induced order. -/
def induced (P : Pomset.{u} L) (S : P.E → Prop) : Pomset.{u} L where
  E := {e // S e}
  lt a b := P.lt a.1 b.1
  lt_irrefl a := P.lt_irrefl a.1
  lt_trans := P.lt_trans
  label a := P.label a.1

/-- Sequential composition `P;Q` (§3.2): `P` itself when `P` is infinite, the
concatenation otherwise. Right events survive only when `P`'s carrier is finite. -/
def seq (P Q : Pomset.{u} L) : Pomset.{u} L :=
  (concat P Q).induced fun s => s.isLeft = true ∨ Finite P.E

/-- Unconditional ω-concatenation `Q 0 · Q 1 · …`. -/
def omegaConcat (Q : ℕ → Pomset.{u} L) : Pomset.{u} L where
  E := Σ n, (Q n).E
  lt := omegaLt Q
  lt_irrefl := by
    rintro ⟨n, a⟩ (h | ⟨h, h'⟩)
    · exact Nat.lt_irrefl _ h
    · exact (Q n).lt_irrefl a h'
  lt_trans := by
    rintro ⟨n, a⟩ ⟨m, b⟩ ⟨k, c⟩ (h₁ | ⟨rfl, h₁⟩) (h₂ | ⟨rfl, h₂⟩)
    · exact Or.inl (Nat.lt_trans h₁ h₂)
    · exact Or.inl h₁
    · exact Or.inl h₂
    · exact Or.inr ⟨rfl, (Q n).lt_trans h₁ h₂⟩
  label a := (Q a.1).label a.2

/-- ω-fold sequential composition `Q 0; Q 1; …`: as with `seq`, the events of `Q n`
survive only when every earlier `Q m` is finite. Used for the infinite unrolling
`I^ω` of `while` loops (§3.2). -/
def omegaSeq (Q : ℕ → Pomset.{u} L) : Pomset.{u} L :=
  (omegaConcat Q).induced fun a => ∀ m < a.1, Finite (Q m).E

/-- The linear pomset of an infinite sequence, ordered like `ℕ`. -/
def ofStream (f : ℕ → L) : Pomset.{0} L where
  E := ULift ℕ
  lt a b := a.down < b.down
  lt_irrefl a := Nat.lt_irrefl a.down
  lt_trans := Nat.lt_trans
  label i := f i.down

/-- Order of a pomset of pomsets with each event replaced by its label. -/
def flattenLt (P : Pomset.{u} (Pomset.{u} L)) :
    (Σ e : P.E, (P.label e).E) → (Σ e : P.E, (P.label e).E) → Prop
  | ⟨e, a⟩, ⟨e', b⟩ => P.lt e e' ∨ ∃ h : e = e', (P.label e').lt (h ▸ a) b

/-- Substitute each event of a pomset of pomsets by its label: `(e₀, p₀) < (e₁, p₁)` iff
`e₀ < e₁`, or `e₀ = e₁` and `p₀ < p₁` (the paper's `π₂` of §3.6). -/
def flatten (P : Pomset.{u} (Pomset.{u} L)) : Pomset.{u} L where
  E := Σ e : P.E, (P.label e).E
  lt := flattenLt P
  lt_irrefl := by
    rintro ⟨e, a⟩ (h | ⟨h, h'⟩)
    · exact P.lt_irrefl e h
    · exact (P.label e).lt_irrefl a h'
  lt_trans := by
    rintro ⟨e, a⟩ ⟨f, b⟩ ⟨g, c⟩ (h₁ | ⟨rfl, h₁⟩) (h₂ | ⟨rfl, h₂⟩)
    · exact Or.inl (P.lt_trans h₁ h₂)
    · exact Or.inl h₁
    · exact Or.inl h₂
    · exact Or.inr ⟨rfl, (P.label e).lt_trans h₁ h₂⟩
  label a := (P.label a.1).label a.2

/-- Restriction `P↾L'` to the events labelled in `L'` (§3.2). -/
def restrict (P : Pomset.{u} L) (L' : Set L) : Pomset.{u} L :=
  P.induced fun e => P.label e ∈ L'

/-- Deletion of the labels in `L'`: `P↾(L \ L')`. -/
def delete (P : Pomset.{u} L) (L' : Set L) : Pomset.{u} L :=
  P.restrict {l | l ∉ L'}

/-- Relabelling along `f`, keeping events and order. -/
def relabel (f : L → L') (P : Pomset.{u} L) : Pomset.{u} L' where
  E := P.E
  lt := P.lt
  lt_irrefl := P.lt_irrefl
  lt_trans := P.lt_trans
  label := f ∘ P.label

/-- The linear pomset of a list (the paper identifies lists with linear pomsets). -/
def ofList (l : List L) : Pomset.{0} L where
  E := Fin l.length
  lt a b := a < b
  lt_irrefl a := Nat.lt_irrefl a.val
  lt_trans := Nat.lt_trans
  label i := l.get i

/-- `Λ` lists every event of `P` exactly once, respecting `<_P`: a linearisation
(the paper's `Lin(P)`). -/
def IsLinearization (P : Pomset.{u} L) (Λ : List L) : Prop :=
  ∃ f : Fin Λ.length ≃ P.E, (∀ i, P.label (f i) = Λ.get i) ∧ ∀ i j, P.lt (f i) (f j) → i < j

end Pomset

end Silmaril.Semantics
