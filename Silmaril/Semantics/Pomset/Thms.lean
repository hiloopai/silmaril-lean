module

public import Silmaril.Semantics.Pomset.Defs
import Silmaril.Proofs.Semantics.Pomset.Basic
import Silmaril.Proofs.Semantics.Pomset.Linearization

/-!
# Pomsets: laws

The identities the paper uses implicitly when it identifies pomsets up to
isomorphism (arXiv:1711.00931v4, §3.2): parallel composition is commutative and
associative with unit `∅`; concatenation is associative with unit `∅`; sequential
composition is concatenation on a finite left operand and the left operand itself
otherwise, and is separately proved associative with unit `∅` in both cases; all
three are congruences for `Iso`. The finite height property
is preserved by every composition. Proofs are in
`Silmaril.Proofs.Semantics.Pomset.Basic`.
-/

public section

namespace Silmaril.Semantics.Pomset

universe u v w x

variable {L : Type v}

namespace Iso

/-- Identity isomorphism. -/
def refl (P : Pomset.{u} L) : Iso P P := Proofs.Semantics.Pomset.isoRefl P

/-- Inverse isomorphism. -/
def symm {P : Pomset.{u} L} {Q : Pomset.{w} L} (e : Iso P Q) : Iso Q P :=
  Proofs.Semantics.Pomset.isoSymm e

theorem refl_toEquiv (P : Pomset.{u} L) : (Iso.refl P).toEquiv = Equiv.refl P.E :=
  Equiv.ext fun _ => rfl

theorem symm_toEquiv {P : Pomset.{u} L} {Q : Pomset.{w} L} (e : Iso P Q) :
    e.symm.toEquiv = e.toEquiv.symm :=
  Equiv.ext fun _ => rfl

/-- Composite isomorphism. -/
def trans {P : Pomset.{u} L} {Q : Pomset.{w} L} {R : Pomset.{x} L} (e : Iso P Q)
    (f : Iso Q R) : Iso P R :=
  Proofs.Semantics.Pomset.isoTrans e f

theorem trans_toEquiv {P : Pomset.{u} L} {Q : Pomset.{w} L} {R : Pomset.{x} L} (e : Iso P Q)
    (f : Iso Q R) : (e.trans f).toEquiv = e.toEquiv.trans f.toEquiv :=
  Equiv.ext fun _ => rfl

end Iso

/-- `P ∥ Q ≅ Q ∥ P`. -/
def parComm (P Q : Pomset.{u} L) : Iso (par P Q) (par Q P) :=
  Proofs.Semantics.Pomset.parComm P Q

/-- `(P ∥ Q) ∥ R ≅ P ∥ (Q ∥ R)`. -/
def parAssoc (P Q R : Pomset.{u} L) : Iso (par (par P Q) R) (par P (par Q R)) :=
  Proofs.Semantics.Pomset.parAssoc P Q R

/-- `P ∥ ∅ ≅ P`. -/
def parEmpty (P : Pomset.{u} L) : Iso (par P empty) P := Proofs.Semantics.Pomset.parEmpty P

/-- `∅ ∥ P ≅ P`. -/
def emptyPar (P : Pomset.{u} L) : Iso (par empty P) P := Proofs.Semantics.Pomset.emptyPar P

/-- Parallel composition respects isomorphism. -/
def parCongr {P P' Q Q' : Pomset.{u} L} (e : Iso P P') (f : Iso Q Q') :
    Iso (par P Q) (par P' Q') :=
  Proofs.Semantics.Pomset.parCongr e f

/-- Concatenation is associative. -/
def concatAssoc (P Q R : Pomset.{u} L) :
    Iso (concat (concat P Q) R) (concat P (concat Q R)) :=
  Proofs.Semantics.Pomset.concatAssoc P Q R

/-- `P · ∅ ≅ P`. -/
def concatEmpty (P : Pomset.{u} L) : Iso (concat P empty) P :=
  Proofs.Semantics.Pomset.concatEmpty P

/-- `∅ · P ≅ P`. -/
def emptyConcat (P : Pomset.{u} L) : Iso (concat empty P) P :=
  Proofs.Semantics.Pomset.emptyConcat P

/-- Concatenation respects isomorphism. -/
def concatCongr {P P' Q Q' : Pomset.{u} L} (e : Iso P P') (f : Iso Q Q') :
    Iso (concat P Q) (concat P' Q') :=
  Proofs.Semantics.Pomset.concatCongr e f

/-- On a finite left operand, `P;Q` is the concatenation. -/
def seqOfFinite (P Q : Pomset.{u} L) (h : Finite P.E) : Iso (seq P Q) (concat P Q) :=
  Proofs.Semantics.Pomset.seqOfFinite P Q h

/-- On an infinite left operand, `P;Q` is `P`. -/
def seqOfInfinite (P Q : Pomset.{u} L) (h : ¬ Finite P.E) : Iso (seq P Q) P :=
  Proofs.Semantics.Pomset.seqOfInfinite P Q h

/-! ### Laws of `seq`

Unlike `concat`, `seq` drops its right operand when the left one is infinite; these
laws hold in both cases. -/

theorem finite_iff_of_iso {P : Pomset.{u} L} {Q : Pomset.{w} L} (e : Iso P Q) :
    Finite P.E ↔ Finite Q.E :=
  Proofs.Semantics.Pomset.finite_iff_of_iso e

/-- Sequential composition respects isomorphism. -/
noncomputable def seqCongr {P P' Q Q' : Pomset.{u} L} (e : Iso P P') (f : Iso Q Q') :
    Iso (seq P Q) (seq P' Q') :=
  Proofs.Semantics.Pomset.seqCongr e f

/-- `P;∅ ≅ P`, for finite and infinite `P`. -/
noncomputable def seqEmpty (P : Pomset.{u} L) : Iso (seq P empty) P :=
  Proofs.Semantics.Pomset.seqEmpty P

/-- `∅;P ≅ P`. -/
def emptySeq (P : Pomset.{u} L) : Iso (seq empty P) P := Proofs.Semantics.Pomset.emptySeq P

/-- `(P;Q);R ≅ P;(Q;R)`, for finite and infinite operands. -/
noncomputable def seqAssoc (P Q R : Pomset.{u} L) : Iso (seq (seq P Q) R) (seq P (seq Q R)) :=
  Proofs.Semantics.Pomset.seqAssoc P Q R

theorem FiniteHeight.of_iso {P : Pomset.{u} L} {Q : Pomset.{w} L} (e : Iso P Q)
    (h : P.FiniteHeight) : Q.FiniteHeight :=
  Proofs.Semantics.Pomset.finiteHeight_of_iso e h

theorem FiniteHeight.par {P Q : Pomset.{u} L} (hP : P.FiniteHeight) (hQ : Q.FiniteHeight) :
    (par P Q).FiniteHeight :=
  Proofs.Semantics.Pomset.finiteHeight_par hP hQ

theorem FiniteHeight.concat {P Q : Pomset.{u} L} [Finite P.E] (hP : P.FiniteHeight)
    (hQ : Q.FiniteHeight) : (concat P Q).FiniteHeight :=
  Proofs.Semantics.Pomset.finiteHeight_concat hP hQ

theorem FiniteHeight.seq {P Q : Pomset.{u} L} (hP : P.FiniteHeight) (hQ : Q.FiniteHeight) :
    (seq P Q).FiniteHeight :=
  Proofs.Semantics.Pomset.finiteHeight_seq hP hQ

theorem FiniteHeight.induced {P : Pomset.{u} L} (S : P.E → Prop) (hP : P.FiniteHeight) :
    (P.induced S).FiniteHeight :=
  Proofs.Semantics.Pomset.finiteHeight_induced S hP

theorem FiniteHeight.omegaSeq {Q : ℕ → Pomset.{u} L} (hQ : ∀ n, (Q n).FiniteHeight) :
    (omegaSeq Q).FiniteHeight :=
  Proofs.Semantics.Pomset.finiteHeight_omegaSeq hQ

/-- `ofList (l₁ ++ l₂) ≅ ofList l₁ · ofList l₂`. -/
def ofListAppend (l₁ l₂ : List L) : Iso (ofList (l₁ ++ l₂)) (concat (ofList l₁) (ofList l₂)) :=
  Proofs.Semantics.Pomset.ofListAppend l₁ l₂

/-- `Q 0; Q 1; … ≅ Q 0; (Q 1; Q 2; …)`, whether or not `Q 0` is finite. -/
def omegaSeqUnfold (Q : ℕ → Pomset.{u} L) :
    Iso (omegaSeq Q) (seq (Q 0) (omegaSeq fun n => Q (n + 1))) :=
  Proofs.Semantics.Pomset.omegaSeqUnfold Q

/-- ω-fold `;` respects componentwise isomorphism. -/
def omegaSeqCongr {Q : ℕ → Pomset.{u} L} {Q' : ℕ → Pomset.{w} L} (e : ∀ n, Iso (Q n) (Q' n)) :
    Iso (omegaSeq Q) (omegaSeq Q') :=
  Proofs.Semantics.Pomset.omegaSeqCongr e

theorem isLinear_ofList (l : List L) : (ofList l).IsLinear :=
  Proofs.Semantics.Pomset.isLinear_ofList l

theorem finiteHeight_ofList (l : List L) : (ofList l).FiniteHeight :=
  Proofs.Semantics.Pomset.finiteHeight_ofList l

/-! ### Linearisations

`IsLinearization P Λ` is the paper's `Λ ∈ Lin(P)`. Linearisations transport along `Iso`,
exist only for finite pomsets, and split along `;`: a linearisation of `P;Q` is one of
`P` followed by one of `Q`, and conversely. Proofs are in
`Silmaril.Proofs.Semantics.Pomset.Linearization`. -/

namespace IsLinearization

variable {α : Type v}

theorem finite {P : Pomset.{u} α} {Λ : List α} (h : P.IsLinearization Λ) : Finite P.E :=
  Proofs.Semantics.Pomset.Linearization.lin_finite h

theorem of_iso {P : Pomset.{u} α} {Q : Pomset.{w} α} {Λ : List α}
    (h : P.IsLinearization Λ) (e : Iso P Q) : Q.IsLinearization Λ :=
  Proofs.Semantics.Pomset.Linearization.lin_of_iso h e

/-- Every entry of a linearisation labels an event. -/
theorem exists_label {P : Pomset.{u} α} {Λ : List α} (h : P.IsLinearization Λ) {a : α}
    (ha : a ∈ Λ) : ∃ e, P.label e = a :=
  Proofs.Semantics.Pomset.Linearization.lin_label_mem h ha

/-- The only linearisation of a list pomset is the list. -/
theorem eq_of_ofList {l Λ : List α} (h : (ofList l).IsLinearization Λ) : Λ = l :=
  Proofs.Semantics.Pomset.Linearization.lin_ofList h

/-- The only linearisation of `{a}` is `[a]`. -/
theorem eq_of_single {a : α} {Λ : List α} (h : (single.{u} a).IsLinearization Λ) :
    Λ = [a] :=
  Proofs.Semantics.Pomset.Linearization.lin_single h

/-- A linearisation of a concatenation splits into linearisations of its operands. -/
theorem split_concat {P Q : Pomset.{u} α} {Λ : List α} (h : (concat P Q).IsLinearization Λ) :
    ∃ Λ₁ Λ₂, Λ = Λ₁ ++ Λ₂ ∧ P.IsLinearization Λ₁ ∧ Q.IsLinearization Λ₂ :=
  Proofs.Semantics.Pomset.Linearization.lin_concat h

/-- A linearisation of `P;Q` is a linearisation of `P` followed by one of `Q`. -/
theorem split_seq {P Q : Pomset.{u} α} {Λ : List α} (h : (seq P Q).IsLinearization Λ) :
    ∃ Λ₁ Λ₂, Λ = Λ₁ ++ Λ₂ ∧ P.IsLinearization Λ₁ ∧ Q.IsLinearization Λ₂ :=
  Proofs.Semantics.Pomset.Linearization.lin_seq h

theorem concat_append {P Q : Pomset.{u} α} {Λ₁ Λ₂ : List α} (h₁ : P.IsLinearization Λ₁)
    (h₂ : Q.IsLinearization Λ₂) : (concat P Q).IsLinearization (Λ₁ ++ Λ₂) :=
  Proofs.Semantics.Pomset.Linearization.lin_concat_append h₁ h₂

theorem seq_append {P Q : Pomset.{u} α} {Λ₁ Λ₂ : List α} (h₁ : P.IsLinearization Λ₁)
    (h₂ : Q.IsLinearization Λ₂) : (seq P Q).IsLinearization (Λ₁ ++ Λ₂) :=
  Proofs.Semantics.Pomset.Linearization.lin_seq_append h₁ h₂

/-- A list of all events, without duplicates, that never lists an event before one of
its predecessors, gives a linearisation. -/
theorem of_list {P : Pomset.{u} α} (es : List P.E) (hnd : es.Nodup) (hall : ∀ e, e ∈ es)
    (hpw : es.Pairwise fun a b => ¬ P.lt b a) : P.IsLinearization (es.map P.label) :=
  Proofs.Semantics.Pomset.Linearization.lin_of_list es hnd hall hpw

/-- A linearisation of `P ∥ Q` interleaves one of `P` with one of `Q`: tagging each entry
with its side, the left entries linearise `P` and the right entries linearise `Q`. -/
theorem split_par {P Q : Pomset.{u} α} {Λ : List α} (h : (par P Q).IsLinearization Λ) :
    ∃ τ : List (α ⊕ α), Λ = τ.map (Sum.elim id id) ∧
      P.IsLinearization (τ.filterMap Sum.getLeft?) ∧
      Q.IsLinearization (τ.filterMap Sum.getRight?) :=
  Proofs.Semantics.Pomset.Linearization.lin_par h

/-- Conversely to `split_par`: an interleaving of a linearisation of `P` with one of `Q`
is a linearisation of `P ∥ Q`. -/
theorem par_of_split {P Q : Pomset.{u} α} (τ : List (α ⊕ α))
    (hl : P.IsLinearization (τ.filterMap Sum.getLeft?))
    (hr : Q.IsLinearization (τ.filterMap Sum.getRight?)) :
    (par P Q).IsLinearization (τ.map (Sum.elim id id)) :=
  Proofs.Semantics.Pomset.Linearization.par_of_split τ hl hr

end IsLinearization

/-- The linearisations of `P ∥ Q` are exactly the interleavings of linearisations of `P`
and of `Q`. -/
theorem isLinearization_par_iff {α : Type v} {P Q : Pomset.{u} α} {Λ : List α} :
    (par P Q).IsLinearization Λ ↔ ∃ τ : List (α ⊕ α), Λ = τ.map (Sum.elim id id) ∧
      P.IsLinearization (τ.filterMap Sum.getLeft?) ∧
      Q.IsLinearization (τ.filterMap Sum.getRight?) :=
  ⟨IsLinearization.split_par, fun ⟨τ, h, hl, hr⟩ => h ▸ IsLinearization.par_of_split τ hl hr⟩

/-- An infinite pomset has no linearisation. -/
theorem not_isLinearization_of_infinite {α : Type v} {P : Pomset.{u} α} (hP : ¬ Finite P.E)
    (Λ : List α) : ¬ P.IsLinearization Λ :=
  Proofs.Semantics.Pomset.Linearization.not_lin_of_infinite hP Λ

theorem isLinearization_ofList {α : Type v} (l : List α) : (ofList l).IsLinearization l :=
  Proofs.Semantics.Pomset.Linearization.lin_ofList_self l

theorem isLinearization_single {α : Type v} (a : α) : (single.{u} a).IsLinearization [a] :=
  Proofs.Semantics.Pomset.Linearization.lin_single_self a

/-- Every event label of `P;Q` is one of `P` or of `Q`. -/
theorem seq_label_cases {α : Type v} {P Q : Pomset.{u} α} (e : (seq P Q).E) :
    (∃ a, (seq P Q).label e = P.label a) ∨ ∃ b, (seq P Q).label e = Q.label b :=
  Proofs.Semantics.Pomset.Linearization.seq_label e

/-- Every event label of `P ∥ Q` is one of `P` or of `Q`. -/
theorem par_label_cases {α : Type v} {P Q : Pomset.{u} α} (e : (par P Q).E) :
    (∃ a, (par P Q).label e = P.label a) ∨ ∃ b, (par P Q).label e = Q.label b :=
  Proofs.Semantics.Pomset.Linearization.par_label e

end Silmaril.Semantics.Pomset
