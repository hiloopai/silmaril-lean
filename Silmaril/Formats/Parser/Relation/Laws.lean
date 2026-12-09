module

public import Silmaril.Formats.Parser.Relation.Thms
public import Silmaril.Formats.Parser.Lattice.Thms
public import Silmaril.Formats.Parser.Category.Defs

@[expose] public section

/-!
# Domains, ranges and parser-square laws

`domain` records the carrier values with at least one AST witness.  `range`
records the AST values represented by at least one carrier value.  The formulas
below keep the existential witnesses visible, which is useful when a parser is
composed or transported between carriers.
-/

namespace Silmaril.Formats.Parser.ParseAST

open Silmaril.Formats.Tokenization

universe u v u' v'

variable {S : Type u} {S' : Type u'} {A : Type v} {B : Type v'}

def domain (R : ParseAST S A) : Set S := {s | ∃ a, R s a}

def range (R : ParseAST S A) : Set A := {a | ∃ s, R s a}

abbrev BytesDomain (R : BytesParse A) : Set Bytes := domain R
abbrev BytesRange (R : BytesParse A) : Set A := range R
abbrev StringDomain (R : StringParse A) : Set String := domain R
abbrev StringRange (R : StringParse A) : Set A := range R
abbrev NatDomain (R : NatParse A) : Set Nat := domain R
abbrev NatRange (R : NatParse A) : Set A := range R

abbrev image (R : ParseAST S A) : Set A := range R

def TaggedCar (R : ParseAST S A) := {s // s ∈ domain R}

def tagged (R : ParseAST S A) : ParseAST (TaggedCar R) A :=
  fun s a => R s.1 a

theorem tagged_total (R : ParseAST S A) : Total (tagged R) :=
  fun ⟨_s, hs⟩ => hs

theorem tagged_domain (R : ParseAST S A) : domain (tagged R) = Set.univ := by
  ext ⟨s, hs⟩
  change (∃ a, R s a) ↔ True
  exact ⟨fun h => trivial, fun _ => hs⟩

def relationalImage (R : ParseAST S A) (Q : ParseAST A B) : ParseAST S B :=
  comp R Q

def relationalPreimage (P : ParseAST S' S) (R : ParseAST S A) : ParseAST S' A :=
  pull P R

theorem domain_mono {R T : ParseAST S A} (h : R ≤ T) : domain R ⊆ domain T :=
  fun _ ⟨a, ha⟩ => ⟨a, h _ _ ha⟩

theorem range_mono {R T : ParseAST S A} (h : R ≤ T) : range R ⊆ range T :=
  fun _ ⟨s, hs⟩ => ⟨s, h _ _ hs⟩

theorem domain_map (f : A → B) (R : ParseAST S A) :
    domain (map f R) = domain R := by
  ext s
  constructor
  · rintro ⟨b, a, ha, rfl⟩
    exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨f a, a, ha, rfl⟩

theorem range_map (f : A → B) (R : ParseAST S A) :
    range (map f R) = f '' range R := by
  ext b
  constructor
  · rintro ⟨s, a, ha, rfl⟩
    exact ⟨a, ⟨s, ha⟩, rfl⟩
  · rintro ⟨a, ⟨s, ha⟩, rfl⟩
    exact ⟨s, a, ha, rfl⟩

theorem domain_relationalImage (R : ParseAST S A) (Q : ParseAST A B) :
    domain (relationalImage R Q) = {s | ∃ a, R s a ∧ a ∈ domain Q} := by
  ext s
  constructor
  · rintro ⟨b, a, hR, hQ⟩
    exact ⟨a, hR, ⟨b, hQ⟩⟩
  · rintro ⟨a, hR, b, hQ⟩
    exact ⟨b, a, hR, hQ⟩

theorem range_relationalImage (R : ParseAST S A) (Q : ParseAST A B) :
    range (relationalImage R Q) = {b | ∃ a, a ∈ range R ∧ Q a b} := by
  ext b
  constructor
  · rintro ⟨s, a, hR, hQ⟩
    exact ⟨a, ⟨s, hR⟩, hQ⟩
  · rintro ⟨a, ha, hQ⟩
    rcases ha with ⟨s, hR⟩
    exact ⟨s, a, hR, hQ⟩

theorem domain_relationalImage_eq (R : ParseAST S A) (Q : ParseAST A B)
    (hQ : ∀ a, a ∈ range R → ∃ b, Q a b) :
    domain (relationalImage R Q) = domain R := by
  rw [domain_relationalImage]
  apply Set.Subset.antisymm
  · rintro s ⟨a, hR, _⟩
    exact ⟨a, hR⟩
  · intro s hs
    rcases hs with ⟨a, hR⟩
    rcases hQ a ⟨s, hR⟩ with ⟨b, hQab⟩
    exact ⟨a, hR, ⟨b, hQab⟩⟩

theorem range_relationalImage_eq (R : ParseAST S A) (Q : ParseAST A B) :
    range (relationalImage R Q) = {b | ∃ a ∈ range R, Q a b} :=
  range_relationalImage R Q

theorem domain_relationalPreimage (P : ParseAST S' S) (R : ParseAST S A) :
    domain (relationalPreimage P R) = {s' | ∃ s, P s' s ∧ s ∈ domain R} :=
  domain_relationalImage P R

theorem range_relationalPreimage (P : ParseAST S' S) (R : ParseAST S A) :
    range (relationalPreimage P R) = {a | ∃ s' s, P s' s ∧ R s a} := by
  ext a
  constructor
  · rintro ⟨s', s, hP, hR⟩
    exact ⟨s', s, hP, hR⟩
  · rintro ⟨s', s, hP, hR⟩
    exact ⟨s', s, hP, hR⟩

theorem square_domain_image (σ : S → S') (f : A → B)
    {R : ParseAST S A} {T : ParseAST S' B}
    (h : ∀ ⦃s a⦄, R s a → T (σ s) (f a)) :
    σ '' domain R ⊆ domain T := by
  rintro s' ⟨s, ⟨a, hR⟩, rfl⟩
  exact ⟨f a, h hR⟩

theorem square_range_image (σ : S → S') (f : A → B)
    {R : ParseAST S A} {T : ParseAST S' B}
    (h : ∀ ⦃s a⦄, R s a → T (σ s) (f a)) :
    f '' range R ⊆ range T := by
  rintro b ⟨a, ⟨s, hR⟩, rfl⟩
  exact ⟨σ s, h hR⟩

theorem functional_square_iff_map_le (σ : S → S') (f : A → B)
    (R : ParseAST S A) (T : ParseAST S' B) :
    (∀ ⦃s a⦄, R s a → T (σ s) (f a)) ↔ map f R ≤ pull (graph σ) T :=
  square_iff_map_le σ f R T

theorem functional_square_iff_inverse_image (σ : S → S') (f : A → B)
    (R : ParseAST S A) (T : ParseAST S' B) :
    (∀ ⦃s a⦄, R s a → T (σ s) (f a)) ↔ R ≤ comap f (precomp σ T) :=
  square_iff_le_comap σ f R T

theorem equal_domain_range_no_inclusion :
    ∃ R T : ParseAST Bool Bool,
      domain R = domain T ∧ range R = range T ∧ ¬ R ≤ T := by
  let R : ParseAST Bool Bool := fun s a => s = a
  let T : ParseAST Bool Bool := fun s a => s ≠ a
  refine ⟨R, T, ?_, ?_, ?_⟩
  · ext s
    simp [domain, R, T]
  · ext a
    simp [range, R, T]
  · intro h
    have := h false false rfl
    exact this rfl

theorem equal_domain_range_no_fixed_carrier_hom :
    ∃ R T : ParseAST Bool Bool,
      domain R = domain T ∧ range R = range T ∧
        ¬ Nonempty ((⟨Bool, R⟩ : _root_.Silmaril.Formats.Parser.ParseAST.CarrierObj Bool) ⟶
          ⟨Bool, T⟩) := by
  let R : ParseAST Bool Bool := fun _ _ => True
  let T : ParseAST Bool Bool := fun s a => s = a
  refine ⟨R, T, ?_, ?_, ?_⟩
  · ext s
    simp [domain, R, T]
  · ext a
    simp [range, R, T]
  · rintro ⟨f⟩
    have hfalse := f.sound (s := false) (a := false) trivial
    have htrue := f.sound (s := true) (a := false) trivial
    exact Bool.noConfusion (hfalse.trans htrue.symm)

end Silmaril.Formats.Parser.ParseAST
