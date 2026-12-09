module

public import Silmaril.Semantics.SparcTso.Buffered.Thms
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Data.Fintype.EquivFin

/-!
# Proofs: label shapes of composite pomsets

A small calculus for reading facts about labels off `;`, `∥`, singletons and
flushed buffers: some event carries a label (`Lbl`), an event with one label
precedes an event with another (`Before`), and every label satisfies a predicate
(`Only`).
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Litmus

open Silmaril.Semantics Silmaril.Semantics.SparcTso Pomset

universe u v w

section General

variable {L : Type v}

/-- Some event of `P` is labelled `a`. -/
def Lbl (P : Pomset.{u} L) (a : L) : Prop := ∃ e, P.label e = a

/-- An event labelled `a` precedes an event labelled `b` in `P`. -/
def Before (P : Pomset.{u} L) (a b : L) : Prop :=
  ∃ e₁ e₂, P.label e₁ = a ∧ P.label e₂ = b ∧ P.lt e₁ e₂

/-- Every label of `P` satisfies `p`. -/
def Only (P : Pomset.{u} L) (p : L → Prop) : Prop := ∀ e, p (P.label e)

variable {P Q : Pomset.{u} L} {a b : L} {p : L → Prop}

theorem lbl_seq (h : Lbl (seq P Q) a) : Lbl P a ∨ Lbl Q a := by
  obtain ⟨⟨e, _⟩, he⟩ := h
  cases e with
  | inl e => exact Or.inl ⟨e, he⟩
  | inr e => exact Or.inr ⟨e, he⟩

theorem lbl_seq_left (h : Lbl P a) : Lbl (seq P Q) a :=
  let ⟨e, he⟩ := h; ⟨⟨.inl e, Or.inl rfl⟩, he⟩

theorem lbl_seq_right (hP : Finite P.E) (h : Lbl Q a) : Lbl (seq P Q) a :=
  let ⟨e, he⟩ := h; ⟨⟨.inr e, Or.inr hP⟩, he⟩

theorem before_seq (hP : Finite P.E) (ha : Lbl P a) (hb : Lbl Q b) : Before (seq P Q) a b :=
  let ⟨e₁, h₁⟩ := ha; let ⟨e₂, h₂⟩ := hb
  ⟨⟨.inl e₁, Or.inl rfl⟩, ⟨.inr e₂, Or.inr hP⟩, h₁, h₂, trivial⟩

theorem before_seq_left (h : Before P a b) : Before (seq P Q) a b :=
  let ⟨e₁, e₂, h₁, h₂, h⟩ := h; ⟨⟨.inl e₁, Or.inl rfl⟩, ⟨.inl e₂, Or.inl rfl⟩, h₁, h₂, h⟩

theorem before_seq_right (hP : Finite P.E) (h : Before Q a b) : Before (seq P Q) a b :=
  let ⟨e₁, e₂, h₁, h₂, h⟩ := h; ⟨⟨.inr e₁, Or.inr hP⟩, ⟨.inr e₂, Or.inr hP⟩, h₁, h₂, h⟩

theorem only_seq (hP : Only P p) (hQ : Only Q p) : Only (seq P Q) p := by
  rintro ⟨e, _⟩
  cases e with
  | inl e => exact hP e
  | inr e => exact hQ e

theorem finite_seq (hP : Finite P.E) (hQ : Finite Q.E) : Finite (seq P Q).E :=
  Subtype.finite (α := P.E ⊕ Q.E)

theorem lbl_par (h : Lbl (par P Q) a) : Lbl P a ∨ Lbl Q a := by
  obtain ⟨e, he⟩ := h
  cases e with
  | inl e => exact Or.inl ⟨e, he⟩
  | inr e => exact Or.inr ⟨e, he⟩

theorem lbl_par_left (h : Lbl P a) : Lbl (par P Q) a := let ⟨e, he⟩ := h; ⟨.inl e, he⟩

theorem lbl_par_right (h : Lbl Q a) : Lbl (par P Q) a := let ⟨e, he⟩ := h; ⟨.inr e, he⟩

theorem only_par (hP : Only P p) (hQ : Only Q p) : Only (par P Q) p := by
  rintro (e | e)
  · exact hP e
  · exact hQ e

theorem finite_par (hP : Finite P.E) (hQ : Finite Q.E) : Finite (par P Q).E :=
  inferInstanceAs (Finite (P.E ⊕ Q.E))

theorem lbl_single {l : L} (h : Lbl (single.{u} l) a) : a = l := let ⟨_, he⟩ := h; he.symm

theorem lbl_single_self (l : L) : Lbl (single.{u} l) l := ⟨PUnit.unit, rfl⟩

theorem only_single {l : L} (h : p l) : Only (single.{u} l) p := fun _ => h

theorem finite_single (l : L) : Finite (single.{u} l).E :=
  Finite.of_injective (β := Fin 1) (fun _ => 0) (fun a b _ => by cases a; cases b; rfl)

end General

section Buffers

variable {Loc : Type v} {Val : Type w}

theorem finite_pomset (Lb : Buf Loc Val) : Finite (Buf.pomset Lb).E :=
  inferInstanceAs (Finite (Fin _))

theorem lbl_pomset {Lb : Buf Loc Val} {a : Act Loc Val} (h : Lbl (Buf.pomset Lb) a) :
    ∃ x v, (x, v) ∈ Lb ∧ a = .write x v := by
  obtain ⟨⟨n, hn⟩, rfl⟩ := h
  have hi : n < Lb.length := by simpa using hn
  refine ⟨Lb[n].1, Lb[n].2, List.getElem_mem hi, ?_⟩
  simp [Buf.pomset, ofList]

theorem lbl_pomset_of_mem {Lb : Buf Loc Val} {x : Loc} {v : Val} (h : (x, v) ∈ Lb) :
    Lbl (Buf.pomset Lb) (.write x v) := by
  obtain ⟨i, hi⟩ := List.get_of_mem h
  refine ⟨⟨i, by simp⟩, ?_⟩
  simp only [Buf.pomset, ofList, List.get_eq_getElem, List.getElem_map]
  simp only [List.get_eq_getElem] at hi
  rw [hi]

theorem only_pomset {Lb : Buf Loc Val} {p : Act Loc Val → Prop}
    (h : ∀ x v, (x, v) ∈ Lb → p (.write x v)) : Only (Buf.pomset Lb) p := fun e => by
  obtain ⟨x, v, hm, he⟩ := lbl_pomset ⟨e, rfl⟩
  rw [he]; exact h x v hm

end Buffers

end Silmaril.Proofs.Semantics.SparcTso.Litmus
