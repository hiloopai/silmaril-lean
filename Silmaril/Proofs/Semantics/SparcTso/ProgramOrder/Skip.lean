module

public import Silmaril.Semantics.SparcTso.ProgramOrder.Defs
public import Silmaril.Semantics.Pomset.Thms
public import Mathlib.Data.Fintype.EquivFin

/-!
# SPARC TSO: `δ`-identification

Basic properties of `SkipEquiv` and the paper's examples: `{δ};P`, `{δ} ∥ P` and `P`
are identified when `P ≠ ∅`, while `{δ};∅ = {δ}` is not identified with `∅`.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.ProgramOrder

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.Pomset

universe v w

variable {Loc : Type v} {Val : Type w}

/-- Deleting nothing. -/
def inducedNone (P : TPomset Loc Val) : Iso (P.induced fun e => e ∉ (∅ : Set P.E)) P where
  toEquiv :=
    { toFun := fun a => a.1
      invFun := fun a => ⟨a, fun h => h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  lt_iff _ _ := Iff.rfl
  label_eq _ := rfl

theorem deletesSkips_of_iso {P Q : TPomset Loc Val} (e : Iso P Q) : DeletesSkips P Q :=
  ⟨∅, Finite.of_injective (fun x : (∅ : Set P.E) => (x.2.elim : PEmpty.{1})) (fun x => x.2.elim),
    fun _ h => h.elim, ⟨Iso.trans (inducedNone P) e⟩⟩

theorem skipEquiv_symm {P P' : TPomset Loc Val} (h : SkipEquiv P P') : SkipEquiv P' P := by
  obtain ⟨R, hR, h₁, h₂⟩ := h
  exact ⟨R, hR, h₂, h₁⟩

theorem skipEquiv_of_iso {P Q : TPomset Loc Val} (hP : Nonempty P.E) (e : Iso P Q) :
    SkipEquiv P Q :=
  ⟨P, hP, deletesSkips_of_iso (Iso.refl P), deletesSkips_of_iso e.symm⟩

theorem skipEquiv_refl {P : TPomset Loc Val} (hP : Nonempty P.E) : SkipEquiv P P :=
  skipEquiv_of_iso hP (Iso.refl P)

/-- Deleting all events of a pomset with a single-event-wide left part `{δ}` that are
on the left. -/
def dropLeftSkipSeq (P : TPomset Loc Val) :
    Iso ((seq (single .skip) P).induced fun e => e ∉ {e | e.1.isLeft = true}) P where
  toEquiv :=
    { toFun := fun a => match a with
        | ⟨⟨.inr b, _⟩, _⟩ => b
        | ⟨⟨.inl _, _⟩, h⟩ => absurd rfl h
      invFun := fun b => ⟨⟨.inr b, Or.inr (inferInstanceAs (Finite PUnit))⟩, Bool.false_ne_true⟩
      left_inv := by
        rintro ⟨⟨a | a, _⟩, h⟩
        · exact absurd rfl h
        · rfl
      right_inv := fun _ => rfl }
  lt_iff a b := by
    rcases a with ⟨⟨a | a, _⟩, ha⟩
    · exact absurd rfl ha
    rcases b with ⟨⟨b | b, _⟩, hb⟩
    · exact absurd rfl hb
    rfl
  label_eq a := by
    rcases a with ⟨⟨a | a, _⟩, ha⟩
    · exact absurd rfl ha
    rfl

def dropLeftSkipPar (P : TPomset Loc Val) :
    Iso ((par (single .skip) P).induced fun e => e ∉ {e | e.isLeft = true}) P where
  toEquiv :=
    { toFun := fun a => match a with
        | ⟨.inr b, _⟩ => b
        | ⟨.inl _, h⟩ => absurd rfl h
      invFun := fun b => ⟨.inr b, Bool.false_ne_true⟩
      left_inv := by
        rintro ⟨a | a, h⟩
        · exact absurd rfl h
        · rfl
      right_inv := fun _ => rfl }
  lt_iff a b := by
    rcases a with ⟨a | a, ha⟩
    · exact absurd rfl ha
    rcases b with ⟨b | b, hb⟩
    · exact absurd rfl hb
    rfl
  label_eq a := by
    rcases a with ⟨a | a, ha⟩
    · exact absurd rfl ha
    rfl

theorem skipEquiv_skip_seq {P : TPomset Loc Val} (hP : Nonempty P.E) :
    SkipEquiv (seq (single .skip) P) P := by
  refine ⟨P, hP, ⟨{e | e.1.isLeft = true}, ?_, ?_, ⟨dropLeftSkipSeq P⟩⟩,
    deletesSkips_of_iso (Iso.refl P)⟩
  · refine Finite.of_injective (fun _ => PUnit.unit.{1}) ?_
    rintro ⟨⟨a | a, _⟩, ha⟩ ⟨⟨b | b, _⟩, hb⟩ _
    · rfl
    · exact (Bool.false_ne_true hb).elim
    · exact (Bool.false_ne_true ha).elim
    · exact (Bool.false_ne_true ha).elim
  · rintro ⟨a | a, _⟩ h
    · rfl
    · exact (Bool.false_ne_true h).elim

theorem skipEquiv_skip_par {P : TPomset Loc Val} (hP : Nonempty P.E) :
    SkipEquiv (par (single .skip) P) P := by
  refine ⟨P, hP, ⟨{e | e.isLeft = true}, ?_, ?_, ⟨dropLeftSkipPar P⟩⟩,
    deletesSkips_of_iso (Iso.refl P)⟩
  · refine Finite.of_injective (fun _ => PUnit.unit.{1}) ?_
    rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩ _
    · rfl
    · exact (Bool.false_ne_true hb).elim
    · exact (Bool.false_ne_true ha).elim
    · exact (Bool.false_ne_true ha).elim
  · rintro (a | a) h
    · rfl
    · exact (Bool.false_ne_true h).elim

theorem not_skipEquiv_empty_right (P : TPomset Loc Val) : ¬ SkipEquiv P empty := by
  rintro ⟨R, ⟨r⟩, -, _, -, -, ⟨e⟩⟩
  exact (e.toEquiv.symm r).1.elim

theorem not_skipEquiv_skip_seq_empty :
    ¬ SkipEquiv (seq (single (Act.skip : Act Loc Val)) empty) empty :=
  not_skipEquiv_empty_right _

end Silmaril.Proofs.Semantics.SparcTso.ProgramOrder
