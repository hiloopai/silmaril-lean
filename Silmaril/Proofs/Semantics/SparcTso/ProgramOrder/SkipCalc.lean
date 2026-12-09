module

public import Silmaril.Proofs.Semantics.SparcTso.ProgramOrder.Skip
public import Mathlib.Basic.Finite.Sum

/-!
# SPARC TSO: a calculus for deleting `δ` events

`DeletesSkips` is transported along isomorphisms on both sides, preserves
finiteness of carriers, and is a congruence for concatenation and for sequential
composition (in both the finite and the infinite case). Deleting the only event
of `{δ}` gives `∅`.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.ProgramOrder

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.Pomset

universe v w

variable {Loc : Type v} {Val : Type w}

theorem deletesSkips_iso_right {P R R' : TPomset Loc Val} (h : DeletesSkips P R) (e : Iso R R') :
    DeletesSkips P R' := by
  obtain ⟨S, hS, hl, ⟨f⟩⟩ := h
  exact ⟨S, hS, hl, ⟨f.trans e⟩⟩

theorem deletesSkips_iso_left {P P' R : TPomset Loc Val} (e : Iso P P') (h : DeletesSkips P R) :
    DeletesSkips P' R := by
  obtain ⟨S, hS, hl, ⟨f⟩⟩ := h
  refine ⟨{x | e.toEquiv.symm x ∈ S}, ?_, ?_, ⟨Iso.trans ?_ f⟩⟩
  · refine Finite.of_injective (fun x : {x | e.toEquiv.symm x ∈ S} =>
      (⟨e.toEquiv.symm x.1, x.2⟩ : S)) ?_
    rintro ⟨a, _⟩ ⟨b, _⟩ hab
    have : e.toEquiv.symm a = e.toEquiv.symm b := congrArg Subtype.val hab
    exact Subtype.ext (e.toEquiv.symm.injective this)
  · intro x hx
    have := e.label_eq (e.toEquiv.symm x)
    rw [Equiv.apply_symm_apply] at this
    rw [this]
    exact hl _ hx
  · exact
      { toEquiv :=
          { toFun := fun x => ⟨e.toEquiv.symm x.1, x.2⟩
            invFun := fun y => ⟨e.toEquiv y.1, by simpa using y.2⟩
            left_inv := fun x => Subtype.ext (by simp)
            right_inv := fun y => Subtype.ext (by simp) }
        lt_iff := fun x y => by
          show P.lt (e.toEquiv.symm x.1) (e.toEquiv.symm y.1) ↔ P'.lt x.1 y.1
          rw [← e.lt_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        label_eq := fun x => by
          show P.label _ = P'.label x.1
          have := e.label_eq (e.toEquiv.symm x.1)
          rw [Equiv.apply_symm_apply] at this
          exact this.symm }

theorem deletesSkips_refl (P : TPomset Loc Val) : DeletesSkips P P :=
  deletesSkips_of_iso (Iso.refl P)

theorem finite_iff_of_deletesSkips {P P' : TPomset Loc Val} (h : DeletesSkips P P') :
    Finite P.E ↔ Finite P'.E := by
  classical
  obtain ⟨S, hS, -, ⟨f⟩⟩ := h
  have e : P.E ≃ S ⊕ {e // e ∉ S} := (Equiv.sumCompl fun e => e ∈ S).symm
  constructor
  · intro hP
    have : Finite (P.induced fun e => e ∉ S).E := Subtype.finite (α := P.E)
    exact Finite.of_equiv _ f.toEquiv
  · intro hP'
    have : Finite {e // e ∉ S} := Finite.of_equiv _ f.toEquiv.symm
    have := hS
    exact Finite.of_equiv _ e.symm

/-- Deleting the only event of `{δ}` gives `∅`. -/
theorem deletesSkips_single_skip : DeletesSkips (single (Act.skip : Act Loc Val)) empty := by
  refine ⟨Set.univ, Subtype.finite (α := PUnit.{1}), fun _ _ => rfl, ⟨?_⟩⟩
  exact
    { toEquiv :=
        { toFun := fun x => absurd trivial x.2
          invFun := fun a => a.elim
          left_inv := fun x => absurd trivial x.2
          right_inv := fun a => a.elim }
      lt_iff := fun x => absurd trivial x.2
      label_eq := fun x => absurd trivial x.2 }

theorem deletesSkips_concat {P P' Q Q' : TPomset Loc Val} (hP : DeletesSkips P P')
    (hQ : DeletesSkips Q Q') : DeletesSkips (concat P Q) (concat P' Q') := by
  obtain ⟨S, hS, hl, ⟨f⟩⟩ := hP
  obtain ⟨T, hT, hl', ⟨g⟩⟩ := hQ
  have := hS
  have := hT
  refine ⟨{s | Sum.elim (· ∈ S) (· ∈ T) s}, ?_, ?_, ⟨Iso.trans ?_ (concatCongr f g)⟩⟩
  · refine Finite.of_injective (fun x : {s | Sum.elim (· ∈ S) (· ∈ T) s} =>
      match x with
      | ⟨.inl a, h⟩ => (Sum.inl ⟨a, h⟩ : S ⊕ T)
      | ⟨.inr b, h⟩ => Sum.inr ⟨b, h⟩) ?_
    rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩ h <;> simp at h
    · have : a = b := congrArg Subtype.val h
      subst this; rfl
    · have : a = b := congrArg Subtype.val h
      subst this; rfl
  · rintro (a | b) h
    · exact hl a h
    · exact hl' b h
  · exact
      { toEquiv :=
          { toFun := fun x => match x with
              | ⟨.inl a, h⟩ => .inl ⟨a, h⟩
              | ⟨.inr b, h⟩ => .inr ⟨b, h⟩
            invFun := fun y => match y with
              | .inl a => ⟨.inl a.1, a.2⟩
              | .inr b => ⟨.inr b.1, b.2⟩
            left_inv := by rintro ⟨a | b, h⟩ <;> rfl
            right_inv := by rintro (a | b) <;> rfl }
        lt_iff := by
          rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩ <;> rfl
        label_eq := by
          rintro ⟨a | a, ha⟩ <;> rfl }

theorem deletesSkips_seq {P P' Q Q' : TPomset Loc Val} (hP : DeletesSkips P P')
    (hQ : DeletesSkips Q Q') : DeletesSkips (seq P Q) (seq P' Q') := by
  by_cases h : Finite P.E
  · have h' := (finite_iff_of_deletesSkips hP).1 h
    exact deletesSkips_iso_left (seqOfFinite P Q h).symm
      (deletesSkips_iso_right (deletesSkips_concat hP hQ) (seqOfFinite P' Q' h').symm)
  · have h' : ¬ Finite P'.E := fun h' => h ((finite_iff_of_deletesSkips hP).2 h')
    exact deletesSkips_iso_left (seqOfInfinite P Q h).symm
      (deletesSkips_iso_right hP (seqOfInfinite P' Q' h').symm)

theorem skipEquiv_of_deletesSkips {P Q : TPomset Loc Val} (h : DeletesSkips P Q)
    (hQ : Nonempty Q.E) : SkipEquiv P Q :=
  ⟨Q, hQ, h, deletesSkips_refl Q⟩

end Silmaril.Proofs.Semantics.SparcTso.ProgramOrder
