module

public import Silmaril.Semantics.Pomset.Defs
public import Mathlib.Logic.Equiv.Basic

/-!
# Pomsets: splitting by a predicate

A predicate `D` on the events of `P` splits `P` into the sub-pomsets `P↾D` and
`P↾¬D` (`Pomset.induced`).

* `IsCut P D`: every `D`-event precedes every other event. Then
  `P ≅ P↾D · P↾¬D` (`Pomset.cutIso` in `Thms.lean`), and `P ≅ P↾D ; P↾¬D`
  when `P↾D` is finite.
* `IsParSplit P D`: no `D`-event is comparable with another event. Then
  `P ≅ P↾D ∥ P↾¬D`.

Up to isomorphism these are exactly the decompositions of `P` as a
concatenation or parallel composition of two pomsets. They are stated on `P`
itself, so they need no isomorphism to apply.
-/

@[expose] public section

namespace Silmaril.Semantics.Pomset

universe u v w

variable {L : Type v}

/-- `D` cuts `P` sequentially: every `D`-event precedes every other event. -/
def IsCut (P : Pomset.{u} L) (D : P.E → Prop) : Prop :=
  ∀ a b, D a → ¬ D b → P.lt a b

/-- `D` splits `P` in parallel: `D`-events are incomparable with the other events. -/
def IsParSplit (P : Pomset.{u} L) (D : P.E → Prop) : Prop :=
  ∀ a b, D a → ¬ D b → ¬ P.lt a b ∧ ¬ P.lt b a

/-- `D` is a proper split: both sides have an event. -/
def Proper (P : Pomset.{u} L) (D : P.E → Prop) : Prop :=
  (∃ a, D a) ∧ ∃ b, ¬ D b

/-- Series-parallel pomsets (§3.4 of Kavanagh–Brookes): linear pomsets, and
sequential or parallel compositions of SP pomsets. A sequential composition
`P₁;P₂` with `P₁` infinite is `P₁` itself, so `seq` needs only finite left
parts. The class is closed under isomorphism (`SP.of_iso`), `Pomset.seq` and
`Pomset.par` (`SP.seq_of`, `SP.par_of`), and it is the least such class
containing the linear pomsets. -/
inductive SP : Pomset.{u} L → Prop
  | linear (P : Pomset.{u} L) (h : P.IsLinear) : SP P
  | seq (P : Pomset.{u} L) (D : P.E → Prop) (hD : IsCut P D) (hfin : Finite (P.induced D).E)
      (h₁ : SP (P.induced D)) (h₂ : SP (P.induced fun e => ¬ D e)) : SP P
  | par (P : Pomset.{u} L) (D : P.E → Prop) (hD : IsParSplit P D)
      (h₁ : SP (P.induced D)) (h₂ : SP (P.induced fun e => ¬ D e)) : SP P

/-- An isomorphism restricts to the sub-pomsets on corresponding predicates. -/
def Iso.induced {P : Pomset.{u} L} {Q : Pomset.{w} L} (e : Iso P Q) {D : P.E → Prop}
    {D' : Q.E → Prop} (h : ∀ a, D' (e.toEquiv a) ↔ D a) :
    Iso (P.induced D) (Q.induced D') where
  toEquiv := e.toEquiv.subtypeEquiv fun a => (h a).symm
  lt_iff a b := e.lt_iff a.1 b.1
  label_eq a := e.label_eq a.1

/-- An isomorphism `Q ≅ P↾S` restricts to `Q↾D ≅ P↾T` when `T ⊆ S` corresponds to `D`. -/
def Iso.inducedSub {Q : Pomset.{w} L} {P : Pomset.{u} L} {S : P.E → Prop}
    (e : Iso Q (P.induced S)) {D : Q.E → Prop} {T : P.E → Prop} (hTS : ∀ p, T p → S p)
    (hTD : ∀ q, T (e.toEquiv q).1 ↔ D q) : Iso (Q.induced D) (P.induced T) where
  toEquiv :=
    { toFun := fun q => ⟨(e.toEquiv q.1).1, (hTD q.1).2 q.2⟩
      invFun := fun p => ⟨e.toEquiv.symm ⟨p.1, hTS p.1 p.2⟩,
        (hTD _).1 ((congrArg (fun x : (P.induced S).E => T x.1)
          (e.toEquiv.apply_symm_apply ⟨p.1, hTS p.1 p.2⟩)).mpr p.2)⟩
      left_inv := fun q => Subtype.ext (p := D) (e.toEquiv.symm_apply_apply q.1)
      right_inv := by
        rintro ⟨p, hp⟩
        have h := congrArg Subtype.val (e.toEquiv.apply_symm_apply ⟨p, hTS p hp⟩)
        exact Subtype.ext h }
  lt_iff a b := e.lt_iff a.1 b.1
  label_eq a := e.label_eq a.1

/-- `P↾T ≅ (P↾S)↾D` when `T ⊆ S` corresponds to `D`. -/
def inducedNested {P : Pomset.{u} L} {S T : P.E → Prop} {D : (P.induced S).E → Prop}
    (hTS : ∀ p, T p → S p) (hD : ∀ p (hp : S p), D ⟨p, hp⟩ ↔ T p) :
    Iso (P.induced T) ((P.induced S).induced D) where
  toEquiv :=
    { toFun := fun p => ⟨⟨p.1, hTS p.1 p.2⟩, (hD p.1 _).2 p.2⟩
      invFun := fun q => ⟨q.1.1, (hD q.1.1 q.1.2).1 q.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  lt_iff _ _ := Iff.rfl
  label_eq _ := rfl

end Silmaril.Semantics.Pomset
