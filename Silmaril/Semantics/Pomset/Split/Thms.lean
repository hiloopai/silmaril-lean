module

public import Silmaril.Semantics.Pomset.Split.Defs
import Silmaril.Proofs.Semantics.Pomset.Split
public import Silmaril.Semantics.Pomset.Thms

/-!
# Pomsets: splits are compositions

A cut `D` gives `P ≅ P↾D · P↾¬D` and a parallel split gives `P ≅ P↾D ∥ P↾¬D`.
Isomorphisms restrict to corresponding sub-pomsets. Two cuts are nested, and a
pomset with a proper cut has no proper parallel split.
Proofs are in `Silmaril.Proofs.Semantics.Pomset.Split`.
-/

public section

namespace Silmaril.Semantics.Pomset

universe u v w

variable {L : Type v}

theorem Iso.induced_apply {P : Pomset.{u} L} {Q : Pomset.{w} L} (e : Iso P Q)
    {D : P.E → Prop} {D' : Q.E → Prop} (h : ∀ a, D' (e.toEquiv a) ↔ D a)
    (a : (P.induced D).E) : ((e.induced h).toEquiv a).1 = e.toEquiv a.1 := rfl

/-- A cut `D` exhibits `P` as the concatenation `P↾D · P↾¬D`. -/
noncomputable def cutIso {P : Pomset.{u} L} {D : P.E → Prop} (h : IsCut P D) :
    Iso P (concat (P.induced D) (P.induced fun e => ¬ D e)) :=
  Proofs.Semantics.Pomset.Split.cutIso h

/-- A parallel split `D` exhibits `P` as `P↾D ∥ P↾¬D`. -/
noncomputable def parSplitIso {P : Pomset.{u} L} {D : P.E → Prop} (h : IsParSplit P D) :
    Iso P (par (P.induced D) (P.induced fun e => ¬ D e)) :=
  Proofs.Semantics.Pomset.Split.parSplitIso h

/-- Cuts are nested. -/
theorem IsCut.comparable {P : Pomset.{u} L} {D D' : P.E → Prop} (h : IsCut P D)
    (h' : IsCut P D') : (∀ a, D a → D' a) ∨ ∀ a, D' a → D a :=
  Proofs.Semantics.Pomset.Split.isCut_comparable h h'

/-- A pomset with a proper cut has no proper parallel split. -/
theorem IsCut.not_isParSplit {P : Pomset.{u} L} {D E : P.E → Prop} (hD : IsCut P D)
    (hDp : Proper P D) (hE : IsParSplit P E) (hEp : Proper P E) : False :=
  Proofs.Semantics.Pomset.Split.not_isCut_isParSplit hD hDp hE hEp

theorem proper_iff {P : Pomset.{u} L} {D : P.E → Prop} :
    Proper P D ↔ Nonempty (P.induced D).E ∧ Nonempty (P.induced fun e => ¬ D e).E :=
  Proofs.Semantics.Pomset.Split.proper_iff

/-! ## Canonical splits of `·` and `∥` -/

/-- The left events of `P · Q` form `P`. -/
def concatLeft (P Q : Pomset.{u} L) : Iso ((concat P Q).induced fun s => s.isLeft = true) P :=
  Proofs.Semantics.Pomset.Split.concatLeft P Q

/-- The right events of `P · Q` form `Q`. -/
def concatRight (P Q : Pomset.{u} L) :
    Iso ((concat P Q).induced fun s => ¬ s.isLeft = true) Q :=
  Proofs.Semantics.Pomset.Split.concatRight P Q

def parLeft (P Q : Pomset.{u} L) : Iso ((par P Q).induced fun s => s.isLeft = true) P :=
  Proofs.Semantics.Pomset.Split.parLeft P Q

def parRight (P Q : Pomset.{u} L) : Iso ((par P Q).induced fun s => ¬ s.isLeft = true) Q :=
  Proofs.Semantics.Pomset.Split.parRight P Q

theorem concatLeft_symm_apply (P Q : Pomset.{u} L) (a : P.E) :
    ((concatLeft P Q).symm.toEquiv a).1 = Sum.inl a := by
  rw [Iso.symm_toEquiv]; rfl

theorem concatRight_symm_apply (P Q : Pomset.{u} L) (b : Q.E) :
    ((concatRight P Q).symm.toEquiv b).1 = Sum.inr b := by
  rw [Iso.symm_toEquiv]; rfl

theorem parLeft_symm_apply (P Q : Pomset.{u} L) (a : P.E) :
    ((parLeft P Q).symm.toEquiv a).1 = Sum.inl a := by
  rw [Iso.symm_toEquiv]; rfl

theorem parRight_symm_apply (P Q : Pomset.{u} L) (b : Q.E) :
    ((parRight P Q).symm.toEquiv b).1 = Sum.inr b := by
  rw [Iso.symm_toEquiv]; rfl

theorem isCut_concat (P Q : Pomset.{u} L) : IsCut (concat P Q) fun s => s.isLeft = true :=
  Proofs.Semantics.Pomset.Split.isCut_concat P Q

theorem isParSplit_par (P Q : Pomset.{u} L) : IsParSplit (par P Q) fun s => s.isLeft = true :=
  Proofs.Semantics.Pomset.Split.isParSplit_par P Q

/-! ## Series-parallel pomsets -/

theorem IsLinear.of_iso {P : Pomset.{u} L} {Q : Pomset.{w} L} (e : Iso P Q) (h : P.IsLinear) :
    Q.IsLinear :=
  Proofs.Semantics.Pomset.Split.isLinear_of_iso e h

theorem SP.of_iso {P : Pomset.{u} L} {Q : Pomset.{w} L} (e : Iso P Q) (h : SP P) : SP Q :=
  Proofs.Semantics.Pomset.Split.sp_of_iso h e

theorem SP.concat_of {P Q : Pomset.{u} L} [Finite P.E] (hP : SP P) (hQ : SP Q) :
    SP (concat P Q) :=
  Proofs.Semantics.Pomset.Split.sp_concat hP hQ

/-- `P₁;P₂` is SP when `P₁` and `P₂` are, whether or not `P₁` is finite. -/
theorem SP.seq_of {P Q : Pomset.{u} L} (hP : SP P) (hQ : SP Q) : SP (Pomset.seq P Q) :=
  Proofs.Semantics.Pomset.Split.sp_seq hP hQ

theorem SP.par_of {P Q : Pomset.{u} L} (hP : SP P) (hQ : SP Q) : SP (Pomset.par P Q) :=
  Proofs.Semantics.Pomset.Split.sp_par hP hQ

end Silmaril.Semantics.Pomset
