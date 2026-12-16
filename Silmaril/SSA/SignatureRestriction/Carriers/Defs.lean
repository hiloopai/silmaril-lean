module

public import Silmaril.SSA.SignatureRestriction.Action.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.Seg.NomCat.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Term.Thms

/-! Nominal carriers along a signature map. -/

@[expose] public section

namespace SSA.SignatureRestriction

open Nom Ref

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]

variable {X Y : NomCat.{0,0} 𝔸}

/-- Cast a value along an equality of *nominal* carriers. -/
def elem (e : X = Y) (a : X) : Y := cast (congrArg NomCat.carrier e) a

/-- Change the index sort of a supported family, preserving its entire meaning. -/
def family (e : X = Y) (P : Fam 𝔸 X W) : Fam 𝔸 Y W := e ▸ P

omit [Infinite 𝔸] in
theorem elem_smul (e : X = Y) (π : FinPerm 𝔸) (a : X) :
    elem e (π • a) = π • elem e a := by cases e; rfl

omit [Infinite 𝔸] in
theorem family_smul (e : X = Y) (π : FinPerm 𝔸) (P : Fam 𝔸 X W) :
    family e (π • P) = π • family e P := by cases e; rfl

omit [Infinite 𝔸] in
theorem family_sat (e : X = Y) (P : Fam 𝔸 X W) (a : Y) :
    (family e P).sat a = P.sat (elem e.symm a) := by cases e; rfl

omit [Infinite 𝔸] in
theorem elem_bijective (e : X = Y) : Function.Bijective (elem e) := by
  cases e; exact Function.bijective_id

variable {s t : Sig} (h : Sig.Hom s t) (b : t.Base → Type) [∀ k, Nominal 𝔸 (b k)]

abbrev tyObj {B : Type} (b : B → Type) [∀ k, Nominal 𝔸 (b k)] (A : Ty B) : NomCat 𝔸 :=
  NomCat.of (TyDen b A)

abbrev envObj {B : Type} (b : B → Type) [∀ k, Nominal 𝔸 (b k)] (Γ : List (Ty B)) : NomCat 𝔸 :=
  NomCat.of (EnvDen b Γ)

abbrev pairObj (X Y : NomCat.{0,0} 𝔸) : NomCat 𝔸 := NomCat.of (X × Y)
abbrev sumObj (X Y : NomCat.{0,0} 𝔸) : NomCat 𝔸 := NomCat.of (X ⊕ Y)

variable {Z V : NomCat.{0,0} 𝔸}

omit [Infinite 𝔸] in
theorem elem_pair (e : X = Y) (d : Z = V) (a : X) (c : Z) :
    elem (congrArg₂ pairObj e d) (a, c) = (elem e a, elem d c) := by cases e; cases d; rfl

omit [Infinite 𝔸] in
theorem elem_inl (e : X = Y) (d : Z = V) (a : X) :
    elem (congrArg₂ sumObj e d) (.inl a) = .inl (elem e a) := by cases e; cases d; rfl

omit [Infinite 𝔸] in
theorem elem_inr (e : X = Y) (d : Z = V) (a : Z) :
    elem (congrArg₂ sumObj e d) (.inr a) = .inr (elem d a) := by cases e; cases d; rfl

omit [Infinite 𝔸] in
theorem elem_inv (e : X = Y) (a : X) : elem e.symm (elem e a) = a := by cases e; rfl

theorem supp_elem (e : X = Y) (a : X) : supp (𝔸 := 𝔸) (elem e a) = supp a := by cases e; rfl

end SSA.SignatureRestriction
