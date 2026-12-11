module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Normalization.Institution.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Normalization.Institution.Comparison

/-! # Natural isomorphisms onto the observational normalization image -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.Normalization.Institution

open CategoryTheory
open Silmaril.Elgot (Iterate LawfulElgotMonad)
open LambdaSSA.Semantics
open Interaction.Typed (AtomValues typeModel)
open Interaction.Typed.Ordered

universe u v
variable {κ V K : Type (u + 1)} [DecidableEq V] [DecidableEq K] {I : Entry.Interface κ V K}
  {P Q : FlatInstitution.Signature.{u, v} κ}

theorem normalize_surjective : Function.Surjective (normalize (P := P) (I := I)) :=
  fun t => let ⟨a, h⟩ := t.property; ⟨a, Subtype.ext h⟩

/-- Literal normalization commutes with primitive, type-preserving signature maps. -/
theorem normalize_map (a : Entry.RTL P I) (f : P ⟶ Q) :
    normalize (a.map f) = (normalize a).map f := rfl

variable [AtomValues κ] {m : Type (u + 1) → Type (u + 1)} [Monad m] [Iterate m]
  [LawfulMonad m] [LawfulElgotMonad m] (zero : Failure m)
attribute [local instance] typeModel

omit [DecidableEq V] [DecidableEq K] in
include zero in
/-- Choosing a typed implementation changes no native table arrow. -/
theorem arrow_ofCompatible (M : LetIter.ProofRelevant.Semantics.InstructionModel P.Instr (Ty κ) Bool m)
    (raw : Erasure.Primitive m P.Instr (Atoms κ)) (h : Compatible M raw)
    (t : EntryInstitution.Table P I.context I.external) :
    arrow (Model.ofCompatible M raw h).instructions t.typed.erase = arrow M t.typed.erase :=
  (arrow_eq_iff _ _ _ _).mpr fun ρ =>
    (denoteAt_eq zero (Model.ofCompatible M raw h).compatible _ (record_encodes I.context ρ)).trans
      (denoteAt_eq zero h _ (record_encodes I.context ρ)).symm

theorem rtl_named (a : Entry.RTL P I) : rtlTransfer zero a = namedTransfer zero a.versioned :=
  Proofs.SSA.Isotope.Bridge.NamedFlat.Normalization.Institution.rtl_named zero a

theorem rtl_positional (a : Entry.RTL P I) :
    rtlTransfer zero a = positionalDen (I := I) (normalize a).val :=
  Proofs.SSA.Isotope.Bridge.NamedFlat.Normalization.Institution.rtl_positional zero a

omit [DecidableEq V] [DecidableEq K] in
include zero in
/-- Denotation commutes with literal relabelling even outside the image. -/
theorem positional_map (f : P ⟶ Q) (t : EntryInstitution.Table P I.context I.external) :
    positionalDen (I := I) (m := m) (t.map f) = rename f (positionalDen (I := I) t) :=
  Proofs.SSA.Isotope.Bridge.NamedFlat.Normalization.Institution.positional_map zero f t

theorem rtl_map (f : P ⟶ Q) (a : Entry.RTL P I) :
    rtlTransfer zero (a.map f) = rename f (rtlTransfer zero a) := by
  rw [rtl_positional, rtl_positional, normalize_map]
  exact positional_map zero f (normalize a).val

/-- Satisfaction of equations is equality of the actual categorical arrows. -/
theorem transfer_satisfies_iff (M : Model m P) (a b : Entry.RTL P I) :
    arrow M.instructions (normalize a).val.typed.erase = arrow M.instructions (normalize b).val.typed.erase ↔
      ∀ ρ, rtlTransfer zero a M ρ = rtlTransfer zero b M ρ := by
  rw [rtl_positional, rtl_positional]
  exact arrow_eq_iff _ _ _ _

variable (I)

/-- Transfer classes of all admitted mutable programs. -/
def transferLanguage : Language.{u, v} m I where
  programs P := Set.range (rtlTransfer (P := P) (I := I) zero)
  closed f _ hx := by obtain ⟨a, rfl⟩ := hx; exact ⟨a.map f, rtl_map zero f a⟩

/-- Classes of positional tables in the normalization image. Only
denotation of the table is used to identify programs. -/
noncomputable def positionalLanguage : Language.{u, v} m I where
  programs P := Set.range fun t : Image P I => positionalDen (I := I) (m := m) t.val
  closed f _ hx := by obtain ⟨t, rfl⟩ := hx; exact ⟨t.map f, positional_map zero f t.val⟩

variable {I}

theorem transfer_eq (P : FlatInstitution.Signature.{u, v} κ) :
    (transferLanguage I zero).programs P = (positionalLanguage I zero).programs P := by
  ext x
  exact ⟨fun ⟨a, h⟩ => ⟨normalize a, (rtl_positional zero a).symm.trans h⟩,
    fun ⟨t, h⟩ => let ⟨a, e⟩ := normalize_surjective t; ⟨a, (rtl_positional zero a).trans (e ▸ h)⟩⟩

omit [DecidableEq V] [DecidableEq K] in
theorem positionalDen_eq_iff (t u : EntryInstitution.Table P I.context I.external) :
    positionalDen (I := I) (m := m) t = positionalDen (I := I) u ↔
      ∀ M : Model m P, arrow M.instructions t.typed.erase = arrow M.instructions u.typed.erase := by
  simp only [funext_iff, positionalDen, arrow_eq_iff]

/-- A table realizes a class of the target precisely when its native arrow
agrees with that of one generated table in every compatible model. -/
theorem mem_image_iff (t : EntryInstitution.Table P I.context I.external) :
    positionalDen (I := I) t ∈ (positionalLanguage I zero).programs P ↔
      ∃ a : Entry.RTL P I, ∀ M : Model m P,
        arrow M.instructions (normalize a).val.typed.erase = arrow M.instructions t.typed.erase := by
  rw [← transfer_eq]
  simp only [transferLanguage, Set.mem_range, rtl_positional, positionalDen_eq_iff]

variable (I) (R : m (Result κ) → m (Result κ) → Prop)

/-- The transfer-to-arrow comparison over the same typed signatures.
Choose equality or a directed relation on whole monadic outcomes. -/
noncomputable def transferIso :
    ((transferLanguage.{u, v} I zero).institution R).I ≅ ((positionalLanguage I zero).institution R).I :=
  Language.comparison _ _ R (transfer_eq zero)

variable {I}

def transferClass (a : Entry.RTL P I) : (transferLanguage I zero).programs P := ⟨rtlTransfer zero a, a, rfl⟩

noncomputable def positionalClass (t : Image P I) : (positionalLanguage I zero).programs P :=
  ⟨positionalDen t.val, t, rfl⟩

/-- The forward isomorphism on representatives really is normalization. -/
theorem transferIso_apply (a b : Entry.RTL P I) :
    ((transferIso I zero R).hom.app P).sen (transferClass zero a, transferClass zero b) =
      (positionalClass zero (normalize a), positionalClass zero (normalize b)) :=
  Prod.ext (Subtype.ext (rtl_positional zero a)) (Subtype.ext (rtl_positional zero b))

/-- Any preimages determine the same inverse class. -/
theorem transferIso_inv_apply (a b : Entry.RTL P I) :
    ((transferIso I zero R).inv.app P).sen
      (positionalClass zero (normalize a), positionalClass zero (normalize b)) =
        (transferClass zero a, transferClass zero b) :=
  Prod.ext (Subtype.ext (rtl_positional zero a).symm) (Subtype.ext (rtl_positional zero b).symm)

variable (σ : Type (u + 1))

theorem rtlOp_eq (a : Entry.RTL P I) : rtlOp σ a = rtlTransfer (mayFailure σ) a :=
  funext fun _ => funext fun _ => rtlOutcomes_eq

omit [DecidableEq V] [DecidableEq K] in
theorem positionalOp_eq (t : EntryInstitution.Table P I.context I.external) :
    positionalOp (I := I) σ t = positionalDen (I := I) (m := May σ) t :=
  funext fun M => funext fun ρ => (outcomes_eq t.code.erase).trans
    (denoteAt_eq (mayFailure σ) M.compatible t.typed.erase (record_encodes I.context ρ)).symm

theorem normalize_op (a : Entry.RTL P I) :
    rtlOp σ a = positionalOp (I := I) σ (normalize a).val := by
  rw [rtlOp_eq, positionalOp_eq, rtl_positional]

variable (I)

def rtlOperational : Language.{u, v} (May σ) I where
  programs P := Set.range (rtlOp (P := P) (I := I) σ)
  closed f _ hx := by
    obtain ⟨a, rfl⟩ := hx
    exact ⟨a.map f, by rw [rtlOp_eq, rtlOp_eq, rtl_map]⟩

def positionalOperational : Language.{u, v} (May σ) I where
  programs P := Set.range fun t : Image P I => positionalOp (I := I) σ t.val
  closed f _ hx := by
    obtain ⟨t, rfl⟩ := hx
    exact ⟨t.map f, by dsimp only; rw [positionalOp_eq, positionalOp_eq]; exact positional_map (mayFailure σ) f _⟩

theorem operational_eq (P : FlatInstitution.Signature.{u, v} κ) :
    (rtlOperational I σ).programs P = (positionalOperational I σ).programs P := by
  ext x
  exact ⟨fun ⟨a, h⟩ => ⟨normalize a, (normalize_op σ a).symm.trans h⟩,
    fun ⟨t, h⟩ => let ⟨a, e⟩ := normalize_surjective t; ⟨a, (normalize_op σ a).trans (e ▸ h)⟩⟩

variable (S : May σ (Result κ) → May σ (Result κ) → Prop)

def pathIso :
    ((rtlOperational.{u, v} I σ).institution S).I ≅ ((transferLanguage I (mayFailure σ)).institution S).I :=
  Language.comparison _ _ S fun _ => congrArg Set.range (funext (rtlOp_eq σ))

noncomputable def positionalAdequacyIso :
    ((positionalOperational.{u, v} I σ).institution S).I ≅
      ((positionalLanguage I (mayFailure σ)).institution S).I :=
  Language.comparison _ _ S fun _ => congrArg Set.range (funext fun t => positionalOp_eq σ t.val)

/-- The finite operational comparison retains every final primitive state. -/
def operationalIso :
    ((rtlOperational.{u, v} I σ).institution S).I ≅ ((positionalOperational I σ).institution S).I :=
  Language.comparison _ _ S (operational_eq I σ)

/-- Normalization followed by adequacy equals adequacy followed by normalization. -/
theorem transfer_square :
    operationalIso.{u, v} I σ S ≪≫ positionalAdequacyIso I σ S =
      pathIso I σ S ≪≫ transferIso I (mayFailure σ) S := by
  rfl

variable {I}

def rtlOpClass (a : Entry.RTL P I) : (rtlOperational I σ).programs P := ⟨rtlOp σ a, a, rfl⟩

def positionalOpClass (t : Image P I) : (positionalOperational I σ).programs P :=
  ⟨positionalOp σ t.val, t, rfl⟩

theorem operationalIso_apply (a b : Entry.RTL P I) :
    ((operationalIso I σ S).hom.app P).sen (rtlOpClass σ a, rtlOpClass σ b) =
      (positionalOpClass σ (normalize a), positionalOpClass σ (normalize b)) :=
  Prod.ext (Subtype.ext (normalize_op σ a)) (Subtype.ext (normalize_op σ b))

end Silmaril.Isotope.Bridge.NamedFlat.Normalization.Institution
