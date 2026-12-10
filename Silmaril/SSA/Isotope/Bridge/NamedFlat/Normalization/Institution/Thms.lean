module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Normalization.Institution.Transfer.Thms

/-! # Independent block and positional institutions

Mutable and lexical meanings solve the named block equations. Positional
meanings are Kleisli arrows of open Isotope regions. Normalization is
invertible on their realized observations at the common typed interface.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.Normalization.Institution

open CategoryTheory
open Silmaril.Elgot (Iterate LawfulElgotMonad)
open LambdaSSA.Semantics.Interaction.Typed (AtomValues typeModel)
open LambdaSSA.Semantics.Interaction.Typed.Ordered

universe u
variable {κ V K : Type (u + 1)} [DecidableEq V] [DecidableEq K] [AtomValues κ] {I : Entry.Interface κ V K}
  {P Q : FlatInstitution.Signature.{u, u + 1} κ} {m : Type (u + 1) → Type (u + 1)}
  [Monad m] [Iterate m] [LawfulMonad m] [LawfulElgotMonad m] (zero : Failure m)
attribute [local instance] typeModel

theorem rtlDen_eq (a : Entry.RTL P I) : rtlDen zero a = rtlTransfer zero a :=
  funext fun _ => funext fun _ => rtlBlocks_eq_run zero _ _ _

theorem namedDen_eq (a : Entry.SSA P I) : namedDen zero a = namedTransfer zero a :=
  funext fun _ => funext fun _ => namedBlocks_eq_run zero _ _ _

theorem version_denote (a : Entry.RTL P I) : rtlDen zero a = namedDen zero a.versioned := by
  rw [rtlDen_eq, namedDen_eq, rtl_named]

theorem normalize_denote (a : Entry.RTL P I) :
    rtlDen zero a = positionalDen (I := I) (normalize a).val :=
  (rtlDen_eq zero a).trans (rtl_positional zero a)

/-- Equality of the positional arrows iff equality of the observed mutable
block denotations at every typed input, in this model. -/
theorem satisfies_iff (M : Model m P) (a b : Entry.RTL P I) :
    arrow M.instructions (normalize a).val.typed.erase = arrow M.instructions (normalize b).val.typed.erase ↔
      ∀ ρ, rtlDen zero a M ρ = rtlDen zero b M ρ := by
  rw [rtlDen_eq, rtlDen_eq]
  exact transfer_satisfies_iff zero M a b

theorem rtlDen_map (f : P ⟶ Q) (a : Entry.RTL P I) :
    rtlDen zero (a.map f) = rename f (rtlDen zero a) := by
  rw [rtlDen_eq, rtlDen_eq, rtl_map]

variable (I)

def rtlLanguage : Language.{u, u + 1} m I where
  programs P := Set.range (rtlDen (S := P) (I := I) zero)
  closed f _ hx := by
    obtain ⟨a, rfl⟩ := hx
    exact ⟨a.map f, rtlDen_map zero f a⟩

/-- The middle language contains precisely the meanings of the named
tables produced on the way to the positional image. -/
def namedLanguage : Language.{u, u + 1} m I where
  programs P := Set.range fun a : Entry.RTL P I => namedDen (I := I.version) zero a.versioned
  closed f _ hx := by
    obtain ⟨a, rfl⟩ := hx
    exact ⟨a.map f, by dsimp only; rw [← version_denote, ← version_denote, rtlDen_map]⟩

theorem denotations_eq (P : FlatInstitution.Signature.{u, u + 1} κ) :
    (rtlLanguage I zero).programs P = (positionalLanguage I zero).programs P :=
  (congrArg Set.range (funext (rtlDen_eq zero))).trans (transfer_eq zero P)

variable (R : m (Result κ) → m (Result κ) → Prop)

def versionIso : ((rtlLanguage I zero).institution R).I ≅ ((namedLanguage I zero).institution R).I :=
  Language.comparison _ _ R fun _ => congrArg Set.range (funext (version_denote zero))

/-- The inverse acts on program classes and requires no fresh register supply. -/
noncomputable def denotationIso :
    ((rtlLanguage I zero).institution R).I ≅ ((positionalLanguage I zero).institution R).I :=
  Language.comparison _ _ R (denotations_eq I zero)

noncomputable def elaborationIso :
    ((namedLanguage I zero).institution R).I ≅ ((positionalLanguage I zero).institution R).I :=
  (versionIso I zero R).symm ≪≫ denotationIso I zero R

theorem via_named : versionIso I zero R ≪≫ elaborationIso I zero R = denotationIso I zero R := rfl

variable {I}

def rtlClass (a : Entry.RTL P I) : (rtlLanguage I zero).programs P := ⟨rtlDen zero a, a, rfl⟩

theorem denotationIso_apply (a b : Entry.RTL P I) :
    ((denotationIso I zero R).hom.app P).sen (rtlClass zero a, rtlClass zero b) =
      (positionalClass zero (normalize a), positionalClass zero (normalize b)) :=
  Prod.ext (Subtype.ext (normalize_denote zero a)) (Subtype.ext (normalize_denote zero b))

theorem denotationIso_inv_apply (a b : Entry.RTL P I) :
    ((denotationIso I zero R).inv.app P).sen
      (positionalClass zero (normalize a), positionalClass zero (normalize b)) =
        (rtlClass zero a, rtlClass zero b) :=
  Prod.ext (Subtype.ext (normalize_denote zero a).symm) (Subtype.ext (normalize_denote zero b).symm)

variable (I) (σ : Type (u + 1)) (S : May σ (Result κ) → May σ (Result κ) → Prop)

def rtlAdequacyIso :
    ((rtlOperational I σ).institution S).I ≅ ((rtlLanguage I (mayFailure σ)).institution S).I :=
  Language.comparison _ _ S fun _ => congrArg Set.range (funext fun a =>
    (rtlOp_eq σ a).trans (rtlDen_eq (mayFailure σ) a).symm)

/-- Either order of normalization and operational adequacy gives the same
natural isomorphism from mutable paths to the positional denotations. -/
theorem square :
    operationalIso I σ S ≪≫ positionalAdequacyIso I σ S =
      rtlAdequacyIso I σ S ≪≫ denotationIso I (mayFailure σ) S := rfl

end Silmaril.Isotope.Bridge.NamedFlat.Normalization.Institution
