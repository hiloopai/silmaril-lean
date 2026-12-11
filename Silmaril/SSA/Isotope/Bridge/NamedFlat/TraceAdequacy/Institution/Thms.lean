module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.TraceAdequacy.Institution.Defs

/-!
# Normalization into the positional image with ordered logs

Each program class retains its behavior in every compatible model.
The maps change its realization, act identically on models, and commute
with the flat signature maps. Comparison predicates can inspect every
logged return. The inverse works on the observational image only.
-/

@[expose] public section
namespace Silmaril.Isotope.Bridge.NamedFlat.TraceAdequacy

open CategoryTheory Silmaril.Elgot Silmaril.Semantics.NondeterministicTrace
open Normalization Normalization.Institution
open LambdaSSA.Semantics.Interaction.Typed (AtomValues typeModel)
open LambdaSSA.Semantics.Interaction.Typed.Ordered

universe u
variable {κ V K W : Type (u + 1)} [DecidableEq V] [DecidableEq K] [AtomValues κ] [Monoid W]
  {I : Entry.Interface κ V K} {P : FlatInstitution.Signature.{u, u + 1} κ}
attribute [local instance] typeModel

section General

variable {M : Type (u + 1) → Type (u + 1)} [Monad M] [Iterate M]
  [LawfulMonad M] [LawfulElgotMonad M] (E : TraceView M W) (zero : Failure M)
  (a b : Entry.RTL P I) (m : Institution.Model M P)

theorem source_adequacy (ρ : Input I) :
    sourcePaths E zero a m ρ = sourceLeast E zero a m ρ :=
  named_adequacy _ _ _ _ _ _

theorem source_read (ρ : Input I) :
    sourcePaths E zero a m ρ = E.read (rtlDen zero a m ρ) :=
  (source_adequacy E zero a m ρ).trans (namedLeast_eq _ _ _ _ _ _)

/-- Exact equality of the two native categorical arrows is equivalent
to agreement of the primitive deductions for every typed input. The
faithful observable may also include errors, logs and external states. -/
theorem arrow_eq_iff_paths :
    arrow m.instructions (normalize a).val.typed.erase = arrow m.instructions (normalize b).val.typed.erase ↔
      ∀ ρ, sourcePaths E zero a m ρ = sourcePaths E zero b m ρ := by
  simp only [source_read, E.faithful.eq_iff]
  exact satisfies_iff zero m a b

end General

variable (W)

theorem sourceOp_eq (a : Entry.RTL P I) : sourceOp W a = rtlDen (logFailure W) a :=
  funext fun m => funext fun ρ => Finite.outcomes_injective
    (congrFun (source_read (TraceView.finite W) (logFailure W) a m ρ) .unit)

omit [DecidableEq V] [DecidableEq K] in
theorem targetOp_eq (t : EntryInstitution.Table P I.context I.external) :
    targetOp (I := I) W t = positionalDen (I := I) t :=
  funext fun m => funext fun ρ => (positional_eq m.raw _ _).trans
    (denoteAt_eq (logFailure W) m.compatible t.typed.erase (record_encodes I.context ρ)).symm

theorem normalize_op (a : Entry.RTL P I) :
    sourceOp W a = targetOp (I := I) W (normalize a).val := by
  rw [sourceOp_eq, targetOp_eq, normalize_denote]

variable (I)

def sourceLanguage : Language.{u, u + 1} (Finite W) I where
  programs P := Set.range (sourceOp (P := P) (I := I) W)
  closed f _ hx := by
    obtain ⟨a, rfl⟩ := hx
    exact ⟨a.map f, by rw [sourceOp_eq, sourceOp_eq, rtlDen_map]⟩

def targetLanguage : Language.{u, u + 1} (Finite W) I where
  programs P := Set.range fun t : Image P I => targetOp (I := I) W t.val
  closed f _ hx := by
    obtain ⟨t, rfl⟩ := hx
    exact ⟨t.map f, by dsimp only; rw [targetOp_eq, targetOp_eq]; exact positional_map (logFailure W) f _⟩

variable (R : Finite W (Result κ) → Finite W (Result κ) → Prop)

def sourceIso :
    ((sourceLanguage W I).institution R).I ≅ ((rtlLanguage I (logFailure W)).institution R).I :=
  Language.comparison _ _ R fun _ => congrArg Set.range (funext (sourceOp_eq W))

noncomputable def targetIso :
    ((targetLanguage W I).institution R).I ≅ ((positionalLanguage I (logFailure W)).institution R).I :=
  Language.comparison _ _ R fun _ => congrArg Set.range (funext fun t => targetOp_eq W t.val)

/-- The operational isomorphism retains the outcome function, realized
on the target by the actual normalized positional program. -/
def operationalIso :
    ((sourceLanguage W I).institution R).I ≅ ((targetLanguage W I).institution R).I :=
  Language.comparison _ _ R fun _ => Set.ext fun _ =>
    ⟨fun ⟨a, h⟩ => ⟨normalize a, (normalize_op W a).symm.trans h⟩,
      fun ⟨t, h⟩ => let ⟨a, e⟩ := normalize_surjective t
                    ⟨a, (normalize_op W a).trans (e ▸ h)⟩⟩

def sourceClass (a : Entry.RTL P I) : (sourceLanguage W I).programs P :=
  ⟨sourceOp W a, a, rfl⟩

def targetClass (t : Image P I) : (targetLanguage W I).programs P :=
  ⟨targetOp W t.val, t, rfl⟩

theorem operationalIso_apply (a b : Entry.RTL P I) :
    ((operationalIso W I R).hom.app P).sen (sourceClass W I a, sourceClass W I b) =
      (targetClass W I (normalize a), targetClass W I (normalize b)) :=
  Prod.ext (Subtype.ext (normalize_op W a)) (Subtype.ext (normalize_op W b))

theorem operationalIso_inv_apply (a b : Entry.RTL P I) :
    ((operationalIso W I R).inv.app P).sen (targetClass W I (normalize a), targetClass W I (normalize b)) =
      (sourceClass W I a, sourceClass W I b) :=
  Prod.ext (Subtype.ext (normalize_op W a).symm) (Subtype.ext (normalize_op W b).symm)

/-- Equality of natural isomorphisms, including the inverse on classes. -/
theorem square :
    operationalIso W I R ≪≫ targetIso W I R =
      sourceIso W I R ≪≫ denotationIso I (logFailure W) R := rfl

open Silmaril.Logic.Institution (CoIns Room)

/-- Include room diagrams over the typed signature category into the
category of institutions and comorphisms. -/
def flatToCoIns (κ : Type (u + 1)) :
    (FlatInstitution.Signature.{u, u + 1} κ ⥤ Room.{u + 1, u + 1, u + 1}) ⥤
      CoIns.{u + 2, u + 1, u + 1, u + 1, u + 1} where
  obj J := ⟨_, J⟩
  map f := ⟨𝟭 _, f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem square_coIns :
    (flatToCoIns κ).mapIso (operationalIso W I R) ≪≫ (flatToCoIns κ).mapIso (targetIso W I R) =
      (flatToCoIns κ).mapIso (sourceIso W I R) ≪≫
        (flatToCoIns κ).mapIso (denotationIso I (logFailure W) R) :=
  congrArg (flatToCoIns κ).mapIso (square W I R)

/-- The stateful powerset square over the same typed signatures also
packages as inverse institution comorphisms. -/
theorem stateSquare_coIns (S : Type (u + 1)) (Q : May S (Result κ) → May S (Result κ) → Prop) :
    (flatToCoIns κ).mapIso (Normalization.Institution.operationalIso I S Q) ≪≫
        (flatToCoIns κ).mapIso (positionalAdequacyIso I S Q) =
      (flatToCoIns κ).mapIso (rtlAdequacyIso I S Q) ≪≫
        (flatToCoIns κ).mapIso (denotationIso I (mayFailure S) Q) :=
  congrArg (flatToCoIns κ).mapIso (Normalization.Institution.square I S Q)

end Silmaril.Isotope.Bridge.NamedFlat.TraceAdequacy
