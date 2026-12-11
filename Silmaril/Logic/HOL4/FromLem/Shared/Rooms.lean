module

public import Silmaril.Logic.HOL4.FromLem.Shared.History

/-! # One signature, with the common pointed parameters varying across models -/

@[expose] public section
namespace Silmaril.Logic.HOL4.FromLem.Shared
open Lem CategoryTheory
open Lem.ToHOL.Shared (Site Goal entries goalSite)
open Lem.ToHOL.Shared.Schema (width bound)
open Lem.Standard.VerifiedTargets (Imports restore includeImports restore_reduct)
open Development (linked InstallPolicy Contract)
open Development.Target (hol permitted permitted_iff)
open Institution (Room Corridor)
open Silmaril.Inst (Disc)

variable {O : TypeOps} {B : Library O} {S : Signature O}
variable {t reg w fs} (b : Elaboration.Build t reg w fs) (P : InstallPolicy) (C : Contract w.frag)

def rows : Room.{0, 0, 1} :=
  ⟨Site b, Disc.cat (linked b P C).Model, fun X i => Lem.ToHOL.family.holds X.val i.val.2.source⟩

/-- Enough fresh nullary operators for one independent vector per row. -/
def capacity : Nat := (entries b).length * width (entries b)

variable {b} (L : Scope b B S) (V : Parameters B (width (entries b)))

def instanceAt (i : Site b) : Sentence S :=
  sentence L i (V.args ∘ Fin.castLE (bound _ i))

def conclusion (q : Goal b) := instanceAt L V (goalSite b q)

/-- The input is one permitted table throughout. The models may vary
independently subject to the carrier, primitive and equation checks. -/
structure Joint where
  input : Core.Interpretation (Imports b.files.extension)
  allowed : permitted P b.files.extension C input
  native : Core.TyEnv (width (entries b)) → Model S
  fits : ∀ δ, Fits L (restore b.files.extension input) (native δ)
  parameters : ∀ δ, params (native δ).families V.args = δ

variable {P C L V} (A : Joint P C L V)

def Joint.read : (linked b P C).Model :=
  ⟨restore b.files.extension A.input, (permitted_iff _ _ _ _).mp A.allowed⟩

theorem Joint.at_iff (δ : Core.TyEnv (width (entries b))) (i : Site b) :
    (room S).Sat (.mk (A.native δ)) (instanceAt L V i) ↔ (ToHOL.Shared.Schema.row _ i).At A.read.val δ := by
  erw [ToHOL.Shared.Schema.at_iff]
  conv_rhs => rw [← A.parameters δ]
  exact agreement L _ A.read (A.fits _) i _

theorem Joint.holds_iff (i : Site b) :
    (∀ δ, (room S).Sat (.mk (A.native δ)) (instanceAt L V i)) ↔
      Lem.ToHOL.family.holds A.read.val i.val.2.source :=
  (forall_congr' fun δ => A.at_iff δ i).trans (ToHOL.Shared.Schema.all_iff _ _ _)

/-- Compare directly with the shared HOL sequent of the same typed row. -/
theorem Joint.hol_iff [DecidableEq (Core.Ref b.world.frag (width (entries b)))]
    (δ : Core.TyEnv (width (entries b))) (i : Site b) :
    (room S).Sat (.mk (A.native δ)) (instanceAt L V i) ↔
      (Institution.Metatheory.HOL.room (ToHOL.Shared.Schema.layout (entries b)).sign).Sat
        (.mk (ToHOL.Shared.Schema.project A.input δ)) (ToHOL.Shared.Schema.sequent _ i) :=
  (A.at_iff δ i).trans (ToHOL.Shared.Batch.sat_iff (ToHOL.Shared.Schema.row (entries b))
    ((ToHOL.Shared.Schema.binding (entries b)).representation A.read.val.terms δ) i).symm

variable (P C L V)

def jointRoom : Room.{0, 0, 1} :=
  ⟨Sentence S, Disc.cat (Joint P C L V), fun A p => ∀ δ, (room S).Sat (.mk (A.native δ)) p⟩

def corridor : rows b P C ⟶ jointRoom P C L V where
  sen := instanceAt L V
  mod := Disc.functor Joint.read
  sat A i := Joint.holds_iff A i

variable (sep : B.Separated) (inj : Function.Injective (fun k => (L k).key))

/-- Choose native values from a reconstruction. The signature, shapes,
templates and legal substitutions are independent of the input. -/
noncomputable def project (I : Core.Interpretation (Imports b.files.extension))
    (ok : permitted P b.files.extension C I) : Joint P C L V :=
  let X : (linked b P C).Model := ⟨_, (permitted_iff P _ C I).mp ok⟩
  let h := expand_at L X sep inj V
  ⟨I, ok, fun δ => (h δ).choose, fun δ => (h δ).choose_spec.1, fun δ => (h δ).choose_spec.2.2⟩

include sep inj in
theorem nonempty_iff : Nonempty (Joint P C L V) ↔ ∃ I, permitted P b.files.extension C I :=
  ⟨fun ⟨A⟩ => ⟨A.input, A.allowed⟩, fun ⟨I, ok⟩ => ⟨project P C L V sep inj I ok⟩⟩

include sep inj in
theorem expansive : Corridor.ModelExpansive (corridor P C L V) := by
  intro X
  exact ⟨project P C L V sep inj _ ((hol.admitted_iff P _ C _).mp X.property).2,
    Subtype.ext (restore_reduct _ X.property)⟩

end Silmaril.Logic.HOL4.FromLem.Shared
