module

public import Silmaril.Logic.Inst.Satisfiability.Thms
public import Silmaril.Logic.Institution.Defs
public import Silmaril.Logic.Checker.Defs
public import Silmaril.Logic.Reduction.Defs

@[expose] public section

/-! The semantics of assumptions and goals come from the existing institution.
A presentation fixes the background; a logical system can be supplied separately
when a result needs derivability. -/

namespace Silmaril.Logic.Institution

open CategoryTheory

universe u v w m₁ m₂ p e

namespace Room

variable {R : Room.{w, m₁, m₂}}

/-- A checked SAT or UNSAT answer. `none` represents unknown. -/
abbrev CertifiedResult (R : Room.{w, m₁, m₂}) (Γ : Set R.Sen) := Option (R.Certificate Γ)

/-- Check a refutation against its concrete input problem, with semantics given
by the sentences of that input. -/
def checkUnsat {Problem : Type p} {Evidence : Problem → Type e}
    (sentences : Problem → Set R.Sen)
    (checker : SoundChecker (fun q => R.Unsatisfiable (sentences q)) Evidence)
    (q : Problem) (proof : Evidence q) : R.CertifiedResult (sentences q) :=
  (checker.certify q proof).map fun h => .unsat h.down

/-- Check evidence that a particular model satisfies every assumption. -/
def checkModel {Evidence : R.Mod → Type e} (Γ : Set R.Sen)
    (checker : SoundChecker (fun M : R.Mod => M ∈ R.modelsOf Γ) Evidence)
    (M : R.Mod) (evidence : Evidence M) : R.CertifiedResult Γ :=
  (checker.certify M evidence).map fun h => .sat M h.down

end Room

namespace Presentation

variable {Sign : Type u} [Category.{v} Sign] {I : Sign ⥤ Room.{w, m₁, m₂}}

/-- Validity of a goal under the background axioms and local assumptions. A
closed `Theory` can supply its underlying presentation. -/
def Entails (P : Presentation I) (Γ : Set (I.obj P.sig).Sen) (φ : (I.obj P.sig).Sen) : Prop :=
  (I.obj P.sig).Entails (P.axioms ∪ Γ) φ

/-- Refutation of the background axioms together with the local assumptions. -/
def Unsatisfiable (P : Presentation I) (Γ : Set (I.obj P.sig).Sen) : Prop :=
  (I.obj P.sig).Unsatisfiable (P.axioms ∪ Γ)

end Presentation

namespace Metatheory.LogicalSystem

/-- Derivability over a presentation, using a chosen logical system for its
institution. -/
def DerivesOver {Sign : Type u} [Category.{v} Sign] (L : LogicalSystem.{u, v, w, m₁, m₂} Sign)
    (P : Presentation L.I) (Γ : Set (L.I.obj P.sig).Sen) (φ : (L.I.obj P.sig).Sen) : Prop :=
  L.Derives P.sig (P.axioms ∪ Γ) φ

end Metatheory.LogicalSystem

namespace Corridor

variable {R₁ R₂ : Room.{w, m₁, m₂}} (c : R₁ ⟶ R₂)

/-- A target model satisfies the translated assumptions exactly when its reduct
satisfies the source assumptions. -/
theorem modelsOf_map_iff {Γ : Set R₁.Sen} (N : R₂.Mod) :
    N ∈ R₂.modelsOf (c.sen '' Γ) ↔ c.mod.obj N ∈ R₁.modelsOf Γ := by
  change N ∈ R₂.modelsOf (c.sen '' Γ) ↔ N ∈ c.mod.obj ⁻¹' R₁.modelsOf Γ
  rw [c.preimage_modelsOf]

/-- Reduce a certified target model to an actual model of the source assumptions. -/
def reductModel {Γ : Set R₁.Sen} (N : ↥(R₂.modelsOf (c.sen '' Γ))) : ↥(R₁.modelsOf Γ) :=
  ⟨c.mod.obj N.val, (c.modelsOf_map_iff N.val).mp N.property⟩

/-- Reduce refutation to the translated sentence set. Elementary expansivity
supplies the direction from target UNSAT to source UNSAT. -/
def unsatReduction (expansive : c.ElemExpansive) :
    SoundReduction R₁.Unsatisfiable R₂.Unsatisfiable :=
  SoundReduction.ofFunction (fun Γ => c.sen '' Γ)
    (fun Γ => (c.unsatisfiable_map_iff_of_elemExpansive expansive Γ).mpr)

end Corridor

end Silmaril.Logic.Institution
