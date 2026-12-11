module
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Sums.Polymorphic.Defs
import Silmaril.Proofs.Logic.Lem.Standard.VerifiedTargets.Emitted.Sums.Polymorphic

/-! # Determine the whole saved comparator from either installed presentation -/

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Sums.Polymorphic
open Core
variable {w : Elaboration.World} (L : Inputs w) (z : Saved L) (ok : w.rules.isSome)
  (K : @Model w.types fragment) (isa : Bool)

theorem logical (op : Principal w) {n d} {Γ : Ctx n d} (δ : TyEnv n) (p : Quantified.Law fragment Γ) :
    letI := w.types
    p.logical operators (model L op) δ :=
  Proofs.logical L op δ p

/-- The instantiated type recovers even the unused parameter of an injection. -/
theorem typed_key_injective {n} :
    Function.Injective (fun r : Ref fragment n => (name isa r.sym, r.type)) :=
  Proofs.typed_key_injective isa

include ok in
theorem assignment_iff (δ : TyEnv 4) (h : Initial L (installed isa) K δ) :
    letI := w.types
    (∀ p ∈ installed isa, (p.term operators).value K δ = true) ↔ K _ .cmp δ = w.runtime _ z.sym δ :=
  Proofs.assignment_iff L δ K isa ok z h

include ok in
theorem principal_iff (h : ∀ δ, Initial L (installed isa) K δ) :
    (∀ p ∈ installed isa, (sentence p).holds ⟨w.types, K⟩) ↔ K _ .cmp = w.runtime _ z.sym :=
  Proofs.principal_iff L K isa ok z h

include ok in
/-- One Core interpretation per link for both presentations at every assignment. -/
theorem simultaneous : ∀ b p, p ∈ installed b → (sentence p).holds (interpretation L z) :=
  fun b => (principal_iff L z ok _ b (fun _ _ _ _ _ _ => rfl)).mpr rfl

include ok in
theorem specializes (h : ∀ δ, Initial L (installed isa) K δ)
    (sat : ∀ p ∈ installed isa, (sentence p).holds ⟨w.types, K⟩) {n} (σ : Fin 4 → Ty n) (δ : TyEnv n) :
    letI := w.types
    Ref.eval K δ ⟨sig, .cmp, σ⟩ = Ref.eval w.runtime δ ⟨sig, z.sym, σ⟩ :=
  congrArg (cast _) (congrFun ((principal_iff L z ok K isa h).mp sat) _)

open HOL4.FromLem in
include ok in
theorem hol4_iff (V : Family.Supply) (h : ∀ δ, Initial L (installed false) K δ) :
    (∀ p ∈ installed false, Family.family.holds ⟨w.types, K⟩ (Family.sentence V (sentence p))) ↔
      K _ .cmp = w.runtime _ z.sym := by
  simp only [Family.sat_iff]
  exact principal_iff L z ok K false h

include ok in
theorem isabelle_iff (h : ∀ δ, Initial L (installed true) K δ) :
    (∀ p ∈ installed true, (ToIsabelle.translate (sentence p)).holds (ToIsabelle.expand ⟨w.types, K⟩)) ↔
      K _ .cmp = w.runtime _ z.sym := by
  simp only [ToIsabelle.satisfaction, ToIsabelle.restrict_expand]
  exact principal_iff L z ok K true h

theorem read_exported (isa) (p : Law) (mem : p ∈ exported isa) :
    readLaw isa p (fields isa p) = some (p.term operators) :=
  Proofs.read_exported isa p mem

theorem read_law_iff (p : Law) (mem : p ∈ exported isa) (xs : Fields) :
    readLaw isa p xs = some (p.term operators) ↔ fields isa p = xs :=
  ⟨fun h => (Quantified.read_exact h).1, fun e => e ▸ read_exported isa p mem⟩

theorem decode_map (ps : List Law) (mem : ps ⊆ exported isa) :
    decode isa ps (ps.map (fields isa)) = some (ps.map (·.term operators)) :=
  Proofs.decode_map isa ps mem

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Sums.Polymorphic
