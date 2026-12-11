module

public import Silmaril.Logic.HOL4.FromLem.Shared.Syntax
import Silmaril.Proofs.Logic.HOL4.FromLem.Shared.Ports

/-! # Interpreting a shared declaration once for all its instances -/

public section
namespace Silmaril.Logic.HOL4.FromLem.Shared
open Lem

variable {O : TypeOps} {B : Library O} {S : Signature O}
variable {t reg w fs} {b : Elaboration.Build t reg w fs} (L : Scope b B S)

theorem Port.read_subst {n s} (p : Port B S s) (N : Model S) {Δ : List (Ty O n)}
    (σ : Fin n → Ty O 0) (η : Env N.families (Δ.map (Fam.subst σ))) (τ : Fin s.arity → Ty O n) :
    HEq (((p.term τ).subst σ).denote N η) (p.read N (fun i => (τ i).subst σ)) :=
  Proofs.read N σ η p τ

/-- For an existing polymorphic link the leaf contract is exactly
the one for the original direct translation. -/
theorem ofLink_hit_iff (link : Link B b.world.frag S) (M : Core.Interpretation b.world.frag) (N : Model S)
    {n} (σ : Fin n → Ty O 0) (r : Core.Ref b.world.frag n) (h : covered b r) :
    Hit (ofLink b link) M N σ r ↔ AgreesAt link M.terms N σ r :=
  ⟨fun ⟨_, ok⟩ => ok, fun ok => ⟨h, ok⟩⟩

/-- A single interpretation works at every substitution of every used
scheme. A supplied external signature needs an injective scope here. -/
theorem realize (M : Core.Interpretation b.world.frag) {H : Families O}
    (std : @Standard _ M.types B H) (inj : Function.Injective (fun k => (L k).key)) :
    ∃ N : Model S, N.families = H ∧ Represents L M N :=
  Proofs.realize std L inj M.terms

variable (b) [DecidableEq (Seen b)]

/-- All numbered keys are already distinct and outside the reserved theories. -/
theorem names_key (i : Fin (slots b).length) :
    (names b).key i = ⟨"LemGenerated", "lem_decl" ++ toString i.val⟩ :=
  Proofs.names_key b i

variable (lib : Library O)

private def useTable (xs : List (Seen b)) (h : xs = slots b) : Scope b lib (signature b lib) := fun k =>
  ⟨⟨"LemGenerated", "lem_decl" ++ toString (xs.idxOf k)⟩, shape lib k.val.1, by
    erw [h, ← names_key b (index b k)]
    exact (allocate b lib k).declared⟩

/-- Capture the deduplicated table once for a batch. The equality
transports all declaration and model laws of the original allocation. -/
def prepare : {L : Scope b lib (signature b lib) // L = allocate b lib} :=
  ⟨useTable b lib (slots b) rfl, by
    funext k
    unfold useTable allocate
    simp only [names_key, index]⟩

/-- The entire ordered compilation agrees, including both labels and typed bodies. -/
theorem compile_prepare : compile (prepare b lib).val = compile (allocate b lib) :=
  congrArg compile (prepare b lib).property

end Silmaril.Logic.HOL4.FromLem.Shared
