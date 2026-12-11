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

end Silmaril.Logic.HOL4.FromLem.Shared
