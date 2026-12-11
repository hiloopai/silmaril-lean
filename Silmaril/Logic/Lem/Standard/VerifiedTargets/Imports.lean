module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Sites
public import Silmaril.Logic.Lem.Development.Continuation.Standard
public import Silmaril.Logic.HOL4.FromLem.Mapping.Thms

/-! # Checking a qualified HOL4 use against a linked public value -/

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets

open Core (TypeModel Ty TyEnv)
open Elaboration (World Sources Key Build)
open HOL4.FromLem

variable {t : Surface.Target} {ss more : Sources} {k : Key}

/-- A continuation can retain further keys. It cannot forget an earlier
foreign obligation or resolve its subject in a different scope. -/
theorem retain_after {a : Linked t ss} {b : Linked t (ss ++ more)} (ok : linkAfter a more = .ok b)
    (h : retainSites a.foreignSites k = true) : retainSites b.foreignSites k = true := by
  obtain ⟨j, hj, key⟩ := (retainSites_iff _ _).mp h
  exact (retainSites_iff _ _).mpr ⟨j, (Development.standard_foreignSites ok).subset hj, key⟩

variable {O : HOL4.TypeOps} {B : HOL4.FromLem.Library O} {S : HOL4.Signature O}
  {plan : Mapping.Plan} {s : Core.Scheme} {n : Nat}

private theorem at_heq (w : World) {D : TypeModel} (eq : w.types = D)
    {c c' : w.frag.Const s} (e : c = c') (δ : TyEnv s.arity) :
    HEq (w.runtime s c δ) (w.runtimeAt eq s c' δ) := by
  cases e; cases eq; rfl

/-- Read the designated runtime in the final frame, even if the
prepared and final carrier tables are only propositionally equal. -/
theorem import_value {reg w fs} {b : Build t reg w fs} (x : Shallow.Value b k s) (δ : TyEnv s.arity) :
    HEq (b.world.runtime s x.symbol δ) (x.apply δ) :=
  at_heq b.world b.files.extension.types_eq rfl δ

/-- Discharge a leaf of `Mapping.onUses_iff` using the public source
value at the *composed* type arguments. The printed name is irrelevant. -/
theorem hol4_import_iff {reg w fs} {b : Build .hol reg w fs} (x : Shallow.Value b k s)
    (r : Mapping.Visible plan b.world B S s) (eq : r.route.source = x.key)
    (args : Fin s.arity → Ty n) (N : HOL4.Model S) (σ : Fin n → HOL4.Ty O 0) :
    letI := b.world.types
    let τ := fun i => (HOL4.FromLem.ty B (args i)).subst σ
    AgreesAt (Mapping.link plan b.world B S) (b.world.runtime.reduct (Mapping.forget plan b.world B S))
      N σ ⟨s, r, args⟩ ↔ HEq (N.value _ _ r.declared τ) (x.apply (params N.families τ)) := by
  intro τ
  have sym := eq_of_heq (Sigma.mk.inj (Option.some.inj (r.resolved.symm.trans (eq ▸ x.found)))).2
  have h := at_heq b.world b.files.extension.types_eq sym (params N.families τ)
  exact ⟨fun ok => ok.trans h, fun op => op.trans h.symm⟩

/-- A theorem about an earlier public value suffices even if the new
lookup uses an alias. Both keys, the scheme and the instance must match. -/
theorem hol4_after_iff {a : Linked .hol ss} {b : Linked .hol (ss ++ more)} (ok : linkAfter a more = .ok b)
    {k' : Key} (x : Shallow.Value a.development k s) (y : Shallow.Value b.development k' s)
    (same : x.key = y.key) (r : Mapping.Visible plan b.development.world B S s) (eq : r.route.source = y.key)
    (args : Fin s.arity → Ty n) (N : HOL4.Model S) (σ : Fin n → HOL4.Ty O 0) :
    let w := b.development.world
    letI := w.types
    let τ := fun i => (HOL4.FromLem.ty B (args i)).subst σ
    AgreesAt (Mapping.link plan w B S) (w.runtime.reduct (Mapping.forget plan w B S))
      N σ ⟨s, r, args⟩ ↔ HEq (N.value _ _ r.declared τ) (x.apply (params N.families τ)) := by
  intro w τ
  have h := (heq_of_eq (Development.standard_value_eq ok x y same (params N.families τ))).trans (cast_heq _ _)
  exact (hol4_import_iff y r eq args N σ).trans ⟨fun op => op.trans h.symm, fun op => op.trans h⟩

end Silmaril.Logic.Lem.Standard.VerifiedTargets
