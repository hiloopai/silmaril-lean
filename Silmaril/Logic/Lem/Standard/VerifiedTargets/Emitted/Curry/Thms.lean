module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Curry.HOL4
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Curry.Isabelle

/-! # Composing the two defining equations in both targets -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Curry

open HOL4.FromLem Basic.Lowering
attribute [local irreducible] project holCurry holTest holClaim

variable {O : HOL4.TypeOps} (B : HOL4.FromLem.Library O) {S : HOL4.Signature O}
  (dp : S.lookup (Basic.Product.comma (O := O)).key = some (Basic.Product.mkScheme B))
  (dc : S.lookup route.target = some (curryScheme B))
  (dt : S.lookup clientRoute.target = some (testScheme B))

noncomputable def curryEquation : HOL4.Sentence S :=
  Checked.mixedEquation (xs := (curryFields false).drop 4) (libraryUse B dc) (holCurry B dp)

noncomputable def testEquation : HOL4.Sentence S :=
  Checked.mixedEquation (xs := (testFields false).drop 4) (clientUse B dt) (holTest B dp dc)

variable (N : HOL4.Model S) (std : @HOL4.FromLem.Standard _ (world false).types B N.families)
  (pair : ∀ x y, HEq (N.value _ _ dp (fun _ => .bool) x y) (x, y))

include pair in
private theorem tuple_ok : Required N Fin.elim0 (mkPair B dp) :=
  ⟨(world false).dataLaw (by rw [(build false).files.extension.rules_eq]; rfl), pair⟩

include pair std in
theorem library_iff : (curryEquation B dp dc).closed N = true ↔ Required N Fin.elim0 (libraryRef B dc) :=
  Checked.mixed_local_iff (Development.adaptedModel (build false)).property std (libraryUse B dc)
    (keys false).1.symm (xs := (curryFields false).drop 4) (holCurry B dp)
    ((Mapping.onUses_iff _ _).mpr (by rw [curry_uses, List.forall_mem_singleton]; exact tuple_ok B dp N pair))

include pair std in
private theorem test_ok (lib : (curryEquation B dp dc).closed N = true) :
    OnUses (Required N Fin.elim0) (holTest B dp dc).term := by
  rw [Mapping.onUses_iff, test_uses, List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_singleton]
  exact ⟨(library_iff B dp dc N std pair).mp lib, eq_law false, tuple_ok B dp N pair⟩

include pair std in
theorem client_iff (lib : (curryEquation B dp dc).closed N = true) :
    (testEquation B dp dc dt).closed N = true ↔ Required N Fin.elim0 (clientRef B dt) :=
  Checked.mixed_local_iff (Development.adaptedModel (build false)).property std (clientUse B dt)
    (keys false).2.1.symm (xs := (testFields false).drop 4) (holTest B dp dc) (test_ok B dp dc N std pair lib)

include pair std in
/-- The assertion depends on matches, which depends on the separately
emitted instance of curry and the two primitive kernel operations. -/
theorem hol4_claim (lib : (curryEquation B dp dc).closed N = true)
    (client : (testEquation B dp dc dt).closed N = true) :
    (Basic.Lowering.closed (holClaim B dt).mixed).closed N = true := by
  have ok := (client_iff B dp dc dt N std pair lib).mp client
  exact (eq_of_heq ((holClaim B dt).hol4_mixed (Development.adaptedModel (build false)).property std
    ((Mapping.onUses_iff _ _).mpr (by rw [claim_uses, List.forall_mem_singleton]; exact ok)))).trans (holds false)

/-- The two actual equations and the coordinate law are jointly realizable. -/
theorem hol4_model (sep : B.Separated) :
    ∃ N : HOL4.Model S, @HOL4.FromLem.Standard _ (world false).types B N.families ∧
      (∀ x y, HEq (N.value _ _ dp (fun _ => .bool) x y) (x, y)) ∧
      (curryEquation B dp dc).closed N = true ∧ (testEquation B dp dc dt).closed N = true := by
  obtain ⟨N, std, ok⟩ := mixed_model (S := S) plan (world false) sep
    (by rw [(build false).files.extension.rules_eq]; rfl) (eq_law false)
  have pair := (ok Fin.elim0 (mkPair B dp)).2
  have lib := (library_iff B dp dc N std pair).mpr (ok _ _)
  exact ⟨N, std, pair, lib, (client_iff B dp dc dt N std pair lib).mpr (ok _ _)⟩

/-- The hypotheses on qualified declarations need only the product
signature and two fresh constants. -/
def signature : HOL4.Signature O :=
  let f : HOL4.FreshName (Basic.Product.sig B) := ⟨route.target, by decide, rfl⟩
  let g : HOL4.FreshName (f.declare (curryScheme B)) := ⟨clientRoute.target, by decide, rfl⟩
  g.declare (testScheme B)

theorem hol4_witness :
    ∃ V : Family.Vocabulary 0, ∃ N : HOL4.Model (signature V.lib),
      (curryEquation V.lib rfl rfl).closed N = true ∧ (testEquation V.lib rfl rfl rfl).closed N = true ∧
      (Basic.Lowering.closed (holClaim V.lib rfl).mixed).closed N = true := by
  obtain ⟨V⟩ := Family.vocabulary_exists 0
  obtain ⟨N, std, pair, lib, client⟩ := hol4_model (S := signature V.lib) V.lib rfl rfl rfl V.separated
  exact ⟨V, N, lib, client, hol4_claim _ _ _ _ N std pair lib client⟩

open Lem.ToIsabelle.Basic
attribute [local irreducible] equality claimCert
variable (K : @Core.Model (world true).types (world true).frag)

theorem isabelle_claim (pair : agrees K (pairRef true)) (lib : libraryLaw K) (client : clientLaw K) :
    let x := (claimCert true).term
    Isabelle.Pure.Valid (Isabelle.HOL.expand ((binding x).model K Fin.elim0))
      (Inline.sentence (world true).symbolEq equality.val bits x) := by
  have ok : ∀ r ∈ (binding (claimCert true).term).refs, agrees K r :=
    claim_slots.symm ▸ List.forall_mem_singleton.mpr ((client_slot_iff K pair lib).mp client)
  exact ((claimCert true).isabelle_inline_claim (Development.adaptedModel (build true)).property equality
    (Isabelle.HOL.model _) (transferSlots ((binding _).representation K Fin.elim0) ok)).mpr (holds true)

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Curry
