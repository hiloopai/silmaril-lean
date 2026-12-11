module

public import TupleHol
public import TupleIsabelle
public import Inputbool
public import Inputbasic_classes
meta import Lean.Util.CollectAxioms

/-! # Reusable evidence for the original Tuple closure -/

@[expose] public section
namespace Silmaril.Logic.Lem.Shallow.TupleClaims.Whole
open Elaboration
noncomputable section
variable (t : Surface.Target) (ht : t = .hol ∨ t = .isabelle)
attribute [local irreducible] prepared Standard.Prepared.rules Standard.prepare

def files := cert_bool.append (cert_basic_classes.append cert_tuple)

theorem observed : evidence t ht := by
  rcases ht with rfl | rfl
  · exact tupleHol
  · exact tupleIsabelle

theorem accepted : (result t ht).toOption.isSome := accepted_of_view _ inspect (observed t ht)
def linked := files.start (prepared t ht).val (accepted t ht)

theorem replay : Standard.linkSources t _ (some Standard.fullPredicates) = .ok (linked t ht) :=
  files.start_standard_ok (plan := (prepared t ht).val) (prepared t ht).property (accepted t ht)

theorem inventory : inspect (linked t ht).development =
    (41, 38, if t == .hol then 8 else 6, expected) :=
  success_view (result t ht) inspect (observed t ht)

attribute [local irreducible] linked

theorem table : views (linked t ht).development keep = expected :=
  (curriedViews_eq _ keep).symm.trans (congrArg (fun x => x.2.2.2) (inventory t ht))

theorem lookup (k : Key) (hk : k ∈ keys) :
    proposition? (linked t ht).development k = ClaimView.lookup expected k := by
  rw [views_lookup keep (by intro q h; simp [keep, h, hk]), table]

theorem all_schemas :
    let b := (linked t ht).development
    ∀ q ∈ b.obligations, q.concrete?.isNone → q.sentence.holds ⟨b.world.types, b.world.runtime⟩ := by
  intro b q m incl
  apply views_hold (b := b) (keep := keep) _ q m (by simp [keep, incl])
  rw [show views b keep = _ from table t ht]
  simp only [expected, List.forall_mem_cons]
  exact ⟨reconstruct_holds, curryUncurry_holds, uncurryCurry_holds, by simp⟩

-- A client uses the small public table without opening the compiler.
theorem curryEquation : proposition? (linked t ht).development ["Tuple", "curry_uncurry"] =
    some curryUncurry := (lookup t ht _ (by decide +kernel)).trans (by lem_rfl)

def curryGoal := NamedObligation.ofEquation (curryEquation t ht)

theorem curryProof : (curryGoal t ht).Holds := by
  lem_apply curryUncurry_holds via curryEquation t ht

run_elab do
  for thm in [``replay, ``inventory, ``lookup, ``all_schemas, ``curryProof] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {thm}"

end
end Silmaril.Logic.Lem.Shallow.TupleClaims.Whole
