module

public import Hol
public import Isabelle
public import Inputbool
public import Inputbasic_classes
public import Inputfunction
public import Inputmaybe
meta import Lean.Util.CollectAxioms

/-! # Truth of the polymorphic obligations of the original Maybe closure -/

@[expose] public section
namespace Silmaril.Logic.Lem.Shallow.MaybeClaims.Whole
open Core Elaboration
noncomputable section
variable (t : Surface.Target) (ht : t = .hol ∨ t = .isabelle)
attribute [local irreducible] prepared Standard.Prepared.rules Standard.prepare

def files := cert_bool.append (cert_basic_classes.append (cert_function.append cert_maybe))

theorem observed : evidence t ht := by
  rcases ht with rfl | rfl
  · exact hol
  · exact isabelle

theorem accepted : (result t ht).toOption.isSome := accepted_of_view (result t ht) inspect (observed t ht)
def linked := files.start (plan t ht) (accepted t ht)

theorem replay : Standard.linkSources t _ (some Standard.fullPredicates) = .ok (linked t ht) :=
  files.start_standard_ok (plan := plan t ht) (prepared t ht).property (accepted t ht)

theorem inventory : inspect (linked t ht).development =
    (58, 54, if t == .hol then 11 else 10, expected t ht) :=
  success_view (result t ht) inspect (observed t ht)

attribute [local irreducible] linked

theorem table : views (linked t ht).development keep = expected t ht :=
  congrArg (fun x => x.2.2.2) (inventory t ht)

theorem lookup (k : Key) (hk : k ∈ keys) :
    proposition? (linked t ht).development k = ClaimView.lookup (expected t ht) k := by
  rw [views_lookup keep (by intro q h; simp [keep, h, hk]), table]

private theorem proved : ∀ x ∈ expected t ht, x.statement := by
  simp only [expected, List.forall_mem_cons]
  exact ⟨tag_holds _ _, from_holds _ _, laws_hold _ _ _ _, laws_hold _ _ _ _, by simp⟩

/-- No obligation without a concrete observation is omitted. -/
theorem all_schemas :
    let b := (linked t ht).development
    ∀ q ∈ b.obligations, q.concrete?.isNone → q.sentence.holds ⟨b.world.types, b.world.runtime⟩ := by
  intro b q m incl
  apply views_hold (b := b) (keep := keep) _ q m (by simp [keep, incl])
  rw [show views b keep = _ from table t ht]; exact proved t ht

/-- Independent of the enumeration proof, recover a named goal with its
lookup certificate for any of the four keys. -/
def goal (k : Key) (hk : k ∈ keys) : NamedObligation (linked t ht).development k :=
  namedObligation _ k (by
    have m : k ∈ (expected t ht).map ClaimView.key := hk
    obtain ⟨x, hx, e⟩ := List.mem_map.mp m
    have hit : ((expected t ht).find? fun a => a.key == k).isSome :=
      List.find?_isSome.mpr ⟨x, hx, by simp [e]⟩
    have h := congrArg Option.isSome (lookup t ht k hk)
    simpa [proposition?, ClaimView.lookup, hit] using h)

theorem named (k : Key) (hk : k ∈ keys) : (goal t ht k hk).Holds := by
  let q := goal t ht k hk
  apply views_hold (keep := keep) _ q.claim (List.mem_of_find?_eq_some q.found)
    (by simp [keep, q.key_eq, hk])
  rw [table]; exact proved t ht

open Development in
theorem hol4_valid (k : Key) (hk : k ∈ keys) (V : HOL4.FromLem.Family.Supply) :
    ((hol4 V).I.obj (adapted (linked .hol (.inl rfl)).development)).Entails ∅
      (HOL4.FromLem.Family.sentence V (goal .hol (.inl rfl) k hk).claim.sentence) :=
  (obligation_target_iff _ ((toHOL4 V).ρ.app _) (hol4_expansive V _)).mp
    (named .hol (.inl rfl) k hk)

open Development in
theorem isabelle_valid (k : Key) (hk : k ∈ keys) :
    (Development.isabelle.I.obj (adapted (linked .isabelle (.inr rfl)).development)).Entails ∅
      (ToIsabelle.translate (goal .isabelle (.inr rfl) k hk).claim.sentence) :=
  (obligation_target_iff _ (toIsabelle.ρ.app _) (isabelle_expansive _)).mp
    (named .isabelle (.inr rfl) k hk)

run_elab do
  for thm in [``replay, ``inventory, ``lookup, ``all_schemas, ``named, ``hol4_valid, ``isabelle_valid] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {thm}"

end
end Silmaril.Logic.Lem.Shallow.MaybeClaims.Whole
