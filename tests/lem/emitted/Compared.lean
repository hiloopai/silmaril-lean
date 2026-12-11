module

public import NativeValues
public import Whole
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Operations.Batch
import all Silmaril.Logic.Lem.Shallow.Standard
import all Init.Data.String.Modify

/-! # Compare the native propositions with the four-file Standard link -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Paired
open Shallow NativeFields MaybeClaims.Whole
variable {ss : Elaboration.Sources} (d : Standard.Linked target ss)
set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000
set_option Elab.async false

def keys := booleans.map (claimKey ["Bool"]) ++ ordering.map (claimKey ["Basic_classes"]) ++
  options.map (claimKey ["Maybe"])

theorem distinct : keys.Nodup := by decide +kernel

def inspect : Bool :=
  (d.development.claims.map Elaboration.Claim.key == keys) &&
  booleans.all ((Boolean.reader d).accepts (d := d) ["Bool"]) &&
  (Order.inputs? d).any (fun L => ordering.all ((Order.reader d L).accepts (d := d) ["Basic_classes"])) &&
  (Options.inputs? d).any (fun L => options.all ((Options.reader d L).accepts (d := d) ["Maybe"]))

/-- The conclusion keeps the inputs and comparison evidence available
for either deep target. It makes no truth assumption. -/
theorem observations (ok : inspect d) :
    d.development.claims.map Elaboration.Claim.key = keys ∧
    (∀ xs ∈ booleans, (Boolean.reader d).accepts (d := d) ["Bool"] xs) ∧
    (∃ L, Order.inputs? d = some L ∧ ∀ xs ∈ ordering, (Order.reader d L).accepts (d := d) ["Basic_classes"] xs) ∧
    (∃ L, Options.inputs? d = some L ∧ ∀ xs ∈ options, (Options.reader d L).accepts (d := d) ["Maybe"] xs) := by
  simpa only [inspect, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Option.any_eq_true, and_assoc] using ok

theorem ground (ok : inspect d) : ∀ c ∈ d.development.claims, c.run = true := by
  obtain ⟨names, hb, ⟨o, _, ho⟩, ⟨p, _, hp⟩⟩ := observations d ok
  apply claims_hold _ names distinct
  intro k hk
  simp only [keys, List.mem_append, List.mem_map] at hk
  rcases hk with (⟨xs, h, rfl⟩ | ⟨xs, h, rfl⟩) | ⟨xs, h, rfl⟩
  · obtain ⟨q, hq⟩ := ClaimTable.accepts_observation _ (hb xs h)
    exact ⟨q, Boolean.checked_claim d q h hq⟩
  · obtain ⟨q, hq⟩ := ClaimTable.accepts_observation _ (ho xs h)
    exact ⟨q, Order.checked_claim d q o h hq⟩
  · obtain ⟨q, hq⟩ := ClaimTable.accepts_observation _ (hp xs h)
    exact ⟨q, Options.checked_claim d q p h hq⟩

theorem selected : target = .hol ∨ target = .isabelle := by simp [target]

noncomputable def view (parsed : Elaboration.parseSources ss = .ok AST.inputs) :=
  (result target selected).toOption.map fun b => inspect ⟨plan target selected, AST.inputs, parsed, b⟩

theorem compared (parsed : Elaboration.parseSources ss = .ok AST.inputs) : view parsed = some true :=
  by lem_rfl

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Paired
