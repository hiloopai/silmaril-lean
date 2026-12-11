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

def keys := booleans.map (claimKey ["Bool"]) ++ ordering.map (claimKey ["Basic_classes"]) ++
  options.map (claimKey ["Maybe"])

theorem distinct : keys.Nodup := by decide +kernel

def prefixCheck : Bool :=
  (d.development.claims.map Elaboration.Claim.key == keys) &&
  booleans.all ((Boolean.reader d).accepts (d := d) ["Bool"]) &&
  (Order.inputs? d).any (fun L => ordering.all ((Order.reader d L).accepts (d := d) ["Basic_classes"]))

def checkPart (rows : List Fields) : Bool :=
  (Options.inputs? d).any (fun L => rows.all ((Options.reader d L).accepts (d := d) ["Maybe"]))

def inspect : Bool := prefixCheck d && checkPart d options

/-- The conclusion keeps the inputs and comparison evidence available
for either deep target. It makes no truth assumption. -/
theorem observations (ok : inspect d) :
    d.development.claims.map Elaboration.Claim.key = keys ∧
    (∀ xs ∈ booleans, (Boolean.reader d).accepts (d := d) ["Bool"] xs) ∧
    (∃ L, Order.inputs? d = some L ∧ ∀ xs ∈ ordering, (Order.reader d L).accepts (d := d) ["Basic_classes"] xs) ∧
    (∃ L, Options.inputs? d = some L ∧ ∀ xs ∈ options, (Options.reader d L).accepts (d := d) ["Maybe"] xs) := by
  simpa only [inspect, prefixCheck, checkPart, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Option.any_eq_true, and_assoc] using ok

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

-- Split the conversion into smaller kernel declarations. Prove coverage
-- by equality with the complete list of kernel readbacks.
def part (n : Nat) := (options.drop (4 * n)).take 4
private def indices := [0, 1, 2, 3, 4, 5]
private theorem coverage : indices.flatMap part = options := rfl

private theorem combine (h : ∀ n ∈ indices, checkPart d (part n)) : checkPart d options := by
  have first := h 0 (by decide)
  rw [checkPart, Option.any_eq_true] at first
  obtain ⟨L, eq, _⟩ := first
  simp only [checkPart, eq, Option.any_some, List.all_eq_true] at h ⊢
  intro xs hx
  obtain ⟨n, hn, hm⟩ := List.mem_flatMap.mp (coverage.symm ▸ hx)
  exact h n hn xs hm

private theorem collect {X} (x : Option X) (f : X → Standard.Linked target ss)
    (init : x.map (fun v => prefixCheck (f v)) = some true)
    (h : ∀ n ∈ indices, x.map (fun v => checkPart (f v) (part n)) = some true) :
    x.map (fun v => inspect (f v)) = some true := by
  cases x with
  | none => cases init
  | some v =>
    simp only [Option.map_some, Option.some.injEq] at *
    exact Bool.and_eq_true_iff.mpr ⟨init, combine _ h⟩

variable (parsed : Elaboration.parseSources ss = .ok AST.inputs)

noncomputable def test (p : Standard.Linked target ss → Bool) :=
  (result target selected).toOption.map fun b => p ⟨plan target selected, AST.inputs, parsed, b⟩
noncomputable def testPart (n : Nat) := test parsed (fun d => checkPart d (part n))

private theorem firstOk : test parsed prefixCheck = some true := by lem_rfl
private theorem p0 : testPart parsed 0 = some true := by lem_rfl
private theorem p1 : testPart parsed 1 = some true := by lem_rfl
private theorem p2 : testPart parsed 2 = some true := by lem_rfl
private theorem p3 : testPart parsed 3 = some true := by lem_rfl
private theorem p4 : testPart parsed 4 = some true := by lem_rfl
private theorem p5 : testPart parsed 5 = some true := by lem_rfl

attribute [local irreducible] prepared Standard.Prepared.rules Standard.prepare

theorem compared : view parsed = some true := by
  refine collect (result target selected).toOption (fun b => ⟨plan target selected, AST.inputs, parsed, b⟩)
    (firstOk parsed) ?_
  change ∀ n ∈ indices, testPart parsed n = some true
  simp only [indices, List.forall_mem_cons]
  exact ⟨p0 parsed, p1 parsed, p2 parsed, p3 parsed, p4 parsed, p5 parsed, by simp⟩

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Paired
