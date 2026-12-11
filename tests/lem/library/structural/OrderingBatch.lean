module

public import OrderingRows
public import OrderingNative
public import OrderingConsumers
import all Silmaril.Logic.Lem.Shallow.Standard
import all Init.Data.String.Modify
meta import Lean.Util.CollectAxioms

/-! # Both sides of the installed equations and all original consumer propositions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.OrderingClient.Native
open Core OrderingInput
open scoped Shallow
set_option maxRecDepth 131072
set_option maxHeartbeats 12000000

def isa := target == .isabelle
def I := imports isa root
theorem equations_read : equationsInput.mapM (Branch.read? I isa) = some rows := by lem_rfl
theorem claims_read : fields.mapM (fun xs => read I (xs.take 4) .bool xs) = some (consumers bad) := by lem_rfl

def installed := (equationsInput.mapM (Branch.read? I isa)).get (by rw [equations_read]; rfl)
theorem installed_eq : installed = rows := Option.some.inj ((Option.some_get _).trans equations_read)

def terms := (fields.mapM (fun xs => read I (xs.take 4) .bool xs)).get (by rw [claims_read]; rfl)
theorem terms_eq : terms = consumers bad := Option.some.inj ((Option.some_get _).trans claims_read)

attribute [local irreducible] linked client installed terms
abbrev D := linked.development.world.types
def M : @Model D F := model client

theorem specification : Branch.Specifies I M base installed :=
  installed_eq.symm ▸ specifies client isa rules

theorem coverage : terms.flatMap Lem.ToHOL.refs ⊆ I.instances := by
  rw [terms_eq]; exact Equation.covers_subset (eq := Ground.symbolEq) (by lem_rfl)

def locals := installed.flatMap Branch.domains ++ terms.flatMap Lem.ToHOL.domains

theorem domains : installed.flatMap Branch.domains ⊆ locals := List.subset_append_left ..
def verdict (v : Closed F .bool) := @Term.value _ D _ _ M v Fin.elim0

theorem source_values : terms.map verdict = linked.development.claims.map (·.run) := by
  rw [terms_eq, calls]; exact consumer_values client bad

theorem signs : terms.map verdict = expected bad := source_values.trans results

/-- Changing the tag in the mixed row stays well typed but changes the equation. -/
private theorem inverted :
    (equationsInput[2]?.bind fun (l, r) =>
      (Branch.read? I isa (l, r.set (r.length - 2) (if isa then "ordering.GT" else "GREATER"))).map
        fun b => some (Branch.fields I isa b) == equationsInput[2]?) = some false := by lem_rfl

private theorem foreign :
    (equationsInput.head?.bind fun (l, r) =>
      Branch.read? I isa (l.set (l.idxOf "const" + 1) "Other", r)) = none := by lem_rfl

run_elab do
  for thm in [``specification, ``coverage, ``source_values, ``signs, ``matched, ``inverted, ``foreign] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {thm}"

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.OrderingClient.Native
