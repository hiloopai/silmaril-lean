module

public import Silmaril.Machine.DriverBag.Thms
public import Mathlib.Order.Sublattice

/-! One-pass linking and selective substitution for typed driver bags. -/

@[expose] public section

namespace Silmaril.Machine.DriverBag

open Silmaril.Semantics.TrackA.Interaction (Signature)

variable {Exports Actions Residual : Signature.{0, 0}} {Group World Event Private A B : Type}

/-- The left injection names a linked action and the right injection a residual import.
Each injection retains the original response family. -/
@[reducible] def LinkedImports (actions residual : Signature.{0, 0}) : Signature.{0, 0} where
  Request := actions.Request ⊕ residual.Request
  Response := Sum.elim actions.Response residual.Response

/-- A fixed linked installation with candidate implementations. Group identities are
assigned to typed action requests, so selection also covers occurrences behind replies.
A provider's persistent resources can be carried in the shared world. -/
structure ActionProvider (Actions Residual : Signature.{0, 0}) (Group World Event : Type) where
  actions : Behavior Actions World Event
  residual : Behavior Residual World Event
  group : Actions.Request → Group
  prerequisite : Group → Group → Prop
  body : (q : Actions.Request) → Program Residual (Actions.Response q)

namespace ActionProvider

variable (provider : ActionProvider Actions Residual Group World Event)

/-- Link the action imports to the supplied action interpretation, keeping residual
imports routed to their own environment. The event batches are used verbatim. -/
def link : Behavior (LinkedImports Actions Residual) World Event where
  returns
    | .inl q => provider.actions.returns q
    | .inr q => provider.residual.returns q
  total
    | .inl q => provider.actions.total q
    | .inr q => provider.residual.total q
  hasReturn {q s} h := by
    cases q
    · exact provider.actions.hasReturn h
    · exact provider.residual.hasReturn h

/-- Exact agreement at every request in a group. Trace equality keeps all
observed effects, and the separate totality test checks progress. An administrative
boundary is absent from these observations; an observed action event must match. -/
structure Certified (g : Group) : Prop where
  returns : ∀ (q : Actions.Request), provider.group q = g → ∀ w log reply final,
    (provider.body q).Runs provider.residual w log reply final ↔
      provider.actions.returns q w log reply final
  total : ∀ (q : Actions.Request), provider.group q = g → ∀ w,
    (provider.body q).Total provider.residual w ↔ provider.actions.total q w

/-- Plans select only certified groups and include each selected group's
prerequisites. The orientation is `prerequisite selected required`. -/
def plans : Sublattice (Set Group) where
  carrier := {groups | (∀ g ∈ groups, provider.Certified g) ∧
    ∀ g ∈ groups, ∀ required, provider.prerequisite g required → required ∈ groups}
  supClosed' := by
    intro left hl right hr
    exact ⟨fun g h => h.elim (hl.1 g) (hr.1 g), fun g h required dep =>
      h.elim (fun h => Or.inl (hl.2 g h required dep)) (fun h => Or.inr (hr.2 g h required dep))⟩
  infClosed' := by
    intro left hl right hr
    exact ⟨fun g h => hl.1 g h.1, fun g h required dep =>
      ⟨hl.2 g h.1 required dep, hr.2 g h.2 required dep⟩⟩

/-- The lattice order is inclusion of selected groups, with the provider, its
observation model and the prerequisite relation fixed. -/
abbrev Plan := ↥provider.plans

end ActionProvider

namespace Program

/-- Insert residual provider code into the combined signature, passing each
reachable result to the caller's continuation. -/
def spliceResidual (p : Program Residual A) (next : A → Program (LinkedImports Actions Residual) B) :
    Program (LinkedImports Actions Residual) B :=
  match p with
  | .ret a => next a
  | .call q k => .call (.inr q) fun reply => (k reply).spliceResidual next
termination_by structural p

end Program

namespace ActionProvider

variable (provider : ActionProvider Actions Residual Group World Event)

/-- Substitute in the original driver's continuations only. Inserted code can
invoke residual imports and has no access to the linked action names. -/
noncomputable def inlineProgram (provider : ActionProvider Actions Residual Group World Event)
    (plan : provider.Plan) (p : Program (LinkedImports Actions Residual) A) :
    Program (LinkedImports Actions Residual) A :=
  match p with
  | .ret a => .ret a
  | .call (.inl q) next =>
    letI := Classical.propDecidable (provider.group q ∈ plan.val)
    if provider.group q ∈ plan.val then
      (provider.body q).spliceResidual (fun reply => inlineProgram provider plan (next reply))
    else .call (.inl q) fun reply => inlineProgram provider plan (next reply)
  | .call (.inr q) next => .call (.inr q) fun reply => inlineProgram provider plan (next reply)
termination_by structural p

/-- Apply the same selection to every export and initial private state. -/
noncomputable def inline (plan : provider.Plan) (bag : ProgramBag Exports (LinkedImports Actions Residual) Private) :
    ProgramBag Exports (LinkedImports Actions Residual) Private where
  body q s := provider.inlineProgram plan (bag.body q s)

/-- Plan-indexed inlining relation on bags. Its plan records which import groups
were selected at the fixed installation, even when two selections produce equal code. -/
def Inlines (source : ProgramBag Exports (LinkedImports Actions Residual) Private)
    (plan : provider.Plan) (target : ProgramBag Exports (LinkedImports Actions Residual) Private) : Prop :=
  target = provider.inline plan source

end ActionProvider

end Silmaril.Machine.DriverBag
