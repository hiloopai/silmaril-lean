module

public import Silmaril.SSA.SchedulerRecords.Defs

/-! # Matching observable choices in Neel Krishnaswami's base calculus

Independent definitions. See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/scheduler-records.md`. -/

@[expose] public section
namespace SSA.SchedulerRecords
open Ref SSA.Std Nom ReturningRecords
open Silmaril.SSA.AssertionCompleteness (realize)
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
local notation "I" => model N

/-- Compare the original outcomes at each owned input, with no extra frame. -/
def Bare (M : LTyR I Γ k) (s t : Lbl sig Γ l k) : Prop :=
  ∀ γ x w, w ∈ M.at γ x →
    (model N).M.out ((realize I s).den γ x) w = (model N).M.out ((realize I t).den γ x) w

/-- An exit with its final heap modulo private names, or possible divergence.
Fault freedom comes separately from the endpoint typings. -/
def events (t : RTm I Γ l (.lab k)) (γ : (model N).env Γ) (x : (model N).lab k) (w : Heap N) :
    Set (Option (Res N ((model N).lab l × Heap N))) :=
  {o | match o with
    | some y => (model N).M.ExitsTo (t.den γ x) w y
    | none => (model N).M.Diverges (t.den γ x) w}

/-- At each admitted bare input an outcome of one implementation
cannot come from the opposite reply in the other. -/
def Separated (M : LTyR I Γ k) (p q : Bool → Lbl sig Γ l k) : Prop :=
  ∀ b γ x w, w ∈ M.at γ x →
    Disjoint (events (realize I (p b)) γ x w) (events (realize I (q (!b))) γ x w)

/-- A finite tree of independently rewritten choices. Test opposite
branches only. Identical subtrees may use arbitrary ordinary code. -/
inductive Observable (M : LTyR I Γ k) : Lbl sig Γ l k → Lbl sig Γ l k → Prop where
  | same (t) : Observable M t t
  | straight {s t} : RecordSaturation.Straight s → RecordSaturation.Straight t → Observable M s t
  | returning {s t} : HeapProgram s → HeapProgram t →
      (ReturnsOn s M ∨ ReturnsOn t M) → Observable M s t
  | query {p q} : Separated M p q → (∀ b, Observable M (p b) (q b)) →
      Observable M (scheduled p) (scheduled q)
  | rewrite {s t u v} : LEqv s u → LEqv t v → Observable M u v → Observable M s t

end SSA.SchedulerRecords
