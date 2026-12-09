module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Dynamic.Thms
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.HeapView.Thms
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Dynamic.Client

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (Program)
open Example18.OpenCall.Context.Coherent.Pool.Growing (Adequacy discard_selected)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Dynamic
open Example18.OpenCall.Context.Whole.EmptyMain (prepared_initial)
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Fork
open ProtectedWrite (SparseTreeEqual)
open ProtectorEnd (BlockEqual)

private def answer (v : Int) : Plan := .result (.val [.integer v])
private def child : Plan := .store 1 0 (.integer 23) (answer 47)
private def parent : Plan := .store 2 1 (.integer 31) (answer 11)
private def parentDiscard : Plan := .discard (.val [.poison]) parent
private def original : List Plan := [.spin, .fork parent child]

def table : Program
  | "ownedSpin" => some ⟨"unused", spinCode⟩
  | _ => none

private theorem installed : SpinTable table := rfl

private def before := Entry.Allocation.withCell OpenCall.Context.Whole.EmptyMain.prepared 2 (.integer 8)

def assigned : Assignment
  | 1 | 2 => some 1
  | _ => none

def transferred : Assignment := split assigned 1 2 child.transfer

def view : HeapletView := ⟨fun l => (assigned l.1).isSome = true ∧ l.2 = 0, fun _ _ => False⟩
def owners : CallMap := fun _ => none

def initial (side : Bool) : Example18.Pool := ⟨original.map (Plan.thread side), before⟩

private theorem before_wf : Source.StateWF before := by
  apply Entry.Allocation.state_with_cell_wf prepared_initial.wfS
  refine ⟨?_, .inr ⟨(1, 0), rfl, rfl⟩⟩
  intro loc someByte
  by_cases atRoot : loc = (1, 0)
  · cases atRoot
    decide
  · simp [OpenCall.Context.Whole.EmptyMain.prepared, Entry.Allocation.withCell, Sparse.empty, atRoot] at someByte

private theorem root_equal (tag : Sparse.NumericTag) :
    SparseTreeEqual before.calls .forwards [Entry.Allocation.root tag] [Entry.Allocation.root tag] := by
  intro off
  refine ⟨rfl, ?_⟩
  intro a ha b hb _
  rw [List.mem_singleton.mp ha, List.mem_singleton.mp hb]
  exact ⟨rfl, .refl _⟩

private theorem before_related : StateRel Eq view owners before before := by
  refine ⟨fun _ => rfl, ?_, rfl, rfl, rfl, fun _ _ => .inl (fun v hv => ⟨v, hv, rfl⟩), ?_, ?_⟩
  · intro b
    by_cases one : b = 1
    · subst b
      exact root_equal 0
    · by_cases two : b = 2
      · subst b
        exact root_equal 1
      · simp [BlockEqual, before, OpenCall.Context.Whole.EmptyMain.prepared, Entry.Allocation.withCell,
          Sparse.empty, replaceBlock, one, two]
  · simp [owners]
  · simp [CallMap.uniqueOwner, owners]

private theorem initial_fits : WithPlans Eq view owners assigned original (initial true) (initial false) := by
  refine ⟨before_related, before_wf, rfl, rfl, ?_, ?_⟩
  · intro b i atB
    match b with
    | 0 | _ + 3 => simp [assigned] at atB
    | 1 | 2 => cases Option.some.inj atB; decide
  · intro i plan atPlan
    match i with
    | 0 =>
      cases Option.some.inj (show some Plan.spin = some plan from atPlan)
      exact ⟨trivial, by simp [Plan.roots]⟩
    | 1 =>
      cases Option.some.inj (show some (.fork parent child) = some plan from atPlan)
      constructor
      · simp [Plan.Separated, Plan.roots, Plan.transfer, parent, child, answer]
      · intro root mem
        simp [Plan.roots, parent, child, answer] at mem
        rcases mem with rfl | rfl
        · exact ⟨.integer 8, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩
        · exact ⟨.integer 5, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩
    | _ + 2 => simp [original] at atPlan

private def bornT : Example18.Pool :=
  replaceAndAppend (initial true) 1 (parentDiscard.thread true) before [child.code true]
private def childDoneT := bornT.replace 2 ((answer 47).thread true) before
private def parentReadyT := childDoneT.replace 1 (parent.thread true) before
private def parked := parentReadyT.replace 1 ((answer 11).thread true) before

private theorem birth : Fork.Step table (initial true) 1 [child.code true] bornT :=
  fork_selected (parent := parent.code true) rfl

private theorem child_step : Fork.Step table bornT 2 [] childDoneT :=
  discard_selected (result := .val [.poison]) (tail := (answer 47).code true) rfl

private theorem parent_bind : Fork.Step table childDoneT 1 [] parentReadyT :=
  discard_selected (result := .val [.poison]) (tail := parent.code true) rfl

private theorem parent_step : Fork.Step table parentReadyT 1 [] parked :=
  discard_selected (result := .val [.poison]) (tail := (answer 11).code true) rfl

theorem adequate : Adequacy table table Eq (initial true) (initial false) :=
  Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Dynamic.adequacy installed installed ⟨original, initial_fits⟩

/-- The transferred root is used by the first actual child selection.
The source has one write and one poison discard at the appended index. -/
theorem child_writes :
    ∃ born s',
      Finite.Steps table (initial false) [1] born ∧
      Concurrent.PoolSteps (Entry.Scheduled.Step table) born [2, 2] s' ∧
      LocalByte view transferred 2 1 0 (.integer 23) s'.state ∧
      LocalByte view transferred 1 2 1 (.integer 8) s'.state ∧
      StateRel Eq view owners (initial true).state s'.state ∧ Source.StateWF s'.state ∧
      s'.threads[2]? = some (.inr (.val [.integer 47])) := by
  obtain ⟨_, sourceBirth, afterBirth⟩ := fork_step (source := table) initial_fits
    (i := 1) (parent := parent) (child := child) rfl birth
  obtain ⟨_, run, afterChild, selected, framed⟩ :=
    store_step (source := table) afterBirth (i := 2) (block := 1) (tag := 0)
      (value := .integer 23) (tail := answer 47) rfl child_step
  have sibling : LocalByte view transferred 1 2 1 (.integer 8) before :=
    ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨tree, heap⟩ := framed 1 2 (by decide) sibling.owned
  exact ⟨_, _, .cons sourceBirth .refl, run, selected,
    { sibling with byte := (heap 0).trans sibling.byte, root := tree.trans sibling.root },
    afterChild.related, afterChild.wf, rfl⟩

private def fairRun : Fair.Run table (initial true) where
  pool
    | 0 => initial true
    | 1 => bornT
    | _ + 2 => parked
  schedule
    | 0 => [0, 1]
    | 1 => [2, 1, 1, 0]
    | _ + 2 => [0]
  start := rfl
  steps := by
    intro n
    match n with
    | 0 => exact .cons (spin_selected installed rfl) (.cons birth .refl)
    | 1 => exact .cons child_step (.cons parent_bind (.cons parent_step (.cons (spin_selected installed rfl) .refl)))
    | _ + 2 => exact .cons (spin_selected installed rfl) .refl
  nonempty := by
    intro n
    match n with
    | 0 | 1 | _ + 2 => nofun

private theorem fair : fairRun.Fair := by
  intro n i ⟨e, active⟩
  match n with
  | 0 =>
    match i with
    | 0 | 1 => simp [fairRun]
    | _ + 2 => simp [fairRun, initial, original] at active
  | 1 =>
    match i with
    | 0 | 1 | 2 => simp [fairRun]
    | _ + 3 => simp [fairRun, bornT, initial, original, replaceAndAppend, Concurrent.Pool.replace] at active
  | _ + 2 =>
    match i with
    | 0 => simp [fairRun]
    | 1 | 2 => cases active
    | _ + 3 =>
      have bound := (List.getElem?_eq_some_iff.mp active).1
      change _ + 3 < 3 at bound
      omega

theorem fair_after_birth :
    (∃ run : Fair.Run table (initial true), run.Fair ∧ 2 ∈ run.schedule 1) ∧
      (∃ run : Fair.Run table (initial false), run.Fair) :=
  ⟨⟨fairRun, fair, by simp [fairRun]⟩, adequate.2.2 ⟨fairRun, fair⟩⟩

section IrisResources

open Iris Iris.ProofMode

variable {GF : BundledGFunctors} [HeapView.Resource GF]

local bi (IProp GF)

/-- Reuse the physical birth and child selection above with two private
fragments. The child writes under the transferred fragment, the parent
keeps its root, and an arbitrary Iris frame survives both transitions. -/
theorem child_writes_with_view (γ : GName) (m : HeapView.Map) (frame : IProp GF) :
    ⊢ HeapView.Interpreted γ m (initial false).state ∗
      HeapView.OwnByte γ view assigned 1 1 0 (.integer 5) (initial false).state ∗
      HeapView.OwnByte γ view assigned 1 2 1 (.integer 8) (initial false).state ∗ frame ==∗
      ∃ born back, ⌜Finite.Steps table (initial false) [1] born ∧
        Concurrent.PoolSteps (Entry.Scheduled.Step table) born [2, 2] back ∧
        StateRel Eq view owners (initial true).state back.state ∧ Source.StateWF back.state ∧
        back.threads[2]? = some (.inr (.val [.integer 47]))⌝ ∗
      HeapView.Interpreted γ (HeapView.writeByte m 1 0 (.integer 23)) back.state ∗
      HeapView.OwnByte γ view transferred 2 1 0 (.integer 23) back.state ∗
      HeapView.OwnByte γ view transferred 1 2 1 (.integer 8) back.state ∗ frame := by
  iintro ⟨auth, childRoot, parentRoot, frame⟩
  ihave ⟨%forked, auth, childRoot, parentRoot, frame⟩ :=
    HeapView.fork_step (source := table) (parent := parent) (child := child)
      initial_fits rfl birth
      iprop(HeapView.OwnByte γ view assigned 1 2 1 (.integer 8) (initial false).state ∗ frame)
      $$ [$auth $childRoot $parentRoot $frame]
  obtain ⟨_, sourceBirth, afterBirth, _⟩ := forked
  let born := replaceAndAppend (initial false) 1 (parentDiscard.thread false) before [child.code false]
  have held : WithPlans Eq view owners transferred [.spin, parentDiscard, child] bornT born := afterBirth
  ihave parentRoot := HeapView.reassign (parent := 1) (fresh := 2)
    (transfer := child.transfer) $$ parentRoot
  ieval (change HeapView.Interpreted (GF := GF) γ m born.state ⊢ _) at auth
  ieval (change HeapView.OwnByte (GF := GF) γ view transferred 2 1 0 (.integer 5) born.state ⊢ _) at childRoot
  ieval (change HeapView.OwnByte (GF := GF) γ view transferred 1 2 1 (.integer 8) born.state ⊢ _) at parentRoot
  imod HeapView.store_step (source := table) (i := 2) (block := 1) (tag := 0)
    (old := .integer 5) (value := .integer 23) (tail := answer 47) held rfl child_step
    iprop(HeapView.OwnByte γ view transferred 1 2 1 (.integer 8) born.state ∗ frame)
    $$ [$auth $childRoot $parentRoot $frame] with ⟨%stored, auth, childRoot, parentRoot, frame⟩
  obtain ⟨_, run, afterChild, siblings⟩ := stored
  ihave parentRoot := HeapView.frame_sibling (by decide : 1 ≠ 2) siblings $$ parentRoot
  imodintro
  iexists born, _
  iframe auth childRoot parentRoot frame
  ipureintro
  exact ⟨.cons sourceBirth .refl, run, afterChild.related, afterChild.wf, rfl⟩

end IrisResources

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Dynamic.Client
