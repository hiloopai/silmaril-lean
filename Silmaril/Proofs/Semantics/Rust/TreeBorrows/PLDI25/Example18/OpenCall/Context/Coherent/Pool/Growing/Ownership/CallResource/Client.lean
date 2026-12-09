module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Control
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed.Control

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Client

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (Program overwrite seq)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView (Live)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed (ReservedControl ReservedShape)
open ProtectedWrite
open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView (item_effect)
open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed (find_after_write)
open ProtectorEnd (BlockEqual BlocksEqual)

abbrev address : Location := (1, 0)

private def writer : Sparse.Item :=
  ⟨⟨1, [0], some ⟨0, .strong⟩, .reserved false⟩,
    fun off => if off = 0 then some ⟨.initialized, .reserved false⟩ else none⟩

private def dead : Sparse.Item :=
  ⟨⟨2, [0], none, .disabled⟩, fun _ => none⟩

private def child (perm : Permission) : Sparse.Item :=
  ⟨⟨3, [0, 2], none, perm⟩, fun _ => none⟩

private def tree (perm : Permission) : Sparse.Tree :=
  [Entry.Allocation.root 0, writer, dead, child perm]

private def state (perm : Permission) : Sparse.State :=
  { Entry.Allocation.withCell Sparse.empty 1 (.integer 11) with
    blocks := replaceBlock Sparse.empty.blocks 1 (tree perm)
    nextTag := 4 }

def source : Sparse.State := state .reservedIM
def target : Sparse.State := state .disabled

private theorem shape (perm : Permission) :
    ReservedShape ((tree perm).map (Sparse.Item.project 0)) writer.info.path := by
  intro item mem
  simp only [tree, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · exact .inl rfl
  · exact .inl rfl

private theorem control (perm : Permission) : ReservedControl (state perm) address 1 (.integer 11) :=
  ⟨rfl, tree perm, writer, rfl, rfl, rfl, shape perm⟩

private theorem protectedAt (perm : Permission) : ProtectedAt (state perm) 0 1 address :=
  ⟨List.mem_cons_self, by change 1 < 4; decide, tree perm, writer, rfl, rfl, rfl,
    fun _ clash => Permission.noConfusion clash⟩

private theorem dead_ancestor (perm : Permission) (off : Int) :
    DisabledInPractice [0] ((tree perm).map (Sparse.Item.project off)) [0, 2, 3] [0, 2] :=
  ⟨dead.project off, List.mem_map_of_mem (.tail _ (.tail _ (.head _))), rfl,
    ⟨[3], rfl⟩, .lazy .disabled⟩

private theorem related : BlocksEqual source.calls source.blocks target.blocks := by
  intro block
  by_cases atBlock : block = 1
  · subst block
    intro off
    refine ⟨rfl, ?_⟩
    intro a aMem b bMem path
    simp only [tree, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at aMem bMem
    rcases aMem with rfl | rfl | rfl | rfl <;> rcases bMem with rfl | rfl | rfl | rfl
    all_goals first
      | exact ⟨rfl, .refl _⟩
      | exact ⟨rfl, .disabledParent [0, 2] (dead_ancestor .reservedIM off) (dead_ancestor .disabled off) rfl⟩
      | change _ = _ at path; cases path
  · simp [source, target, state, Sparse.empty, replaceBlock, atBlock, BlockEqual]

private theorem guards : SelectedGuardsAgree target source 1 := fun _ _ => rfl

def view : HeapletView := ⟨fun _ => False, fun _ _ => False⟩

def owners : CallMap := fun c => if c = 0 then some [([0, 1], address)] else none

private theorem call_is_zero {c : CallId} {payload : List (Tag × Location)}
    (found : owners c = some payload) : c = 0 := by
  by_cases zero : c = 0
  · exact zero
  · simp [owners, zero] at found

private theorem state_related : StateRel Eq view owners target source := by
  refine ⟨fun _ => rfl, related, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro loc _
    left
    intro val found
    exact ⟨val, found, rfl⟩
  · intro c payload found
    rw [call_is_zero found]
    exact List.mem_cons_self
  · intro c d p q tag loc other pFound qFound _ _
    exact (call_is_zero pFound).trans (call_is_zero qFound).symm

private theorem sourceClear : ForeignClear source address 1 := by
  intro st sw item atBlock found mem foreign
  change some (tree .reservedIM) = some st at atBlock
  cases atBlock
  change some writer = some sw at found
  cases found
  simp only [tree, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact .inr rfl
  · cases foreign
  · exact .inl rfl
  · exact .inl rfl

def program : Program := fun _ => none
def tail : Source.Expr := .val [.integer 47]
def store (v : Int) : Source.Expr :=
  seq (.write (.place ⟨address, 1, 1⟩) (.val [.integer v])) tail

def childPermission (s : Sparse.State) : Option Permission := do
  let items ← s.blocks 1
  let item ← items.find? (fun item => item.info.tag == 3)
  pure (item.effective 0).permission

private theorem observe {perm : Permission} {v : Int} {next : Sparse.State}
    (kind : perm = .reservedIM ∨ perm = .disabled)
    (actual : Activation.Step program (state perm) (store v) (.inl (seq (.val [.poison]) tail)) next) :
    next.heap address = some (.integer v) ∧ childPermission next = some perm := by
  obtain ⟨_, _, before, updated, atBlock, writing, rfl⟩ := Activation.literal_store_step_iff.mp actual
  change some (tree perm) = some before at atBlock
  cases atBlock
  have mapped : (tree perm).mapM (writeItem [0] [0, 1] [0]) = some updated := writing
  have found : (tree perm).find? (fun item => item.info.tag == 3) = some (child perm) := rfl
  obtain ⟨after, atChild, step⟩ := find_after_write (fun h => (item_effect h).1) mapped found
  have transition := (item_effect step).2.2 0 (.head _)
  have keeps : writeAt [0] [0, 1] (child perm) 0 = some ⟨.lazy, perm⟩ := by
    rcases kind with rfl | rfl <;> rfl
  rw [keeps] at transition
  exact ⟨by simp [overwrite], by
    simp [childPermission, replaceBlock, atChild, ← Option.some.inj transition]⟩

/-- Real one-byte activation keeps the source's interior-mutable child and
the target's Disabled child distinct under the common disabled ancestor. -/
theorem physical_directional_activation :
    ∃ s' t',
      Activation.Step program source (store 19) (.inl (seq (.val [.poison]) tail)) s' ∧
      Activation.Step program target (store 17) (.inl (seq (.val [.poison]) tail)) t' ∧
      s'.heap address = some (.integer 19) ∧ t'.heap address = some (.integer 17) ∧
      childPermission s' = some .reservedIM ∧ childPermission t' = some .disabled ∧
      StateRel Eq (activatedView view [0, 1] address) owners t' s' := by
  obtain ⟨s', sourceStep⟩ := reserved_step (program := program) (stored := 19) (tail := tail)
    (protectedAt .reservedIM) (control .reservedIM) sourceClear
  obtain ⟨t', targetStep, _⟩ := match_activation
    (targetProgram := program) (targetValue := 17) (targetTail := tail)
    related guards (protectedAt .disabled) (control .reservedIM) (control .disabled) sourceStep
  obtain ⟨sourceByte, sourceChild⟩ := observe (.inl rfl) sourceStep
  obtain ⟨targetByte, targetChild⟩ := observe (.inr rfl) targetStep
  exact ⟨s', t', sourceStep, targetStep, sourceByte, targetByte, sourceChild, targetChild,
    state_after_activation (c := 0) (payload := [([0, 1], address)]) state_related
      rfl List.mem_cons_self sourceStep targetStep⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Client
