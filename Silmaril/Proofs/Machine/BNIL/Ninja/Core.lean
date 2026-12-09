module

public import Silmaril.Proofs.Machine.BNIL.Source

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.Ninja
open Silmaril.Machine.BNIL Simulation

abbrev Slots := Array (Option UInt64)

/-- The importer emits only straight-line effects before the terminator.
    Tail calls belong to the terminator, ordinary calls would save a frame. -/
def Simple : Stmt → Prop
  | .call .. => False
  | _ => True

def act (l : MemoryLayout) (tag : UInt64) (w : Slots) (s : State) :
    Stmt → Except String (Slots × State)
  | .assign dst expr => do
    return (w.set! dst (some (← eval w expr)), s)
  | .load dst width endian expr => do
    let addr ← eval w expr
    checkAccess l addr width
    let word ← loadBytes s.memory addr width endian
    return (w.set! dst (some word), {s with trace := s.trace.push ⟨tag, .load, addr, width, word⟩})
  | .store width endian address expr => do
    let addr ← eval w address
    checkAccess l addr width
    let word := mask (8 * width) (← eval w expr)
    return (w, ⟨storeBytes s.memory addr width endian word,
      s.trace.push ⟨tag, .store, addr, width, word⟩⟩)
  | .call .. => .error "unexpected call in straight-line code"

def acts (l : MemoryLayout) (tag : UInt64) (w : Slots) (s : State) :
    List Stmt → Except String (Slots × State)
  | [] => .ok (w, s)
  | stmt :: stmts => do
    let (w', s') ← act l tag w s stmt
    acts l tag w' s' stmts

theorem acts_append (l : MemoryLayout) (tag : UInt64) (w : Slots) (s : State)
    (xs ys : List Stmt) :
    acts l tag w s (xs ++ ys) = (do
      let (w', s') ← acts l tag w s xs
      acts l tag w' s' ys) := by
  induction xs generalizing w s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, acts, acts, bind_assoc]
    exact congrArg (Bind.bind _) (funext fun ⟨w', s'⟩ => ih w' s')

private theorem stepStmt_eq (p : Program) (l : MemoryLayout) (tag : UInt64)
    (f : Frame) (s : State) (stmt : Stmt) (simple : Simple stmt) :
    stepStmt p l tag f [] s stmt = (do
      let (w', s') ← act l tag f.vars s stmt
      return .next {f with index := f.index + 1, vars := w'} [] s') := by
  cases stmt <;> simp only [Simple, stepStmt, act, bind_assoc, pure_bind] at * <;> contradiction

private theorem sourceStep_eq (p : Program) (l : MemoryLayout) (tag : UInt64)
    (f : Frame) (s : State) (b : Block) (w : Slots)
    (found : f.func.blocks.find? (·.label == f.pc) = some b)
    (current : (if f.index == 0 then phiValues f b else .ok f.vars) = .ok w) :
    sourceStep p l tag f [] s =
      match b.body[f.index]? with
      | some stmt => stepStmt p l tag {f with vars := w} [] s stmt
      | _ => stepTerm p {f with vars := w} [] s b.term := by
  simp only [sourceStep, found]
  split at current <;> rename_i test <;> simp only [test, current, ↓reduceIte, Bool.false_eq_true]
  · rfl
  · cases current
    rfl

private theorem run_suffix (p : Program) (l : MemoryLayout) (tag : UInt64) (rest : Nat)
    (f : Frame) (s : State) (b : Block) (w : Slots) (xs : List Stmt)
    (found : f.func.blocks.find? (·.label == f.pc) = some b)
    (current : (if f.index == 0 then phiValues f b else .ok f.vars) = .ok w)
    (suffix : b.body.drop f.index = xs) (bound : f.index ≤ b.body.length)
    (simple : ∀ st ∈ xs, Simple st) :
    sourceRun p l tag (xs.length + 1 + rest) f [] s = (do
      let (w', s') ← acts l tag w s xs
      match ← stepTerm p {f with vars := w', index := b.body.length} [] s' b.term with
      | .next next stack after => sourceRun p l tag rest next stack after
      | .done word after => return (word, after)) := by
  induction xs generalizing f w s with
  | nil =>
    have idx := Nat.le_antisymm bound (List.drop_eq_nil_iff.mp suffix)
    rw [List.length_nil, Nat.zero_add, Nat.add_comm, sourceRun,
      sourceStep_eq p l tag f s b w found current, idx, List.getElem?_eq_none (by omega)]
    rfl
  | cons st xs ih =>
    have head : b.body[f.index]? = some st := by rw [← List.head?_drop, suffix]; rfl
    have tail : b.body.drop (f.index + 1) = xs := by rw [← List.drop_drop, suffix]; rfl
    have len := congrArg List.length suffix
    simp only [List.length_drop, List.length_cons] at len
    rw [List.length_cons, Nat.succ_add, sourceRun, sourceStep_eq p l tag f s b w found current,
      head]
    simp only [stepStmt_eq _ _ _ _ _ _ (simple st (by simp)), acts, bind_assoc, pure_bind]
    refine congrArg (Bind.bind _) ?_
    funext ⟨w', s'⟩
    exact ih {f with vars := w', index := f.index + 1} s' w' found rfl tail
      (show f.index + 1 ≤ b.body.length by omega) (fun t ht => simple t (by simp [ht]))

/-- One core step per emitted statement and one for the terminator. An error
    from any effect stops the block immediately, before the terminator. -/
theorem run_block (p : Program) (l : MemoryLayout) (tag : UInt64) (rest : Nat)
    (f : Frame) (s : State) (b : Block) (w : Slots) (idx : f.index = 0)
    (found : f.func.blocks.find? (·.label == f.pc) = some b)
    (phi : phiValues f b = .ok w) (simple : ∀ st ∈ b.body, Simple st) :
    sourceRun p l tag (b.body.length + 1 + rest) f [] s = (do
      let (w', s') ← acts l tag w s b.body
      match ← stepTerm p {f with vars := w', index := b.body.length} [] s' b.term with
      | .next next stack after => sourceRun p l tag rest next stack after
      | .done word after => return (word, after)) :=
  run_suffix p l tag rest f s b w b.body found (by rw [idx]; exact phi)
    (by rw [idx, List.drop_zero]) (by rw [idx]; omega) simple

private theorem simple_of_acts {l : MemoryLayout} {tag : UInt64} {w : Slots} {s : State}
    {xs : List Stmt} {out : Slots × State} (ok : acts l tag w s xs = .ok out) :
    ∀ st ∈ xs, Simple st := by
  induction xs generalizing w s with
  | nil => simp
  | cons st xs ih =>
    rw [acts] at ok
    cases h : act l tag w s st with
    | error e => rw [h] at ok; contradiction
    | ok pair =>
      rw [h] at ok
      obtain ⟨w', s'⟩ := pair
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · cases t <;> first | trivial | contradiction
      · exact ih (w := w') (s := s') ok t ht

theorem run_block_ok (p : Program) (l : MemoryLayout) (tag : UInt64) (rest : Nat)
    (f : Frame) (s : State) (b : Block) (w : Slots) (idx : f.index = 0)
    (found : f.func.blocks.find? (·.label == f.pc) = some b)
    (phi : phiValues f b = .ok w) {w' : Slots} {s' : State}
    (body : acts l tag w s b.body = .ok (w', s')) :
    sourceRun p l tag (b.body.length + 1 + rest) f [] s = (do
      match ← stepTerm p {f with vars := w', index := b.body.length} [] s' b.term with
      | .next next stack after => sourceRun p l tag rest next stack after
      | .done word after => return (word, after)) := by
  rw [run_block p l tag rest f s b w idx found phi (simple_of_acts body), body]
  rfl

end Silmaril.Proofs.Machine.BNIL.Ninja
