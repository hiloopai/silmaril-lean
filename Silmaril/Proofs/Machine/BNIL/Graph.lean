module

public import Silmaril.Machine.BNIL.VeIRFuel
public import Silmaril.Machine.BNIL.VeIRGraph
public import Silmaril.Proofs.Machine.BNIL.Block
public import Silmaril.Proofs.Machine.BNIL.Path
public import Silmaril.Proofs.Machine.BNIL.VeIRSound

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.Simulation

open Silmaril.Machine.BNIL.VeIRCore
open Silmaril.Machine.BNIL.VeIR.Plan
open VeIRSound

variable {size returns : Nat} {start label dest : String} {g : Graph} {m : VeIRModule}
  {blocks : Blocks} {b target : Block} {s t : State} {words : List UInt64}

/-- Assembly preserves the ordered CFG, checks both namespaces and constructs
    exactly the block map the target evaluator will use. -/
theorem assemble_namespace (assembled : assemble size returns start g = .ok m) :
    m.blocks = emitGraph size start g ∧ m.returnCount = returns ∧
    ∃ blocks, buildBlockMap m.blocks = .ok blocks ∧
      (m.blocks.toList.map (·.label)).Nodup ∧
      (m.blocks.toList.flatMap Block.definitions).Nodup ∧
      (∀ b ∈ m.blocks.toList, blocks[b.label]? = some b) := by
  unfold assemble at assembled
  cases built : buildBlockMap (emitGraph size start g) with
  | error => simp [built, bind, Except.bind] at assembled
  | ok blocks =>
    cases checked : checkDefinitions (emitGraph size start g) with
    | error => simp [built, checked, bind, Except.bind] at assembled
    | ok names =>
      simp only [built, checked, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at assembled
      subst m
      have valid := veir_buildBlockMap_sound _ _ built
      exact ⟨rfl, rfl, blocks, built, valid.1, veir_checkDefinitions_sound _ names checked, valid.2.1⟩

private theorem body_tail_steps (todo : List Instruction) (index : Nat)
    (tail : b.body.toList.drop index = todo) (length : index + todo.length = b.body.size)
    (ok : todo.foldlM execInstruction s = .ok t) :
    Steps blocks returns ⟨b, index, s⟩ todo.length ⟨b, b.body.size, t⟩ := by
  induction todo generalizing s index with
  | nil =>
    cases ok
    rw [List.length_nil, Nat.add_zero] at length
    rw [length]
    exact .refl _
  | cons instr todo ih =>
    have head : b.body[index]? = some instr := by
      rw [← Array.getElem?_toList, ← Nat.add_zero index, ← List.getElem?_drop, tail]
      rfl
    have rest : b.body.toList.drop (index + 1) = todo := by
      rw [← List.tail_drop, tail, List.tail_cons]
    rw [List.foldlM_cons] at ok
    cases one : execInstruction s instr with
    | error => simp [one, bind, Except.bind] at ok
    | ok next =>
      simp only [one, bind, Except.bind] at ok
      refine .next (mid := ⟨b, index + 1, next⟩) ?_ (ih (index + 1) rest ?_ ok)
      · simp [step, head, one, bind, Except.bind, pure, Except.pure]
      · rw [List.length_cons] at length
        omega

/-- One evaluator step per instruction. The final frame is poised to execute
    its terminator, including for a block with no instructions. -/
theorem body_steps (ok : b.body.toList.foldlM execInstruction s = .ok t) :
    Steps blocks returns ⟨b, 0, s⟩ b.body.size ⟨b, b.body.size, t⟩ := by
  simpa only [Array.length_toList] using
    (body_tail_steps (blocks := blocks) (returns := returns) (b := b)
      b.body.toList 0 List.drop_zero (by simp) ok)

private theorem enter_block (found : blocks[label]? = some b) (args : b.args = []) :
    transfer blocks s ⟨label, []⟩ = .ok ⟨b, 0, s⟩ := by
  simp [transfer, found, args, bind, Except.bind, pure, Except.pure]

private theorem jump_step
    (edge : b.term = .br ⟨dest, []⟩ ∨ ∃ c y n bit, b.term = .condBr c ⟨y, []⟩ ⟨n, []⟩ ∧
      s.integer w1 c = .ok bit ∧ (if bit != 0 then y else n) = dest)
    (found : blocks[dest]? = some target) (args : target.args = []) :
    step blocks returns ⟨b, b.body.size, s⟩ = .ok (.next ⟨target, 0, s⟩) := by
  have endBody : b.body[b.body.size]? = none := Array.getElem?_eq_none (Nat.le_refl _)
  have enter := enter_block (s := s) found args
  rcases edge with br | ⟨c, y, n, bit, cond, read, selected⟩
  · simp [step, br, enter, bind, Except.bind, pure, Except.pure]
  · rw [veir_condBr_selected _ _ _ _ _ _ _ endBody cond read]
    subst dest
    split <;> rename_i test <;> simp only [test, ite_true, Bool.false_eq_true, ite_false] at enter <;>
      rw [enter] <;> rfl

private theorem return_step {refs : List Ref} (result : b.term = .ret refs)
    (length : refs.length = returns) (read : refs.mapM (s.integer w64) = .ok words) :
    step blocks returns ⟨b, b.body.size, s⟩ = .ok (.done words) := by
  simp [step, result, length, read, bind, Except.bind, pure, Except.pure]

theorem exec_mono {fuel budget : Nat} (ok : exec m fuel = .ok words) (le : fuel ≤ budget) :
    exec m budget = .ok words := by
  revert ok
  unfold exec
  cases buildBlockMap m.blocks with
  | error => intro h; contradiction
  | ok blocks =>
    cases m.blocks[0]? with
    | none => intro h; contradiction
    | some first =>
      cases enter : transfer blocks {} ⟨first.label, []⟩ with
      | error => simp [enter, bind, Except.bind]
      | ok frame =>
        simp only [enter, bind, Except.bind]
        intro ok
        rw [← Nat.add_sub_of_le le]
        exact veir_execFrom_moreFuel _ _ _ _ _ _ ok

theorem blockCost_bound (mem : b ∈ m.blocks.toList) : b.body.size + 1 ≤ blockCost m := by
  have member : b.body.size ∈ m.blocks.toList.map (·.body.size) :=
    List.mem_map.mpr ⟨b, mem, rfl⟩
  rw [blockCost, List.max?_eq_some_max (List.ne_nil_of_mem member), Option.getD_some]
  exact Nat.add_le_add_right (List.le_max_of_mem member) 1

/-- A template path yields the concrete steps up to the return instruction.
    The extra unit on the left of the bound charges for that final return. -/
theorem BPath.steps {h : Heap} {n : Nat} (path : BPath size g label h words n)
    (installed : ∀ l e, (l, e) ∈ g → blocks[l]? = some (emitBlock l e))
    (listed : ∀ l e, (l, e) ∈ g → emitBlock l e ∈ m.blocks.toList)
    (rep : Represents s size h) (arity : words.length = returns) :
    ∃ b fuel last, blocks[label]? = some b ∧ b.args = [] ∧
      Steps blocks returns ⟨b, 0, s⟩ fuel last ∧ step blocks returns last = .ok (.done words) ∧
      fuel + 1 ≤ n * blockCost m := by
  induction path generalizing s with
  | @jump label dest exit h h' words n member ok rest ih =>
    obtain ⟨next, body, rep', edge⟩ := emitBlock_sound (label := label) rep ok
    obtain ⟨target, fuel, last, found, args, steps, done, cost⟩ := ih rep' arity
    refine ⟨emitBlock label exit, _, last, installed _ _ member, rfl,
      (body_steps body).trans (.next (jump_step edge found args) steps), done, ?_⟩
    have charge := blockCost_bound (listed _ _ member)
    rw [Nat.succ_mul]
    omega
  | @ret label exit h words member ok =>
    obtain ⟨next, body, refs, term, length, read⟩ := emitBlock_sound (label := label) rep ok
    refine ⟨emitBlock label exit, _, _, installed _ _ member, rfl,
      body_steps body, return_step term (length.trans arity) read, ?_⟩
    rw [Nat.one_mul]
    exact blockCost_bound (listed _ _ member)
  | mono _ le ih =>
    obtain ⟨b, fuel, last, found, args, steps, done, cost⟩ := ih rep arity
    exact ⟨b, fuel, last, found, args, steps, done, Nat.le_trans cost (Nat.mul_le_mul_right _ le)⟩

theorem Path.steps {h : Heap} (path : Path size g label h words)
    (installed : ∀ l e, (l, e) ∈ g → blocks[l]? = some (emitBlock l e))
    (rep : Represents s size h) (arity : words.length = returns) :
    ∃ b fuel last, blocks[label]? = some b ∧ b.args = [] ∧
      Steps blocks returns ⟨b, 0, s⟩ fuel last ∧ step blocks returns last = .ok (.done words) := by
  obtain ⟨_, run⟩ := path.bounded
  let m : VeIRModule := ⟨(g.map fun (l, e) => emitBlock l e).toArray, returns⟩
  have listed (l : String) (e : Exit) (mem : (l, e) ∈ g) : emitBlock l e ∈ m.blocks.toList := by
    simp only [m]
    exact List.mem_map.mpr ⟨(l, e), mem, rfl⟩
  obtain ⟨b, fuel, last, found, args, steps, done, _⟩ := run.steps installed listed rep arity
  exact ⟨b, fuel, last, found, args, steps, done⟩

/-- One extra block covers the LLVM entry allocation and branch. The static
    maximum block cost then converts the template budget to instruction fuel. -/
theorem assemble_exec_bound {n budget : Nat} (assembled : assemble size returns start g = .ok m)
    (bound : size < 2^60) (path : BPath size g start (fun _ => none) words n)
    (arity : words.length = returns) (le : (n + 1) * blockCost m ≤ budget) :
    exec m budget = .ok words := by
  obtain ⟨cfg, count, blocks, built, _, _, installed⟩ := assemble_namespace assembled
  have first : m.blocks[0]? = some (arenaEntry size start) := by
    rw [cfg, emitGraph, List.getElem?_toArray, List.getElem?_cons_zero]
  have entryMem : arenaEntry size start ∈ m.blocks.toList := by
    rw [cfg, emitGraph, List.toList_toArray]
    exact List.mem_cons_self
  have found := installed _ entryMem
  have listed (l : String) (e : Exit) (member : (l, e) ∈ g) : emitBlock l e ∈ m.blocks.toList := by
    rw [cfg, emitGraph, List.toList_toArray]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(l, e), member, rfl⟩)
  have code (l : String) (e : Exit) (member : (l, e) ∈ g) :
      blocks[l]? = some (emitBlock l e) := installed _ (listed l e member)
  obtain ⟨s, init, rep⟩ := allocCode_sound bound
  have body : (arenaEntry size start).body.toList.foldlM execInstruction {} = .ok s := by
    simpa only [arenaEntry, List.toList_toArray] using init
  obtain ⟨target, fuel, last, targetAt, args, steps, done, cost⟩ :=
    path.steps code listed rep (arity.trans count.symm)
  refine exec_mono (veir_exec_of_steps m blocks _ _ _ _ _ built first (enter_block found rfl)
    ((body_steps body).trans (.next (jump_step (Or.inl rfl) targetAt args) steps)) done) ?_
  have charge := blockCost_bound entryMem
  rw [Nat.succ_mul] at le
  omega

theorem assemble_exec (assembled : assemble size returns start g = .ok m)
    (bound : size < 2^60) (path : Path size g start (fun _ => none) words)
    (arity : words.length = returns) :
    ∃ fuel, exec m fuel = .ok words := by
  obtain ⟨n, run⟩ := path.bounded
  exact ⟨_, assemble_exec_bound assembled bound run arity (Nat.le_refl _)⟩

/-- Any larger instruction budget yields the identical wire. -/
theorem assemble_exec_stable (assembled : assemble size returns start g = .ok m)
    (bound : size < 2^60) (path : Path size g start (fun _ => none) words)
    (arity : words.length = returns) :
    ∃ fuel, ∀ budget ≥ fuel, exec m budget = .ok words := by
  obtain ⟨fuel, ok⟩ := assemble_exec assembled bound path arity
  exact ⟨fuel, fun _ le => exec_mono ok le⟩

end Silmaril.Proofs.Machine.BNIL.Simulation
