module

public import Silmaril.Proofs.Machine.BNIL.VeIRWords

public section

namespace Silmaril.Proofs.Machine.BNIL.VeIRSound

open Silmaril.Machine.BNIL

/-- A checked call has a real callee, supplies every parameter, and only
    reads expressions validated in the calling frame. -/
@[expose] def CallValidated (p : Program) (locals target : Nat) (args : List Expr) : Prop :=
  ∃ callee, p.functions[target]? = some callee ∧ args.length = callee.params.length ∧
    ∀ e ∈ args, e.validate locals = .ok ()

/-- Operand requirements extracted from `Program.validate`. -/
@[expose] def StatementValidated (p : Program) (locals : Nat) : Stmt → Prop
  | .assign dst e => dst < locals ∧ e.validate locals = .ok ()
  | .load dst width _ address =>
    dst < locals ∧ address.validate locals = .ok () ∧ address.width = 64 ∧ 0 < width ∧ width ≤ 8
  | .store width _ address e =>
    address.validate locals = .ok () ∧ address.width = 64 ∧ 0 < width ∧ width ≤ 8 ∧
      e.validate locals = .ok () ∧ e.width = 8 * width
  | .call dst target args => dst < locals ∧ CallValidated p locals target args

@[expose] def TerminatorValidated (p : Program) (locals : Nat) : Term → Prop
  | .condBr test _ _ => test.validate locals = .ok () ∧ test.width = 1
  | .ret e => e.validate locals = .ok ()
  | .tailCall target args => CallValidated p locals target args
  | .br _ | .trap => True

private theorem forM_member {α : Type} (items : List α) (f : α → Except String Unit)
    (run : items.forM f = .ok ()) (x : α) (mem : x ∈ items) : f x = .ok () := by
  induction items with
  | nil => simp at mem
  | cons head rest ih =>
    change (f head >>= fun _ => rest.forM f) = .ok () at run
    obtain ⟨⟨⟩, first, tail⟩ := veir_except_bind_ok run
    rcases List.mem_cons.mp mem with rfl | later
    · exact first
    · exact ih tail later

private theorem yieldStep_member {α : Type} (items : List α)
    (f : α → PUnit → Except String (ForInStep PUnit))
    (noDone : ∀ x ∈ items, f x () ≠ .ok (.done ()))
    (run : (forIn items PUnit.unit f : Except String PUnit) = .ok ())
    (x : α) (mem : x ∈ items) : f x () = .ok (.yield ()) := by
  induction items with
  | nil => simp at mem
  | cons head rest ih =>
    rw [List.forIn_cons] at run
    obtain ⟨step, headRun, tail⟩ := veir_except_bind_ok run
    cases step with
    | done out => cases out; exact (noDone _ List.mem_cons_self headRun).elim
    | yield out =>
      cases out
      rcases List.mem_cons.mp mem with rfl | later
      · exact headRun
      · exact ih (fun a h => noDone a (List.mem_cons_of_mem _ h)) tail later

private theorem checkedCall (p : Program) (locals target : Nat) (args : List Expr)
    (run : (do
      let some fn := p.functions[target]? | throw "unknown callee"
      unless args.length == fn.params.length do throw "wrong argument count"
      args.forM (Expr.validate locals) : Except String Unit) = .ok ()) :
    CallValidated p locals target args := by
  cases found : p.functions[target]? with
  | none => simp [found, throw] at run
  | some fn =>
    simp only [found, beq_iff_eq] at run
    by_cases count : args.length = fn.params.length
    · simp only [ite_eq_left count] at run
      exact ⟨fn, found, count, fun e h => forM_member _ _ run e h⟩
    · simp [count, bind, Except.bind, throw] at run

private theorem checkedMemory (locals width : Nat) (address : Expr)
    (run : (do
      address.validate locals
      unless address.width == 64 && 0 < width && width ≤ 8 do throw "invalid memory operand" :
        Except String Unit) = .ok ()) :
    address.validate locals = .ok () ∧ address.width = 64 ∧ 0 < width ∧ width ≤ 8 := by
  obtain ⟨⟨⟩, first, condition⟩ := veir_except_bind_ok run
  split at condition
  · rename_i yes
    simpa only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, first, and_assoc, true_and] using
      (show address.validate locals = .ok () ∧ _ from ⟨first, yes⟩)
  · cases condition

private theorem eraseDupsNodup (items : List Nat) : items.eraseDups.Nodup := by
  cases items with
  | nil => simp
  | cons x rest =>
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨?_, eraseDupsNodup _⟩
    intro member
    have hit := (List.mem_filter.mp (List.mem_eraseDups.mp member)).2
    simp at hit
termination_by items.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem nodupOfChecked (items : List Nat) (unique : (items.eraseDups == items) = true) : items.Nodup :=
  (beq_iff_eq.mp unique) ▸ eraseDupsNodup items

/-- Facts established by the function-level part of program validation. -/
structure FunctionValidated (fn : Function) : Prop where
  blocks : 0 < fn.blocks.size
  labels : (fn.blocks.toList.map (·.label)).Nodup
  parameters : fn.params.Nodup
  parameterSlots : ∀ i ∈ fn.params, i < fn.locals

/-- Fresh-entry and predecessor checks needed when matching a compiled
    source block. An undef value carried by an in-range phi is still legal. -/
structure BlockValidated (p : Program) (fn : Function) (b : Block) : Prop where
  destinations : (b.phis.map (·.dst)).Nodup
  destinationSlots : ∀ phi ∈ b.phis, phi.dst < fn.locals
  entryPhis : b.label = fn.blocks[0]!.label → b.phis = []
  incomingSlots : ∀ phi ∈ b.phis, ∀ pair ∈ phi.incoming, pair.2 < fn.locals
  predecessors : ∀ phi ∈ b.phis, ∀ pred : Block, pred ∈ fn.blocks → b.label ∈ pred.term.successors →
    ∃ pair ∈ phi.incoming, pair.1 = pred.label
  successorLabels : ∀ pc ∈ b.term.successors, pc ∈ fn.blocks.toList.map (·.label)
  statements : ∀ stmt ∈ b.body, StatementValidated p fn.locals stmt
  terminator : TerminatorValidated p fn.locals b.term

/-- Validation supplies the slot and expression checks for each instruction
    of each block, including blocks reached only by a later invocation. -/
theorem veir_program_validated (p : Program) (verified : p.validate = .ok ())
    (fn : Function) (fnMember : fn ∈ p.functions) :
    FunctionValidated fn ∧ ∀ b ∈ fn.blocks, BlockValidated p fn b := by
  unfold Program.validate at verified
  obtain ⟨⟨⟩, functions, _⟩ := veir_except_bind_ok verified
  rw [← Array.forIn_toList] at functions
  have functionYield := yieldStep_member _ _ ?_ functions fn (Array.mem_toList_iff.mpr fnMember)
  · dsimp only at functionYield
    by_cases labels : (!((fn.blocks.toList.map (·.label)).isEmpty) &&
      (fn.blocks.toList.map (·.label)).eraseDups == fn.blocks.toList.map (·.label)) = true
    case neg => rw [ite_eq_right labels] at functionYield; cases functionYield
    rw [ite_eq_left labels] at functionYield
    by_cases params : (fn.params.eraseDups == fn.params && fn.params.all (· < fn.locals)) = true
    case neg => rw [ite_eq_right params] at functionYield; cases functionYield
    rw [ite_eq_left params] at functionYield
    have labelsChecked := Bool.and_eq_true_iff.mp labels
    have paramsChecked := Bool.and_eq_true_iff.mp params
    refine ⟨⟨?_, nodupOfChecked _ labelsChecked.2, nodupOfChecked _ paramsChecked.1, ?_⟩, ?_⟩
    · simpa [Array.size_pos_iff] using labelsChecked.1
    · intro i member
      exact decide_eq_true_eq.mp (List.all_eq_true.mp paramsChecked.2 i member)
    intro b blockMember
    obtain ⟨⟨⟩, blocks, _⟩ := veir_except_bind_ok functionYield
    rw [← Array.forIn_toList] at blocks
    have blockYield := yieldStep_member _ _ ?_ blocks b (Array.mem_toList_iff.mpr blockMember)
    · split at blockYield
      case isFalse => cases blockYield
      rename_i destinations
      split at blockYield
      · cases blockYield
      rename_i entryCheck
      obtain ⟨⟨⟩, phis, afterPhis⟩ := veir_except_bind_ok blockYield
      obtain ⟨⟨⟩, statements, termRun⟩ := veir_except_bind_ok afterPhis
      have destinationsChecked := Bool.and_eq_true_iff.mp destinations
      have phiChecked (phi : Phi) (member : phi ∈ b.phis) := yieldStep_member _ _ (by
        intro item _ early
        split at early <;> cases early) phis phi member
      have phiChecks (phi : Phi) (member : phi ∈ b.phis) :
          let preds := fn.blocks.toList.filterMap (fun other =>
            if other.term.successors.contains b.label then some other.label else none)
          (preds.all (fun pred => phi.incoming.any (·.1 == pred))) = true ∧
            phi.incoming.all (·.2 < fn.locals) = true := by
        have checked := phiChecked phi member
        split at checked
        · rename_i condition
          have clauses := Bool.and_eq_true_iff.mp condition
          exact ⟨(Bool.and_eq_true_iff.mp clauses.1).2, clauses.2⟩
        · cases checked
      have successors : b.term.successors.all (fun i => (fn.blocks.toList.map (·.label)).contains i) = true := by
        split at termRun
        · assumption
        · cases termRun
      refine ⟨nodupOfChecked _ destinationsChecked.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro phi member
        have contains : phi.dst ∈ b.phis.map (·.dst) := List.mem_map_of_mem member
        exact decide_eq_true_eq.mp (List.all_eq_true.mp destinationsChecked.2 phi.dst contains)
      · intro entryIdent
        simpa [entryIdent] using entryCheck
      · intro phi member pair included
        exact decide_eq_true_eq.mp (List.all_eq_true.mp (phiChecks phi member).2 pair included)
      · intro phi member pred predMember reaches
        have inPreds : pred.label ∈ fn.blocks.toList.filterMap (fun other =>
            if other.term.successors.contains b.label then some other.label else none) :=
          List.mem_filterMap.mpr ⟨pred, Array.mem_toList_iff.mpr predMember, by simp [reaches]⟩
        have hit := List.all_eq_true.mp (phiChecks phi member).1 pred.label inPreds
        obtain ⟨pair, inPhi, eq⟩ := List.any_eq_true.mp hit
        exact ⟨pair, inPhi, beq_iff_eq.mp eq⟩
      · intro i includes
        exact List.mem_of_elem_eq_true (List.all_eq_true.mp successors i includes)
      · intro stmt member
        have statement := yieldStep_member _ _ ?_ statements stmt member
        · cases kind : stmt <;> try rw [kind] at statement
          all_goals dsimp only at statement
          case assign dst e =>
            dsimp only [StatementValidated]
            split at statement
            · rename_i bound
              exact ⟨bound, (veir_except_bind_ok statement).choose_spec.1⟩
            · cases statement
          case load dst width endian addr =>
            dsimp only [StatementValidated]
            split at statement
            · rename_i bound
              exact ⟨bound, checkedMemory _ _ _ (veir_except_bind_ok statement).choose_spec.1⟩
            · cases statement
          case store width endian addr value =>
            dsimp only [StatementValidated]
            obtain ⟨⟨⟩, addresses, more⟩ := veir_except_bind_ok statement
            obtain ⟨⟨⟩, checked, size⟩ := veir_except_bind_ok more
            obtain ⟨addressValid, bits, lower, upper⟩ := checkedMemory _ _ _ addresses
            split at size
            · rename_i equal
              exact ⟨addressValid, bits, lower, upper, checked, beq_iff_eq.mp equal⟩
            · cases size
          case call dst target args =>
            dsimp only [StatementValidated]
            split at statement
            · rename_i bound
              exact ⟨bound, checkedCall _ _ _ _ (veir_except_bind_ok statement).choose_spec.1⟩
            · cases statement
        · intro stmt _ early
          cases stmt <;> simp only [bind, Except.bind, pure, Except.pure] at early <;>
            repeat' first | contradiction | split at early
          all_goals cases Except.ok.inj early
      · rw [ite_eq_left successors] at termRun
        cases term : b.term <;> rw [term] at termRun
        case br => trivial
        case trap => trivial
        case ret e => exact (veir_except_bind_ok termRun).choose_spec.1
        case tailCall target args => exact checkedCall _ _ _ _ (veir_except_bind_ok termRun).choose_spec.1
        case condBr e yes no =>
          obtain ⟨⟨⟩, checked, width⟩ := veir_except_bind_ok termRun
          split at width
          · rename_i eq
            exact ⟨checked, beq_iff_eq.mp eq⟩
          · cases width
    · intro x _ early
      simp only [bind, Except.bind, pure, Except.pure] at early
      repeat' first | contradiction | split at early
      all_goals cases term : x.term <;> try rw [term] at early
      all_goals
        repeat' first | contradiction | split at early
      all_goals cases Except.ok.inj early
  · intro x _ early
    dsimp only at early
    by_cases labels : (!((x.blocks.toList.map (·.label)).isEmpty) &&
      (x.blocks.toList.map (·.label)).eraseDups == x.blocks.toList.map (·.label)) = true
    case neg => rw [ite_eq_right labels] at early; cases early
    rw [ite_eq_left labels] at early
    by_cases params : (x.params.eraseDups == x.params && x.params.all (· < x.locals)) = true
    case neg => rw [ite_eq_right params] at early; cases early
    rw [ite_eq_left params] at early
    obtain ⟨⟨⟩, _, finished⟩ := veir_except_bind_ok early
    cases finished

end Silmaril.Proofs.Machine.BNIL.VeIRSound
