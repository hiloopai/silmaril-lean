module

public import Silmaril.Proofs.Machine.BNIL.VeIRActivation
import all Silmaril.Proofs.Machine.BNIL.VeIRActivation
import all Silmaril.Proofs.Machine.BNIL.VeIRSimulation
import all Silmaril.Proofs.Machine.BNIL.VeIRBuilder
import all Silmaril.Proofs.Machine.BNIL.VeIRExpr
import all Silmaril.Proofs.Machine.BNIL.VeIRMemory
import all Silmaril.Proofs.Machine.BNIL.VeIRSource

public section

namespace Silmaril.Proofs.Machine.BNIL.VeIRSound

open Silmaril.Machine.BNIL VeIRCore

/-- The part of statement emission that is indexed by a single source
    instruction, with recursive lowering made explicit at call sites. -/
@[expose] def activationStatement (p : Program) (id base depth : Nat) (ancestors : List Nat) :
    Stmt → VeIR.Emit PUnit
  | .assign dst value => do VeIR.writeLocal (base + dst) (← VeIR.word base value)
  | .load dst width endian addr => do
    VeIR.emitMemory (some (base + dst)) width endian (← VeIR.word base addr) (← VeIR.lit 0)
  | .store width endian addr value => VeIR.emitStore base width endian addr value
  | .call dst child args => do
    let callSite ← get
    let afterCall ← VeIR.fresh "afterCall"
    let callee ← VeIR.lowerActivation p child (base + dst) afterCall (id :: ancestors) depth
    modify fun s => {s with point := callSite.point, localValues := callSite.localValues}
    VeIR.enter callee (← args.mapM (VeIR.word base))
    VeIR.begin afterCall

/-- Terminator emission for one block, retaining predecessor labels on
    phi edges and the caller continuation on a tail call. -/
@[expose] def activationTerminator (p : Program) (fn : Function) (id base result depth : Nat)
    (ancestors : List Nat) (site ret : String) (label : Nat) : Term → VeIR.Emit PUnit
  | .br dst => VeIR.edge site fn base label dst
  | .condBr test yes no => do
    let yesEdge ← VeIR.fresh "onTrue"
    let noEdge ← VeIR.fresh "onFalse"
    VeIR.condBranch (← VeIR.condition base test) yesEdge noEdge
    VeIR.begin yesEdge
    VeIR.edge site fn base label yes
    VeIR.begin noEdge
    VeIR.edge site fn base label no
  | .ret value => do
    VeIR.writeLocal result (← VeIR.word base value)
    VeIR.branch ret
  | .trap => VeIR.branch "trap"
  | .tailCall child args => do
    let callSite ← get
    let callee ← VeIR.lowerActivation p child result ret (id :: ancestors) depth
    modify fun s => {s with point := callSite.point, localValues := callSite.localValues}
    VeIR.enter callee (← args.mapM (VeIR.word base))

/-- Emission of consecutive source statements. The state on entry to the
    terminator is the result of emitting all statements in order. -/
@[expose] def activationStatements (p : Program) (id base depth : Nat) (ancestors : List Nat)
    (stmts : List Stmt) : VeIR.Emit PUnit :=
  stmts.foldlM (fun _ stmt => activationStatement p id base depth ancestors stmt) PUnit.unit

@[expose] def activationBlock (p : Program) (fn : Function) (id base result depth : Nat)
    (ancestors : List Nat) (site ret : String) (b : Silmaril.Machine.BNIL.Block) : VeIR.Emit PUnit := do
  VeIR.begin (VeIR.blockName site b.label)
  activationStatements p id base depth ancestors b.body
  activationTerminator p fn id base result depth ancestors site ret b.label b.term

@[expose] def activationBlocks (p : Program) (fn : Function) (id base result depth : Nat)
    (ancestors : List Nat) (site ret : String) : VeIR.Emit PUnit :=
  fn.blocks.toList.foldlM (fun _ b => activationBlock p fn id base result depth ancestors site ret b) PUnit.unit

/-- Successful sequential emission determines the builder input and output
    at every source index. These witnesses are the same states that `foldlM`
    threads through the actual emitter. -/
theorem veir_emitted_index {α : Type} (emit : α → VeIR.Emit PUnit)
    (items : List α) (s t : VeIR.Output) (index : Nat) (item : α)
    (built : (items.foldlM (fun (_ : PUnit) x => emit x) PUnit.unit).run s = .ok (PUnit.unit, t))
    (found : items[index]? = some item) :
    ∃ before after,
      ((items.take index).foldlM (fun (_ : PUnit) x => emit x) PUnit.unit).run s = .ok (PUnit.unit, before) ∧
      (emit item).run before = .ok (PUnit.unit, after) ∧
      ((items.drop (index + 1)).foldlM (fun (_ : PUnit) x => emit x) PUnit.unit).run after = .ok (PUnit.unit, t) := by
  induction items generalizing index s with
  | nil => cases found
  | cons x xs ih =>
    rw [List.foldlM_cons, StateT.run_bind] at built
    obtain ⟨⟨⟨⟩, mid⟩, head, rest⟩ := veir_except_bind_ok built
    cases index with
    | zero =>
      cases Option.some.inj found
      exact ⟨s, mid, rfl, head, rest⟩
    | succ j =>
      obtain ⟨before, after, prefixRun, itemRun, tailRun⟩ := ih mid j rest found
      refine ⟨before, after, ?_, itemRun, tailRun⟩
      simp only [List.take_succ_cons, List.foldlM_cons, StateT.run_bind, head]
      exact prefixRun

/-- Expose the exact intermediate builder states meeting at the beginning
    and end of one source block. -/
theorem veir_activationBlock_emitted (p : Program) (fn : Function) (id base result depth : Nat)
    (ancestors : List Nat) (site ret : String) (b : Silmaril.Machine.BNIL.Block) (s t : VeIR.Output)
    (built : (activationBlock p fn id base result depth ancestors site ret b).run s = .ok (PUnit.unit, t)) :
    ∃ opened beforeTerm,
      (VeIR.begin (VeIR.blockName site b.label)).run s = .ok ((), opened) ∧
      (activationStatements p id base depth ancestors b.body).run opened = .ok (PUnit.unit, beforeTerm) ∧
      (activationTerminator p fn id base result depth ancestors site ret b.label b.term).run beforeTerm =
        .ok (PUnit.unit, t) := by
  simp only [activationBlock, StateT.run_bind] at built
  obtain ⟨⟨⟨⟩, opened⟩, opening, afterOpening⟩ := veir_except_bind_ok built
  obtain ⟨⟨⟨⟩, beforeTerm⟩, stmts, term⟩ := veir_except_bind_ok afterOpening
  exact ⟨opened, beforeTerm, opening, stmts, term⟩

/-- Successful expansion resolves the function and its first block, reserves
    exactly its local slice, chooses its label namespace, and emits each block.
    This is an inversion lemma for the executable `lowerActivation`. -/
theorem veir_lowerActivation_emitted (p : Program) (id result fullDepth : Nat) (ret : String)
    (ancestors : List Nat) (s t : VeIR.Output) (activation : VeIR.Instance)
    (built : (VeIR.lowerActivation p id result ret ancestors fullDepth).run s = .ok (activation, t)) :
    ∃ depth fn first reserved site named,
      fullDepth = depth + 1 ∧ ancestors.contains id = false ∧
      p.functions[id]? = some fn ∧ fn.blocks[0]? = some first ∧
      (VeIR.reserveLocals fn.locals).run s = .ok (s.nextSlot, reserved) ∧
      (VeIR.fresh "fn").run reserved = .ok (site, named) ∧
      (activationBlocks p fn id s.nextSlot result depth ancestors site ret).run named = .ok (PUnit.unit, t) ∧
      activation = ⟨VeIR.blockName site first.label, fn.params.map (s.nextSlot + ·), s.nextSlot, fn.locals⟩ := by
  cases fullDepth with
  | zero => cases built
  | succ depth =>
    rw [VeIR.lowerActivation] at built
    cases recursion : ancestors.contains id with
    | true =>
      simp only [recursion, ite_true, StateT.run_bind] at built
      change Except.error "VeIR call expansion requires an acyclic graph" = _ at built
      cases built
    | false =>
      simp only [recursion, Bool.false_eq_true, ite_false] at built
      cases checked : p.functions[id]? with
      | none =>
        rw [checked] at built
        change Except.error s!"unknown function {id}" = _ at built
        cases built
      | some fn =>
        rw [checked] at built
        dsimp only at built
        cases firstBlock : fn.blocks[0]? with
        | none =>
          rw [firstBlock] at built
          change Except.error "empty function" = _ at built
          cases built
        | some first =>
          rw [firstBlock] at built
          simp only [StateT.run_bind] at built
          obtain ⟨⟨base, reserved⟩, held, afterReserve⟩ := veir_except_bind_ok built
          rw [veir_reserveLocals] at held
          have baseEq := Prod.mk.inj (Except.ok.inj held) |>.1
          subst base
          obtain ⟨⟨site, named⟩, name, afterName⟩ := veir_except_bind_ok afterReserve
          obtain ⟨⟨⟨⟩, beforeResult⟩, blocks, returned⟩ := veir_except_bind_ok afterName
          cases Except.ok.inj returned
          refine ⟨depth, fn, first, reserved, site, named, rfl, rfl, rfl, firstBlock, ?_, name, ?_, rfl⟩
          · rw [veir_reserveLocals]; exact held
          · have statements (stmts : List Stmt) :
                (forIn stmts PUnit.unit fun stmt _ =>
                  (fun _ => ForInStep.yield PUnit.unit) <$>
                    activationStatement p id s.nextSlot depth ancestors stmt) =
                  activationStatements p id s.nextSlot depth ancestors stmts := by
                rw [List.forIn_yield_eq_foldlM
                  (fun stmt _ => activationStatement p id s.nextSlot depth ancestors stmt)
                  (fun _ _ _ => PUnit.unit)]
                simp [activationStatements]
            have loop : (forIn fn.blocks PUnit.unit fun b _ =>
                (fun _ => ForInStep.yield PUnit.unit) <$>
                  activationBlock p fn id s.nextSlot result depth ancestors site ret b) =
                activationBlocks p fn id s.nextSlot result depth ancestors site ret := by
              rw [Array.forIn_yield_eq_foldlM
                (fun b _ => activationBlock p fn id s.nextSlot result depth ancestors site ret b)
                (fun _ _ _ => PUnit.unit)]
              simp [activationBlocks]
            rw [← loop]
            refine Eq.trans ?_ blocks
            congr 1
            congr 1
            funext b unused
            simp only [activationBlock, ← statements, map_eq_pure_bind, bind_assoc]
            congr 1
            funext u
            congr 1
            · congr 1
              funext stmt unused'
              cases stmt <;> simp only [activationStatement, bind_assoc]
            · funext done
              cases b.term <;> simp only [activationTerminator, bind_assoc]

/-- Recover a source block's emission from the actual activation expansion.
    Recursive call subtrees remain in the suffix and prefix builder states. -/
theorem veir_activationBlock_at (p : Program) (fn : Function) (id base result depth : Nat)
    (ancestors : List Nat) (site ret : String) (s t : VeIR.Output) (index : Nat)
    (b : Silmaril.Machine.BNIL.Block) (found : fn.blocks[index]? = some b)
    (built : (activationBlocks p fn id base result depth ancestors site ret).run s = .ok (PUnit.unit, t)) :
    let emit := activationBlock p fn id base result depth ancestors site ret
    ∃ before after,
      ((fn.blocks.toList.take index).foldlM (fun (_ : PUnit) x => emit x) PUnit.unit).run s =
        .ok (PUnit.unit, before) ∧
      (emit b).run before = .ok (PUnit.unit, after) ∧
      ((fn.blocks.toList.drop (index + 1)).foldlM (fun (_ : PUnit) x => emit x) PUnit.unit).run after =
        .ok (PUnit.unit, t) :=
  veir_emitted_index (activationBlock p fn id base result depth ancestors site ret) fn.blocks.toList s t index b built
    (by simpa only [Array.getElem?_toList] using found)

/-- Recover the builder states at a statement boundary without approximating
    the order in which its operands and subsequent statements are emitted. -/
theorem veir_activationStatement_at (p : Program) (id base depth : Nat) (ancestors : List Nat)
    (stmts : List Stmt) (s t : VeIR.Output) (index : Nat) (stmt : Stmt)
    (found : stmts[index]? = some stmt)
    (built : (activationStatements p id base depth ancestors stmts).run s = .ok (PUnit.unit, t)) :
    ∃ before after,
      (activationStatements p id base depth ancestors (stmts.take index)).run s = .ok (PUnit.unit, before) ∧
      (activationStatement p id base depth ancestors stmt).run before = .ok (PUnit.unit, after) ∧
      (activationStatements p id base depth ancestors (stmts.drop (index + 1))).run after = .ok (PUnit.unit, t) :=
  veir_emitted_index _ stmts s t index stmt built found

/-- Non-tail calls expand a callee, restore the caller's emission cursor and
    cache, emit argument evaluation and entry, and open a fresh continuation. -/
theorem veir_activationCall_emitted (p : Program) (id base depth dst child : Nat)
    (ancestors : List Nat) (args : List Expr) (s t : VeIR.Output)
    (built : (activationStatement p id base depth ancestors (.call dst child args)).run s = .ok (PUnit.unit, t)) :
    ∃ afterCall named callee lowered refs ready entered,
      (VeIR.fresh "afterCall").run s = .ok (afterCall, named) ∧
      (VeIR.lowerActivation p child (base + dst) afterCall (id :: ancestors) depth).run named = .ok (callee, lowered) ∧
      (args.mapM (VeIR.word base)).run {lowered with point := s.point, localValues := s.localValues} =
        .ok (refs, ready) ∧
      (VeIR.enter callee refs).run ready = .ok ((), entered) ∧
      (VeIR.begin afterCall).run entered = .ok ((), t) := by
  simp only [activationStatement, StateT.run_bind, StateT.run_get, pure_bind] at built
  obtain ⟨⟨label, named⟩, fresh, more⟩ := veir_except_bind_ok built
  obtain ⟨⟨callee, lowered⟩, loweredRun, more⟩ := veir_except_bind_ok more
  simp only [StateT.run_modify, pure_bind] at more
  obtain ⟨⟨refs, ready⟩, evaluated, more⟩ := veir_except_bind_ok more
  obtain ⟨⟨⟨⟩, entered⟩, enterRun, beginRun⟩ := veir_except_bind_ok more
  exact ⟨label, named, callee, lowered, refs, ready, entered, fresh, loweredRun, evaluated, enterRun, beginRun⟩

/-- Tail calls keep the original result slot and continuation and restore
    the emission cursor and cache before emitting the callee's entry. -/
theorem veir_activationTail_emitted (p : Program) (fn : Function) (id base result depth block child : Nat)
    (ancestors : List Nat) (site ret : String) (args : List Expr) (s t : VeIR.Output)
    (built : (activationTerminator p fn id base result depth ancestors site ret block (.tailCall child args)).run s =
      .ok (PUnit.unit, t)) :
    ∃ callee lowered refs ready,
      (VeIR.lowerActivation p child result ret (id :: ancestors) depth).run s = .ok (callee, lowered) ∧
      (args.mapM (VeIR.word base)).run {lowered with point := s.point, localValues := s.localValues} =
        .ok (refs, ready) ∧
      (VeIR.enter callee refs).run ready = .ok ((), t) := by
  simp only [activationTerminator, StateT.run_bind, StateT.run_get, pure_bind] at built
  obtain ⟨⟨callee, lowered⟩, loweredRun, more⟩ := veir_except_bind_ok built
  simp only [StateT.run_modify, pure_bind] at more
  obtain ⟨⟨refs, ready⟩, evaluated, enterRun⟩ := veir_except_bind_ok more
  exact ⟨callee, lowered, refs, ready, loweredRun, evaluated, enterRun⟩

/-- The emitter keeps each conditional phi edge in its own fresh block. -/
theorem veir_activationCond_emitted (p : Program) (fn : Function) (id base result depth label yes no : Nat)
    (ancestors : List Nat) (site ret : String) (test : Expr) (s t : VeIR.Output)
    (built : (activationTerminator p fn id base result depth ancestors site ret label (.condBr test yes no)).run s =
      .ok (PUnit.unit, t)) :
    ∃ onTrue withTrue onFalse withFalse cond tested closed yesIn yesOut noIn,
      (VeIR.fresh "onTrue").run s = .ok (onTrue, withTrue) ∧
      (VeIR.fresh "onFalse").run withTrue = .ok (onFalse, withFalse) ∧
      (VeIR.condition base test).run withFalse = .ok (cond, tested) ∧
      (VeIR.condBranch cond onTrue onFalse).run tested = .ok ((), closed) ∧
      (VeIR.begin onTrue).run closed = .ok ((), yesIn) ∧
      (VeIR.edge site fn base label yes).run yesIn = .ok ((), yesOut) ∧
      (VeIR.begin onFalse).run yesOut = .ok ((), noIn) ∧
      (VeIR.edge site fn base label no).run noIn = .ok ((), t) := by
  simp only [activationTerminator, StateT.run_bind] at built
  obtain ⟨⟨onTrue, withTrue⟩, newTrue, more⟩ := veir_except_bind_ok built
  obtain ⟨⟨onFalse, withFalse⟩, newFalse, more⟩ := veir_except_bind_ok more
  obtain ⟨⟨cond, tested⟩, testRun, more⟩ := veir_except_bind_ok more
  obtain ⟨⟨⟨⟩, closed⟩, branchRun, more⟩ := veir_except_bind_ok more
  obtain ⟨⟨⟨⟩, yesIn⟩, yesBegin, more⟩ := veir_except_bind_ok more
  obtain ⟨⟨⟨⟩, yesOut⟩, yesEdge, more⟩ := veir_except_bind_ok more
  obtain ⟨⟨⟨⟩, noIn⟩, noBegin, noEdge⟩ := veir_except_bind_ok more
  exact ⟨_, _, _, _, _, _, _, _, _, _, newTrue, newFalse, testRun, branchRun, yesBegin, yesEdge, noBegin, noEdge⟩

/-- The source successor and its validated simultaneous phi edges, together
    with the block allocated to that successor by the emitter. -/
structure ActivationSuccessor (fn : Function) (site : String) (prev target : Nat)
    (blocks : Blocks) (localCount : Nat) where
  source : Silmaril.Machine.BNIL.Block
  targetBlock : VeIRCore.Block
  pairs : List (Nat × Nat)
  found : fn.blocks.find? (·.label == target) = some source
  resolved : blocks[VeIR.blockName site target]? = some targetBlock
  noArgs : targetBlock.args = []
  sources : phiSources (some prev) source.phis = .ok pairs
  unique : (pairs.map Prod.fst).Nodup
  bounded : ∀ pair ∈ pairs, pair.1 < localCount ∧ pair.2 < localCount

private theorem blockLookup_label (blocks : Blocks) (mod : VeIRModule) (name : String) (b : VeIRCore.Block)
    (built : buildBlockMap mod.blocks = .ok blocks) (lookup : blocks[name]? = some b) : b.label = name := by
  obtain ⟨_, found, absent⟩ := veir_buildBlockMap_sound mod.blocks blocks built
  by_cases occurs : name ∈ mod.blocks.toList.map VeIRCore.Block.label
  · obtain ⟨listed, mem, eq⟩ := List.mem_map.mp occurs
    have output : blocks[name]? = some listed := eq ▸ found listed mem
    cases Option.some.inj (lookup.symm.trans output)
    exact eq
  · rw [absent name occurs] at lookup
    cases lookup

/-- Execute the selected predecessor edge after the branch condition has
    been computed. The untaken phi copies are absent from the execution. -/
theorem veir_condEdge_suffix_steps {setup body : VeIR.Output} {mod : VeIRModule} {blocks : Blocks}
    (assembly : BodyAssembly setup body mod blocks) (start : VeIRCore.Frame)
    (s closed yesIn yesOut noIn t : VeIR.Output) (site onTrue onFalse : String) (fn : Function)
    (base prev yes no : Nat) (layout : MemoryLayout) (slots first capacity : Nat)
    (old : Array (Option UInt64)) (cond : Ref) (bit : UInt64)
    (point : AtPoint blocks s start) (extension : OutputExtends t body)
    (built : (VeIR.condBranch cond onTrue onFalse).run s = .ok ((), closed))
    (opensTrue : (VeIR.begin onTrue).run closed = .ok ((), yesIn))
    (trueEdge : (VeIR.edge site fn base prev yes).run yesIn = .ok ((), yesOut))
    (opensFalse : (VeIR.begin onFalse).run yesOut = .ok ((), noIn))
    (falseEdge : (VeIR.edge site fn base prev no).run noIn = .ok ((), t))
    (live : start.state.integer w1 cond = .ok bit)
    (fixed : ActivationFixed setup layout slots first capacity start.state)
    (locals : LocalsMatch start.state base old) (isLocal : first ≤ base) (fits : base + old.size ≤ slots)
    (seen : Std.HashSet String) (checked : checkDefinitions mod.blocks = .ok seen)
    (header : VeIRCore.Block) (headerAt : mod.blocks[0]? = some header)
    (trueNotHeader : onTrue ≠ header.label) (falseNotHeader : onFalse ≠ header.label)
    (fixedInHeader : ∀ name, RuntimeName setup layout slots first name → name ∈ header.definitions)
    (ifTrue : ActivationSuccessor fn site prev yes blocks old.size)
    (ifFalse : ActivationSuccessor fn site prev no blocks old.size) :
    let dest := if bit ≠ 0 then ifTrue.targetBlock else ifFalse.targetBlock
    let pairs := if bit ≠ 0 then ifTrue.pairs else ifFalse.pairs
    ∃ fuel out, Steps blocks mod.returnCount start fuel ⟨dest, 0, out⟩ ∧
      LocalsMatch out base (applyPhiSlots old pairs old) ∧ ActivationFixed setup layout slots first capacity out ∧
      (∀ (b : Buffer), b ≠ .arena → b ≠ .localInit → out.memory[b]? = start.state.memory[b]?) ∧
      ∀ (b : Buffer) (i : Nat), i < base ∨ base + old.size ≤ i → backingCell out b i = backingCell start.state b i := by
  obtain ⟨openFalseExt, openFalse⟩ := veir_begin_mono onFalse [] _ _ _ trivial opensFalse
  obtain ⟨falseExt, _⟩ := veir_edge_mono site fn base prev no _ _ _ openFalse falseEdge
  have falsePrefix := falseExt.trans extension
  have trueSuffix := openFalseExt.trans falsePrefix
  obtain ⟨openTrueExt, openTrue⟩ := veir_begin_mono onTrue [] _ _ _ trivial opensTrue
  obtain ⟨trueExt, _⟩ := veir_edge_mono site fn base prev yes _ _ _ openTrue trueEdge
  have truePrefix := trueExt.trans trueSuffix
  have allExt := openTrueExt.trans truePrefix
  by_cases taken : bit = 0
  · simp only [taken, ne_eq, not_true_eq_false, ite_false]
    obtain ⟨passing, resolved, empty, _, place⟩ := veir_begin_in_map assembly yesOut noIn onFalse [] opensFalse falsePrefix
    have notHeader : passing.label ≠ header.label := by
      have labelEq := blockLookup_label blocks mod _ _ assembly.blockMap resolved
      exact fun eq => falseNotHeader (labelEq.symm.trans eq)
    have branch := veir_condBranch_steps assembly s closed start point allExt cond onTrue onFalse bit passing
      built live (by simpa [taken] using resolved) empty
    obtain ⟨_, out, completed, matched, bounded, frame, outside⟩ := veir_edge_steps assembly noIn t
      ⟨passing, 0, start.state⟩ site fn base prev no ifFalse.source layout slots first capacity old
      (place _) extension falseEdge ifFalse.found ifFalse.pairs ifFalse.sources ifFalse.unique ifFalse.bounded
      fixed locals isLocal fits seen checked header headerAt notHeader fixedInHeader
      ifFalse.targetBlock ifFalse.resolved ifFalse.noArgs
    exact ⟨_, out, branch.steps.trans completed, matched, bounded, frame, outside⟩
  · simp only [taken, ne_eq, not_false_eq_true, ite_true]
    obtain ⟨passing, resolved, empty, _, place⟩ := veir_begin_in_map assembly closed yesIn onTrue [] opensTrue truePrefix
    have notHeader : passing.label ≠ header.label := by
      have labelEq := blockLookup_label blocks mod _ _ assembly.blockMap resolved
      exact fun eq => trueNotHeader (labelEq.symm.trans eq)
    have branch := veir_condBranch_steps assembly s closed start point allExt cond onTrue onFalse bit passing
      built live (by simpa [taken] using resolved) empty
    obtain ⟨_, out, completed, matched, bounded, frame, outside⟩ := veir_edge_steps assembly yesIn yesOut
      ⟨passing, 0, start.state⟩ site fn base prev yes ifTrue.source layout slots first capacity old
      (place _) trueSuffix trueEdge ifTrue.found ifTrue.pairs ifTrue.sources ifTrue.unique ifTrue.bounded
      fixed locals isLocal fits seen checked header headerAt notHeader fixedInHeader
      ifTrue.targetBlock ifTrue.resolved ifTrue.noArgs
    exact ⟨_, out, branch.steps.trans completed, matched, bounded, frame, outside⟩

private theorem word_open (base : Nat) (expr : Expr) : OpenEmit (VeIR.word base expr) :=
  openThen (veir_expression_mono base expr) fun _ => openConvert _ _ _ _

/-- Arguments are lowered and executed from left to right. The list preserves
    the SSA values of earlier arguments while evaluating later ones. The
    hypotheses describe one expression and are shared by calls and tail calls. -/
theorem veir_callArgs_steps (blocks : Blocks) (returns base : Nat)
    (locals : Array (Option UInt64)) (body : VeIR.Output)
    (ready : VeIR.Output → VeIRCore.Frame → Prop) (liveBefore : VeIR.Output → Ref → Prop)
    (trapped : VeIRCore.Frame → Prop)
    (opened : ∀ s frame, ready s frame → OpenPoint s)
    (liveMono : ∀ (s t : VeIR.Output), OutputExtends s t → ∀ r, liveBefore s r → liveBefore t r)
    (wordSteps : ∀ e s t r frame, e.validate locals.size = .ok () →
      (VeIR.word base e).run s = .ok (r, t) → OutputExtends t body → ready s frame →
      ∃ fuel last, Steps blocks returns frame fuel last ∧ last.state.memory = frame.state.memory ∧
        (∀ ref, liveBefore s ref → last.state.values[ref.name]? = frame.state.values[ref.name]?) ∧
        match eval locals e with
        | .ok v => ready t last ∧ last.state.integer w64 r = .ok v ∧ liveBefore t r
        | .error _ => trapped last)
    (args : List Expr) (refs : List Ref) (s t : VeIR.Output) (start : VeIRCore.Frame)
    (wellTyped : ∀ e ∈ args, e.validate locals.size = .ok ())
    (built : (args.mapM (VeIR.word base)).run s = .ok (refs, t))
    (extension : OutputExtends t body) (initial : ready s start) :
    ∃ fuel out, Steps blocks returns start fuel out ∧ out.state.memory = start.state.memory ∧
      (∀ ref, liveBefore s ref → out.state.values[ref.name]? = start.state.values[ref.name]?) ∧
      match args.mapM (eval locals) with
      | .ok words => ready t out ∧ refs.mapM (out.state.integer w64) = .ok words
      | .error _ => trapped out := by
  induction args generalizing refs s start with
  | nil =>
    cases Except.ok.inj built
    exact ⟨0, start, .refl _, rfl, fun _ _ => rfl, initial, rfl⟩
  | cons e es ih =>
    rw [List.mapM_cons, StateT.run_bind] at built
    obtain ⟨⟨arg, mid⟩, argRun, rest⟩ := veir_except_bind_ok built
    rw [StateT.run_bind] at rest
    obtain ⟨⟨otherRefs, last⟩, tailRun, done⟩ := veir_except_bind_ok rest
    cases Except.ok.inj done
    obtain ⟨prefixExt, midOpen⟩ := word_open base e _ _ _ (opened s start initial) argRun
    obtain ⟨tailExt, _⟩ := openListMapM es _ (word_open base) _ _ _ midOpen tailRun
    obtain ⟨argFuel, afterArg, executed, memory, framed, spec⟩ := wordSteps e s mid arg start
      (wellTyped e List.mem_cons_self) argRun (tailExt.trans extension) initial
    rw [List.mapM_cons]
    cases evalHead : eval locals e with
    | error msg =>
      rw [evalHead] at spec
      exact ⟨argFuel, afterArg, executed, memory, framed, spec⟩
    | ok value =>
      rw [evalHead] at spec
      obtain ⟨readyMid, readArg, liveArg⟩ := spec
      obtain ⟨_, out, tail, sameMem, keep, result⟩ := ih otherRefs mid afterArg
        (fun a mem => wellTyped a (List.mem_cons_of_mem e mem)) tailRun readyMid
      refine ⟨_, out, executed.trans tail, sameMem.trans memory, fun r live => ?_, ?_⟩
      · exact (keep r (liveMono s mid prefixExt r live)).trans (framed r live)
      · cases evalTail : es.mapM (eval locals) with
        | error msg =>
          rw [evalTail] at result
          exact result
        | ok values =>
          rw [evalTail] at result
          obtain ⟨finished, reads⟩ := result
          have retained : out.state.integer w64 arg = .ok value :=
            (veir_integer_congr arg w64 (keep arg liveArg)).trans readArg
          refine ⟨finished, ?_⟩
          rw [List.mapM_cons, retained]
          change (do let tail ← otherRefs.mapM (out.state.integer w64); pure (value :: tail)) = .ok (value :: values)
          rw [reads]
          rfl

/-- Enter a callee from the exact entry fragment emitted at a call site.
    The source parameter initialization agrees with the actual stores, and
    caller cells below the callee's slice stay live. -/
theorem veir_callEntry_steps {setup body : VeIR.Output} {mod : VeIRModule} {blocks : Blocks}
    (assembly : BodyAssembly setup body mod blocks) (start : VeIRCore.Frame)
    (s t : VeIR.Output) (activation : VeIR.Instance) (args : List Ref) (words : List UInt64)
    (p : Program) (target : Nat) (fn : Function) (sourceFrame : Silmaril.Machine.BNIL.Frame)
    (layout : MemoryLayout) (slots first capacity : Nat)
    (point : AtPoint blocks s start) (extension : OutputExtends t body)
    (built : (VeIR.enter activation args).run s = .ok ((), t))
    (pool : ConstantsDeclared s) (constantPrefix : t.constantDecls.toList <+: setup.constantDecls.toList)
    (firstInBuilder : s.firstLocalSlot = first)
    (fixed : ActivationFixed setup layout slots first capacity start.state)
    (isLocal : first ≤ activation.base) (fits : activation.base + activation.locals ≤ slots)
    (function : p.functions[target]? = some fn) (initialized : entry p target words = .ok sourceFrame)
    (params : activation.params = fn.params.map (activation.base + ·)) (size : activation.locals = fn.locals)
    (valid : ∀ i ∈ fn.params, i < fn.locals) (argsRead : args.mapM (start.state.integer w64) = .ok words)
    (dest : VeIRCore.Block) (resolved : blocks[activation.entryBlock]? = some dest) (noArgs : dest.args = []) :
    ∃ fuel out, Steps blocks mod.returnCount start fuel ⟨dest, 0, out⟩ ∧
      LocalsMatch out activation.base sourceFrame.vars ∧
      ActivationFixed setup layout slots first capacity out ∧ out.values = start.state.values ∧
      (∀ (b : Buffer), b ≠ .arena → b ≠ .localInit → out.memory[b]? = start.state.memory[b]?) ∧
      ∀ (b : Buffer) (i : Nat), i < activation.base ∨ activation.base + activation.locals ≤ i →
        backingCell out b i = backingCell start.state b i := by
  have slotsValid (i : Nat) (mem : i ∈ activation.params) :
      activation.base ≤ i ∧ i < activation.base + activation.locals := by
    rw [params] at mem
    obtain ⟨j, param, rfl⟩ := List.mem_map.mp mem
    have bounded := valid j param
    omega
  obtain ⟨fuel, out, ran, locals, preserved, ssa, foreign, outside⟩ :=
    veir_enter_steps assembly start s t activation args words layout slots first capacity point extension built
      pool constantPrefix firstInBuilder fixed isLocal fits slotsValid argsRead dest resolved noArgs
  rw [veir_enteredVars_eq_entry p target words fn sourceFrame activation function initialized params size] at locals
  exact ⟨fuel, out, ran, locals, preserved, ssa, foreign, outside⟩

/-- The logical source memory depends only on the byte buffers and their
    initialization cells. Slot stores do not affect it. -/
theorem ActivationMemory.ofUnchangedBuffers {layout : MemoryLayout} {memory : Memory} {before after : VeIRCore.State}
    (matching : ActivationMemory layout memory before)
    (preserves : ∀ b : Buffer, b ≠ .arena → b ≠ .localInit → after.memory[b]? = before.memory[b]?) :
    ActivationMemory layout memory after := by
  intro i region found off bound
  have flags := preserves .byteInit (by decide) (by decide)
  have bytes := preserves (.region i) (by intro h; cases h) (by intro h; cases h)
  simpa only [backingCell, flags, bytes] using matching i region found off bound

/-- A slot-only fragment preserves the trace when it leaves the reserved
    trace-count cell undisturbed. -/
theorem ActivationTrace.ofUnchangedBuffers {capacity : Nat} {tr : Array (Nat × MemEvent)} {before after : VeIRCore.State}
    (matching : ActivationTrace capacity tr before)
    (trace : after.memory[Buffer.trace]? = before.memory[Buffer.trace]?)
    (count : backingCell after .arena VeIR.traceCountSlot = backingCell before .arena VeIR.traceCountSlot) :
    ActivationTrace capacity tr after := by
  refine ⟨matching.1, count.trans matching.2.1, ?_⟩
  intro k invocation ev entry
  simpa only [backingCell, trace] using matching.2.2 k invocation ev entry

/-- Updating a disjoint activation preserves the caller's local flags and
    values. The frame condition needs only the two slot buffers. -/
theorem LocalsMatch.ofSlotsBelow {base stop : Nat} {vars : Array (Option UInt64)} {before after : VeIRCore.State}
    (matching : LocalsMatch before base vars) (bound : base + vars.size ≤ stop)
    (preserves : ∀ b i, i < stop → backingCell after b i = backingCell before b i) :
    LocalsMatch after base vars := by
  intro i value read
  have indexBound := (Array.getElem?_eq_some_iff.mp read).1
  obtain ⟨flag, word⟩ := matching i value read
  exact ⟨(preserves .localInit (base + i) (by omega)).trans flag,
    fun v equal => (preserves .arena (base + i) (by omega)).trans (word v equal)⟩

/-- The source performs a block's pending phi copies before executing its
    first instruction. Target lowering performs those same copies on the
    predecessor edge, so the activation relation uses these normalized locals. -/
@[expose] def sourceBlockLocals (frame : Silmaril.Machine.BNIL.Frame) (block : Silmaril.Machine.BNIL.Block) :
    Except String (Array (Option UInt64)) :=
  if frame.index == 0 then phiValues frame block else .ok frame.vars

/-- Evaluate a source assignment after the pending edge copies. The source
    leaves the activation stack, byte memory, and trace unchanged. -/
theorem veir_sourceStep_assign (p : Program) (layout : MemoryLayout) (tag : UInt64) (cfg : SourceConfig)
    (block : Silmaril.Machine.BNIL.Block) (locals : Array (Option UInt64)) (dst : Nat) (expr : Expr)
    (found : cfg.frame.func.blocks.find? (·.label == cfg.frame.pc) = some block)
    (phi : sourceBlockLocals cfg.frame block = .ok locals)
    (statement : block.body[cfg.frame.index]? = some (.assign dst expr)) :
    sourceStep p layout tag cfg = (do
      let word ← eval locals expr
      return .next {cfg with frame := {cfg.frame with
        index := cfg.frame.index + 1
        vars := locals.set! dst (some word)}}) := by
  simp only [sourceBlockLocals] at phi
  unfold sourceStep sourceIteration
  dsimp only
  rw [found]
  dsimp only
  split at phi
  · rename_i h
    simp only [h, ite_true, phi, statement]
    simp only [bind, Except.bind, pure, Except.pure]
    cases eval locals expr <;> rfl
  · rename_i h
    cases Except.ok.inj phi
    simp only [h, statement]
    cases eval cfg.frame.vars expr <;> rfl

private theorem wordWidth_eq64 {w : Width} (bits : w.bits = 64) : w = w64 := by
  cases w
  cases bits
  rfl

/-- A lowered source assignment executes the precise source step, including
    pending predecessor copies already reflected in `vars`. An undefined
    read takes the trap edge before any write. -/
theorem veir_assignment_steps {blocks : Blocks} {setup body : VeIR.Output} {mod : VeIRModule}
    {layout : MemoryLayout} {slots first capacity base dst : Nat} {trap : VeIRCore.Block}
    {vars : Array (Option UInt64)} {s t : VeIR.Output} {start : VeIRCore.Frame}
    (env : ExprEnvironment blocks setup body mod layout slots first capacity trap)
    (ready : ExprFrameReady blocks setup layout slots first capacity base vars s start)
    (slice : first ≤ base) (fits : base + vars.size ≤ slots) (bound : dst < vars.size)
    (e : Expr) (valid : e.validate vars.size = .ok ())
    (p : Program) (id depth : Nat) (ancestors : List Nat) (tag : UInt64) (cfg : SourceConfig)
    (block : Silmaril.Machine.BNIL.Block)
    (found : cfg.frame.func.blocks.find? (·.label == cfg.frame.pc) = some block)
    (phi : sourceBlockLocals cfg.frame block = .ok vars)
    (statement : block.body[cfg.frame.index]? = some (.assign dst e))
    (built : (activationStatement p id base depth ancestors (.assign dst e)).run s = .ok (PUnit.unit, t))
    (extension : OutputExtends t body) :
    ∃ fuel out, Steps blocks mod.returnCount start fuel out ∧
      match sourceStep p layout tag cfg with
      | .ok (.next next) => ExprFrameReady blocks setup layout slots first capacity base next.frame.vars t out ∧
          (∀ (b : Buffer), b ≠ .arena → b ≠ .localInit → out.state.memory[b]? = start.state.memory[b]?) ∧
          ∀ (b : Buffer) (i : Nat), i ≠ base + dst → backingCell out.state b i = backingCell start.state b i
      | .ok (.returned _ _) => False
      | .error _ => ActivationTrap blocks setup layout slots first capacity out := by
  simp only [activationStatement, StateT.run_bind] at built
  obtain ⟨⟨arg, evaluated⟩, emitted, writeRun⟩ := veir_except_bind_ok built
  obtain ⟨_, openEval⟩ := word_open base e _ _ _ ready.openBlock emitted
  obtain ⟨writeExt, writeOpen⟩ := openWriteLocal (base + dst) arg _ _ _ openEval writeRun
  obtain ⟨fuel, atWrite, ran, memory, result⟩ :=
    veir_word_steps env slice fits e valid ready (writeExt.trans extension) emitted
  rw [veir_sourceStep_assign p layout tag cfg block vars dst e found phi statement]
  cases value : eval vars e with
  | error _ =>
    rw [value] at result
    obtain ⟨label, index⟩ := result
    exact ⟨fuel, atWrite, ran.steps, ⟨label ▸ env.trapBlock, index⟩, env.fixedAfter ready.fixed ran memory⟩
  | ok word =>
    rw [value] at result
    obtain ⟨atResult, olderArg, w, width, live⟩ := result
    have read : atWrite.state.integer w64 arg = .ok word := wordWidth_eq64 width ▸ live
    obtain ⟨_, out, assigned, point, fixed, locals, cache, writes⟩ :=
      veir_assignment_suffix_steps env.assembly evaluated t atWrite layout slots first capacity base dst vars arg word
        atResult.point extension atResult.pool (extension.constants.trans env.constantPrefix) atResult.firstSlot
        slice fits bound atResult.fixed atResult.locals atResult.cache read writeRun
    obtain ⟨_, _, _, append⟩ := appendWriteLocal evaluated t (base + dst) arg
      (by rw [atResult.firstSlot]; omega) atResult.pool writeRun
    have updated := veir_writeLocal_cache evaluated t (base + dst) arg writeRun
    have oldNames : ∀ (i : Nat) (ref : Ref), t.localValues[i]? = some ref → ExprNameBefore ref.name t.nextName := by
      intro i ref hit
      rw [updated] at hit
      by_cases same : base + dst = i
      · subst i
        have eq : arg = ref := by simpa using hit
        exact eq ▸ olderArg.mono writeExt.nextName
      · have before : evaluated.localValues[i]? = some ref := by
          simpa [Std.HashMap.getElem?_insert, same, Ne.symm same] using hit
        exact (atResult.olderCache i ref before).mono writeExt.nextName
    refine ⟨_, out, ran.steps.trans assigned, ⟨point, writeOpen, append.declared atResult.pool,
      append.firstLocalSlot.trans atResult.firstSlot, fixed, locals, cache, oldNames⟩, ?_, ?_⟩
    · intro b notArena notFlags
      rw [writes.foreign b notArena notFlags, memory]
    · intro b i different
      rw [writes.frameCell b i different]
      simp only [backingCell, memory]

/-- Execute the actual argument list with expression soundness instantiated
    at the caller's locals. Earlier argument values survive later evaluation. -/
theorem veir_callArgs_expression_steps {blocks : Blocks} {setup body : VeIR.Output} {mod : VeIRModule}
    {layout : MemoryLayout} {slots first capacity base : Nat} {trap : VeIRCore.Block}
    {vars : Array (Option UInt64)} {s t : VeIR.Output} {start : VeIRCore.Frame}
    (env : ExprEnvironment blocks setup body mod layout slots first capacity trap)
    (initial : ExprFrameReady blocks setup layout slots first capacity base vars s start)
    (slice : first ≤ base) (fits : base + vars.size ≤ slots) (args : List Expr) (refs : List Ref)
    (valid : ∀ e ∈ args, e.validate vars.size = .ok ())
    (built : (args.mapM (VeIR.word base)).run s = .ok (refs, t)) (extension : OutputExtends t body) :
    ∃ fuel out, Steps blocks mod.returnCount start fuel out ∧ out.state.memory = start.state.memory ∧
      (∀ r : Ref, ExprNameBefore r.name s.nextName → out.state.values[r.name]? = start.state.values[r.name]?) ∧
      match args.mapM (eval vars) with
      | .ok words => ExprFrameReady blocks setup layout slots first capacity base vars t out ∧
          refs.mapM (out.state.integer w64) = .ok words
      | .error _ => ActivationTrap blocks setup layout slots first capacity out := by
  refine veir_callArgs_steps blocks mod.returnCount base vars body
    (ExprFrameReady blocks setup layout slots first capacity base vars)
    (fun state ref => ExprNameBefore ref.name state.nextName)
    (ActivationTrap blocks setup layout slots first capacity) (fun _ _ ready => ready.openBlock)
    (fun _ _ extension _ old => old.mono extension.nextName) ?_ args refs s t start valid built extension initial
  intro e before after ref frame valid emitted ext ready
  obtain ⟨fuel, out, ran, memory, observed⟩ := veir_word_steps env slice fits e valid ready ext emitted
  refine ⟨fuel, out, ran.steps, memory, fun r old => ran.frame r.name old.excludes, ?_⟩
  cases evaluated : eval vars e with
  | error _ =>
    rw [evaluated] at observed
    obtain ⟨block, index⟩ := observed
    exact ⟨⟨block ▸ env.trapBlock, index⟩, env.fixedAfter ready.fixed ran memory⟩
  | ok word =>
    rw [evaluated] at observed
    obtain ⟨next, older, w, bits, read⟩ := observed
    exact ⟨next, wordWidth_eq64 bits ▸ read, older⟩

private theorem wordWidth_eq1 {w : Width} (bits : w.bits = 1) : w = w1 := by
  cases w
  cases bits
  rfl

private theorem ExprFrameReady.afterFresh {blocks : Blocks} {setup : VeIR.Output} {layout : MemoryLayout}
    {slots first capacity base : Nat} {vars : Array (Option UInt64)} {s t : VeIR.Output} {frame : VeIRCore.Frame}
    {tag name : String} (ready : ExprFrameReady blocks setup layout slots first capacity base vars s frame)
    (run : (VeIR.fresh tag).run s = .ok (name, t)) :
    ExprFrameReady blocks setup layout slots first capacity base vars t frame := by
  rw [veir_fresh] at run
  cases Except.ok.inj run
  exact ⟨ready.point, ready.openBlock, ready.pool, ready.firstSlot, ready.fixed, ready.locals, ready.cache,
    fun i r hit => (ready.olderCache i r hit).mono (Nat.le_succ _)⟩

/-- Execute the original conditional terminator, starting from the source test
    expression and ending after the selected edge has performed its phi copies. -/
theorem veir_activationCond_steps {setup body : VeIR.Output} {mod : VeIRModule} {blocks : Blocks}
    {layout : MemoryLayout} {slots first capacity base prev yes no : Nat} {trap : VeIRCore.Block}
    {vars : Array (Option UInt64)} {s t : VeIR.Output} {start : VeIRCore.Frame}
    (env : ExprEnvironment blocks setup body mod layout slots first capacity trap)
    (ready : ExprFrameReady blocks setup layout slots first capacity base vars s start)
    (slice : first ≤ base) (fits : base + vars.size ≤ slots)
    (test : Expr) (valid : test.validate vars.size = .ok ()) (boolean : test.width = 1)
    (p : Program) (fn : Function) (id result depth : Nat) (ancestors : List Nat) (site ret : String)
    (built : (activationTerminator p fn id base result depth ancestors site ret prev (.condBr test yes no)).run s =
      .ok (PUnit.unit, t)) (extension : OutputExtends t body)
    (seen : Std.HashSet String) (checked : checkDefinitions mod.blocks = .ok seen)
    (header : VeIRCore.Block) (headerAt : mod.blocks[0]? = some header)
    (armLabels : ∀ n : Nat, s!"onTrue{n}" ≠ header.label ∧ s!"onFalse{n}" ≠ header.label)
    (fixedInHeader : ∀ name, RuntimeName setup layout slots first name → name ∈ header.definitions)
    (ifTrue : ActivationSuccessor fn site prev yes blocks vars.size)
    (ifFalse : ActivationSuccessor fn site prev no blocks vars.size) :
    ∃ fuel out, Steps blocks mod.returnCount start fuel out ∧
      match eval vars test with
      | .error _ => ActivationTrap blocks setup layout slots first capacity out
      | .ok bit =>
        let dest := if bit ≠ 0 then ifTrue.targetBlock else ifFalse.targetBlock
        let pairs := if bit ≠ 0 then ifTrue.pairs else ifFalse.pairs
        out.block = dest ∧ out.index = 0 ∧ LocalsMatch out.state base (applyPhiSlots vars pairs vars) ∧
          ActivationFixed setup layout slots first capacity out.state ∧
          (∀ (b : Buffer), b ≠ .arena → b ≠ .localInit → out.state.memory[b]? = start.state.memory[b]?) ∧
          ∀ (b : Buffer) (i : Nat), i < base ∨ base + vars.size ≤ i →
            backingCell out.state b i = backingCell start.state b i := by
  obtain ⟨onTrue, withTrue, onFalse, withFalse, cond, tested, closed, yesIn, yesOut, noIn,
      freshTrue, freshFalse, testRun, branchRun, trueBegin, trueEdge, falseBegin, falseEdge⟩ :=
    veir_activationCond_emitted p fn id base result depth prev yes no ancestors site ret test s t built
  have startTest := (ready.afterFresh freshTrue).afterFresh freshFalse
  have conditionOpen : OpenEmit (VeIR.condition base test) := by
    unfold VeIR.condition
    refine openThen (veir_expression_mono base test) fun value => ?_
    rw [boolean]
    exact openPure value
  obtain ⟨_, testedOpen⟩ := conditionOpen _ _ _ startTest.openBlock testRun
  obtain ⟨closedExt, _⟩ := sealCond cond onTrue onFalse _ _ _ testedOpen branchRun
  obtain ⟨trueOpenExt, trueOpen⟩ := veir_begin_mono onTrue [] _ _ _ trivial trueBegin
  obtain ⟨trueExt, _⟩ := veir_edge_mono site fn base prev yes _ _ _ trueOpen trueEdge
  obtain ⟨falseOpenExt, falseOpen⟩ := veir_begin_mono onFalse [] _ _ _ trivial falseBegin
  obtain ⟨falseExt, _⟩ := veir_edge_mono site fn base prev no _ _ _ falseOpen falseEdge
  have testedExt := closedExt.trans (trueOpenExt.trans (trueExt.trans (falseOpenExt.trans (falseExt.trans extension))))
  obtain ⟨fuel, afterCond, ran, memory, observed⟩ :=
    veir_condition_steps env slice fits test valid boolean startTest testedExt testRun
  cases evaluated : eval vars test with
  | error _ =>
    rw [evaluated] at observed
    obtain ⟨label, index⟩ := observed
    exact ⟨fuel, afterCond, ran.steps, ⟨label ▸ env.trapBlock, index⟩, env.fixedAfter startTest.fixed ran memory⟩
  | ok bit =>
    rw [evaluated] at observed
    obtain ⟨atBranch, _, w, bits, read⟩ := observed
    have yesName := (Prod.mk.inj (Except.ok.inj ((veir_fresh s "onTrue").symm.trans freshTrue))).1
    have noName := (Prod.mk.inj (Except.ok.inj ((veir_fresh withTrue "onFalse").symm.trans freshFalse))).1
    obtain ⟨_, out, moved, localMatch, runtime, sameMem, unchanged⟩ :=
      veir_condEdge_suffix_steps env.assembly afterCond tested closed yesIn yesOut noIn t site onTrue onFalse fn
        base prev yes no layout slots first capacity vars cond bit atBranch.point extension branchRun trueBegin trueEdge
        falseBegin falseEdge (wordWidth_eq1 bits ▸ read) atBranch.fixed atBranch.locals slice fits seen checked header
        headerAt (yesName ▸ (armLabels s.nextName).1) (noName ▸ (armLabels withTrue.nextName).2) fixedInHeader ifTrue ifFalse
    refine ⟨_, _, ran.steps.trans moved, rfl, rfl, localMatch, runtime, fun b h k => ?_, fun b i outside => ?_⟩
    · rw [sameMem b h k, memory]
    · rw [unchanged b i outside]
      simp only [backingCell, memory]

/-- Entering a compiled activation preserves the earlier builder output.
    Both slot-reset stores and parameter stores extend only its open block. -/
theorem veir_enter_mono (activation : VeIR.Instance) (args : List Ref) :
    EmitMono OpenPoint (VeIR.enter activation args) (fun _ _ => True) := by
  unfold VeIR.enter
  split
  · refine EmitMono.bind (veir_constant_mono 0 8) fun zero => ?_
    refine EmitMono.bind (openRangeLoop _ PUnit.unit _ (fun slot _ => ?_)) fun _ => ?_
    · exact openThen (openStore zero _ .i8) fun _ => openPure _
    · refine EmitMono.bind (openListLoop _ PUnit.unit _ (fun pair _ => ?_)) fun _ => sealBranch _ _
      exact openThen (openWriteLocal pair.1 pair.2) fun _ => openPure _
  · intro s _ t _ h
    change Except.error "wrong argument count" = _ at h
    cases h

/-- The source return either resumes the saved caller with an updated slot
    or finishes the invocation. Both outcomes retain memory and the trace. -/
theorem veir_sourceStep_ret (p : Program) (layout : MemoryLayout) (tag : UInt64) (cfg : SourceConfig)
    (block : Silmaril.Machine.BNIL.Block) (locals : Array (Option UInt64)) (expr : Expr)
    (found : cfg.frame.func.blocks.find? (·.label == cfg.frame.pc) = some block)
    (phi : sourceBlockLocals cfg.frame block = .ok locals)
    (endOfBody : block.body[cfg.frame.index]? = none) (term : block.term = .ret expr) :
    sourceStep p layout tag cfg = (do
      let word ← eval locals expr
      match cfg.stack with
      | [] => return .returned word cfg.state
      | (caller, slot) :: rest => return .next ⟨{caller with vars := caller.vars.set! slot (some word)}, rest, cfg.state⟩) := by
  simp only [sourceBlockLocals] at phi
  unfold sourceStep sourceIteration
  dsimp only
  rw [found]
  dsimp only
  split at phi
  · rename_i h
    simp only [h, ite_true, phi, endOfBody, term]
    simp only [bind, Except.bind, pure, Except.pure]
    cases eval locals expr <;> cases cfg.stack <;> rfl
  · rename_i h
    cases Except.ok.inj phi
    simp only [h, endOfBody, term]
    cases eval cfg.frame.vars expr <;> cases cfg.stack <;> rfl

/-- Execute a complete return terminator from expression evaluation through
    the result-slot write and transfer to the saved continuation. -/
theorem veir_activationRet_steps {setup body : VeIR.Output} {mod : VeIRModule} {blocks : Blocks}
    {layout : MemoryLayout} {slots first capacity base result : Nat} {trap : VeIRCore.Block}
    {vars : Array (Option UInt64)} {s t : VeIR.Output} {start : VeIRCore.Frame}
    (env : ExprEnvironment blocks setup body mod layout slots first capacity trap)
    (ready : ExprFrameReady blocks setup layout slots first capacity base vars s start)
    (slice : first ≤ base) (fits : base + vars.size ≤ slots)
    (e : Expr) (valid : e.validate vars.size = .ok ()) (p : Program) (fn : Function)
    (id depth prev : Nat) (ancestors : List Nat) (site ret : String) (resultFits : result < slots)
    (built : (activationTerminator p fn id base result depth ancestors site ret prev (.ret e)).run s =
      .ok (PUnit.unit, t)) (extension : OutputExtends t body)
    (destination : VeIRCore.Block) (mapped : blocks[ret]? = some destination) (noArgs : destination.args = []) :
    ∃ fuel out, Steps blocks mod.returnCount start fuel out ∧
      match eval vars e with
      | .error _ => ActivationTrap blocks setup layout slots first capacity out
      | .ok word => out.block = destination ∧ out.index = 0 ∧
          ActivationFixed setup layout slots first capacity out.state ∧
          backingCell out.state .arena result = some word ∧
          (first ≤ result → backingCell out.state .localInit result = some 1) ∧
          (∀ (b : Buffer), b ≠ .arena → b ≠ .localInit → out.state.memory[b]? = start.state.memory[b]?) ∧
          ∀ (b : Buffer) (i : Nat), i ≠ result → backingCell out.state b i = backingCell start.state b i := by
  simp only [activationTerminator, StateT.run_bind] at built
  obtain ⟨⟨arg, evaluated⟩, wordRun, suffixRun⟩ := veir_except_bind_ok built
  obtain ⟨_, openEval⟩ := word_open base e _ _ _ ready.openBlock wordRun
  have suffix : (do VeIR.writeLocal result arg; VeIR.branch ret : VeIR.Emit Unit).run evaluated = .ok ((), t) := by
    rw [StateT.run_bind]
    exact suffixRun
  obtain ⟨suffixExt, _⟩ := sealAfterOpen (openWriteLocal result arg) (fun _ => sealBranch ret []) _ _ _ openEval suffix
  obtain ⟨fuel, atWrite, ran, memory, observed⟩ :=
    veir_word_steps env slice fits e valid ready (suffixExt.trans extension) wordRun
  cases evaluated : eval vars e with
  | error _ =>
    rw [evaluated] at observed
    obtain ⟨trapBlock, trapIndex⟩ := observed
    exact ⟨fuel, atWrite, ran.steps, ⟨trapBlock ▸ env.trapBlock, trapIndex⟩, env.fixedAfter ready.fixed ran memory⟩
  | ok word =>
    rw [evaluated] at observed
    obtain ⟨atResult, _, w, width, read⟩ := observed
    obtain ⟨_, out, returned, fixed, writes⟩ := veir_return_suffix_steps env.assembly _ t atWrite layout
      slots first capacity result arg word ret destination atResult.point atResult.openBlock extension atResult.pool
      (extension.constants.trans env.constantPrefix) atResult.firstSlot resultFits atResult.fixed (wordWidth_eq64 width ▸ read)
      suffix mapped noArgs
    refine ⟨_, _, ran.steps.trans returned, rfl, rfl, fixed, ?_, ?_, ?_, ?_⟩
    · rw [writes.wordCells, ite_eq_left rfl]
    · intro localSlot
      rw [writes.flagCells, ite_eq_left ⟨localSlot, rfl⟩]
    · intro b h k
      rw [writes.foreign b h k, memory]
    · intro b i other
      have readSame : backingCell atWrite.state b i = backingCell start.state b i := by simp only [backingCell, memory]
      cases b with
      | arena => simpa [writes.wordCells, other] using readSame
      | localInit => simpa [writes.flagCells, other] using readSame
      | trace => simpa only [backingCell, writes.foreign .trace (by decide) (by decide)] using readSame
      | byteInit => simpa only [backingCell, writes.foreign .byteInit (by decide) (by decide)] using readSame
      | region region =>
        simpa only [backingCell, writes.foreign (.region region) (by intro h; cases h) (by intro h; cases h)] using readSame

private theorem outputSize {s t : VeIR.Output} (ext : OutputExtends s t) : s.blocks.size ≤ t.blocks.size := by
  by_cases h : s.blocks.size ≤ t.blocks.size
  · exact h
  exfalso
  have before : t.blocks.size < s.blocks.size := by omega
  obtain ⟨_, present, _⟩ := ext.blocks _ _ (Array.getElem?_eq_getElem before)
  exact (Nat.lt_irrefl _) (getElem_some_bound present)

/-- An emission extends the program while keeping the inactive block prefix
    byte-for-byte identical, including any suspended open caller. -/
structure ActivationExtends (limit : Nat) (s t : VeIR.Output) : Prop where
  output : OutputExtends s t
  inactive : ∀ i < limit, t.blocks[i]? = s.blocks[i]?
  firstSlot : t.firstLocalSlot = s.firstLocalSlot
  declared : ConstantsDeclared s → ConstantsDeclared t

private theorem ActivationExtends.refl (limit : Nat) (s : VeIR.Output) : ActivationExtends limit s s :=
  ⟨OutputExtends.refl _, fun _ _ => rfl, rfl, id⟩

private theorem ActivationExtends.trans {limit : Nat} {r s t : VeIR.Output}
    (first : ActivationExtends limit r s) (second : ActivationExtends limit s t) : ActivationExtends limit r t :=
  ⟨first.output.trans second.output, fun i h => (second.inactive i h).trans (first.inactive i h),
    second.firstSlot.trans first.firstSlot, second.declared ∘ first.declared⟩

private theorem ActivationExtends.weaken {lim hi : Nat} {s t : VeIR.Output}
    (built : ActivationExtends hi s t) (bound : lim ≤ hi) : ActivationExtends lim s t :=
  ⟨built.output, fun i h => built.inactive i (Nat.lt_of_lt_of_le h bound), built.firstSlot, built.declared⟩

private def FencedBuild {α : Type} (n : Nat) (pre : VeIR.Output → Prop)
    (action : VeIR.Emit α) (post : α → VeIR.Output → Prop) : Prop :=
  ∀ s r t, n ≤ s.blocks.size → pre s → action.run s = .ok (r, t) → ActivationExtends n s t ∧ post r t

private def FencedOpen (n : Nat) (s : VeIR.Output) : Prop := n ≤ s.point ∧ OpenPoint s

private abbrev FOpen {α : Type} (n : Nat) (m : VeIR.Emit α) : Prop := FencedBuild n (FencedOpen n) m (fun _ => FencedOpen n)

private theorem FencedBuild.bind {n : Nat} {α β : Type} {m : VeIR.Emit α} {k : α → VeIR.Emit β}
    {pre : VeIR.Output → Prop} {mid : α → VeIR.Output → Prop} {post : β → VeIR.Output → Prop}
    (h : FencedBuild n pre m mid) (next : ∀ a, FencedBuild n (mid a) (k a) post) :
    FencedBuild n pre (m >>= k) post := by
  intro s b t bound ready built
  rw [StateT.run_bind] at built
  obtain ⟨⟨a, u⟩, first, last⟩ := veir_except_bind_ok built
  obtain ⟨front, prepared⟩ := h s a u bound ready first
  obtain ⟨rest, postcond⟩ := next a u b t (Nat.le_trans bound (outputSize front.output)) prepared last
  exact ⟨front.trans rest, postcond⟩

private theorem fThen {n : Nat} {α β : Type} {m : VeIR.Emit α} {k : α → VeIR.Emit β}
    (h : FOpen n m) (next : ∀ a, FOpen n (k a)) : FOpen n (m >>= k) := FencedBuild.bind h next

private theorem fPure {α : Type} (a : α) (n : Nat) (pre : VeIR.Output → Prop) :
    FencedBuild n pre (pure a) (fun _ => pre) := by
  intro s r t _ ready built
  cases Except.ok.inj built
  exact ⟨ActivationExtends.refl _ _, ready⟩

private theorem fLift {α : Type} (a : Except String α) (n : Nat) : FOpen n (liftM a) := by
  intro s r t bound ready built
  cases a with
  | error _ => cases built
  | ok u => exact fPure u n _ s r t bound ready built

private theorem fGet (n : Nat) : FOpen n (get : VeIR.Emit VeIR.Output) := by
  intro s r t _ ready built
  cases Except.ok.inj built
  exact ⟨ActivationExtends.refl _ _, ready⟩

private theorem fUpdate (n : Nat) (f : VeIR.Output → VeIR.Output)
    (blocks : ∀ s, (f s).blocks = s.blocks) (point : ∀ s, (f s).point = s.point)
    (extendsOutput : ∀ s, OutputExtends s (f s)) (metadata : ∀ s, KeepsExprMetadata s (f s)) :
    FOpen n (modify f) := by
  intro s r t _ ready built
  cases Except.ok.inj built
  refine ⟨⟨extendsOutput s, fun i _ => by rw [blocks], (metadata s).1, (metadata s).2⟩, ?_⟩
  obtain ⟨before, present, opening⟩ := ready.2
  exact ⟨(point s).symm ▸ ready.1, ⟨before, by rw [blocks, point]; exact present, opening⟩⟩

private theorem fCache (n : Nat) (f : Std.HashMap Nat Ref → Std.HashMap Nat Ref) :
    FOpen n (modify fun s => {s with localValues := f s.localValues}) := by
  apply fUpdate n (fun s => {s with localValues := f s.localValues}) (fun _ => rfl) (fun _ => rfl)
  · intro s
    exact ⟨fun _ b found => ⟨b, found, DraftExtends.refl b⟩, ⟨[], by simp⟩, ⟨[], by simp⟩, Nat.le_refl _, Nat.le_refl _⟩
  · intro s
    exact ⟨rfl, id⟩

private theorem fConst (n : Nat) (v : UInt64) (w : Nat) : FOpen n (VeIR.constant v w) := by
  intro s r t _ ready built
  obtain ⟨ext, opened⟩ := veir_constant_mono v w s r t ready.2 built
  have ⟨blocks, same⟩ := veir_constant_blocks s t v w r built
  have metadata := metaConst v w s r t built
  exact ⟨⟨ext, fun i _ => by rw [blocks], metadata.1, metadata.2⟩, same.symm ▸ ready.1, opened⟩

private theorem fInst (n : Nat) (op : Op) : FOpen n (VeIR.inst op) := by
  intro s r t _ ready built
  obtain ⟨ext, opened⟩ := veir_inst_mono op s r t ready.2 built
  rw [veir_inst] at built
  cases Except.ok.inj built
  refine ⟨⟨ext, ?_, rfl, id⟩, ready.1, opened⟩
  intro i before
  rw [Array.getElem?_modify]
  have limit := ready.1
  have distinct : s.point ≠ i := by omega
  simp [distinct]

private theorem fAdd (n : Nat) (instr : Instruction) : FOpen n (VeIR.addInstruction instr) := by
  intro s r t _ ready built
  obtain ⟨ext, opened⟩ := veir_append_mono instr s r t ready.2 built
  cases Except.ok.inj built
  refine ⟨⟨ext, ?_, rfl, id⟩, ready.1, opened⟩
  intro i before
  rw [Array.getElem?_modify]
  have limit := ready.1
  have distinct : s.point ≠ i := by omega
  simp [distinct]

private theorem fTerm (n : Nat) (term : Terminator) :
    FencedBuild n (FencedOpen n) (VeIR.terminate term) (fun _ _ => True) := by
  intro s r t _ ready built
  obtain ⟨ext, _⟩ := veir_terminate_mono term s r t ready.2 built
  cases Except.ok.inj built
  refine ⟨⟨ext, ?_, rfl, id⟩, trivial⟩
  intro i before
  rw [Array.getElem?_modify]
  have limit := ready.1
  have distinct : s.point ≠ i := by omega
  simp [distinct]

private theorem fBegin (n : Nat) (label : String) (args : List Ref) :
    FencedBuild n (fun _ => True) (VeIR.begin label args) (fun _ => FencedOpen n) := by
  intro s r t bound _ built
  obtain ⟨ext, opened⟩ := veir_begin_mono label args s r t trivial built
  cases Except.ok.inj built
  refine ⟨⟨ext, ?_, rfl, id⟩, bound, opened⟩
  intro i h
  exact Array.getElem?_push_lt (Nat.lt_of_lt_of_le h bound) |>.trans (Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le h bound)).symm

private theorem fFresh (n : Nat) (label : String) (pre : VeIR.Output → Prop)
    (stable : ∀ s, pre s → pre {s with nextName := s.nextName + 1}) :
    FencedBuild n pre (VeIR.fresh label) (fun _ => pre) := by
  intro s r t _ ready built
  obtain ⟨ext, after⟩ := veir_fresh_mono label pre stable s r t ready built
  rw [veir_fresh] at built
  cases Except.ok.inj built
  exact ⟨⟨ext, fun _ _ => rfl, rfl, id⟩, after⟩

private theorem fConvert (n : Nat) (v : Ref) (w w' : Nat) (sign : Bool) : FOpen n (VeIR.convert v w w' sign) := by
  unfold VeIR.convert
  split
  · exact fPure _ _ _
  · exact fThen (fLift _ _) fun _ => fThen (fLift _ _) fun _ => fInst _ _

private theorem fBin (n : Nat) (op : BinOp) (a b : Ref) (w : Nat) : FOpen n (VeIR.bin op a b w) :=
  fThen (fLift _ _) fun _ => fInst _ _

private theorem fCmp (n : Nat) (op : Pred) (a b : Ref) (w : Nat) : FOpen n (VeIR.cmp op a b w) :=
  fThen (fLift _ _) fun _ => fInst _ _

private theorem fSelect (n : Nat) (test a b : Ref) (w : Nat) : FOpen n (VeIR.select test a b w) :=
  fThen (fLift _ _) fun _ => fInst _ _

private theorem fRead (n slot : Nat) : FOpen n (VeIR.readLocal slot) := by
  unfold VeIR.readLocal
  refine fThen (fGet _) fun s => ?_
  split
  · exact fPure _ _ _
  · refine fThen (fGet _) fun state => ?_
    split
    · refine fThen (fGet _) fun saved => fThen ?_ fun _ => fThen (fCache _ (fun _ => saved.localValues)) fun _ =>
        fThen (fInst _ _) fun _ => fThen (fCache _ (·.insert ..)) fun _ => fPure _ _ _
      unfold VeIR.requireInitialized
      refine fThen (fInst _ _) fun _ => fThen (fConst _ _ _) fun _ => fThen (fCmp _ _ _ _ _) fun _ =>
        fThen (fFresh _ _ _ (fun _ h => h)) fun _ => ?_
      exact FencedBuild.bind (fTerm _ _) fun _ => fBegin _ _ _
    · exact fThen (fInst _ _) fun _ => fThen (fCache _ (·.insert ..)) fun _ => fPure _ _ _

private theorem fShift (n : Nat) (op : BinOp) (w rw : Nat) (a b : Ref) : FOpen n (VeIR.emitShift op w rw a b) := by
  unfold VeIR.emitShift
  split
  · exact fThen (fConvert _ _ _ _ _) fun _ => fBin _ _ _ _ _
  · refine fThen (fConvert _ _ _ _ _) fun _ => fThen (fConst _ _ _) fun _ => fThen (fCmp _ _ _ _ _) fun _ =>
      fThen (fConst _ _ _) fun _ => fThen (fSelect _ _ _ _ _) fun _ => fThen (fConvert _ _ _ _ _) fun _ =>
      fThen (fBin _ _ _ _ _) fun _ => fThen (fConst _ _ _) fun _ => ?_
    split
    · exact fThen (fCmp _ _ _ _ _) fun _ => fThen (fConst _ _ _) fun _ =>
        fThen (fSelect _ _ _ _ _) fun _ => fSelect _ _ _ _ _
    · exact fThen (fPure _ _ _) fun _ => fSelect _ _ _ _ _

private theorem fExpr (n base : Nat) (e : Expr) : FOpen n (VeIR.expression base e) := by
  induction e with
  | literal => exact fConst _ _ _
  | var => exact fThen (fRead _ _) fun _ => fConvert _ _ _ _ _
  | unary op arg ih =>
    cases op
    exact fThen ih fun _ => fThen (fConst _ _ _) fun _ => fBin _ _ _ _ _
  | cast op width arg ih => exact fThen ih fun _ => fConvert _ _ _ _ _
  | binary op lhs rhs leftIH rightIH =>
    rw [VeIR.expression]
    refine fThen leftIH fun _ => fThen rightIH fun _ => ?_
    split
    · exact fShift _ _ _ _ _ _
    · split
      · exact fCmp _ _ _ _ _
      · exact fBin _ _ _ _ _
  | select cond yes no condIH yesIH noIH =>
    have downstream (choice : Ref) : FOpen n (do
        let onTrue ← VeIR.fresh "select_true"
        let onFalse ← VeIR.fresh "select_false"
        let join ← VeIR.fresh "select_join"
        let result := VeIR.intRef ("%" ++ (← VeIR.fresh "selected")) (← Width.checked yes.width)
        VeIR.condBranch choice onTrue onFalse
        VeIR.begin onTrue
        VeIR.branch join [← VeIR.expression base yes]
        VeIR.begin onFalse
        VeIR.branch join [← VeIR.expression base no]
        VeIR.begin join [result]
        return result) := by
      refine fThen (fFresh _ _ _ (fun _ h => h)) fun _ => fThen (fFresh _ _ _ (fun _ h => h)) fun _ =>
        fThen (fFresh _ _ _ (fun _ h => h)) fun _ => fThen (fFresh _ _ _ (fun _ h => h)) fun _ =>
        fThen (fLift _ _) fun _ => ?_
      refine FencedBuild.bind (fTerm _ _) fun _ => FencedBuild.bind (fBegin _ _ _) fun _ => ?_
      refine FencedBuild.bind yesIH fun _ => FencedBuild.bind (fTerm _ _) fun _ => FencedBuild.bind (fBegin _ _ _) fun _ => ?_
      refine FencedBuild.bind noIH fun _ => FencedBuild.bind (fTerm _ _) fun _ => FencedBuild.bind (fBegin _ _ _) fun _ => ?_
      exact fPure _ _ _
    rw [VeIR.expression]
    refine fThen condIH fun _ => ?_
    split
    · exact fThen (fPure _ _ _) downstream
    · exact fThen (fConst _ _ _) fun _ => fThen (fCmp _ _ _ _ _) downstream

private theorem fListMapM {α β : Type} (limit : Nat) (xs : List α) (body : α → VeIR.Emit β)
    (h : ∀ x, FOpen limit (body x)) : FOpen limit (xs.mapM body) := by
  induction xs with
  | nil => exact fPure _ _ _
  | cons x xs ih =>
    rw [List.mapM_cons]
    exact fThen (h x) fun _ => fThen ih fun _ => fPure _ _ _

private theorem fListLoop {α β : Type} (limit : Nat) (xs : List α) (init : β)
    (body : α → β → VeIR.Emit (ForInStep β)) (h : ∀ x acc, FOpen limit (body x acc)) :
    FOpen limit (forIn xs init body) := by
  induction xs generalizing init with
  | nil => exact fPure _ _ _
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine fThen (h x init) fun status => ?_
    cases status with
    | done r => exact fPure _ _ _
    | yield r => exact ih r

private theorem fFold {α β : Type} {pre : VeIR.Output → Prop} (limit : Nat) (xs : List α)
    (init : β) (body : β → α → VeIR.Emit β)
    (h : ∀ x acc, FencedBuild limit pre (body acc x) (fun _ => pre)) :
    FencedBuild limit pre (xs.foldlM body init) (fun _ => pre) := by
  induction xs generalizing init with
  | nil => exact fPure _ _ _
  | cons x xs ih =>
    rw [List.foldlM_cons]
    exact FencedBuild.bind (h x init) fun r => ih r

private theorem fWord (n base : Nat) (expr : Expr) : FOpen n (VeIR.word base expr) :=
  fThen (fExpr n base expr) fun _ => fConvert _ _ _ _ _

private theorem fCondition (n base : Nat) (expr : Expr) : FOpen n (VeIR.condition base expr) := by
  unfold VeIR.condition
  refine fThen (fExpr n base expr) fun x => ?_
  split
  · exact fPure _ _ _
  · exact fThen (fConst _ _ _) fun _ => fCmp _ _ _ _ _

private theorem fStore (n : Nat) (value ptr : Ref) (elem : Element) : FOpen n (VeIR.store value ptr elem) := fAdd _ _

private theorem fWrite (n slot : Nat) (value : Ref) : FOpen n (VeIR.writeLocal slot value) := by
  unfold VeIR.writeLocal
  refine fThen (fStore _ _ _ _) fun _ => fThen (fGet _) fun s => ?_
  split
  · exact fThen (fConst _ _ _) fun _ => fThen (fStore _ _ _ _) fun _ => fCache _ (·.insert ..)
  · exact fCache _ (·.insert ..)

private theorem fEnter (n : Nat) (activation : VeIR.Instance) (args : List Ref) :
    FencedBuild n (FencedOpen n) (VeIR.enter activation args) (fun _ _ => True) := by
  unfold VeIR.enter
  split
  · refine FencedBuild.bind (fConst _ _ _) fun zero => ?_
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    refine FencedBuild.bind (fListLoop _ _ _ _ (fun _ _ => ?_)) fun _ => ?_
    · exact fThen (fStore _ zero _ _) fun _ => fPure _ _ _
    · refine FencedBuild.bind (fListLoop _ _ _ _ (fun pair _ => ?_)) fun _ => fTerm _ _
      exact fThen (fWrite n pair.1 pair.2) fun _ => fPure _ _ _
  · intro s _ t _ _ built
    change Except.error "wrong argument count" = _ at built
    cases built

private theorem fEdge (n : Nat) (site : String) (fn : Function) (base prev target : Nat) :
    FencedBuild n (FencedOpen n) (VeIR.edge site fn base prev target) (fun _ _ => True) := by
  unfold VeIR.edge
  split
  · next dst _ =>
    have capture (phi : Phi) (pending : List PendingPhi) : FOpen n (do
      let some (_, src) := phi.incoming.find? (·.1 == prev) | do
        throw "missing phi edge"
        return .yield pending
      let slot := base + src
      let flag ← VeIR.load (VeIR.ptrRef s!"%slot_init{slot}") .i8
      let value ← VeIR.load (VeIR.ptrRef s!"%slot{slot}")
      return .yield ((base + phi.dst, value, flag) :: pending) : VeIR.Emit (ForInStep (List PendingPhi))) := by
      split
      · exact fThen (fInst _ _) fun _ => fThen (fInst _ _) fun _ => fPure _ _ _
      · intro s _ t _ _ built
        change Except.error "missing phi edge" = _ at built
        cases built
    refine FencedBuild.bind (fListLoop _ _ [] _ capture) fun pending => ?_
    refine FencedBuild.bind (fListLoop _ pending PUnit.unit _ (fun pair _ => ?_)) fun _ => fTerm _ _
    exact fThen (fStore _ _ _ _) fun _ => fThen (fStore _ _ _ _) fun _ => fPure _ _ _
  · intro s _ t _ _ built
    change Except.error _ = _ at built
    cases built

private theorem fResume (n : Nat) (join : String) : FOpen n (do
    let s ← get
    set {s with resumes := s.resumes.push join}
    return s.resumes.size : VeIR.Emit Nat) := by
  intro s r t _ ready built
  cases Except.ok.inj built
  exact ⟨⟨⟨fun _ b found => ⟨b, found, DraftExtends.refl b⟩, ⟨[], by simp⟩, ⟨[join], by simp⟩,
    Nat.le_refl _, Nat.le_refl _⟩, fun _ _ => rfl, rfl, id⟩, ready⟩

private theorem fEmitMemory (n : Nat) (dst : Option Nat) (width : Nat) (endian : Endian) (addr value : Ref) :
    FOpen n (VeIR.emitMemory dst width endian addr value) := by
  unfold VeIR.emitMemory
  refine fThen (fFresh _ _ _ (fun _ h => h)) fun join => ?_
  have syntaxEq : (do
      let s ← get
      set {s with resumes := s.resumes.push join}
      let width ← VeIR.lit width
      let little ← VeIR.lit (if endian == .little then 1 else 0)
      let op ← VeIR.lit (if dst.isSome then 0 else 1)
      let resume ← VeIR.lit s.resumes.size
      VeIR.branch "access" [addr, value, width, little, op, resume]
      VeIR.begin join
      if let some slot := dst then
        VeIR.writeLocal slot (← VeIR.readLocal VeIR.memoryResultSlot) : VeIR.Emit Unit) =
      ((do
        let s ← get
        set {s with resumes := s.resumes.push join}
        return s.resumes.size : VeIR.Emit Nat) >>= fun index => do
        let width ← VeIR.lit width
        let little ← VeIR.lit (if endian == .little then 1 else 0)
        let op ← VeIR.lit (if dst.isSome then 0 else 1)
        let resume ← VeIR.lit index
        VeIR.branch "access" [addr, value, width, little, op, resume]
        VeIR.begin join
        if let some slot := dst then
          VeIR.writeLocal slot (← VeIR.readLocal VeIR.memoryResultSlot)) := by
    simp only [bind_assoc, pure_bind]
  refine (congrArg (FOpen n) syntaxEq).mpr ?_
  refine fThen (fResume _ _) fun _ => fThen (fConst _ _ _) fun _ => fThen (fConst _ _ _) fun _ =>
    fThen (fConst _ _ _) fun _ => fThen (fConst _ _ _) fun _ => ?_
  refine FencedBuild.bind (fTerm _ _) fun _ => FencedBuild.bind (fBegin _ _ _) fun _ => ?_
  cases dst with
  | none => exact fPure _ _ _
  | some slot => exact fThen (fRead _ _) fun _ => fWrite _ _ _

private theorem fReserve (n count : Nat) :
    FencedBuild n (fun _ => True) (VeIR.reserveLocals count) (fun b s => s.nextSlot = b + count) := by
  intro s r t _ _ built
  obtain ⟨ext, _⟩ := veir_reserveLocals_mono count (fun _ => True) (fun _ h => h) s r t trivial built
  rw [veir_reserveLocals] at built
  cases Except.ok.inj built
  exact ⟨⟨ext, fun _ _ => rfl, rfl, id⟩, rfl⟩

/-- Preservation promised by each successfully expanded child activation. -/
@[expose] def ActivationLoweringPreserves (p : Program) (depth : Nat) : Prop :=
  ∀ id result : Nat, ∀ ret : String, ∀ ancestors : List Nat, ∀ s t : VeIR.Output, ∀ instance_ : VeIR.Instance,
    (VeIR.lowerActivation p id result ret ancestors depth).run s = .ok (instance_, t) →
    ActivationExtends s.blocks.size s t ∧ instance_.base = s.nextSlot ∧ instance_.base + instance_.locals ≤ t.nextSlot

private theorem restoreCaller {n : Nat} {s t : VeIR.Output} (ready : FencedOpen n s)
    (emitted : ActivationExtends s.blocks.size s t) :
    let restored := {t with point := s.point, localValues := s.localValues}
    ActivationExtends n s restored ∧ FencedOpen n restored := by
  obtain ⟨draft, found, opened⟩ := ready.2
  have present : s.point < s.blocks.size := getElem_some_bound found
  have info : ActivationExtends n s t := emitted.weaken (Nat.le_trans ready.1 (Nat.le_of_lt present))
  exact ⟨⟨⟨info.output.blocks, info.output.constants, info.output.resumes, info.output.nextName, info.output.nextSlot⟩,
    info.inactive, info.firstSlot, info.declared⟩,
    ready.1, draft, (emitted.inactive _ present).trans found, opened⟩

private theorem fStatement (n : Nat) (p : Program) (id base depth : Nat) (ancestors : List Nat)
    (preserves : ActivationLoweringPreserves p depth) (stmt : Stmt) :
    FOpen n (activationStatement p id base depth ancestors stmt) := by
  cases stmt with
  | assign dst expr => exact fThen (fWord _ _ _) fun _ => fWrite _ _ _
  | load dst width endian addr =>
    exact fThen (fWord _ _ _) fun _ => fThen (fConst _ _ _) fun _ => fEmitMemory _ _ _ _ _ _
  | store width endian addr expr =>
    exact fThen (fWord _ _ _) fun _ => fThen (fWord _ _ _) fun _ => fEmitMemory _ _ _ _ _ _
  | call dst child args =>
    intro s r t bound ready built
    cases r
    obtain ⟨afterCall, named, callee, lowered, refs, writtenArgs, entered, nameRun, callRun, argsRun, enterRun, beginRun⟩ :=
      veir_activationCall_emitted p id base depth dst child ancestors args s t built
    obtain ⟨namedExt, namedOpen⟩ := fFresh n "afterCall" (FencedOpen n) (fun _ h => h) _ _ _ bound ready nameRun
    have samePoint : named.point = s.point := by
      rw [veir_fresh] at nameRun
      cases Except.ok.inj nameRun
      rfl
    have sameCache : named.localValues = s.localValues := by
      rw [veir_fresh] at nameRun
      cases Except.ok.inj nameRun
      rfl
    obtain ⟨restoredExt, restoredOpen⟩ := restoreCaller namedOpen (preserves _ _ _ _ _ _ _ callRun).1
    rw [samePoint, sameCache] at restoredExt restoredOpen
    have prefixExt := namedExt.trans restoredExt
    obtain ⟨argExt, argOpen⟩ := fListMapM n args _ (fWord n base) _ _ _
      (Nat.le_trans bound (outputSize prefixExt.output)) restoredOpen argsRun
    have prefixExt := prefixExt.trans argExt
    obtain ⟨enterExt, _⟩ := fEnter n callee refs _ _ _ (Nat.le_trans bound (outputSize prefixExt.output)) argOpen enterRun
    have prefixExt := prefixExt.trans enterExt
    obtain ⟨beginExt, openAfter⟩ := fBegin n afterCall [] _ _ _ (Nat.le_trans bound (outputSize prefixExt.output)) trivial beginRun
    exact ⟨prefixExt.trans beginExt, openAfter⟩

private theorem fActivationTerminator (n : Nat) (p : Program) (fn : Function) (id base result depth : Nat)
    (ancestors : List Nat) (site ret : String) (label : Nat) (preserves : ActivationLoweringPreserves p depth)
    (term : Term) :
    FencedBuild n (FencedOpen n) (activationTerminator p fn id base result depth ancestors site ret label term)
      (fun _ _ => True) := by
  cases term with
  | br dst => exact fEdge _ _ _ _ _ _
  | condBr test yes no =>
    unfold activationTerminator
    refine FencedBuild.bind (fFresh _ _ _ (fun _ h => h)) fun _ =>
      FencedBuild.bind (fFresh _ _ _ (fun _ h => h)) fun _ => FencedBuild.bind (fCondition _ _ _) fun _ => ?_
    refine FencedBuild.bind (fTerm _ _) fun _ => FencedBuild.bind (fBegin _ _ _) fun _ => ?_
    exact FencedBuild.bind (fEdge _ _ _ _ _ _) fun _ => FencedBuild.bind (fBegin _ _ _) fun _ => fEdge _ _ _ _ _ _
  | ret expr =>
    exact FencedBuild.bind (fWord _ _ _) fun _ => FencedBuild.bind (fWrite _ _ _) fun _ => fTerm _ _
  | trap => exact fTerm _ _
  | tailCall child args =>
    intro s r t bound ready built
    cases r
    obtain ⟨callee, lowered, refs, writtenArgs, callRun, argsRun, enterRun⟩ :=
      veir_activationTail_emitted p fn id base result depth label child ancestors site ret args s t built
    obtain ⟨restoredExt, restoredOpen⟩ := restoreCaller ready (preserves _ _ _ _ _ _ _ callRun).1
    obtain ⟨argExt, argOpen⟩ := fListMapM n args _ (fWord n base) _ _ _
      (Nat.le_trans bound (outputSize restoredExt.output)) restoredOpen argsRun
    have prefixExt := restoredExt.trans argExt
    obtain ⟨enterExt, _⟩ := fEnter n callee refs _ _ _ (Nat.le_trans bound (outputSize prefixExt.output)) argOpen enterRun
    exact ⟨prefixExt.trans enterExt, trivial⟩

private theorem fBlock (n : Nat) (p : Program) (fn : Function) (id base result depth : Nat)
    (ancestors : List Nat) (site ret : String) (preserves : ActivationLoweringPreserves p depth)
    (b : Silmaril.Machine.BNIL.Block) :
    FencedBuild n (fun _ => True) (activationBlock p fn id base result depth ancestors site ret b) (fun _ _ => True) := by
  unfold activationBlock
  refine FencedBuild.bind (fBegin _ _ _) fun _ => ?_
  have statements : FOpen n (activationStatements p id base depth ancestors b.body) :=
    fFold _ _ _ _ fun stmt _ => fStatement n p id base depth ancestors preserves stmt
  exact FencedBuild.bind statements fun _ =>
    fActivationTerminator n p fn id base result depth ancestors site ret b.label preserves b.term

private theorem fBlocks (n : Nat) (p : Program) (fn : Function) (id base result depth : Nat)
    (ancestors : List Nat) (site ret : String) (preserves : ActivationLoweringPreserves p depth) :
    FencedBuild n (fun _ => True) (activationBlocks p fn id base result depth ancestors site ret) (fun _ _ => True) :=
  fFold _ _ _ _ fun b _ => fBlock n p fn id base result depth ancestors site ret preserves b

/-- A successful recursive expansion appends its own CFG without changing
    any pre-existing block, even an open suspended caller. The expanded
    frame starts at the previous allocation frontier and fits in the result.
    Previously closed blocks, constant declarations, resume labels and the
    monotone name and slot counters are included in `ActivationExtends`. -/
theorem veir_lowerActivation_mono (p : Program) (depth : Nat) : ActivationLoweringPreserves p depth := by
  induction depth with
  | zero =>
    intro id result ret ancestors s t activation built
    cases built
  | succ depth ih =>
    intro id result ret ancestors s t activation built
    obtain ⟨fuel, fn, _, reserved, site, named, depthEq, _, _, _, reserve, name, blocks, activationEq⟩ :=
      veir_lowerActivation_emitted p id result (depth + 1) ret ancestors s t activation built
    cases Nat.succ.inj depthEq
    obtain ⟨resExt, frontier⟩ := fReserve s.blocks.size fn.locals s s.nextSlot reserved (Nat.le_refl _) trivial reserve
    obtain ⟨nameExt, _⟩ := fFresh s.blocks.size "fn" (fun _ => True) (fun _ h => h) reserved site named
      (outputSize resExt.output) trivial name
    have first := resExt.trans nameExt
    obtain ⟨codeExt, _⟩ := fBlocks s.blocks.size p fn id s.nextSlot result depth ancestors site ret ih named _ t
      (outputSize first.output) trivial blocks
    refine ⟨first.trans codeExt, ?_, ?_⟩
    · rw [activationEq]
    · rw [activationEq]
      change s.nextSlot + fn.locals ≤ t.nextSlot
      rw [← frontier]
      exact Nat.le_trans nameExt.output.nextSlot codeExt.output.nextSlot

/-- Restoring a suspended caller after recursive expansion recovers its
    exact block, cursor and cached names while retaining the callee's code. -/
theorem veir_lowerActivation_restoreCaller (p : Program) (id result depth : Nat) (ret : String)
    (ancestors : List Nat) (s t : VeIR.Output) (activation : VeIR.Instance)
    (opened : OpenPoint s)
    (built : (VeIR.lowerActivation p id result ret ancestors depth).run s = .ok (activation, t)) :
    let restored := {t with point := s.point, localValues := s.localValues}
    OutputExtends s restored ∧ OpenPoint restored ∧
      restored.blocks[restored.point]? = s.blocks[s.point]? ∧ restored.localValues = s.localValues ∧
      restored.firstLocalSlot = s.firstLocalSlot ∧ (ConstantsDeclared s → ConstantsDeclared restored) := by
  have expanded := (veir_lowerActivation_mono p depth id result ret ancestors s t activation built).1
  obtain ⟨recovered, _, stillOpen⟩ := restoreCaller (n := 0) ⟨Nat.zero_le _, opened⟩ expanded
  obtain ⟨_, found, _⟩ := opened
  exact ⟨recovered.output, stillOpen, expanded.inactive _ (getElem_some_bound found), rfl,
    recovered.firstSlot, recovered.declared⟩

/-- Statement lowering, including recursive expansion at a call site, keeps
    the enclosing function's CFG extensible and the current block open. -/
theorem veir_activationStatement_mono (p : Program) (id base depth : Nat) (ancestors : List Nat) (stmt : Stmt) :
    OpenEmit (activationStatement p id base depth ancestors stmt) := by
  intro s u t opened run
  obtain ⟨ext, ready⟩ := fStatement 0 p id base depth ancestors (veir_lowerActivation_mono p depth) stmt
    s u t (Nat.zero_le _) ⟨Nat.zero_le _, opened⟩ run
  exact ⟨ext.output, ready.2⟩

/-- A consecutive statement list preserves the builder's earlier output. -/
theorem veir_activationStatements_mono (p : Program) (id base depth : Nat) (ancestors : List Nat) (stmts : List Stmt) :
    OpenEmit (activationStatements p id base depth ancestors stmts) := by
  intro s u t opened run
  have statements := fFold (pre := FencedOpen 0) 0 stmts PUnit.unit
    (fun _ stmt => activationStatement p id base depth ancestors stmt)
    (fun stmt _ => fStatement 0 p id base depth ancestors (veir_lowerActivation_mono p depth) stmt)
  obtain ⟨ext, ready⟩ := statements s u t (Nat.zero_le _) ⟨Nat.zero_le _, opened⟩ run
  exact ⟨ext.output, ready.2⟩

/-- Terminator lowering seals the active block or creates the necessary
    edge blocks while preserving all earlier closed blocks. -/
theorem veir_activationTerminator_mono (p : Program) (fn : Function) (id base result depth : Nat)
    (ancestors : List Nat) (site ret : String) (label : Nat) (term : Term) :
    EmitMono OpenPoint (activationTerminator p fn id base result depth ancestors site ret label term) (fun _ _ => True) := by
  intro s u t opened run
  obtain ⟨ext, _⟩ := fActivationTerminator 0 p fn id base result depth ancestors site ret label
    (veir_lowerActivation_mono p depth) term s u t (Nat.zero_le _) ⟨Nat.zero_le _, opened⟩ run
  exact ⟨ext.output, trivial⟩

/-- Resolve a block from the function's actual emission schedule in the
    final module, with builder extensions for its statement and terminator
    boundaries. Its entry has no SSA block arguments and an empty cache. -/
theorem veir_activationBlock_in_map {setup body : VeIR.Output} {mod : VeIRModule} {blocks : Blocks}
    (assembly : BodyAssembly setup body mod blocks) (p : Program) (fn : Function) (id base result depth : Nat)
    (ancestors : List Nat) (site ret : String) (s t : VeIR.Output) (index : Nat)
    (b : Silmaril.Machine.BNIL.Block) (found : fn.blocks[index]? = some b)
    (built : (activationBlocks p fn id base result depth ancestors site ret).run s = .ok (PUnit.unit, t))
    (extension : OutputExtends t body) :
    ∃ (opened beforeTerm after : VeIR.Output) (target : VeIRCore.Block),
      blocks[VeIR.blockName site b.label]? = some target ∧ target.args = [] ∧ opened.localValues = {} ∧
      (∀ state, AtPoint blocks opened ⟨target, 0, state⟩) ∧
      OpenPoint opened ∧
      (activationStatements p id base depth ancestors b.body).run opened = .ok (PUnit.unit, beforeTerm) ∧
      (activationTerminator p fn id base result depth ancestors site ret b.label b.term).run beforeTerm =
        .ok (PUnit.unit, after) ∧ OutputExtends opened body ∧ OutputExtends beforeTerm body ∧ OutputExtends after body ∧
      ActivationExtends 0 s opened := by
  obtain ⟨before, after, prefixRun, blockRun, tailRun⟩ :=
    veir_activationBlock_at p fn id base result depth ancestors site ret s t index b found built
  obtain ⟨opened, beforeTerm, openedRun, stmtRun, termRun⟩ :=
    veir_activationBlock_emitted p fn id base result depth ancestors site ret b before after blockRun
  have prefixMono := fFold (pre := fun _ => True) 0 (fn.blocks.toList.take index) PUnit.unit
    (fun _ b => activationBlock p fn id base result depth ancestors site ret b)
    (fun b _ => fBlock 0 p fn id base result depth ancestors site ret (veir_lowerActivation_mono p depth) b)
  obtain ⟨prefixExt, _⟩ := prefixMono s _ before (Nat.zero_le _) trivial prefixRun
  have tailMono := fFold (pre := fun _ => True) 0 (fn.blocks.toList.drop (index + 1)) PUnit.unit
    (fun _ b => activationBlock p fn id base result depth ancestors site ret b)
    (fun b _ => fBlock 0 p fn id base result depth ancestors site ret (veir_lowerActivation_mono p depth) b)
  obtain ⟨tailExt, _⟩ := tailMono after _ t (Nat.zero_le _) trivial tailRun
  have afterExt := tailExt.output.trans extension
  obtain ⟨entryExt, _, openedPoint⟩ := fBegin 0 _ _ _ _ _ (Nat.zero_le _) trivial openedRun
  obtain ⟨stmtExt, termOpen⟩ := veir_activationStatements_mono p id base depth ancestors b.body _ _ _ openedPoint stmtRun
  obtain ⟨termExt, _⟩ := veir_activationTerminator_mono p fn id base result depth ancestors site ret b.label b.term
    _ _ _ termOpen termRun
  have beforeExt := termExt.trans afterExt
  have openedExt := stmtExt.trans beforeExt
  obtain ⟨target, mapped, noArgs, empty, point⟩ :=
    veir_begin_in_map assembly before opened (VeIR.blockName site b.label) [] openedRun openedExt
  exact ⟨opened, beforeTerm, after, target, mapped, noArgs, empty, point, openedPoint, stmtRun, termRun,
    openedExt, beforeExt, afterExt, prefixExt.trans entryExt⟩

/-- Two consecutive expansions reserve disjoint activation slices. Nested
    descendants of the first expansion are included in its final frontier. -/
theorem veir_lowerActivation_disjoint (p : Program) (left right leftResult rightResult leftDepth rightDepth : Nat)
    (leftRet rightRet : String) (leftAncestors rightAncestors : List Nat)
    (s middle t : VeIR.Output) (a b : VeIR.Instance)
    (first : (VeIR.lowerActivation p left leftResult leftRet leftAncestors leftDepth).run s = .ok (a, middle))
    (second : (VeIR.lowerActivation p right rightResult rightRet rightAncestors rightDepth).run middle = .ok (b, t)) :
    a.base + a.locals ≤ b.base := by
  have here := (veir_lowerActivation_mono p leftDepth left leftResult leftRet leftAncestors s middle a first).2.2
  have later := (veir_lowerActivation_mono p rightDepth right rightResult rightRet rightAncestors middle t b second).2.1
  rw [later]
  exact here

/-- The compiler state at a source statement index extends the block's
    opening state and can be located in the final CFG by its body prefix. -/
theorem veir_activationStatement_prefix (p : Program) (id base depth : Nat) (ancestors : List Nat)
    (stmts : List Stmt) (s t final : VeIR.Output) (index : Nat) (stmt : Stmt)
    (found : stmts[index]? = some stmt) (opening : OpenPoint s)
    (built : (activationStatements p id base depth ancestors stmts).run s = .ok (PUnit.unit, t))
    (extension : OutputExtends t final) :
    ∃ before after, (activationStatement p id base depth ancestors stmt).run before = .ok (PUnit.unit, after) ∧
      OpenPoint before ∧ OutputExtends before final ∧ OpenPoint after ∧ OutputExtends after final ∧
      ActivationExtends 0 s before ∧ ActivationExtends 0 before after := by
  obtain ⟨before, after, prefixRun, statementRun, tailRun⟩ :=
    veir_activationStatement_at p id base depth ancestors stmts s t index stmt found built
  have sequence (items : List Stmt) : FOpen 0 (activationStatements p id base depth ancestors items) :=
    fFold _ _ _ _ fun x _ => fStatement 0 p id base depth ancestors (veir_lowerActivation_mono p depth) x
  obtain ⟨prefixExt, atBefore⟩ := sequence _ s _ before (Nat.zero_le _) ⟨Nat.zero_le _, opening⟩ prefixRun
  obtain ⟨statementExt, atAfter⟩ := fStatement 0 p id base depth ancestors (veir_lowerActivation_mono p depth)
    stmt before _ after (Nat.zero_le _) atBefore statementRun
  obtain ⟨tailExt, _⟩ := sequence _ after _ t (Nat.zero_le _) atAfter tailRun
  have endExt := tailExt.output.trans extension
  exact ⟨before, after, statementRun, atBefore.2, statementExt.output.trans endExt, atAfter.2, endExt,
    prefixExt, statementExt⟩

/-- The builder state for a source instruction index is the output after
    exactly the preceding statements of the same block have been emitted. -/
@[expose] def ActivationCursor (p : Program) (id base depth : Nat) (ancestors : List Nat)
    (b : Silmaril.Machine.BNIL.Block) (index : Nat) (opened current : VeIR.Output) : Prop :=
  (activationStatements p id base depth ancestors (b.body.take index)).run opened = .ok (PUnit.unit, current)

/-- A new block starts at source instruction zero. -/
theorem veir_activationCursor_entry (p : Program) (id base depth : Nat) (ancestors : List Nat)
    (b : Silmaril.Machine.BNIL.Block) (opened : VeIR.Output) : ActivationCursor p id base depth ancestors b 0 opened opened := by
  simp [ActivationCursor, activationStatements]
  rfl

/-- Match a source instruction's actual builder fragment at the current
    cursor. Its emitted successor prefix is the cursor for the next source
    instruction, including the continuation after expanded direct calls. -/
theorem veir_activationCursor_statement (p : Program) (id base depth : Nat) (ancestors : List Nat)
    (b : Silmaril.Machine.BNIL.Block) (opened current beforeTerm body : VeIR.Output) (index : Nat) (stmt : Stmt)
    (cursor : ActivationCursor p id base depth ancestors b index opened current)
    (found : b.body[index]? = some stmt) (openCurrent : OpenPoint current)
    (emitted : (activationStatements p id base depth ancestors b.body).run opened = .ok (PUnit.unit, beforeTerm))
    (extension : OutputExtends beforeTerm body) :
    ∃ after, (activationStatement p id base depth ancestors stmt).run current = .ok (PUnit.unit, after) ∧
      ActivationCursor p id base depth ancestors b (index + 1) opened after ∧ OutputExtends after body ∧
      ActivationExtends 0 current after ∧ OpenPoint after := by
  obtain ⟨before, after, prefixRun, statementRun, tailRun⟩ :=
    veir_activationStatement_at p id base depth ancestors b.body opened beforeTerm index stmt found emitted
  have currentEq : current = before := (Prod.mk.inj (Except.ok.inj (cursor.symm.trans prefixRun))).2
  subst before
  obtain ⟨stmtExt, afterReady⟩ := fStatement 0 p id base depth ancestors (veir_lowerActivation_mono p depth) stmt
    current _ after (Nat.zero_le _) ⟨Nat.zero_le _, openCurrent⟩ statementRun
  have sequence := veir_activationStatements_mono p id base depth ancestors (b.body.drop (index + 1))
  obtain ⟨tailExt, _⟩ := sequence after _ beforeTerm afterReady.2 tailRun
  refine ⟨after, statementRun, ?_, tailExt.trans extension, stmtExt, afterReady.2⟩
  unfold ActivationCursor
  rw [List.take_add_one, found]
  simp only [Option.toList_some, activationStatements, List.foldlM_append, StateT.run_bind]
  change (List.foldlM (fun _ stmt => activationStatement p id base depth ancestors stmt) PUnit.unit
    (b.body.take index)).run opened = .ok (PUnit.unit, current) at cursor
  rw [cursor]
  simp only [List.foldlM_cons, List.foldlM_nil, bind_pure]
  exact statementRun

/-- When the source reaches the terminator, the cursor is exactly the
    builder state after emitting the block's complete statement list. -/
theorem veir_activationCursor_terminator (p : Program) (id base depth : Nat) (ancestors : List Nat)
    (b : Silmaril.Machine.BNIL.Block) (opened current beforeTerm : VeIR.Output) (index : Nat)
    (cursor : ActivationCursor p id base depth ancestors b index opened current)
    (endOfBody : b.body[index]? = none)
    (emitted : (activationStatements p id base depth ancestors b.body).run opened = .ok (PUnit.unit, beforeTerm)) :
    current = beforeTerm := by
  unfold ActivationCursor at cursor
  rw [List.take_of_length_le (List.getElem?_eq_none_iff.mp endOfBody)] at cursor
  exact (Prod.mk.inj (Except.ok.inj (cursor.symm.trans emitted))).2

/-- The actual emission schedule of an expanded activation in the final
    function body. This record carries the source function and exact
    compiler witness needed to locate any of its blocks. -/
structure ActivationPlan (p : Program) (id result : Nat) (ret : String) (ancestors : List Nat)
    (body : VeIR.Output) (first : Nat) (instance_ : VeIR.Instance) where
  fn : Function
  sourceEntry : Silmaril.Machine.BNIL.Block
  bodyDepth : Nat
  site : String
  input : VeIR.Output
  output : VeIR.Output
  sourceFunction : p.functions[id]? = some fn
  sourceEntryAt : fn.blocks[0]? = some sourceEntry
  entryName : instance_.entryBlock = VeIR.blockName site sourceEntry.label
  localCount : instance_.locals = fn.locals
  parameters : instance_.params = fn.params.map (instance_.base + ·)
  reserved : instance_.base + fn.locals ≤ input.nextSlot
  emitted : (activationBlocks p fn id instance_.base result bodyDepth ancestors site ret).run input =
    .ok (PUnit.unit, output)
  extension : OutputExtends output body
  constants : ConstantsDeclared input
  firstSlot : input.firstLocalSlot = first

/-- Read the full activation plan from the real `VeIR.lowerActivation` run. -/
theorem veir_activationPlan (p : Program) (id result depth : Nat) (ret : String) (ancestors : List Nat)
    (s t body : VeIR.Output) (first : Nat) (instance_ : VeIR.Instance) (pool : ConstantsDeclared s)
    (firstSlot : s.firstLocalSlot = first) (extension : OutputExtends t body)
    (built : (VeIR.lowerActivation p id result ret ancestors depth).run s = .ok (instance_, t)) :
    Nonempty (ActivationPlan p id result ret ancestors body first instance_) := by
  obtain ⟨fuelDepth, fn, sourceEntry, reserved, site, opened, _, _, function, entryAt, reserve, named, compiled, eq⟩ :=
    veir_lowerActivation_emitted p id result depth ret ancestors s t instance_ built
  obtain ⟨reservedExt, reservedAt⟩ := fReserve 0 fn.locals s _ reserved (Nat.zero_le _) trivial reserve
  obtain ⟨namedExt, _⟩ := fFresh 0 "fn" (fun _ => True) (fun _ h => h) reserved site opened (Nat.zero_le _) trivial named
  have metadata := reservedExt.trans namedExt
  refine ⟨⟨fn, sourceEntry, fuelDepth, site, opened, t, function, entryAt, ?_, ?_, ?_, ?_, ?_, extension,
    metadata.declared pool, metadata.firstSlot.trans firstSlot⟩⟩
  · rw [eq]
  · rw [eq]
  · rw [eq]
  · rw [eq]
    exact reservedAt ▸ namedExt.output.nextSlot
  · rw [eq]
    exact compiled

/-- One source block's compiler output, with its opening, instruction and
    terminator boundaries and the corresponding block in the final map. -/
structure ActivationBlockPlan {p : Program} {id result : Nat} {ret : String} {ancestors : List Nat}
    {body : VeIR.Output} {first : Nat} {instance_ : VeIR.Instance}
    (plan : ActivationPlan p id result ret ancestors body first instance_) (blocks : Blocks)
    (b : Silmaril.Machine.BNIL.Block) where
  opened : VeIR.Output
  beforeTerm : VeIR.Output
  after : VeIR.Output
  target : VeIRCore.Block
  mapped : blocks[VeIR.blockName plan.site b.label]? = some target
  noArgs : target.args = []
  point : ∀ state, AtPoint blocks opened ⟨target, 0, state⟩
  openBlock : OpenPoint opened
  constants : ConstantsDeclared opened
  firstSlot : opened.firstLocalSlot = first
  emptyCache : opened.localValues = {}
  frontier : instance_.base + plan.fn.locals ≤ opened.nextSlot
  statements : (activationStatements p id instance_.base plan.bodyDepth ancestors b.body).run opened =
    .ok (PUnit.unit, beforeTerm)
  term : (activationTerminator p plan.fn id instance_.base result plan.bodyDepth ancestors plan.site ret b.label b.term).run
    beforeTerm = .ok (PUnit.unit, after)
  openingExt : OutputExtends opened body
  termExt : OutputExtends beforeTerm body
  afterExt : OutputExtends after body

/-- Locate an actual source block under a compiled activation, preserving
    the variable frontier and constant pool at its entry. -/
theorem veir_activationBlockPlan {p : Program} {id result : Nat} {ret : String} {ancestors : List Nat}
    {setup body : VeIR.Output} {first : Nat} {instance_ : VeIR.Instance} {mod : VeIRModule} {blocks : Blocks}
    (assembly : BodyAssembly setup body mod blocks) (plan : ActivationPlan p id result ret ancestors body first instance_)
    (i : Nat) (b : Silmaril.Machine.BNIL.Block) (found : plan.fn.blocks[i]? = some b) :
    Nonempty (ActivationBlockPlan plan blocks b) := by
  obtain ⟨opened, beforeTerm, after, target, mapped, noArgs, empty, point, openBlock, statements, term,
    openingExt, termExt, afterExt, prefixExt⟩ := veir_activationBlock_in_map assembly p plan.fn id instance_.base result
      plan.bodyDepth ancestors plan.site ret plan.input plan.output i b found plan.emitted plan.extension
  exact ⟨⟨opened, beforeTerm, after, target, mapped, noArgs, point, openBlock, prefixExt.declared plan.constants,
    prefixExt.firstSlot.trans plan.firstSlot, empty, Nat.le_trans plan.reserved prefixExt.output.nextSlot,
    statements, term, openingExt, termExt, afterExt⟩⟩

/-- The actual cursor of an active block cannot use slots before its local
    reservation. Its constants and fixed slot threshold are also inherited. -/
theorem ActivationBlockPlan.cursorMetadata
    {p : Program} {id result : Nat} {ret : String} {ancestors : List Nat}
    {body : VeIR.Output} {first : Nat} {instance_ : VeIR.Instance} {blocks : Blocks}
    {plan : ActivationPlan p id result ret ancestors body first instance_} {b : Silmaril.Machine.BNIL.Block}
    (block : ActivationBlockPlan plan blocks b) (index : Nat) (current : VeIR.Output)
    (cursor : ActivationCursor p id instance_.base plan.bodyDepth ancestors b index block.opened current) :
    instance_.base + plan.fn.locals ≤ current.nextSlot ∧ current.firstLocalSlot = first ∧ ConstantsDeclared current := by
  have sequence : FOpen 0 (activationStatements p id instance_.base plan.bodyDepth ancestors (b.body.take index)) :=
    fFold _ _ _ _ fun stmt _ => fStatement 0 p id instance_.base plan.bodyDepth ancestors
      (veir_lowerActivation_mono p plan.bodyDepth) stmt
  obtain ⟨extension, _⟩ := sequence block.opened _ current (Nat.zero_le _) ⟨Nat.zero_le _, block.openBlock⟩ cursor
  exact ⟨Nat.le_trans block.frontier extension.output.nextSlot, extension.firstSlot.trans block.firstSlot,
    extension.declared block.constants⟩

end Silmaril.Proofs.Machine.BNIL.VeIRSound
