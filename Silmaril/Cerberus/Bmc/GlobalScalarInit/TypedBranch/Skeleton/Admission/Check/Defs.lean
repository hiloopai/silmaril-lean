module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission

open Silmaril.Logic.Smt GuardBinding
open GuardBinding.Semantics.Decision (wireName)
open ExactRf.Semantics (Value evalWith)

/-- Strict evaluation for operand keys and graph readouts. No absent Boolean
is interpreted as a negative edge in this checker. -/
def strictAlgebra (t : Table) : PointerSupport.Semantics.Algebra Value := fun op name sort args =>
  if op == "uninterpreted" then t.get name args else ReturnJoin.apply t.valuation op name sort args

def strict (t : Table) (a : MemoryAssertions.Capture) := evalWith (strictAlgebra t) a 56

def withDeclaredExtension (t : Table) : PointerSupport.Semantics.Algebra Value := fun op name sort args =>
  if op == "uninterpreted" && t.lookup name args == some .unobserved then
    ReturnJoin.apply t.valuation op name sort args
  else strictAlgebra t op name sort args

def keyCheck (t : Table) (a : MemoryAssertions.Capture) (c : Cell) : Bool :=
  match c.observed with
  | none => true
  | some (args,_) => (a.app c.term).any fun (d,operands) =>
    if d.op == "accessor" then
      match operands with
      | [p] => (a.app p).any (fun (ptr,xs) => ptr.op == "uninterpreted" && xs.isEmpty &&
        ptr.name == wireName "_504_558!119" && t.lookup ptr.name [] == some .nullPointer)
      | _ => false
    else match args.mapM (groundValue a) with
      | some values => operands.mapM (strict t a) == some values
      | none => false

def nullCheck (t : Table) : Bool := t.all (fun (k,v) =>
  if v == .nullPointer then k.name == wireName "_504_558!119" && k.args.isEmpty &&
    t.get (wireName "guard!162") (eventVec 4) == some (.bool false) &&
    (match t.get (wireName "get_addr") [] with | some (.address _) => true | _ => false)
  else true)

def operandRefs (a : MemoryAssertions.Capture) : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,i => match a.app i with
    | some (d,xs) => (if d.op == "uninterpreted" then [i] else []) ++ xs.flatMap (operandRefs a n)
    | none => []

def unique (s : Slice) : Bool :=
  let decls := (s.ast.decls.filter (·.op == "uninterpreted")).toList.map (·.name)
  let cs := s.cells.map Cell.term
  let ss := s.slots.map Slot.index
  MemoryAssertions.tablesOk s.ast && decls == decls.eraseDups && cs == cs.eraseDups && ss == ss.eraseDups

def certifiedTable (s : Slice) : Option Table := do
  if !unique s then none else
    let haveRefs := s.cells.map Cell.term
    if !(s.slots.all (fun r => (operandRefs s.ast 56 r.term).all haveRefs.contains)) then none else
      let t ← s.cells.foldlM (Table.addCell s.ast) []
      if s.cells.all (keyCheck t s.ast) && nullCheck t then some t else none

def SameTerm (s : Slice) (a : MemoryAssertions.Capture) := Projected.Wire.termsSame s.ast a 56

def atSlot (s : Slice) (i : Nat) := s.slots.find? (·.index == i)

def agreesSlots (s : Slice) (r : Enumerator.Capture) (it : Enumerator.Iteration) (ret : ReturnJoin.Slice) : Bool :=
  s.ast.functionKey == r.ast.functionKey && s.iteration == it.ordinal && s.iteration == ret.iteration &&
  s.slots.all (fun h => (r.slots[h.index]?).any fun q =>
    q.ordinal == h.index && q.role == h.role && q.within == h.within &&
    it.beforeBlock[h.index]? == some q.root && Enumerator.termSort s.ast h.term == some .bool) &&
  ((s.slots.filter (·.role == "bind-let")).map Slot.within).isPerm (List.range 81) &&
  ret.slots.all (fun q => (atSlot s q.absolute).any (fun w => SameTerm s ret.ast w.term q.installed))

/-- Check every projected read and the full matrices of tested relations from
the same table. The structural projection checker still owns initial removal,
metadata and the block's AST/event provenance. -/
def agreesGraph (t : Table) (g : Projected.Execution) : Bool :=
  let look := strict t g.ast
  let readOk (tag : String) (r : Projected.Readout) :=
    if tag == "order" then
      (g.ast.app r.term).any (fun (d,args) => d.op == "uninterpreted" &&
        ((args.mapM look).bind (fun xs => t.lookup d.name xs)) == some .na &&
        observation g.ast r.value == some .na)
    else match groundValue g.ast r.value with
      | some v =>
        (if tag == "primitive" then evalWith (withDeclaredExtension t) g.ast 56 r.term else look r.term) == some v
      | none => false
  g.sources.all (fun s => match Projected.truth g s.guardValue with
    | some b => look s.guardTerm == some (.bool b)
    | none => false) &&
  g.reads.all (fun (_,fs) => fs.all (fun (k,r) => readOk k r)) &&
  g.relations.all (fun r => r.cells.all (fun c => look c.term == some (.bool c.bit))) &&
  look g.block == some (.bool true)

structure Inputs where
  guard : GuardBinding.Capture
  bounds : TargetBounds.Capture
  pointer : PointerSupport.Capture
  location : SameLocation.Capture
  write : WritePayload.Capture
  rf : ExactRf.Capture
  cat : CatSource.Capture
  ret : ReturnJoin.Slice
  graph : Projected.Execution

def sortForm : MemoryAssertions.AstSort → Option SE
  | .int => some (.atom "int")
  | .bool => some (.atom "bool")
  | .datatype s => some (.list [.atom "datatype",.atom s])
  | _ => none

/-- Translate only the named grammar already used by the guard sidecar. The
recognizer takes operator and tester identity from the actual declaration. -/
def guardForm (a : MemoryAssertions.Capture) : Nat → Nat → Option SE
  | 0,_ => none
  | n+1,i => do
    match ← a.terms[i]? with
    | .int k => return .list [.atom "numeral",.atom (toString k)]
    | .app d xs =>
      let decl ← a.decls[d]?
      let args ← xs.mapM (guardForm a n)
      let sort ← sortForm (← a.sorts[decl.range]?)
      let form ← match decl.op,args with
        | "true",[] | "false",[] => some (.atom decl.op)
        | "uninterpreted",[] => some (.list [.atom "const",.atom decl.name,sort])
        | "constructor",_ => some (.list ([.atom "ctor",.atom decl.name,sort] ++ args))
        | "is",[x] => do
          let ctr ← ExactRf.testerCtor a decl.parameters
          return .list [.atom "is",.atom ctr.name,x]
        | "accessor",[x] => some (.list [.atom "field",.atom decl.name,sort,x])
        | op,_ => if ["eq","and","or","not","implies","ite","le","add","sub","mul","mod"].contains op
          then some (.list (.atom op :: args)) else none
      if GuardBinding.sortOf 56 form == GuardBinding.parseSort sort then some form else none

def agreesTypedSlots (s : Slice) (e : Enumerator.Capture) (i : Inputs) : Bool :=
  let sl role idx := s.slots.find? (fun q => q.role == role && q.within == idx)
  let memory a idx term := (sl "memory" idx).any (fun q => SameTerm s a q.term term)
  let binds a idx term := (sl "bind-let" idx).any (fun q => SameTerm s a q.term term)
  let common (a : MemoryAssertions.Capture) := a.groups.all (fun (_,xs) =>
    xs.all (fun q => memory a q.queueSlot q.term))
  e.memory.count == i.cat.rf.ast.queueCount && CatSource.commonPrefix i.cat i.rf &&
  (i.guard.decision :: i.guard.support).all (fun c => (sl "bind-let" c.slot).any (fun q =>
    guardForm s.ast 56 q.term == some c.queued)) &&
  (sl "impl" i.bounds.min.installedSlot).any (fun q => guardForm s.ast 56 q.term == some i.bounds.min.term) &&
  (sl "impl" i.bounds.max.installedSlot).any (fun q => guardForm s.ast 56 q.term == some i.bounds.max.term) &&
  i.pointer.producers.all (fun p => binds i.pointer.ast p.slot p.queued) &&
  i.write.producers.all (fun p => binds i.write.ast p.slot p.queued) &&
  common i.pointer.ast && common i.write.ast && common i.cat.rf.ast &&
  i.location.entries.all (fun x => memory i.location.ast x.queueSlot x.term) &&
  i.cat.entries.all (fun p => match p.slots with
    | some (_,q) => memory i.cat.rf.ast q p.term
    | none => true)

/-- Independent checks of the selected hypothesis families, without a call to
Z3. Together with the existing structural links these are the premises of
exact CAT selection and the original-return theorem. -/
def premises (v : ReturnJoin.Valuation) (i : Inputs) : Prop :=
  GuardBinding.Semantics.Holds v.rf.guard i.guard ∧ TargetBounds.Holds i.bounds v.rf.guard ∧
  PointerSupport.Semantics.Holds v.rf.pnvi i.pointer ∧ SameLocation.Holds v.rf.pnvi.location i.location ∧
  WritePayload.Semantics.Holds v.rf.write i.write ∧ ExactRf.Semantics.Holds v.rf i.rf ∧
  CatSource.Semantics.Holds v i.cat ∧ ReturnJoin.satisfied v i.ret = true

def checkPremises (v : ReturnJoin.Valuation) (i : Inputs) : Bool :=
  GuardBinding.Semantics.checkHolds v.rf.guard i.guard &&
  decide (GuardBinding.Semantics.observe v.rf.guard i.bounds.min.term = some (.bool true)) &&
  decide (GuardBinding.Semantics.observe v.rf.guard i.bounds.max.term = some (.bool true)) &&
  decide (PointerSupport.Semantics.Holds v.rf.pnvi i.pointer) &&
  i.location.entries.all (fun k => ((SameLocation.formula i.location.ast 8 k.term).map
    (SameLocation.Formula.eval v.rf.pnvi.location)) == some true) &&
  decide (WritePayload.Semantics.Holds v.rf.write i.write) && decide (ExactRf.Semantics.Holds v.rf i.rf) &&
  CatSource.Semantics.checkHolds v i.cat && ReturnJoin.satisfied v i.ret

/-- Readout equality does not install an assignment. The admitted value is
built once from the conflict-checked model table, with no sidecar overrides. -/
def agreesReturnConstants (t : Table) (s : ReturnJoin.Slice) : Bool :=
  s.constants.all (fun (term,value) => match groundValue s.ast value with
    | some v => strict t s.ast term == some v
    | none => false)

def check (s : Slice) (e : Enumerator.Capture) (it : Enumerator.Iteration) (i : Inputs) : Option Table := do
  if !(agreesSlots s e it i.ret && agreesTypedSlots s e i &&
      ReturnJoin.exact i.ret && ReturnJoin.agrees i.ret e it i.graph) then none else
    let t ← certifiedTable s
    let v := t.valuation
    if (agreesGraph t i.graph && agreesReturnConstants t i.ret) &&
        ReturnJoin.checkReadouts v i.ret && checkPremises v i then some t else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission
