module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Enumerator.Defs

/-! Complete active-pair readouts and the GenericModel execution before
rendering and blocking. The return and blocker roots can be joined to the
original enumerator receipt; the payloads are retained as typed ASTs. -/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected

open Silmaril.Logic.Smt GuardBinding

abbrev Edge := Nat × Nat

structure Source where
  aid : Nat
  tid : Int
  read : Bool
  event : Nat
  rawGuard : Nat
  pointer : Nat
  primitive : Nat
  guardTerm : Nat
  guardValue : Nat
  deriving BEq

structure Action where
  aid : Nat
  tid : Int
  read : Bool
  base : Nat
  payload : Nat
  deriving BEq

structure Readout where
  term : Nat
  value : Nat
  deriving BEq

structure Cell where
  source : Nat
  target : Nat
  term : Nat
  bit : Bool
  deriving BEq

def Cell.ends (c : Cell) : Edge := (c.source,c.target)

structure Relation where
  role : String
  name : String
  cells : List Cell
  upstreamActive : Option (List Edge)
  returned : Option (List Edge)
  deriving BEq

def Relation.keys (r : Relation) := (r.role,r.name)
def Relation.edges (r : Relation) := r.cells.filterMap (fun c => if c.bit then some c.ends else none)

structure Literal where
  role : String
  source : Nat
  target : Nat
  term : Nat
  deriving BEq

def Literal.key (l : Literal) := (l.role,l.source,l.target)

structure Execution where
  iteration : Nat
  initialTid : Int
  sources : List Source
  reads : List (Nat × List (String × Readout))
  active : List Action
  projected : List Action
  threads : List Int
  sc : List Edge
  relations : List Relation
  block : Nat
  literals : List Literal
  retExpr : Nat
  retValue : Nat
  raceFree : Bool
  ast : MemoryAssertions.Capture

structure Capture where
  functionKey : Nat
  executions : List Execution

def integer : SE → Option Int
  | .atom s => s.toInt?
  | _ => none

def bitOf : SE → Option Bool
  | .atom "true" => some true
  | .atom "false" => some false
  | _ => none

def readOf : SE → Option Bool
  | .atom "read" => some true
  | .atom "write" => some false
  | _ => none

def sourceOf : SE → Option Source
  | .list [i,t,k,.atom "na",.atom "signed-int",e,g,p,v,gt,gv] => do
    return ⟨← natural i,← integer t,← readOf k,← natural e,← natural g,← natural p,← natural v,← natural gt,← natural gv⟩
  | _ => none

def actionOf : SE → Option Action
  | .list [i,t,k,.atom "na",.atom "signed-int",p,v] => do
    return ⟨← natural i,← integer t,← readOf k,← natural p,← natural v⟩
  | _ => none

def readoutOf : SE → Option (String × Readout)
  | .list [.atom k,t,v] => do return (k,⟨← natural t,← natural v⟩)
  | _ => none

def readsOf : SE → Option (Nat × List (String × Readout))
  | .list [i,.list rs] => do return (← natural i,← rs.mapM readoutOf)
  | _ => none

def edgeOf : SE → Option Edge
  | .list [a,b] => do return (← natural a,← natural b)
  | _ => none

def optEdges : SE → Option (Option (List Edge))
  | .atom "none" => some none
  | .list es => some <$> es.mapM edgeOf
  | _ => none

def cellOf : SE → Option Cell
  | .list [a,b,t,v] => do return ⟨← natural a,← natural b,← natural t,← bitOf v⟩
  | _ => none

def relOf : SE → Option Relation
  | .list [.atom role,.atom name,.list cs,p,q] => do
    return ⟨role,name,← cs.mapM cellOf,← optEdges p,← optEdges q⟩
  | _ => none

def litOf : SE → Option Literal
  | .list [.atom r,a,b,t] => do return ⟨r,← natural a,← natural b,← natural t⟩
  | _ => none

def execOf (fn : Nat) : SE → Option Execution
  | .list [.atom "execution",it,k,z,.list [.atom "source",.list ss],.list [.atom "reads",.list rs],
      .list [.atom "active",.list as],.list [.atom "projected",.list ps],.list [.atom "threads",.list ts],
      .list [.atom "sc",.list sc],.list [.atom "relations",.list rels],.list [.atom "block",b,.list ls],
      .list [.atom "return",re,rv],.list [.atom "race-free",race],.list [.atom "sorts",.list sorts],
      .list [.atom "decls",.list ds],.list [.atom "terms",.list terms]] => do
    if (← natural k) != fn then none else
      let ast ← MemoryAssertions.decodePayload k (List.replicate 4 (.atom "0")) [] [] sorts ds terms
      return ⟨← natural it,← integer z,← ss.mapM sourceOf,← rs.mapM readsOf,← as.mapM actionOf,
        ← ps.mapM actionOf,← ts.mapM integer,← sc.mapM edgeOf,← rels.mapM relOf,
        ← natural b,← ls.mapM litOf,← natural re,← natural rv,← bitOf race,ast⟩
  | _ => none

def decode (input : String) : Option Capture := do
  if input.utf8ByteSize > 256*1024 then none else
    let some [.list (.atom "projected-v1" :: .list [.atom "stage", .atom "generic-model-before-block"] ::
      .list [.atom "pin",.atom "b3e11ea334e95359907d4abf9194f0e7fedc6c6a"] ::
      .list [.atom "function-key",fn] :: xs)] := readForms input.toUTF8.data.toList | none
    let k ← natural fn
    if xs.isEmpty || xs.length > 32 then none else return ⟨k,← xs.mapM (execOf k)⟩

def Execution.source (e : Execution) (i : Nat) := e.sources.find? (·.aid == i)
def Execution.readout (e : Execution) (i : Nat) (key : String) := (e.reads.lookup i).bind (·.lookup key)
def Execution.relation (e : Execution) (role name : String) := e.relations.find? (·.keys == (role,name))

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected
