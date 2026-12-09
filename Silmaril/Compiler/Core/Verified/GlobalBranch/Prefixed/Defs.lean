module

public import Silmaril.Compiler.Core.Verified.StrongSequence.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed

open Core Core.Dynamics
open Silmaril.Compile.Core.Verified.StrongSequence (Checked parentRows)

/-- The only admitted prefix: a bound, non-locking, positive, ordinary
signed-int store to the selected global of one specified in-range literal. -/
def storeValue (global : Sym) : Body → Option Int
  | .mk _ (.bound (.mk _ (.action (.mk .pos (.mk _ () (.store false
      (.mk _ .ctype (.val (.ctype (.mk _ (.basic (.integer (.signed .int)))))))
      (.mk _ (.object .pointer) (.sym g))
      (.mk _ (.loaded .integer) (.val (.loaded (.specified (.integer z))))) .na)))))) =>
    letI : Decidable (Mem.Concrete.IntRange z) := by unfold Mem.Concrete.IntRange; infer_instance
    if g.key = global.key ∧ Mem.Concrete.IntRange z then some z else none
  | _ => none

def discardUnit : Pattern Sym → Bool
  | .mk _ (.base (none,.unit)) => true
  | _ => false

def ReaderRows (r : Reader) : List SourceRow :=
  [(r.guardPath,.pos,.load .na),(r.yesPath,.neg,.store .na),
    (r.noPath,.neg,.store .na),(r.resultPath,.pos,.load .na)]

structure Selected (p : TypedProfile.FileProjection) where
  loc : Loc
  marker : Option Nat
  source : Body
  declaration : p.file.funs.lookup p.reader = some (.procedure loc marker (.loaded .integer) [] source)
  node : Checked source
  discard : discardUnit node.pat = true
  value : Int
  store : storeValue p.global.name node.left = some value
  prefixRows : node.leftRows = [([0],.pos,.store .na)]
  noPrefixLabels : saves node.rawLeft = []
  converter : Sym
  checkedConverter : integerConverter p.file p.converter = some converter
  suffix : Reader
  suffixSource : suffix.source = node.right
  checkedSuffix : selectSuffix p loc marker converter node.right = some ⟨suffix, suffixSource⟩

def check (p : TypedProfile.FileProjection) : Option (Selected p) := do
  if !BodyRead.signature p.file p.reader then none else
    match hd : p.file.funs.lookup p.reader with
    | some (.procedure loc marker (.loaded .integer) [] source) =>
      let node ← Silmaril.Compile.Core.Verified.StrongSequence.check source
      match hc : integerConverter p.file p.converter, hz : storeValue p.global.name node.left,
          hs : saves node.rawLeft with
      | some ci, some z, [] =>
        match hr : selectSuffix p loc marker ci node.right with
        | some r =>
          letI : Decidable (node.leftRows = [([0],.pos,.store .na)]) := inferInstance
          if h : discardUnit node.pat = true ∧ node.leftRows = [([0],.pos,.store .na)] then
            some ⟨loc,marker,source,hd,node,h.1,z,hz,h.2,hs,ci,hc,r.val,r.property,hr⟩
          else none
        | none => none
      | _, _, _ => none
    | _ => none

/-- Rows of the extended reader. Every suffix path is relative to the
checked child and embedded under edge 1; both alternatives are retained. -/
def Selected.rows {p : TypedProfile.FileProjection} (q : Selected p) : List SourceRow :=
  parentRows [([0],.pos,.store .na)] (ReaderRows q.suffix)

def Selected.stack {p : TypedProfile.FileProjection} (q : Selected p) : List Frame :=
  [.procedureReturn (Map.ofList (saves q.node.raw).reverse)]

def Selected.entry {p : TypedProfile.FileProjection} (q : Selected p) (env : Env) (m : Mem.Concrete.State) : State :=
  ⟨.effectExpr q.node.raw env,q.stack,m⟩

def Selected.suffixEntry {p : TypedProfile.FileProjection} (q : Selected p) (env : Env)
    (m : Mem.Concrete.State) : State :=
  ⟨.effectExpr q.node.rawRight env,q.stack,m⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed