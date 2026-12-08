module

public import Silmaril.Machine.BNIL.VeIRSite
public import Silmaril.Machine.BNIL.VeIRMemory
public import Silmaril.Machine.BNIL.VeIRExpr
public import Silmaril.Machine.BNIL.VeIRTrace

@[expose] public section

namespace Silmaril.Machine.BNIL.VeIR.Plan

/-- A sequence of guards ending in a single committing block. Address checks
    precede any use of the resulting pointer. -/
structure Action where
  guards : List Bit
  writes : List Write
  dest : String

def guardBlocks (label : String) (final : Exit) : List Bit → Graph
  | [] => [(label, final)]
  | g :: gs => (label, .test g (label ++ "_") "trap") :: guardBlocks (label ++ "_") final gs

def Action.blocks (label : String) (action : Action) : Graph :=
  guardBlocks label (.jump action.writes action.dest) action.guards

def callAction (c : Config) (base : Nat) (child : Site) (args : List Expr) : Action :=
  ⟨[argsDefined base args], enter child.base (child.fn c) (args.map (word base)), child.first c⟩

def stmtAction (c : Config) (a : Site) (pc ix : Nat) (s : Stmt) : Action :=
  let next := a.point pc (ix+1)
  let room := hasRoom c.count c.capacity
  match s with
  | .assign dst e => ⟨[defined a.base e], setLocal a.base dst (word a.base e), next⟩
  | .load dst w en e =>
    let addr := word a.base e
    let v := loadWord c.layout c.byteBase w en addr
    ⟨[defined a.base e, inBounds c.layout w addr, initialized c.layout c.byteBase w addr, room],
      setLocal a.base dst v ++ record c.count a.inv .load w addr v, next⟩
  | .store w en e data =>
    let addr := word a.base e
    let v := payload a.base w data
    ⟨[defined a.base e, inBounds c.layout w addr, defined a.base data, room],
      storeWord c.layout c.byteBase w en addr v ++ record c.count a.inv .store w addr v, next⟩
  | .call dst target args => callAction c a.base (a.call c pc ix dst target) args

def edgeExit (c : Config) (a : Site) (prev pc : Nat) : Exit :=
  let b := ((a.fn c).blocks.find? (·.label == pc)).getD default
  .jump (copyPhis a.base prev b.phis) (a.point pc 0)

def termGraph (c : Config) (a : Site) (b : Block) : Graph :=
  let l := a.point b.label b.body.length
  match b.term with
  | .br pc => [(l, edgeExit c a b.label pc)]
  | .condBr e yes no =>
    [(l, .test (defined a.base e) (l ++ "c") "trap"),
     (l ++ "c", .test (test a.base e) (l ++ "y") (l ++ "n")),
     (l ++ "y", edgeExit c a b.label yes), (l ++ "n", edgeExit c a b.label no)]
  | .ret e =>
    guardBlocks l (.jump (a.ret.save (word a.base e)) a.ret.dest) [defined a.base e]
  | .tailCall target args =>
    (callAction c a.base (a.tail c b.label target) args).blocks l
  | .trap => [(l, .jump [] "trap")]

def blockGraph (c : Config) (a : Site) (b : Block) : Graph :=
  (b.body.zipIdx.flatMap fun (s, ix) =>
    (stmtAction c a b.label ix s).blocks (a.point b.label ix)) ++ termGraph c a b

def siteGraph (c : Config) (a : Site) : Graph :=
  (a.fn c).blocks.toList.flatMap (blockGraph c a)

end Silmaril.Machine.BNIL.VeIR.Plan
