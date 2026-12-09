module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Order.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer.ReaderFrame

open Core CoreAdapter Continuation Preexec

/-- The fixed outer reader scaffold. Cuts are strictly below the branch and
its enclosing strong sequences. They are actual subexpressions, not action
rows or edge slices. -/
structure Frame where
  wrapAnn : List Annot
  startAnn : List Annot
  branchAnn : List Annot
  testAnn : List Annot
  ifAnn : List Annot
  wrapPat : Pattern Sym
  startPat : Pattern Sym
  branchPat : Pattern Sym
  testPat : Pattern Sym
  cmp : Body
  test : Body
  condition : TypedProfile.Pure
  yes : Body
  no : Body
  ret : Body
  save : Body

def Frame.body (f : Frame) : Body :=
  .mk f.wrapAnn (.sseq f.wrapPat (.mk f.startAnn (.sseq f.startPat
    (.mk f.branchAnn (.sseq f.branchPat f.cmp (.mk f.testAnn (.sseq f.testPat f.test
      (.mk f.ifAnn (.if_ f.condition f.yes f.no)))))) f.ret)) f.save)

def split : Body → Option Frame
  | .mk a (.sseq pa (.mk b (.sseq pb (.mk c (.sseq pc cmp
      (.mk d (.sseq pd test (.mk e (.if_ condition yes no)))))) ret)) save) =>
    some ⟨a,b,c,d,e,pa,pb,pc,pd,cmp,test,condition,yes,no,ret,save⟩
  | _ => none

/-- Local, fuel-indexed discharge at one cut. For example the return cut
includes the virtual run child; the fallback save is a different cut.
No arm condition is applied here, and no cross-cut order is supplied. -/
structure Local (s : Scope) (n : Nat) (p : Path) (b : Body) (ids : List ActionId) (drop : Bool) : Prop where
  actions : eval s n p b = some ⟨ids.map (·,true),drop⟩
  order : ∃ o, Order.resolve s n p b = some o ∧ o.plan.ids = ids ∧ o.plan.po = []

/-- Residual local work at the six reader cuts. The two arm cuts are
required independently, even if one of them will be inactive. -/
structure Admitted (s : Scope) (n : Nat) (p : Path) (f : Frame)
    (b : Bool) (g l r t : ActionId) : Prop where
  cmp : Local s (n+3) (p ++ [0,0,0]) f.cmp [g] false
  test : Local s (n+2) (p ++ [0,0,1,0]) f.test [] false
  yes : Local s (n+1) (p ++ [0,0,1,1,0]) f.yes [l] false
  no : Local s (n+1) (p ++ [0,0,1,1,1]) f.no [r] false
  returnCut : Local s (n+4) (p ++ [0,1]) f.ret [t] true
  save : Local s (n+5) (p ++ [1]) f.save [] false
  condition : s.condition (p ++ [0,0,1,1]) f.condition = some b

/-- Independently check the local transitions at a cut. The check does not
have access to the returned full reader action list or its candidate PO. -/
def Local.check (s : Scope) (n : Nat) (p : Path) (b : Body) (ids : List ActionId) (drop : Bool) :
    Option (PLift (Local s n p b ids drop)) := do
  let ⟨o,ho⟩ ← (Order.resolve s n p b).attach
  if h : eval s n p b = some ⟨ids.map (·,true),drop⟩ ∧ o.plan.ids = ids ∧ o.plan.po = [] then
    some ⟨⟨h.1,⟨o,ho,h.2.1,h.2.2⟩⟩⟩
  else none

/-- Discharge a save cut from the actual registered expansion's syntax.
The saved body is not walked here: `Esave` visits its substituted child. -/
def Local.checkPureSave (s : Scope) (n : Nat) (p : Path) (b : Body) :
    Option (PLift (Local s n p b [] false)) :=
  match n, b with
  | k+2, .mk _ (.save _ _ _) => do
    let ⟨body,he⟩ ← (s.expansion p).attach
    match hs : body with
    | .mk _ (.pure _) =>
      some ⟨⟨by simp [eval,he,hs],⟨.silent,by simp [Order.resolve,he,hs],rfl,rfl⟩⟩⟩
    | _ => none
  | _, _ => none

/-- The truth case visits a pure specified alternative and two pure
fallback alternatives. Neither traversal examines their pure payloads. -/
def Local.checkTruth (s : Scope) (n : Nat) (p : Path) (b : Body) :
    Option (PLift (Local s n p b [] false)) :=
  match n,b with
  | _+3, .mk _ (.case_ _ [(_,.mk _ (.pure _)),(_,.mk _ (.nd [.mk _ (.pure _),.mk _ (.pure _)]))]) =>
    let tree := Order.Tree.join .silent (.join (.join .silent (.join .silent .silent)) .silent)
    some ⟨⟨by simp [eval],⟨tree,by simp [Order.resolve,tree],rfl,rfl⟩⟩⟩
  | _,_ => none

/-- The scalar assignment frame has one negative store leaf and pure
operand/administrative children. Resolve the actual sequence child UIDs
and leaf binding before constructing the local visits and order tree. -/
def Local.checkStoreArm (s : Scope) (n : Nat) (p : Path) (b : Body) (id : ActionId) :
    Option (PLift (Local s n p b [id] false)) :=
  match n,b with
  | _+5, .mk _ (.sseq _ (.mk _ (.bound (.mk _ (.wseq _
      (.mk _ (.unseq [.mk _ (.pure _),.mk _ (.pure _)]))
      (.mk _ (.wseq _ (.mk _ (.action (.mk .neg (.mk _ _ (.store ..))))) (.mk _ (.pure _))))))))
      (.mk _ (.pure _))) => do
    let ⟨a,ha⟩ ← (s.uid (p ++ [0])).attach
    let ⟨b,hb⟩ ← (s.uid (p ++ [1])).attach
    let ⟨c,hc⟩ ← (s.uid (p ++ [0,0,0])).attach
    let ⟨d,hd⟩ ← (s.uid (p ++ [0,0,1])).attach
    let ⟨e,he⟩ ← (s.uid (p ++ [0,0,1,0])).attach
    let ⟨f,hf⟩ ← (s.uid (p ++ [0,0,1,1])).attach
    if hi : s.leaf (p ++ [0,0,1,0]) = some id then
      let tree := Order.Tree.seq .strong a b
        (.seq .weak c d (.join .silent (.join .silent .silent)) (.seq .weak e f (.leaf id false) .silent)) .silent
      some ⟨⟨by simp [eval,Eval.seq,Eval.guard,child,List.append_assoc,hi],⟨tree,by
        simp [Order.resolve,tree,child,List.append_assoc,ha,hb,hc,hd,he,hf,hi],rfl,rfl⟩⟩⟩
    else none
  | _,_ => none

/-- The return order cut reads the actual registered `Erun` expansion
at the run occurrence. Its virtual child is pure; the preceding positive
load remains in the inventory, and the run drops the continuation. -/
def Local.checkReturn (s : Scope) (n : Nat) (p : Path) (b : Body) (id : ActionId) :
    Option (PLift (Local s n p b [id] true)) :=
  match n,b with
  | _+5, .mk _ (.sseq _ (.mk _ (.sseq _
        (.mk _ (.bound (.mk _ (.wseq _ (.mk _ (.pure _))
          (.mk _ (.action (.mk .pos (.mk _ _ (.load ..)))))))))
        (.mk _ (.run _ _ _)))) (.mk _ (.pure _))) => do
    let ⟨body,hex⟩ ← (s.expansion (p ++ [0,1])).attach
    match hbody : body with
    | .mk _ (.pure _) => do
      let ⟨a,ha⟩ ← (s.uid (p ++ [0])).attach
      let ⟨b,hb⟩ ← (s.uid (p ++ [1])).attach
      let ⟨c,hc⟩ ← (s.uid (p ++ [0,0])).attach
      let ⟨d,hd⟩ ← (s.uid (p ++ [0,1])).attach
      let ⟨e,he⟩ ← (s.uid (p ++ [0,0,0,0])).attach
      let ⟨f,hf⟩ ← (s.uid (p ++ [0,0,0,1])).attach
      if hi : s.leaf (p ++ [0,0,0,1]) = some id then
        let tree := Order.Tree.seq .strong a b (.seq .strong c d (.seq .weak e f .silent (.leaf id true)) .silent) .silent
        some ⟨⟨by simp [eval,Eval.seq,Eval.guard,child,List.append_assoc,hi,hex,hbody],⟨tree,by
          simp [Order.resolve,tree,child,List.append_assoc,ha,hb,hc,hd,he,hf,hi,hex,hbody],rfl,rfl⟩⟩⟩
      else none
    | _ => none
  | _,_ => none

/-- The bound guard comparison has two literal-pair handoffs enclosing
one positive load. Name its actual leaf and all sequence children at the
expanded paths. The pure continuations introduce no order or activity. -/
def Local.checkComparison (s : Scope) (n : Nat) (p : Path) (body : Body) (id : ActionId) :
    Option (PLift (Local s n p body [id] false)) :=
  match n,body with
  | _+7, .mk _ (.bound (.mk _ (.wseq _ (.mk _ (.unseq
      [.mk _ (.wseq _ (.mk _ (.unseq
        [.mk _ (.wseq _ (.mk _ (.pure _)) (.mk _ (.action (.mk .pos (.mk _ _ (.load ..)))))),
         .mk _ (.pure _)])) (.mk _ (.pure _))),
       .mk _ (.pure _)])) (.mk _ (.pure _))))) => do
    let ⟨a,ha⟩ ← (s.uid (p ++ [0,0])).attach
    let ⟨b,hb⟩ ← (s.uid (p ++ [0,1])).attach
    let ⟨c,hc⟩ ← (s.uid (p ++ [0,0,0,0])).attach
    let ⟨d,hd⟩ ← (s.uid (p ++ [0,0,0,1])).attach
    let ⟨e,he⟩ ← (s.uid (p ++ [0,0,0,0,0,0])).attach
    let ⟨f,hf⟩ ← (s.uid (p ++ [0,0,0,0,0,1])).attach
    if hi : s.leaf (p ++ [0,0,0,0,0,1]) = some id then
      let load := Order.Tree.seq .weak e f .silent (.leaf id true)
      let inner := Order.Tree.seq .weak c d (.join load (.join .silent .silent)) .silent
      let tree := Order.Tree.seq .weak a b (.join inner (.join .silent .silent)) .silent
      some ⟨⟨by simp [eval,Eval.seq,Eval.guard,child,List.append_assoc,hi],⟨tree,by
        simp [Order.resolve,tree,inner,load,child,List.append_assoc,ha,hb,hc,hd,he,hf,hi],rfl,rfl⟩⟩⟩
    else none
  | _,_ => none

def Admitted.check (s : Scope) (n : Nat) (p : Path) (f : Frame) (b : Bool) (g l r t : ActionId)
    (structuralOnly : Bool := false) : Option (PLift (Admitted s n p f b g l r t)) := do
  let choose {α : Type} (shape : Option α) (replay : Unit → Option α) :=
    if structuralOnly then shape else shape.orElse replay
  let ⟨hc⟩ ← choose (Local.checkComparison s (n+3) (p ++ [0,0,0]) f.cmp g)
    (fun _ => Local.check s (n+3) (p ++ [0,0,0]) f.cmp [g] false)
  let ⟨ht⟩ ← choose (Local.checkTruth s (n+2) (p ++ [0,0,1,0]) f.test)
    (fun _ => Local.check s (n+2) (p ++ [0,0,1,0]) f.test [] false)
  let ⟨hl⟩ ← choose (Local.checkStoreArm s (n+1) (p ++ [0,0,1,1,0]) f.yes l)
    (fun _ => Local.check s (n+1) (p ++ [0,0,1,1,0]) f.yes [l] false)
  let ⟨hr⟩ ← choose (Local.checkStoreArm s (n+1) (p ++ [0,0,1,1,1]) f.no r)
    (fun _ => Local.check s (n+1) (p ++ [0,0,1,1,1]) f.no [r] false)
  let ⟨he⟩ ← choose (Local.checkReturn s (n+4) (p ++ [0,1]) f.ret t)
    (fun _ => Local.check s (n+4) (p ++ [0,1]) f.ret [t] true)
  let ⟨hs⟩ ← choose (Local.checkPureSave s (n+5) (p ++ [1]) f.save)
    (fun _ => Local.check s (n+5) (p ++ [1]) f.save [] false)
  if h : s.condition (p ++ [0,0,1,1]) f.condition = some b then
    some ⟨⟨hc,ht,hl,hr,he,hs,h⟩⟩
  else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer.ReaderFrame
