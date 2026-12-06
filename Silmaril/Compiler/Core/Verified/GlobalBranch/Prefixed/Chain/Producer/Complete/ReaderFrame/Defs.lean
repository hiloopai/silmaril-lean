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

def Admitted.check (s : Scope) (n : Nat) (p : Path) (f : Frame) (b : Bool) (g l r t : ActionId) :
    Option (PLift (Admitted s n p f b g l r t)) := do
  let ⟨hc⟩ ← Local.check s (n+3) (p ++ [0,0,0]) f.cmp [g] false
  let ⟨ht⟩ ← Local.check s (n+2) (p ++ [0,0,1,0]) f.test [] false
  let ⟨hl⟩ ← Local.check s (n+1) (p ++ [0,0,1,1,0]) f.yes [l] false
  let ⟨hr⟩ ← Local.check s (n+1) (p ++ [0,0,1,1,1]) f.no [r] false
  let ⟨he⟩ ← Local.check s (n+4) (p ++ [0,1]) f.ret [t] true
  let ⟨hs⟩ ← (Local.checkPureSave s (n+5) (p ++ [1]) f.save).orElse
    (fun _ => Local.check s (n+5) (p ++ [1]) f.save [] false)
  if h : s.condition (p ++ [0,0,1,1]) f.condition = some b then
    some ⟨⟨hc,ht,hl,hr,he,hs,h⟩⟩
  else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer.ReaderFrame
