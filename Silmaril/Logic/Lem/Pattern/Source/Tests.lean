module

import Silmaril.Logic.Lem.Pattern.Source.Standard
meta import Silmaril.Logic.Lem.Pattern.Source.Standard

/-! # Reading original pattern declarations after linking -/

namespace Silmaril.Logic.Lem.Pattern.Source.Tests
open Core Elaboration Reconstruction.Expression

private def sources : Sources :=
  [("base.lem", "val pick : forall 'a. 'a -> list ('a * 'a) -> 'a
    let pick x xs = match xs with
    | [] -> x
    | (x,y)::_ -> x
    | (_,y)::_ -> y
    end"),
   ("use.lem", "import Base
    type choice = No | Yes of (bool * bool)
    val applied : choice -> bool
    let applied = function No -> false | Yes (true,y) -> y | Yes (false,_) -> false end
    val f : (bool * bool) -> bool
    let f = function (true,x) -> x | (x,_) -> x end
    val g : (bool * bool) -> bool -> bool
    let g (x,y) b = let (z,w) = (y,b) in Base.pick x [(z,w)]")]

private def inspect {target} (d : Standard.Linked target sources) : Job → Option Bool
  | .definition key ns (some sig) rhs => some <| Id.run do
    let w := d.development.world
    let p := d.prepared
    let hr := d.development.files.extension.rules_eq
    let hd := d.development.files.extension.types_eq
    let prop := standard p (.refl _) w hr hd ns sig.params p.hooks
    let some u := w.bodyAt key | return false
    if h : u.scheme = sig.scheme then
      let t : Body w.frag sig.scheme := h ▸ u.term
      let read := Read.read w ns _ _ prop.step 64
      return (read [] Fin.elim0 rhs.val t).isSome
    else return false
  | _ => none

private def trial (target : Surface.Target) := (Standard.linkSources target sources).map fun d =>
  d.development.files.jobs.filterMap (inspect d)

#guard (trial .hol).toOption == some [true, true, true, true]
#guard (trial .isabelle).toOption == some [true, true, true, true]

-- All names have the same type. The last two functions agree with
-- pick at every input, but change or remove an unreachable child.
private def overlap : Sources := [("test.lem", "
  val pick : bool * bool -> bool
  let pick = function (x,y) -> x | (a,b) -> b end
  val swapped : bool * bool -> bool
  let swapped = function (x,y) -> y | (a,b) -> b end
  val shadow : bool * bool -> bool
  let shadow = function (x,y) -> x | (a,b) -> a end
  val short : bool * bool -> bool
  let short = function (x,y) -> x end")]

private def compare (target : Surface.Target) : Option (List Bool) := do
  let .ok d := Standard.linkSources target overlap | none
  let w := d.development.world
  let p := d.prepared
  let saved ← w.bodyAt ["Test", "pick"]
  let hr := d.development.files.extension.rules_eq
  let hd := d.development.files.extension.types_eq
  let sig : Scheme := ⟨0, .arr (.prod .bool .bool) .bool⟩
  if eq : saved.scheme = sig then
    let t : Body w.frag sig := eq ▸ saved.term
    let run := fun name => do
      let (ns, rhs) ← d.development.files.jobs.findSome? fun
        | .definition k ns _ rhs => if k == ["Test",name] then some (ns,rhs) else none
        | _ => none
      let pat := standard p (.refl _) w hr hd ns [] p.hooks
      return (Read.read w ns _ _ pat.step 16 [] Fin.elim0 rhs.val t).isSome
    -- Supply the old term for an unbound name in the unreachable arm.
    -- Assembly succeeds. Recursive reading must still reject that child.
    let (ns, src) ← d.development.files.jobs.findSome? fun
      | .definition k ns _ rhs => if k == ["Test","pick"] then some (ns,rhs) else none
      | _ => none
    let .cases none [first,(second,rhs)] := src.val | none
    let ghost : Surface.Expr := ⟨rhs.span, .ident ⟨⟨rhs.span,"ghost"⟩,[]⟩⟩
    let node := Surface.ExprNode.cases none [first,(second,ghost)]
    let candidate := Linker.lower (synthUsing w (p.hooks.runGroup w hr hd) ns [] 16)
    let bad := propose (resolver p (.refl _) w hr hd ns []) (w.listsIncludes hr rfl)
      (fun l e a => candidate l (if e.span == rhs.span then rhs else e) a)
    guard (bad ⟨[],Fin.elim0,node,_⟩ t).isSome
    guard (Read.read w ns _ _ bad.step 16 [] Fin.elim0 node t).isNone
    ["pick","swapped","shadow","short"].mapM run
  else none

#guard compare .hol == some [true, false, false, false]
#guard compare .isabelle == some [true, false, false, false]

-- Even when the surrounding policy can complete a partial function,
-- the strict proposer cannot turn that choice into a coverage proof.
private def partialFunction (t : Surface.Target) : Option Bool := do
  let files ← (parseSources [("test.lem", "val f : bool -> bool let f = function true -> false end")]).toOption
  let .ok p := Standard.prepare t files | none
  let .ok b := linkFilesWith _ _ p.functionHooks files | none
  let w := b.world
  let (ns,rhs) ← b.files.jobs.findSome? fun
    | .definition _ ns _ rhs => some (ns,rhs)
    | _ => none
  let u ← w.bodyAt ["Test","f"]
  let sig : Scheme := ⟨0, .arr .bool .bool⟩
  if eq : u.scheme = sig then
    let body : Body w.frag sig := eq ▸ u.term
    let inc := Partial.Function.component p.patterns p.rules p.types
    let pat := standard p inc w b.files.extension.rules_eq b.files.extension.types_eq ns [] p.functionHooks
    return (Read.read w ns _ _ pat.step 16 [] Fin.elim0 rhs.val body).isSome
  else none

#guard partialFunction .hol == some false
#guard partialFunction .isabelle == some false

end Silmaril.Logic.Lem.Pattern.Source.Tests
