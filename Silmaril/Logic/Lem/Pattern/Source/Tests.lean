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

#guard (trial .hol).toOption == some [true, true, true]
#guard (trial .isabelle).toOption == some [true, true, true]

end Silmaril.Logic.Lem.Pattern.Source.Tests
