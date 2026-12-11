module

public import Silmaril.Logic.Lem.Recursion.Spine.Clauses.Written.Contract

/-! # Read multiple clauses for one list function under the issuing policy -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Clauses.Written
open Core Elaboration Reconstruction
open Recursion.Clauses.Written (Lexicon)
open Lem.Standard.Denotation.Whole (inputLaw)
variable {w v : World} {s : Scope} {t : Surface.Target}

def read? (l : Lexicon w t) (go : ∀ ps, Recur w s.visible ps) (read : ∀ ps, l.Reader s ps)
    (e : Extension w v) (loc : Surface.Span) (bs : List Source.Binding) : Option (Reading t e s bs) := do
  if multi : 2 ≤ bs.length then
    let some ⟨b, input⟩ := join? loc bs | none
    let some ⟨o,q⟩ := (lowerWith w s go b).toOption | none
    let some u := Source.Written.Inputs.definition? (sc := o.sig.scheme) e (s.key (Source.name b))
      (q.body w.data w.lists) | none
    let z ← read o.sig.params o.nil.child.locals _ o.nil.child.node o.base
    let a ← read o.sig.params o.cons.child.locals _ o.cons.child.node o.step
    return ⟨l, b, multi, input, o, q, z, a, u⟩
  else none

variable (p : Standard.Prepared t) {host : Elaboration.Rules} (inc : Component p.rules host p.types)
    (hooks : Hooks (some host) p.types)

def reader (fuel : Nat) (A : Development.InstallPolicy) :
    Whole.InstallReaderAt (inputLaw A (meaning t)) (some host) p.types :=
  fun {w s d pub} hr hd i =>
    match d, i with
    | ⟨loc, .value (.recursive ts bs)⟩, i => do
        unless pub.values.length == 1 do none
        let l : Lexicon w t := ⟨p, host, inc, hr, hd, loc.start.file⟩
        let go := fun ps => synthUsing w (hooks.runGroup w hr hd) s.visible ps fuel
        let read := fun ps => l.read s ps hooks (fun _ => none) fuel
        let some g := read? l go read i.extension loc bs | none
        if ok : selected t ts ∧ pub = g.pub then some ⟨g.found ok.1 ok.2 A⟩ else none
    | _, _ => none

def bundle (fuel := 256) (A : Development.InstallPolicy := Development.pinned) : Whole.Bundle (some host) p.types :=
  .ofInstall (reader p inc hooks fuel A)

end Silmaril.Logic.Lem.Recursion.Spine.Clauses.Written
