module

public import Silmaril.Logic.Lem.Recursion.Spine.Search.Written.Contract

/-! # Read a partial search only under an enabled search policy -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Search.Written
open Core Elaboration Reconstruction
open Recursion.Clauses.Written (Lexicon)
open Lem.Standard.Denotation.Whole (inputLaw)
variable {w v : World} {s : Scope} {t : Surface.Target} (p : Standard.Prepared t) {r : Elaboration.Rules}
  (inc : Component p.rules r p.types) (enabled : (Search.rules p.patterns t).Included r)
  (hooks : Hooks (some r) p.types)

def read? (hr : w.rules = some r) (hd : w.types = p.types) (e : Extension w v)
    (b : Source.Binding) (fuel : Nat) : Option (Reading t e s b) := do
  let some layout := layout? s.visible b | none
  let l : Lexicon w t := ⟨p, r, inc, hr, hd, b.body.span.start.file⟩
  let go := synthUsing w (hooks.runGroup w hr hd) s.visible [] fuel
  let some ⟨o, _⟩ := (check p inc hr hd layout go).toOption | none
  let some u := Source.Written.Inputs.definition? (sc := o.scheme) e (s.key (Source.name b)) o.plan.body | none
  let test ← l.read s [] hooks (fun _ => none) fuel [o.layout.key, o.layout.query] _ o.layout.test.val o.plan.compare
  return ⟨l, enabled, o, test, u⟩

def reader (fuel : Nat) (A : Development.InstallPolicy) :
    Whole.InstallReaderAt (inputLaw A (meaning t)) (some r) p.types :=
  fun {w s d pub} hr hd i =>
    match d, i with
    | ⟨loc, .value (.recursive ts [b])⟩, i =>
        if ok : selected t ts ∧ pub = publication b then
          (read? p inc enabled hooks (s := s) hr hd i.extension b fuel).map fun g =>
            ⟨by cases ok.2; exact ⟨g.installation (loc := loc) ok.1, g.valid ok.1 A⟩⟩
        else none
    | _, _ => none

def bundle (fuel := 256) (A : Development.InstallPolicy := Development.pinned) : Whole.Bundle (some r) p.types :=
  .ofInstall (reader p inc enabled hooks fuel A)

end Silmaril.Logic.Lem.Recursion.Spine.Search.Written
