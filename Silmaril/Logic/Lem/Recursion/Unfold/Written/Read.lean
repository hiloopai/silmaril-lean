module

public import Silmaril.Logic.Lem.Recursion.Unfold.Written.Local.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.Unfold.Written.Read

/-! # Use both recursive contracts under the existing library supplements -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Unfold.Written
open Elaboration Reconstruction Library.Lists
open Recursion.Source.Written (decl)
variable {w v : World} {s : Scope} {span : Surface.Span} {ts : Surface.Targets}
  {r : Elaboration.Rules} {b : Source.Binding} {pub : Publication}

theorem ordered (p : Lem.Standard.Prepared .hol) (arb : Library.Collections.Ordered.Arbitrary) :
    ∀ ts bs, Source.Governed (Library.Collections.Ordered.policy p arb) (.value (.recursive ts bs)) :=
  Proofs.ordered p arb

theorem Local.job (e : Extension w v) (hr : w.rules = some r)
    (only : Local.Owns r w.frame s (decl span ts [b]) pub v.frame)
    (ok : Source.Written.Curried.readable w.frame v.frame s b) (auth : Authorized w v s (decl span ts [b]) pub) :
    ∃ x : Whole.Installation (contract r.target) e s (decl span ts [b]) pub, law r.target x :=
  Proofs.job e hr only ok auth

theorem job (e : Extension w v) (hr : w.rules = some r) (only : Governed r)
    (ok : Source.Written.Curried.readable w.frame v.frame s b) (auth : Authorized w v s (decl span ts [b]) pub) :
    ∃ x : Whole.Installation (contract r.target) e s (decl span ts [b]) pub, law r.target x :=
  Local.job e hr (.global only) ok auth

theorem multiple (only : Governed r) (a b : Source.Binding) (bs : List Source.Binding) :
    Source.Governed r (.value (.recursive ts (a :: b :: bs))) :=
  Proofs.multiple only a b bs

def reader (r : Elaboration.Rules) (only : Governed r) : Whole.InstallReader (law r.target) (some r) :=
  fun {w s d p} hr i => match d, i with
    | ⟨_, .value (.recursive _ [b])⟩, i =>
      if ok : Source.Written.Curried.readable w.frame i.world.frame s b then
        some ⟨job i.extension hr only ok i.justified⟩
      else none
    | ⟨_, .value (.recursive _ (a :: b :: bs))⟩, i =>
      if absent : ∀ n ∈ p.values, (i.world.frame.bodyAt (s.key n)).isNone then
        let src := Source.Written.Curried.several i.extension hr (multiple only a b bs)
          (by simp) absent i.justified
        some ⟨src.elim fun x hx => ⟨x.left, .inl ⟨x, rfl, hx⟩⟩⟩
      else none
    | _, _ => none

def standardReader {t} (p : Lem.Standard.Prepared t) :
    Whole.InstallReader (law t) (some ((Unfoldr.rules t).union p.rules rfl)) :=
  reader _ (standard_policy p)

def orderedReader (p : Lem.Standard.Prepared .hol) (arb : Library.Collections.Ordered.Arbitrary) :
    Whole.InstallReader (law .hol) (some ((Unfoldr.rules .hol).union (Library.Collections.Ordered.policy p arb) rfl)) :=
  reader _ (guarded_policy _ (ordered p arb))

end Silmaril.Logic.Lem.Recursion.Unfold.Written
