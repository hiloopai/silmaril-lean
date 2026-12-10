module

public import Silmaril.Logic.Lem.Numeric.Adapter.Defs

public section
namespace Silmaril.Logic.Lem.Numeric.Adapter.Proofs
open Elaboration (Namespace Frame World Key Scope components)
open Core (TypeModel)

private theorem canonical {ns : Namespace} {p x y : Key} (h : ns.Resolves p x)
    (g : ns.Resolves p y) : x = y := by
  induction h generalizing y with
  | value h => cases g <;> simp_all
  | child hv hm _ ih =>
    cases g with
    | value h => simp_all
    | child _ hm' k =>
      cases Option.some.inj (hm.symm.trans hm')
      exact ih k

variable {T : TypeModel} {w : Frame} {v : World} {s : Scope} {x : String}
  {rhs : Surface.Expr} {ns : Namespace} {path : Surface.Path} {sizes : List Nat}
  {args : List (Core.Ty 0)} {a : Core.Ty 0}

theorem atKey {D : Core.TypeModel} {k : Key} {f : Family v.frag}
    (u : Imported v ns path sizes args a) (hd : v.types = D)
    (key : ns.Resolves (components path) k) (found : v.familyAt k = some f) :
    InstanceValue (v.runtimeAt hd) f sizes args u.term := by
  obtain ⟨y, g, res, present, value⟩ := u.denotes
  rw [canonical res key] at present
  cases Option.some.inj (found.symm.trans present)
  cases hd
  exact value

theorem eval_import (h : Defines T w s x rhs v.frame) (key : ns.Resolves (components path) (s.key x))
    (u : Imported v ns path sizes args a) :
    ∃ (b : Body w s.visible rhs (s.familySpecs.lookup x)) (hd : w.types = Vector.types T)
      (hv : v.types = Vector.types T) (hs : b.sig.params.sizes.length = sizes.length)
      (ht : b.sig.params.types.length = args.length),
      letI := Vector.types T
      let ν := fun i => sizes.get (Fin.cast hs i)
      let τ := fun i => args.get (Fin.cast ht i)
      agreesWithSpec s x b.sig ∧ ∃ ok : Satisfies b.sig.scheme.ranges ν,
        a = (b.sig.scheme.body.erase ν).subst τ ∧
        HEq (u.term.value (v.runtimeAt hv) Fin.elim0)
          (b.checked.term.eval (w.runtimeAt hd) ν ok (fun i => (τ i).denote Fin.elim0) (fun i => i.elim0)) := by
  obtain ⟨_, _, _, b, hw, hv, agree, i, found⟩ := h
  obtain ⟨hs, ht, ok, eq, value⟩ := atKey u hv key found
  exact ⟨b, hw, hv, hs, ht, agree, ok, eq, value.trans (heq_of_eq (i.eval _ _ _))⟩

end Silmaril.Logic.Lem.Numeric.Adapter.Proofs
