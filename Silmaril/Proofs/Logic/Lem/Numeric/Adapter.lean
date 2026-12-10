module

public import Silmaril.Logic.Lem.Numeric.Adapter.Defs
public import Silmaril.Logic.Lem.Elaboration.Defs
import Silmaril.Logic.Lem.Elaboration.Thms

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

theorem later {T : Core.TypeModel} {s : Elaboration.Scope} {x : String} {rhs : Surface.Expr}
    {v u : Elaboration.World} (e : Elaboration.Extension v u) (h : Defines T w s x rhs v.frame) :
    Defines T w s x rhs u.frame := by
  obtain ⟨nc, fresh, unused, b, hw, hv, agrees, i, found⟩ := h
  exact ⟨nc, fresh, unused, b, hw, e.types_eq.trans hv, agrees, e.includes hv i, e.family found⟩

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

open Elaboration

variable {T : Core.TypeModel} {t : Surface.Target} {fs : List Surface.File}
    (dev : DevelopmentWith (rules t T) (Vector.types T) fs)
    {s : Scope} {sp : Surface.Span} {p : Publication}

private theorem binding_inv {a v : Frame} {ts b}
    (h : Declaration t T a s (.value (.plain ts b)) p v) :
    selected t ts = true ∧ ∃ x rhs, bindingRhs b = some (x, rhs) ∧
      p = {families := [x.val]} ∧ Defines T a s x.val rhs v := by
  cases h with
  | spec h => cases h
  | binding on form meaning => exact ⟨on, _, _, form, rfl, meaning⟩

private theorem spec_inv {a v : Frame} {n ascii ty sig}
    (h : Declaration t T a s (.spec n ascii ty) p v)
    (found : p.pendingFamily = some (n.val, ascii, sig)) : Source.SpecifiesIn s.visible ty sig := by
  cases h with
  | spec source => cases source; cases found; assumption

theorem linked_definition {ts b}
    (h : Job.install s ⟨sp, .value (.plain ts b)⟩ p ∈ dev.files.jobs) :
    InSources fs s.path (.value (.plain ts b)) ∧ selected t ts = true ∧
      ∃ x rhs, bindingRhs b = some (x, rhs) ∧ p = {families := [x.val]} ∧
        ∃ w, Defines T w s x.val rhs dev.world.frame := by
  obtain ⟨_, i, after, _⟩ := dev.installed h
  have hr := i.extension.rules_eq.symm.trans (after.rules_eq.symm.trans dev.files.extension.rules_eq)
  obtain ⟨on, x, body, form, pub, meaning⟩ := binding_inv (i.direct (r := rules t T) hr (fun _ a => a))
  exact ⟨(dev.install_origin h).1, on, x, body, form, pub, _, later after meaning⟩

theorem linked_spec {k ns ty} (h : dev.familySpec k = some (ns, ty)) :
    ∃ (sig : Source.Signature) (f : Family dev.world.frag), Source.SpecifiesIn ns ty sig ∧
      dev.world.familyAt k = some f ∧ sig.profile = f.profile := by
  obtain ⟨s, n, ascii, pub, span, sig, f, _, job, rfl, _, pending, found, eq⟩ := dev.familySpec_origin h
  obtain ⟨_, i, after, _⟩ := dev.installed job
  have hr := i.extension.rules_eq.symm.trans (after.rules_eq.symm.trans dev.files.extension.rules_eq)
  exact ⟨sig, f, spec_inv (i.direct (r := rules t T) hr (fun _ a => a)) pending, found, eq⟩

end Silmaril.Logic.Lem.Numeric.Adapter.Proofs
