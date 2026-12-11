module

public import Silmaril.Logic.Lem.Numeric.Adapter.Defs
public import Silmaril.Logic.Lem.Elaboration.Defs
import Silmaril.Logic.Lem.Elaboration.Thms
import Silmaril.Logic.Lem.Resolution.Thms

public section
namespace Silmaril.Logic.Lem.Numeric.Adapter.Proofs
open Elaboration (Namespace Frame World Key Scope components)
open Core (TypeModel)

variable {T : TypeModel} {w : Frame} {v : World} {s : Scope} {x : String}
  {rhs : Surface.Expr} {ns : Namespace} {path : Surface.Path} {sizes : List Nat}
  {args : List (Core.Ty 0)} {a : Core.Ty 0}

private theorem vector_key {w : Elaboration.World} {ns ps ls Γ T r sp x xs hint δ go u} (o : Operations T w r)
    (h : o.hookKeys ns ps go ls Γ δ ⟨sp, .vector (x :: xs)⟩ hint = some (.ok u)) :
    ∃ k : TupleShape.Key u.1, Group w ns ps ls Γ δ (.vector (x :: xs)) k.val := by
  simp only [Operations.hookKeys, Option.map_eq_some_iff, ↓reduceIte] at h
  obtain ⟨_ | v, _, eq⟩ := h <;> simp only [Except.bind] at eq
  · cases eq
  · split at eq <;> cases eq
    obtain ⟨k, _⟩ := Option.isSome_iff_exists.mp ‹_ = true›
    exact ⟨k.val, k.property⟩

/-- An ambiguous nonempty literal has one valid element key at every
position, including when the vector is never consumed by a family. -/
theorem vector_agreement {w : Elaboration.World} {ns ps ls Γ T r sp x xs hint δ go u} (o : Operations T w r)
    (h : o.hookKeys ns ps go ls Γ δ ⟨sp, .vector (x :: xs)⟩ hint = some (.ok u))
    (amb : ¬ TupleShape.clear u.1) :
    ∃ k, TupleShape.Valid k ∧ u.1 = Vector.vec (TupleShape.lower k) (x :: xs).length ∧
      ∀ i, Group w ns ps ls Γ δ ((x :: xs).get i).val k := by
  obtain ⟨⟨k, valid, eq⟩, seen⟩ := vector_key o h
  cases seen with
  | clear hc => exact (amb (eq ▸ (TupleShape.ordinary (TupleShape.clear_ordinary hc)).2.symm ▸ hc)).elim
  | vector _ hz =>
    have name : vectorHead.name ≠ "#tuple" := by decide
    exact ⟨_, (TupleShape.valid_named name _ _).mp valid 0,
      eq.symm.trans (TupleShape.lower_named name _ _), hz⟩

theorem atKey {D : Core.TypeModel} {k : Key} {f : Family v.frag}
    (u : Imported v ns path sizes args a) (hd : v.types = D)
    (key : ns.Resolves (components path) k) (found : v.familyAt k = some f) :
    InstanceValue (v.runtimeAt hd) f sizes args u.term := by
  obtain ⟨y, g, res, present, value⟩ := u.denotes
  rw [res.unique key] at present
  cases Option.some.inj (found.symm.trans present)
  cases hd
  exact value

theorem later {T : Core.TypeModel} {s : Elaboration.Scope} {x : String} {rhs : Surface.Expr}
    {v u : Elaboration.World} (e : Elaboration.Extension v u) (h : Defines T w s x rhs v.frame) :
    Defines T w s x rhs u.frame := by
  obtain ⟨nc, fresh, unused, b, hw, hv, agrees, ⟨old, kept⟩, i, found⟩ := h
  exact ⟨nc, fresh, unused, b, hw, e.types_eq.trans hv, agrees,
    ⟨e.includes hv old, fun k f h => e.family (kept k f h)⟩, e.includes hv i, e.family found⟩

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
          (b.term.eval (w.runtimeAt hd) ν ok (fun i => (τ i).denote Fin.elim0) (fun i => i.elim0)) := by
  obtain ⟨_, _, _, b, hw, hv, agree, _, i, found⟩ := h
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

section Imports

variable {r : Rules} {k : Key} {p : Surface.Path} {ns : Namespace}
    {sizes : List Nat} {args : List (Core.Ty 0)} {a : Core.Ty 0}
    {t : Surface.Target} {T D : TypeModel} {fs : List Surface.File}
    (inc : (rules t T).Included r) (b : DevelopmentWith r D fs)

private theorem explicit_complete {w : World} {f : Family w.frag} (c : Calls w r)
    (key : ns.Resolves (components p) k) (found : w.familyAt k = some f)
    (h : InstanceType f.profile sizes args a) :
    ∃ u, c.explicit ns p sizes args a = .ok u := by
  obtain ⟨hs, ht, ok, eq⟩ := h
  simp only [Family.profile] at hs ht ok eq
  unfold Calls.explicit
  rw [key.resolve]
  simp only [bind, Except.bind]
  split
  · rename_i missing
    cases found.symm.trans missing
  · rename_i f' found'
    cases Option.some.inj (found.symm.trans found')
    simp only [dite_eq_left hs, dite_eq_left ht, dite_eq_left ok]
    split
    · exact ⟨_, rfl⟩
    · rename_i hn
      exact (hn eq.symm).elim

theorem specialize_iff (p : Surface.Path) (sizes : List Nat) (args : List (Core.Ty 0)) (a : Core.Ty 0) :
    (∃ u, specialize inc b p sizes args a = .ok u) ↔
      ∃ k f, (publicNames b.exports).Resolves (components p) k ∧ b.world.familyAt k = some f ∧
        InstanceType f.profile sizes args a := by
  constructor
  · rintro ⟨u, _⟩
    obtain ⟨k, f, hk, hf, hs, ht, ok, eq, _⟩ := u.denotes
    exact ⟨k, f, hk, hf, hs, ht, ok, eq⟩
  · rintro ⟨k, f, hk, hf, fits⟩
    exact explicit_complete _ hk hf fits

theorem specialize_at {f : Family b.world.frag} (key : (publicNames b.exports).Resolves (components p) k)
    (found : b.world.familyAt k = some f) :
    (∃ u, specialize inc b p sizes args a = .ok u) ↔ InstanceType f.profile sizes args a := by
  constructor
  · rintro ⟨u, _⟩
    obtain ⟨hs, ht, ok, eq, _⟩ := atKey u rfl key found
    exact ⟨hs, ht, ok, eq⟩
  · exact explicit_complete _ key found

theorem specialize_after {w : World} (e : Extension w b.world) {q : Surface.Path}
    (u : Imported w ns q sizes args a)
    (before : ns.Resolves (components q) k) (after : (publicNames b.exports).Resolves (components p) k) :
    ∃ z, specialize inc b p sizes args a = .ok z ∧
      @Core.Term.value _ w.types _ _ (b.world.runtimeAt e.types_eq) z.term Fin.elim0 =
        @Core.Term.value _ w.types _ _ w.runtime u.term Fin.elim0 := by
  obtain ⟨_, f, res, found, hs, ht, ok, eq, value⟩ := u.denotes
  rw [res.unique before] at found
  have next := e.family found
  obtain ⟨z, got⟩ := (specialize_at inc b after next).2 ⟨hs, ht, ok, eq⟩
  obtain ⟨_, _, _, _, vz⟩ := atKey z e.types_eq after next
  exact ⟨z, got, eq_of_heq (vz.trans ((heq_of_eq (e.family_eval f _ ok _)).trans value.symm))⟩

end Imports

end Silmaril.Logic.Lem.Numeric.Adapter.Proofs
