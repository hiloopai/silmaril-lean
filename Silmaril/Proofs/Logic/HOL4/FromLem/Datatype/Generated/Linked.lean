module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Generated.Linked.Defs
public import Silmaril.Logic.HOL4.FromLem.Datatype.Linked
import Mathlib.Data.List.Nodup
import Silmaril.Logic.Lem.Datatype.Operators.Transport

public section

namespace Silmaril.Proofs.Logic.HOL4.FromLem.Datatype.Generated

open Silmaril.Logic Silmaril.Logic.HOL4 Silmaril.Logic.HOL4.FromLem
open Silmaril.Logic.HOL4.FromLem.Datatype Silmaril.Logic.HOL4.FromLem.Datatype.Generated
open Lem
open Lem.Datatype (Group Header Sizes)
open Lem.Datatype.Adapter (anchor Schema)
open Lem.Standard.Variant (Exported)

variable {O : TypeOps} {B : Library O} {S : Signature O} {p : Mapping.Plan}
  {H : Header} {G : Group H} {ν : Sizes H.lengths} {thy us old}

private theorem resolved {k} {id : G.ConstructorId} (found : G.constructor? k = some id) :
    ∃ x, (G.body id.1).constructorName id.2 = some x ∧ k = H.modulePath ++ [x] := by
  obtain ⟨i, _, row⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨c, _, selected⟩ := List.exists_of_findSome?_eq_some row
  replace selected := Option.bind_eq_some_iff.mp selected
  obtain ⟨x, hx, eq⟩ := selected
  split at eq
  · cases Option.some.inj eq; exact ⟨x, hx, by symm; assumption⟩
  · cases eq

private theorem declared {rs : List Mapping.Route} (ok : (declare G ν B S rs).isSome) :
    ∀ r ∈ rs, (G.constructor? r.source).isSome := by
  induction rs generalizing S with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp ok
    replace hz := Option.bind_eq_some_iff.mp hz
    obtain ⟨⟨i, c⟩, hk, hh⟩ := hz
    obtain ⟨f, _, h⟩ := Option.bind_eq_some_iff.mp hh
    split at h
    · obtain ⟨x, hx, _⟩ := Option.bind_eq_some_iff.mp h
      intro r hr
      rcases List.mem_cons.mp hr with rfl | mem
      · exact Option.isSome_iff_exists.mpr ⟨_, hk⟩
      · exact ih (Option.isSome_iff_exists.mpr ⟨_, hx⟩) r mem
    · cases h

theorem covers (g : Introduction G ν B thy us old p S) {r : Mapping.Route} (mem : r ∈ p.val) :
    ∃ i c x, (g.bindings i c).route = r ∧
      (G.body i).constructorName c = some x ∧ r.source = H.modulePath ++ [x] := by
  obtain ⟨⟨i, c⟩, h⟩ := Option.isSome_iff_exists.mp
    (declared (Option.isSome_iff_exists.mpr ⟨_, g.built⟩) r mem)
  obtain ⟨x, hx, eq⟩ := resolved h
  let b := g.bindings i c
  obtain ⟨y, hy, eq'⟩ := resolved b.resolved
  cases Option.some.inj (hy.symm.trans hx)
  exact ⟨i, c, x, List.inj_on_of_nodup_map p.property.1 b.listed mem (eq'.trans eq.symm), hx, eq⟩

variable {w : Elaboration.World} {k : Schema} (E : Exported w k)
  (size : k.header.lengths = 0)
  (g : Introduction k.group anchor B thy us old p S)

theorem origin {ss : Elaboration.Sources} {d : Lem.Standard.Linked .hol ss}
    (q : Published d k B thy old p S) :
    ∃ ds, Elaboration.InSources d.source.inputs k.header.modulePath (.types ds) ∧
      (Lem.Datatype.Source.inductives ds).map (·.name.val) = k.header.names ∧
      Lem.Datatype.Adapter.Declared d.prepared.groups d.development.world k.header.modulePath ds := by
  obtain ⟨a, h⟩ := Option.isSome_iff_exists.mp q.source
  obtain ⟨job, _, found⟩ := List.exists_of_findSome?_eq_some h
  split at found
  · rename_i scope span ds pub m _
    split at found
    · rename_i e
      have same : ds = a.val := congrArg Subtype.val (Option.some.inj found)
      exact ⟨ds, e.1 ▸ (d.development.install_origin m).1, e.2.1, same.symm ▸ a.property.1⟩
    · cases found
  · cases found

include size in
theorem mapped (N : Model g.target)
    (a : Agrees g.bindings.link
      (@Core.Model.reduct w.types _ _ (includeCtors k.group anchor) E.layout.model) N) :
    letI := w.types
    Agrees (Mapping.link p w B g.target) (w.runtime.reduct (Mapping.forget p w B g.target)) N := by
  let _ := w.types
  intro s u σ
  obtain ⟨i, c, x, r, hx, src⟩ := covers g u.listed
  have h := E.exports i c x hx
  simp only [Lem.Datatype.Adapter.Exports, size, ↓reduceIte] at h
  obtain ⟨z, hz, _⟩ := show Lem.Datatype.Adapter.Exposes _ _ _ _ _ from h
  have eq := congrArg Sigma.fst (Option.some.inj ((u.resolved.symm.trans (congrArg w.lookup src)).trans hz))
  change s = ctorScheme k.group anchor i c at eq
  subst s
  exact linked_at (.id w) h
    g.bindings ((congrArg Mapping.Route.source r).trans src) N σ Core.Ty.param
    (a _ (.mk i c) σ) u (congrArg Mapping.Route.target r.symm)

include size in
theorem implements (N : Model g.target)
    (a : letI := w.types
      Agrees (Mapping.link p w B g.target) (w.runtime.reduct (Mapping.forget p w B g.target)) N) :
    ∀ σ, Implements g.bindings E.layout N σ := by
  let _ := w.types
  intro σ i c
  let b := g.bindings i c
  obtain ⟨x, hx, name⟩ := resolved b.resolved
  have h := E.exports i c x hx
  simp only [Lem.Datatype.Adapter.Exports, size, ↓reduceIte] at h
  obtain ⟨z, hz, law⟩ := show Lem.Datatype.Adapter.Exposes _ _ _ _ _ from h
  let u : Mapping.Visible p w B g.target (ctorScheme k.group anchor i c) :=
    ⟨z, b.route, b.listed, name.symm ▸ hz, b.covers, b.declared⟩
  refine (a _ u σ).trans (heq_of_eq ?_)
  apply (Lem.Datatype.uncurried (params N.families σ) _ _).injective
  exact funext fun xs => (law _ xs).trans (E.layout.ctor_eq anchor i c _ xs).symm

end Silmaril.Proofs.Logic.HOL4.FromLem.Datatype.Generated
