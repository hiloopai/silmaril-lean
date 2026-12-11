module

public import Silmaril.Logic.Lem.Standard.Denotation.Whole.Defs
public import Silmaril.Logic.Lem.Library.Lists.Unfoldr.Adapter
import Silmaril.Proofs.Logic.Lem.Standard.Keys
import Silmaril.Proofs.Logic.Lem.Standard.Denotation.Whole.Policies
import Silmaril.Proofs.Logic.Lem.Standard.Denotation.Whole.Sites
import Silmaril.Proofs.Logic.Lem.Standard.Denotation.Admission
import Silmaril.Proofs.Logic.Lem.Standard.Denotation.Source

namespace Silmaril.Logic.Lem.Standard.Denotation.Whole.Proofs
open Core Elaboration CrossTarget.Scheduled Library.Structural
open Reconstruction.Whole (Covered)

variable {w v z : World} {f : Extension w v} {s : Scope} {d : Surface.Decl} {p : Publication}
  {g : Datatype.Adapter.Prepared} {P : Development.InstallPolicy}

public theorem unfoldr (r : Rules) :
    PreservesDescription r ((Library.Lists.Unfoldr.rules r.target).union r rfl) := by
  intro w s l x ty v path
  dsimp only
  rintro ((h | direct) | ⟨cs, no | std⟩)
  · cases h.2.1
  · exact .inl direct
  · exact no.elim
  · exact .inr ⟨cs, std⟩

public theorem collections {D : TypeModel} (lib : Library.Collections.Supply D) (r : Rules) :
    PreservesDescription r ((Library.Collections.rules lib r.target).union r rfl) := by
  intro w s l x ty v path
  dsimp only
  rintro ((coll | direct) | ⟨cs, no | std⟩)
  · change Library.Collections.Declaration lib r.target w s _ _ v at coll
    generalize Description.publication = pub at coll
    cases coll with
    | op _ _ _ o _ _ h _ _ =>
      cases h with
      | spec _ _ key _ _ _ _ =>
        have bad := (Standard.Proofs.areaAt key).trans (Standard.Proofs.collectionArea o)
        rw [path] at bad
        cases bad
  · exact .inl direct
  · exact no.elim
  · exact .inr ⟨cs, std⟩

public theorem description_law (ref : ReferenceAt P Description.key)
    (x : Reconstruction.Whole.Installation (description g) f s d p) : inputLaw P (descriptionMeaning g) x := by
  obtain ⟨_, _, free, opaqueKey, old, layout, h, c, key, rule⟩ := x.authorized
  apply (input_iff x _).mpr
  intro C N hn
  obtain ⟨types, value⟩ := opaque_value ref f C free key opaqueKey N hn
  cases N with
  | mk T terms =>
    cases types
    exact ⟨old, layout, h, c, key, (eq_of_heq value).trans rule⟩

public theorem wrapper_law (x : Reconstruction.Whole.Installation wrappers f s d p) :
    inputLaw P wrapperMeaning x := by
  apply (input_iff x _).mpr
  intro C N hn b
  let _ := N.types
  have h := template P f C b.old b.found b.op.body b.imports b.syntaxEq hn _ rfl
  erw [Denotation.Proofs.body_slot] at h
  exact ⟨h, by rw [h]; rfl⟩

private theorem erase_slot (e : Library.Adapter.Symbol) :
    ∃ args, e.body.erase = .global ⟨_, catalogueSlot e, args⟩ := by
  cases e with
  | failwith => exact ⟨Ty.param, rfl⟩
  | boolean o => cases o <;> exact ⟨Fin.elim0, rfl⟩
  | scalar e =>
    refine ⟨Fin.elim0, ?_⟩
    change (e.term.map Hom.left).erase = _
    erw [Term.erase_map, Library.Scalar.External.term, Ref.erase_term]
    rfl

public theorem slot_iff (x : Wrapper f s d p) (other : Hom Library.Adapter.fragment w.frag) :
    Stored v x.op.key (s := x.op.scheme) (x.op.body.map (other.comp f.hom)) ↔
      x.imports _ (catalogueSlot x.op) = other _ (catalogueSlot x.op) := by
  obtain ⟨args, body⟩ := erase_slot x.op
  constructor
  · intro saved
    have h := congrArg Term.erase (Denotation.Proofs.unique_term x.syntaxEq saved)
    rw [Term.erase_map, Term.erase_map, body] at h
    exact f.injective _ (eq_of_heq (Ref.mk.inj (Linked.global.inj h)).2.1)
  · intro h
    have eq : x.op.body.map (x.imports.comp f.hom) = x.op.body.map (other.comp f.hom) := by
      apply Term.erase_injective
      rw [Term.erase_map, Term.erase_map, body]
      simp only [Linked.map, Ref.map, Hom.comp, h]
    exact eq ▸ x.syntaxEq

variable {t reg fs} {b : Build t reg w fs}

public theorem wrapper_linked {target : Surface.Target} (p : Prepared target) {r}
    (inc : Component p.rules r p.types) (hr : w.rules = some r) (hd : w.types = p.types)
    (a : Site b.world) (job : a ∈ sites b.files)
    (x : Wrapper a.install.extension a.scope a.decl a.pub)
    (chosen : letI := Library.Scalar.types p.types
      x.imports = (libraryHereWith p inc (a.through.rules_eq.symm.trans (b.files.extension.rules_eq.trans hr))
        (a.through.types_eq.symm.trans (b.files.extension.types_eq.trans hd))).hom)
    C (N : (Development.linked b P C).Model) :
    letI := Library.Scalar.types p.types
    let c := a.suffix.hom _ x.sym
    let slot := (libraryHereWith p inc hr hd).hom _ (catalogueSlot x.op)
    b.world.lookup x.op.key = some ⟨x.op.scheme, c⟩ ∧
      N.val.terms _ c = (N.val.reduct b.files.extension.hom).terms _ slot := by
  obtain ⟨pre, cut⟩ := site_cut b job
  have law := (site_iff wrapperMeaning cut C x.installation).mpr
    (fun I h _ => wrapper_law x.installation I h.2) N.val N.property
  let _ := Library.Scalar.types p.types
  have eq := (law x).1
  rw [chosen, libraryHereWith_along p inc hr hd pre] at eq
  exact ⟨a.suffix.lookup x.found, by rw [cut.hom]; exact eq⟩

private theorem local_key (a : Site z) {k : Key} (pub : k ∈ a.pub.values.map a.scope.key)
    {sc : Scheme} {c : z.frag.Const sc} (found : z.lookup k = some ⟨sc, c⟩) :
    a.before.lookup k = none ∧ ∃ x : a.after.frag.Const sc,
      a.after.lookup k = some ⟨sc, x⟩ ∧ a.suffix.hom _ x = c := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp pub
  have h := a.provided
  simp only [Publication.provided, Bool.and_eq_true] at h
  have hv := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h.1.1 j hj)
  refine ⟨Option.isNone_iff_eq_none.mp hv.1, ?_⟩
  cases eq : a.after.lookup (a.scope.key j) with
  | none => rw [eq] at hv; cases hv.2
  | some x =>
    obtain ⟨_, y⟩ := x
    cases Option.some.inj ((a.suffix.lookup eq).symm.trans found)
    exact ⟨y, rfl, rfl⟩

public theorem description_covered (a : Site z) (spec : Description.Specifies a.scope a.decl.val)
    (scope : a.scope.path = ["Function_extra"]) (pub : a.pub = Description.publication)
    (atPlan : Description.AtPlan g z.frame) (opaqueKey : z.bodyAt Description.key = none) :
    Covered (description g) a.install.extension a.scope a.decl a.pub := by
  obtain ⟨old, layout, h, c, key, value⟩ := atPlan
  have published : Description.key ∈ a.pub.values.map a.scope.key := by
    rw [pub]; simp [Description.publication, Scope.key, scope, Description.key]
  obtain ⟨free, x, hx, eq⟩ := local_key a published key
  have noBody : a.after.bodyAt Description.key = none := by
    cases hb : a.after.bodyAt Description.key with
    | none => rfl
    | some b =>
      obtain ⟨_, after, _⟩ := a.suffix.body b hb
      cases opaqueKey.symm.trans after
  have here : Description.RealizedAt a.after.frame old := by
    have transport {D T : TypeModel} (e : D = T) (lay : (Maybe.group old).Realizes D)
        (m : @Model D z.frag) (hm : m _ c = Description.meaning lay) :
        (e ▸ m : @Model T z.frag) _ c = Description.meaning (e ▸ lay) := by cases e; exact hm
    have hv := transport a.suffix.types_eq h z.runtime value
    rw [← eq] at hv
    have same := congrFun (congrFun a.suffix.runtime_reduct _) x
    exact ⟨_, x, hx, same.symm.trans hv⟩
  have out : (Reconstruction.Whole.operands a.decl.val).length = 0 := by
    generalize a.decl.val = b at spec ⊢
    cases spec; rfl
  exact ⟨fun i => (Fin.cast out i).elim0, ⟨spec, pub, free, noBody, old, layout, here⟩,
    fun i => (Fin.cast out i).elim0⟩

private theorem reflect_body {k : Key} {sc : Scheme} {y : w.frag.Const sc} {u : Body w.frag sc}
    (found : w.lookup k = some ⟨sc, y⟩) (saved : Stored v k (s := sc) (u.map f.hom)) : Stored w k u := by
  cases h : w.bodyAt k with
  | none =>
    obtain ⟨_, someBody, _⟩ := saved
    cases (Denotation.Proofs.opaque_key f found h).symm.trans someBody
  | some b =>
    obtain ⟨_, c, hc, t, _⟩ := b
    cases Option.some.inj (hc.symm.trans found)
    have old : Stored w k (s := sc) t := ⟨_, h, rfl⟩
    have eq := Denotation.Proofs.unique_term (old.map f) saved
    exact Term.map_injective f.hom f.injective eq ▸ old

public theorem wrapper_covered {t ss k} {d : CrossTarget.Spine t ss} (b : Catalogue d k)
    (pub : b.site.pub = b.op.publication) :
    Covered wrappers b.site.install.extension b.site.scope b.site.decl b.site.pub := by
  obtain ⟨l, cut⟩ := site_cut d.development b.job
  obtain ⟨free, y, hy, _⟩ := local_key b.site b.published b.found
  let slots := b.incoming.comp l.hom
  let u := b.op.body.map (slots.comp b.site.install.extension.hom)
  have saved : Stored b.site.after k (s := b.op.scheme) u := by
    apply reflect_body (f := b.site.suffix) hy
    have h := b.saved
    rw [cut.hom] at h
    erw [← Term.map_comp]
    exact h
  have wrap : Wrapper b.site.install.extension b.site.scope b.site.decl b.site.pub :=
    ⟨b.op, b.spec, pub, b.key.symm ▸ free, slots, y, b.key.symm ▸ hy, b.key.symm ▸ saved⟩
  exact (Reconstruction.Whole.covered_iff _).mpr ⟨wrap.installation⟩

end Silmaril.Logic.Lem.Standard.Denotation.Whole.Proofs
