module

public import Silmaril.Logic.Lem.CrossTarget.Thms
public import Silmaril.Logic.Lem.CrossTarget.Collections.Defs
public import Silmaril.Logic.Lem.Library.Collections.Client.Thms

import Silmaril.Proofs.Logic.Lem.CrossTarget.Collections

/-! # Agreement of the jointly installed mathematical collection operations -/

public section
namespace Silmaril.Logic.Lem.CrossTarget
open Core Elaboration Library.Collections

variable {ss : Sources} {manual : Bool} (d : Linked ss manual)

/-- Every admitted key contributes a genuine common symbol. -/
theorem Linked.collection_binding {o} (both : d.uniformCollection o) :
    ∃ c : d.collectionFragment.Const o.profile.lower, c.key = o.slot.key :=
  Proofs.collection_binding d both

/-- The same mathematical defaults give the same operation even
when the two links use different supplements. -/
theorem collections_same (p : Standard.Prepared .hol) (q : Standard.Prepared .isabelle)
    (types : p.types = q.types) (codec : HEq p.results? q.results?)
    (hp : p.collections? = some (Standard.fullCollections .hol))
    (hq : q.collections? = some (Standard.fullCollections .isabelle))
    (o : Op) (un : o ≠ .mapUnion) (ord : o ≠ .ordered) :
    HEq (p.collections o) (q.collections o) := by
  rw [p.collections_eq hp, q.collections_eq hq]
  exact Proofs.catalogue _ _ types codec o un ord

variable (ok : linkSources ss manual (profile := Standard.mathematical) = .ok d)
  (layouts : d.hol.prepared.layouts = d.isa.prepared.layouts)

/-- Equality at every type assignment of the *installed* symbols, including
the complete curried dictionary prefix. No premise about their values. -/
theorem Linked.collection_eq (s) (x : Binding (world d.hol) (world d.isa) d.collectionKeys s) (δ : TyEnv s.arity) :
    (world d.hol).runtimeAt d.hol.development.files.extension.types_eq s x.hol δ =
    (world d.isa).runtimeAt ((d.types_eq ok layouts).symm.trans d.hol.development.files.extension.types_eq) s x.isa δ :=
  Proofs.collection_eq d ok layouts s x δ

include ok layouts in
/-- Arbitrary sentences built over these keys can use both designated
target institutions. This excludes nonuniform printers and absent symbols. -/
theorem Linked.entails_collections (ps : Set (Sentence d.collectionFragment))
    (q : Sentence d.collectionFragment) (V : HOL4.FromLem.Family.Supply) :
    ((Development.hol4 V).I.obj d.hol.signature).Entails
      (HOL4.FromLem.Family.sentence V '' (Sentence.map toHOL '' ps)) (HOL4.FromLem.Family.sentence V (q.map toHOL)) ↔
    (Development.isabelle.I.obj d.isa.signature).Entails
      (ToIsabelle.translate '' (Sentence.map toIsa '' ps)) (ToIsabelle.translate (q.map toIsa)) :=
  d.entails_agree _ _ toHOL toIsa (d.collection_eq ok layouts) ps q V

end Silmaril.Logic.Lem.CrossTarget
