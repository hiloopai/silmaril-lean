module

public import Silmaril.Logic.Lem.CrossTarget.Thms
public import Silmaril.Logic.Lem.CrossTarget.Collections.Defs
public import Silmaril.Logic.Lem.Library.Collections.Client.Thms

namespace Silmaril.Logic.Lem.CrossTarget.Proofs
open Core Elaboration Library.Collections

variable {ss : Sources} {manual : Bool} (d : Linked ss manual)

public theorem collection_binding {o} (both : d.uniformCollection o) :
    ∃ c : d.collectionFragment.Const o.profile.lower, c.key = o.slot.key := by
  have checked := both
  simp only [Linked.uniformCollection, Bool.and_eq_true] at checked
  obtain ⟨_, _, _, c, hc, _⟩ := Client.realized d.hol checked.1.2
  obtain ⟨_, _, _, z, hz, _⟩ := Client.realized d.isa checked.2
  exact ⟨⟨_, ⟨o, both, rfl⟩, c, z, hc, hz⟩, rfl⟩

open Indreln.Source.Adapter (Results)
private theorem catalogue {D E : TypeModel} (l : Carriers D) (r : Carriers E)
    {a : Option (Results D)} {b : Option (Results E)}
    (types : D = E) (codec : HEq a b) (o : Op) (un : o ≠ .mapUnion) (ord : o ≠ .ordered) :
    HEq (l.mathematical .hol a (Standard.partialChoices .hol (Standard.collectionDefaults D)) o)
      (r.mathematical .isabelle b (Standard.partialChoices .isabelle (Standard.collectionDefaults E)) o) := by
  cases types
  cases eq_of_heq codec
  cases o <;> first | rfl | contradiction

private theorem realized_eq {u v : World} {D E : TypeModel} {o : Op} {f : o.Value D} {g : o.Value E}
    (types : D = E) (supply : HEq (some f) (some g))
    (h : Realized o f u.frame) (i : Realized o g v.frame) (hu : u.types = D) (hv : v.types = D)
    {keys s} (x : Binding u v keys s) (k : o.slot.key = x.key) (δ : TyEnv s.arity) :
    u.runtimeAt hu s x.hol δ = v.runtimeAt hv s x.isa δ := by
  cases types
  cases Option.some.inj (eq_of_heq supply)
  obtain ⟨_, c, hc, hl⟩ := h
  obtain ⟨_, z, hz, il⟩ := i
  rcases x with ⟨id, _, x, y, hx, hy⟩
  cases k
  cases Option.some.inj (hx.symm.trans hc)
  cases Option.some.inj (hy.symm.trans hz)
  exact (hl δ).trans (il δ).symm

variable (ok : linkSources ss manual (profile := Standard.mathematical) = .ok d)
  (layouts : d.hol.prepared.layouts = d.isa.prepared.layouts)

public theorem collection_eq (s) (x : Binding (world d.hol) (world d.isa) d.collectionKeys s) (δ : TyEnv s.arity) :
    (world d.hol).runtimeAt d.hol.development.files.extension.types_eq s x.hol δ =
    (world d.isa).runtimeAt ((d.types_eq ok layouts).symm.trans d.hol.development.files.extension.types_eq) s x.isa δ := by
  obtain ⟨o, good, k⟩ := x.allowed
  simp only [Linked.uniformCollection, Bool.and_eq_true, bne_iff_ne] at good
  obtain ⟨⟨⟨un, ord⟩, h⟩, i⟩ := good
  obtain ⟨f, hf, rf⟩ := Client.realized d.hol h
  obtain ⟨g, hg, rg⟩ := Client.realized d.isa i
  obtain ⟨types, codec⟩ := d.preparation ok layouts
  have p := (Standard.prepare_profile (Standard.linkSources_prepared (runs ok).1)).1
  have q := (Standard.prepare_profile (Standard.linkSources_prepared (runs ok).2)).1
  have eq : HEq (some f) (some g) := by
    rw [← hf, ← hg, d.hol.prepared.collections_eq p, d.isa.prepared.collections_eq q]
    exact catalogue _ _ types codec o un ord
  exact realized_eq types eq rf rg _ _ x k δ

end Silmaril.Logic.Lem.CrossTarget.Proofs
