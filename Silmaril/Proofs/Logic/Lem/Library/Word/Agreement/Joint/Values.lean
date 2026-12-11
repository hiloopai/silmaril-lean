module

public import Silmaril.Logic.Lem.Library.Word.Agreement.Joint.Defs
public import Silmaril.Logic.Lem.Library.Word.Agreement.Thms
public import Silmaril.Logic.Lem.Library.Word.Configuration.Standard
public import Silmaril.Logic.Lem.CrossTarget.Thms

public section
namespace Silmaril.Logic.Lem.Library.Word.Agreement.Proofs
open Core CrossTarget Elaboration

variable {ss : Sources} {manual : Bool} {t : Surface.Target} {e : Symbol}

theorem realized {d : Standard.Linked t ss} (h : supplied d e) :
    e.Realized d.prepared.backend (Standard.wordProfile d.prepared.size) d.prepared.types (world d).frame := by
  obtain ⟨j, hj, hs⟩ := List.any_eq_true.mp h
  unfold declares at hs
  split at hs
  · obtain ⟨rfl, key⟩ := of_decide_eq_true hs
    exact (d.word hj key).2
  · cases hs

variable (d : Linked ss manual)

theorem binding (he : portable d e) : ∃ x : (fragment d).Const e.scheme, x.key = e.key := by
  obtain ⟨_, c, l, _⟩ := realized he.1
  obtain ⟨_, z, r, _⟩ := realized he.2.1
  exact ⟨⟨e.key, ⟨e, he, rfl⟩, c, z, l, r⟩, rfl⟩

private theorem across {u : World} {D E : TypeModel}
    (h : u.types = D) (g : u.types = E) {s} (c : u.frag.Const s) (δ : TyEnv s.arity) :
    HEq (u.runtimeAt h s c δ) (u.runtimeAt g s c δ) := by cases h; cases g; rfl

private theorem primitive {l r : Backend} {D E : TypeModel} {P Q : Profile}
    (hl : l.target = .hol) (hr : r.target = .isabelle) (same : P = Q)
    (δ : TyEnv e.scheme.arity) (bound : e.FieldBound P δ) :
    HEq (e.meaning l P D δ) (e.meaning r Q E δ) := by
  cases same
  cases l <;> cases r <;> cases hl <;> cases hr
  exact (e.agree_iff _ _ _ _ _).mpr bound

theorem value (hol : Standard.Linked .hol ss) (isa : Standard.Linked .isabelle ss)
    {D : TypeModel} (hu : (world hol).types = D) (hv : (world isa).types = D)
    (size : hol.prepared.size = isa.prepared.size)
    (s) (x : Binding (world hol) (world isa) (keysOf hol isa) s) (δ : TyEnv s.arity) :
    (world hol).runtimeAt hu s x.hol δ = (world isa).runtimeAt hv s x.isa δ := by
  rcases x with ⟨_, ⟨e, ⟨h,i,bound⟩,rfl⟩, _, _, l, r⟩
  obtain ⟨a,c,lh,cv⟩ := realized h
  obtain ⟨b,z,ri,zv⟩ := realized i
  cases Option.some.inj (l.symm.trans lh)
  cases Option.some.inj (r.symm.trans ri)
  have k := primitive (D := hol.prepared.types) (E := isa.prepared.types)
    hol.prepared.selected isa.prepared.selected (congrArg Standard.wordProfile size) δ (bound δ)
  rw [← cv, ← zv] at k
  exact eq_of_heq ((across hu a _ _).trans (k.trans (across b hv _ _)))

theorem size_eq {full? profile} (ok : linkSources ss manual full? profile = .ok d)
    (words : (profile .hol).words? = (profile .isabelle).words?) :
    d.hol.prepared.size = d.isa.prepared.size := by
  obtain ⟨h,i⟩ := runs ok
  rw [Configuration.prepare_selection (Standard.linkSources_prepared h),
    Configuration.prepare_selection (Standard.linkSources_prepared i), d.inputs_eq, words]

end Silmaril.Logic.Lem.Library.Word.Agreement.Proofs
