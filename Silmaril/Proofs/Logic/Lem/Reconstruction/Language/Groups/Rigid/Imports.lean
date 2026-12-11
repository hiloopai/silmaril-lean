module

public import Silmaril.Logic.Lem.Reconstruction.Language.Meaning

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Groups.Relations.Rigid.Proofs
open Core Elaboration
open Numeric.Class (signatures)
variable {t : Surface.Target} {g u : Store} {s : Scope} {k : Key} {q : Numeric.Class.Qualified}

abbrev Registered (k : Key) (q : Numeric.Class.Qualified) (g : Store) :=
  k ∈ g.rigidModes ∧ (signatures g.numeric).lookup k = some q

private theorem apart (old : Registered k q g) {x} (fresh : g.Vacant x) : k ≠ x := by
  rintro rfl
  exact Option.some_ne_none _ (old.2.symm.trans fresh.2.2.2)

private theorem prepend (old : Registered k q g) {xs : List Numeric.Class.Note}
    (free : ∀ row ∈ signatures xs, k ≠ row.1) :
    (signatures (xs ++ g.numeric)).lookup k = some q := by
  have miss := List.lookup_eq_none_iff.mpr (fun row hr => bne_iff_ne.mpr (free row hr))
  rw [show signatures (xs ++ g.numeric) = signatures xs ++ signatures g.numeric from List.filterMap_append,
    List.lookup_append, miss]
  exact old.2

private theorem one (old : Registered k q g) {x a} (fresh : g.Vacant x) :
    Registered k q (Qualified.record g (.signature x a)) :=
  ⟨old.1, prepend old (xs := [.signature x a]) (by simpa [signatures] using apart old fresh)⟩

private theorem many {α} (old : Registered k q g) (xs : List α) (key : α → Key)
    (spec : α → Numeric.Class.Qualified) (ne : ∀ x ∈ xs, k ≠ key x) :
    (signatures ((xs.map fun x => .signature (key x) (spec x)) ++ g.numeric)).lookup k = some q := by
  apply prepend old
  intro p hp
  obtain ⟨_, hm, e⟩ := List.mem_filterMap.mp hp
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  cases Option.some.inj e
  exact ne _ hx

private theorem members {ps n} (old : Registered k q g) (a : Members ps n) (name : Fin n → String)
    (fresh : ∀ i, g.Vacant (s.key (name i))) : Registered k q (a.publish g s name) := by
  cases a with
  | plain | qualified => exact old
  | sized a =>
    refine ⟨old.1, prepend old ?_⟩
    intro p hp
    obtain ⟨_, hm, e⟩ := List.mem_filterMap.mp hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
    cases Option.some.inj e
    exact apart old (fresh _)

private theorem ctor {ds : List Surface.TypeDef} (d : Surface.TypeDef) (hd : d ∈ ds)
    (p) (hp : p ∈ Datatypes.ctors d) : p.1.val ∈ Datatype.Adapter.constructorNames ds := by
  refine List.mem_flatMap.mpr ⟨d, hd, ?_⟩
  unfold Datatypes.ctors Datatype.Adapter.Member.entries at hp
  cases e : d.body <;> simp [e] at hp ⊢
  exact List.mem_map.mpr ⟨p, hp, rfl⟩

private theorem datatype (old : Registered k q g) {ds} (a : Datatypes.Group g s ds) :
    Registered k q a.publish := by
  unfold Datatypes.Group.publish
  rw [List.partition_eq_filter_filter]
  refine ⟨old.1, many old _ Prod.fst Prod.snd ?_⟩
  intro x hx
  obtain ⟨d, _, found⟩ := List.mem_flatMap.mp (List.mem_filter.mp hx).1
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp found
  exact apart old (a.fresh _ (ctor d.val d.property _ (List.get_mem _ i)))

private theorem header {d pub plan} (old : Registered k q g) (h : Header t g s d pub u plan) :
    Registered k q u := by
  cases h with
  | input => exact old
  | types a => exact datatype old a
  | groups h =>
    cases h with
    | pattern => exact old
    | recursive h => exact members old h.header _ h.fresh
    | relations h a =>
      have pred := members old h.header _ h.fresh
      cases a <;> exact pred
  | rigidModes h m =>
    have pred := members old h.header _ h.fresh
    exact ⟨List.mem_append_right _ pred.1, many pred _ _ _ (fun p _ => apart old (m.fresh p).1)⟩
  | rigidCheckers h m =>
    have pred := members old h.header _ h.fresh
    exact ⟨List.mem_append_right _ pred.1, many pred _ _ _ (fun p _ => apart old (m.fresh p).1)⟩
  | settings h =>
    cases h <;> try exact old
    case template dest => cases dest <;> exact old
    case sized fresh _ => exact one old fresh
    case indexed subject =>
      cases subject <;> try exact old
      case pending => apply one old; assumption
  | qualified h =>
    cases h <;> try exact old
    case sizeValue fresh _ => exact one old fresh
    case lengthClass c fresh _ =>
      refine ⟨old.1, prepend old ?_⟩
      intro p hp
      obtain ⟨_, hm, e⟩ := List.mem_filterMap.mp hp
      rcases List.mem_cons.mp hm with rfl | hm
      · contradiction
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
      cases Option.some.inj e
      exact apart old (fresh i (List.mem_reverse.mp hi))

theorem checks {js} (xs : Checks t g js u) (old : Registered k q g) : Registered k q u := by
  induction xs with
  | nil => exact old
  | cons x _ ih =>
    apply ih
    cases x with
    | install ok => obtain ⟨_, ⟨h⟩, _⟩ := ok; exact header old h
    | definition | claim | sized => exact old

private theorem same {u v : Store} {k q ν} {site : Qualified.RigidSite}
    (x : (Numeric.Class.signatures u.numeric).lookup k = some q)
    (y : (Numeric.Class.signatures v.numeric).lookup k = some q) (eq : Qualified.rigidSite q ν = site) :
    (Qualified.rigidSlot x eq).Same (Qualified.rigidSlot y eq) := by
  have move {p t : Scheme} (e : p = t) {a : Qualified.Slot u p} {b : Qualified.Slot v p} (h : a.Same b) :
      (e ▸ a : Qualified.Slot u t).Same (e ▸ b) := by cases e; exact h
  exact move _ .family

variable {D : TypeModel} {I : Basis D} {ms rs} {g₀ : Store} {h : Relations g₀ s ms rs} {store : Store}
  {f : Operation h store} {B : Valuation D store} {A : Valuation D g} {C : Valuation D u} {ls : Statements}

private theorem keeps (old : f.Saved B A) (reg : Registered f.key f.profile u)
    (keep : A.Retains C) : f.Saved B C :=
  ⟨reg.1, reg.2, fun n => (old.agrees n).trans (keep.qualified (same old.seen reg.2 (f.site n)))⟩

private theorem item {j} {x : Language.Item t g j u} (old : f.Saved B A) (ok : x.Means I A C) : f.Saved B C := by
  cases x with
  | definition => exact keeps old ⟨old.marked, old.seen⟩ ok.1
  | claim | sized => cases ok; exact old
  | install x => exact keeps old (header ⟨old.marked, old.seen⟩ x.header) ok.1

theorem trace {js} {xs : Language.Trace t g js u} (old : f.Saved B A) (ok : xs.Models I A C ls) :
    f.Saved B C := by
  induction xs generalizing ls with
  | nil => cases ok.1; exact old
  | cons _ _ ih =>
    obtain ⟨_, _, step, rest, _⟩ := ok
    exact ih (item old step) rest

theorem chain {a reg out fs} {xs : ChainTree a reg g fs out u} (old : f.Saved B A) (ok : xs.Models I A C ls) :
    f.Saved B C := by
  induction xs generalizing ls with
  | nil => cases ok.1; exact old
  | cons _ _ ih =>
    obtain ⟨_, _, _, step, rest, _⟩ := ok
    exact ih (trace old step) rest

end Silmaril.Logic.Lem.Reconstruction.Language.Groups.Relations.Rigid.Proofs
