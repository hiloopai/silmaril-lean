module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Enumeration.Defs
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas.Enumeration.Methods
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas

public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Enumeration.Proofs
open Core Elaboration Equations Literals
variable {t r fs} {p : Standard.Prepared t} {b : DevelopmentWith r p.types fs}

theorem lists (resolved : Imports p b) (job : b.files.jobs.any (installs .toList)) :
    ∃ off, Realized .toList (p.carriers.toList off) b.world.frame := by
  obtain ⟨f, eq, law⟩ := resolved .toList (by decide) job
  cases h : p.collections? with
  | none => rw [p.collections_none h] at eq; cases eq
  | some m =>
    rw [p.collections_eq h] at eq
    obtain ⟨off, _, hf⟩ := Option.map_eq_some_iff.mp eq
    exact ⟨off, hf.symm ▸ law⟩

theorem sizes (resolved : Imports p b) (job : b.files.jobs.any (installs .size)) :
    ∃ off, Realized .size (p.carriers.size off) b.world.frame := by
  obtain ⟨f, eq, law⟩ := resolved .size (by decide) job
  cases h : p.collections? with
  | none => rw [p.collections_none h] at eq; cases eq
  | some m =>
    rw [p.collections_eq h] at eq
    obtain ⟨off, _, hf⟩ := Option.map_eq_some_iff.mp eq
    exact ⟨off, hf.symm ▸ law⟩

variable {w : World} (h : Carriers w.types) {A : TypeModel} (g : Carriers A)

theorem enumerates (u : Symbol w .toList) (ok : ∃ off, Realized .toList (g.toList off) w.frame)
    (δ : TyEnv 1) (z : Bool) (x : @Val 1 w.types δ Pred) (fin : (h.elts δ Var x).Finite) :
    Sets.Enumerates (h.elts δ Var x) (w.runtime _ u.sym δ z x) := by
  obtain ⟨off, law⟩ := ok
  have hd : w.types = A := law.choose
  subst A
  erw [Schemas.Proofs.law u law]
  exact h.toList_spec δ x off fin

theorem size_length (u : Symbol w .size) (ok : ∃ off, Realized .size (g.size off) w.frame)
    (z : Closed w .bool) (x : SetTerm w) {ns : List Nat} (en : Sets.Enumerates (h.elts nums Var (value x)) ns) :
    value (size u z x) = ns.length := by
  obtain ⟨off, law⟩ := ok
  have hd : w.types = A := law.choose
  subst A
  change w.runtime _ u.sym nums (value z) (value x) = _
  erw [Schemas.Proofs.law u law]
  exact h.size_eq nums (value x) off en

variable (on : w.rules.isSome) (u : Lists.Inline.Check.Symbol w toOrd ordinaryTy)
include on

theorem isabelle (i : Symbol w .ordered) (ok : ∃ off, Realized .ordered (g.ordered off) w.frame)
    (body : @Term.value _ w.types _ _ w.runtime (isaBody i) = u.value) : Ordinary h u := by
  obtain ⟨off, law⟩ := ok
  have hd : w.types = A := law.choose
  subst A
  intro δ z D x fin le e _ _ _
  erw [← body, isa on, e, Schemas.Proofs.law i law]
  exact dite_eq_left fin

theorem hol4 (i : Symbol w .toList) (ok : ∃ off, Realized .toList (g.toList off) w.frame)
    (s : Lists.Inline.Check.Symbol w ["Sorting", "sort"] sortTy) (f : Lists.Sorting.Check.SortingRef w "insertSortBy")
    (body : @Term.value _ w.types _ _ w.runtime (holBody s i) = u.value)
    (method : @Term.value _ w.types _ _ w.runtime (sort f) = s.value) : Ordinary h u := by
  intro δ z D x fin le e total trans anti
  erw [← body, hol, ← method, sorter on, e]
  exact (Ordered.ordinary (q := le) fin (fun _ _ _ => rfl) (enumerates h g i ok δ z x fin)).2

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Enumeration.Proofs
