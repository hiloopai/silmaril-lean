module

public import Silmaril.Logic.Lem.Indreln.Source.Mapped.Model.Defs
import Mathlib.Data.List.Nodup

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Mapped.Group.Proofs

open Core
open Elaboration (World Scope Key Entry)
variable {E : Environment} {w : World} {s : Scope} {rs : List Surface.Relation}
  {rules : List Surface.Rule} (g : Group E w s rs rules)
  (Q : Adapter.Full w.types) (i : Fin rs.length)

private theorem exists_iff (A : Type) (f : Option A → Bool) :
    (!(Q.val _ .all (fun _ => ⟨Option A, none⟩) fun x => !(f x))) = true ↔ ∃ x, f x = true := by
  classical
  rw [Q.property]
  change (!decide (∀ x, (!(f x)) = true)) = true ↔ _
  simp

theorem accepts_iff (xs : Args w.types g.sig Fin.elim0 i) :
    g.accepts Q i xs = true ↔ xs ∈ g.denotes i := by
  let eqs := Q.eqArgs g.sig w.types Fin.elim0
  refine (exists_iff Q (Generation.Mapped.Certificate g.demands i) (fun v =>
    Generation.agrees eqs (v.bind (Generation.Mapped.verify w.runtime g.demands eqs)) xs)).trans ?_
  rw [denotes, ← Generation.Mapped.verify_iff w.runtime g.demands eqs g.all_conjunctive]
  constructor
  · rintro ⟨_ | v, h⟩
    · simp [Generation.agrees] at h
    · exact ⟨v, of_decide_eq_true h⟩
  · rintro ⟨v, h⟩
    exact ⟨some v, decide_eq_true h⟩

theorem predicates_eq : g.predicates Q _ (.rel i) Fin.elim0 = characteristic g.denotes i := by
  classical
  let _ := w.types
  unfold predicates characteristic
  apply congrArg (Curried.curry Fin.elim0 (g.sig i).types .bool)
  funext xs
  exact Bool.eq_iff_iff.mpr ((accepts_iff g Q i xs).trans decide_eq_true_iff.symm)

open Generation
open Adapter (HasW bundle bundleTy)
variable (C : g.Codecs) (hc : (rs.get i).check.isSome)

theorem make_eq (k : Slot g.block) (hw : HasW rs (clause g.block k).head.rel)
    (ρ : @Env 0 _ w.types Fin.elim0 (clause g.block k).locals.types)
    (sub : ∀ j, Witness w.types Fin.elim0 g.block (child (clause g.block k) j).rel) :
    letI := w.types
    let result := witnessType (s := s) (clause g.block k).head.rel
    Curried.uncurry Fin.elim0 (g.childTypes k) result
      (Curried.uncurry Fin.elim0 (clause g.block k).locals.types _ (g.make C k hw) ρ)
      (fun j => C.wit _ ((g.deps.2 k j).1 hw) (sub j)) = C.wit _ hw (.node k ρ sub) := by
  let _ := w.types
  dsimp only [make]
  erw [Curried.uncurry_curry, Curried.uncurry_curry]
  exact congrArg (fun v => C.wit _ hw (.node k ρ v))
    (funext fun j => (C.wit _ ((g.deps.2 k j).1 hw)).symm_apply_apply (sub j))

theorem checker_iff (v : Witness w.types Fin.elim0 g.block i) (xs : Args w.types g.sig Fin.elim0 i) :
    letI := w.types
    (C.results.maybeAt Fin.elim0 _).symm (g.checker Q i C hc (C.wit i (g.deps.1 i hc) v)) =
        some (bundle C.results Fin.elim0 (g.sig i).types xs) ↔
      ∃ a, Generation.Mapped.forget g.demands a = v ∧
        Generation.Mapped.verify w.runtime g.demands (Q.eqArgs g.sig w.types Fin.elim0) a = some xs := by
  let _ := w.types
  let eqs := Q.eqArgs g.sig w.types Fin.elim0
  have exactTest := Generation.Mapped.check_iff w.runtime g.demands eqs (g.test Q)
    g.all_conjunctive (fun _ _ f _ => accepts_iff g Q f.1 f.2) v xs
  rw [← exactTest]
  simp only [checker, Equiv.symm_apply_apply, Option.map_eq_some_iff]
  exact ⟨fun ⟨y, hy, eq⟩ => (Adapter.bundle_injective _ _ _ eq) ▸ hy, fun hy => ⟨xs, hy, rfl⟩⟩

theorem checker_exact (xs : Args w.types g.sig Fin.elim0 i) :
    letI := w.types
    (∃ v, (C.results.maybeAt Fin.elim0 _).symm (g.checker Q i C hc v) =
        some (bundle C.results Fin.elim0 (g.sig i).types xs)) ↔ xs ∈ g.denotes i := by
  rw [denotes, ← Generation.Mapped.verify_iff w.runtime g.demands
    (Q.eqArgs g.sig w.types Fin.elim0) g.all_conjunctive]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨t, rfl⟩ := (C.wit i (g.deps.1 i hc)).surjective v
    obtain ⟨a, _, ok⟩ := (checker_iff g Q i C hc t xs).mp hv
    exact ⟨a, ok⟩
  · rintro ⟨a, ok⟩
    exact ⟨_, (checker_iff g Q i C hc _ xs).mpr ⟨a, rfl, ok⟩⟩

theorem cached {A : Type} (key : A → Elaboration.Key) (xs : List A) (k : Elaboration.Key) :
    (xs.map (fun x => (key x,x))).lookup k = xs.find? (fun x => key x == k) := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    simp only [List.map_cons, List.find?_cons, List.lookup_cons, ih]
    rw [show (k == key x) = (key x == k) from Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact eq_comm)]

private theorem all_symbols (c : Entry g.fragment) : c ∈ g.symbols := by
  rcases c with ⟨_, x⟩
  unfold symbols
  cases x with
  | rel j => exact List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))
  | ctor k h =>
    apply List.mem_append_right
    exact List.mem_filterMap.mpr ⟨k, List.mem_finRange k, by simp only [dite_eq_left h]⟩
  | check j h =>
    apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_filterMap.mpr ⟨j, List.mem_finRange j, by simp only [dite_eq_left h]⟩

theorem symbol_key {k c} (h : g.lookup k = some c) : s.key (g.spelling c) = k :=
  let he := List.find?_some h; beq_iff_eq.mp he

theorem fresh (ha : g.Advertised) (k c) (h : g.lookup k = some c) : w.lookup k = none := by
  rw [← symbol_key g h]
  exact Option.isNone_iff_eq_none.mp (ha.2.2 _ (List.mem_map_of_mem (all_symbols g c)))

theorem lookup_exact (ha : g.Advertised) (c : Entry g.fragment) :
    g.lookup (s.key (g.spelling c)) = some c := by
  cases h : g.lookup (s.key (g.spelling c)) with
  | none => exact False.elim (List.find?_eq_none.mp h c (all_symbols g c) (by simp))
  | some x =>
    have he := List.singleton_inj.mp (List.append_cancel_left (symbol_key g h))
    rw [List.inj_on_of_nodup_map ha.2.1 (all_symbols g x) (all_symbols g c) he]

end Silmaril.Logic.Lem.Indreln.Source.Mapped.Group.Proofs
