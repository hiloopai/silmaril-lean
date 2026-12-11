module

public import Silmaril.Logic.Lem.Library.Lists.Sorting.Check.Defs
public import Silmaril.Logic.Lem.Development.Source.Thms
import Silmaril.Proofs.Logic.Lem.Library.Lists.Sorting.Check

/-! # Certificates for the saved source symbols and a refutation of the linked claim

Failure to recognize a body or a symbol is inconclusive. The checks
leave the interpretation and all foreign jobs unchanged.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Lists.Sorting.Check
open Core Elaboration Recursion.Spine
open Inline.Check (resolve)

variable (w : World) {c : w.frag.Const Cons.scheme}

theorem insertValid (on : w.rules.isSome) (hc : ∀ δ, w.runtime _ c δ = List.cons) :
    letI := w.types
    (arms w c).Valid (w.runtime.sum solution) :=
  Proofs.insertValid w on hc

/-- Check the scoped constructor and the compiled insertion step. -/
def insertion? (w : World) (on : w.rules.isSome) : Option (Insertion w) := do
  let c ← resolve w Cons.key Cons.scheme.body
  let ⟨hc⟩ ← c.check w.symbolEq (Cons.body w)
  let g ← resolve w ["Sorting", "insertBy"] insertTy
  let q ← compile (arms w c.sym)
  let ⟨eq⟩ ← g.check w.symbolEq (q.body w.data w.lists)
  letI := w.types
  have cons := fun δ => (congrFun hc.symm δ).trans (Cons.value w w.runtime (w.listsLaw on) δ)
  have v := (q.implements _ _ _ w.runtime (w.dataLaw on) (w.listsLaw on) _).mp (insertValid w on cons)
  return ⟨g, fun δ => (congrFun eq.symm δ).trans (congrFun (congrFun (congrFun v.symm _) .fresh) δ)⟩

variable {w : World}

theorem fold_value (on : w.rules.isSome) (f : Fold.Resolved w .left) (i : Insertion w) (δ : TyEnv 1) :
    @Term.value _ w.types _ _ w.runtime (foldBody f i) δ = insertSortBy :=
  Proofs.fold_value on f i δ

/-- Check the accumulator order, specialization of foldl and alias. -/
def sort? (w : World) (on : w.rules.isSome) (f : Fold.Resolved w .left) (i : Insertion w) :
    Option (SortingRef w "insertSortBy" × SortingRef w "sortBy") := do
  let g ← resolve w ["Sorting", "insertSortBy"] sortTy
  let ⟨hg⟩ ← g.check w.symbolEq (foldBody f i)
  let s : SortingRef w "insertSortBy" := ⟨g, fun δ => (congrFun hg.symm δ).trans (fold_value on f i δ)⟩
  let a ← resolve w ["Sorting", "sortBy"] sortTy
  let ⟨ha⟩ ← a.check w.symbolEq g.term
  return (s, ⟨a, fun δ => (congrFun (ha.symm.trans g.denotes) δ).trans (s.property δ)⟩)

variable (tests : Patterns w) (on : w.rules.isSome)

theorem sortedValid :
    letI := w.types
    (sortedArms tests on).Valid (w.runtime.sum sortedSolution) :=
  Proofs.sortedValid tests on

/-- Check the nested patterns and the expansion of the selected conjunction. -/
def sorted? (tests : Patterns w) (on : w.rules.isSome) : Option (Predicate w) := do
  let g ← resolve w ["Sorting", "isSortedBy"] predicateTy
  let q ← compile (sortedArms tests on)
  let ⟨eq⟩ ← g.check w.symbolEq (q.body w.data w.lists)
  letI := w.types
  have v := (q.implements _ _ _ w.runtime (w.dataLaw on) (w.listsLaw on) _).mp (sortedValid tests on)
  return ⟨g, fun δ => (congrFun eq.symm δ).trans (congrFun (congrFun (congrFun v.symm _) .fresh) δ)⟩

/-- Recognize the four functions after all files and replacement jobs. -/
def resolved? (tests : Patterns w) (on : w.rules.isSome) : Option (Resolved w) := do
  let s ← sorted? tests on
  let i ← insertion? w on
  let f ← Fold.check? w on .left
  let (b, a) ← sort? w on f i
  return ⟨s, i, b, a⟩

/-- The continuing model interprets the four resolved symbols by the same algorithms. -/
theorem Resolved.after {v : World} (r : Resolved w) (e : Extension w v) (δ : TyEnv 1) :
    let M := @Model.reduct w.types _ _ e.hom (v.runtimeAt e.types_eq)
    M _ r.sorted.val.sym δ = isSortedBy ∧ M _ r.insert.val.sym δ = insertBy ∧
    M _ r.insertSort.val.sym δ = insertSortBy ∧ M _ r.sort.val.sym δ = insertSortBy := by
  erw [e.runtime_reduct]
  exact ⟨r.sorted.property δ, r.insert.property δ, r.insertSort.property δ, r.sort.property δ⟩

variable {d : Nat} {Γ : Ctx 1 d}

variable (L : @Sugar.Library w.types _ w.runtime) (Q : @Sugar.Full w.types _ w.runtime) (r : Resolved w)

/-- At a single carrier the claim requires every transitive comparator to be total. -/
theorem matrix_iff (δ : TyEnv 1) (ρ : @Env _ _ w.types δ Γ) :
    letI := w.types
    (matrix L Q r).eval w.runtime δ ρ = true ↔
      ∀ p : (δ 0).carrier → (δ 0).carrier → Bool, IsTrans _ (R p) → Std.Total (R p) :=
  Proofs.matrix_iff L Q r δ ρ

/-- The empty relation already fails totality on the distinguished point. -/
theorem invalid (δ : TyEnv 1) (ρ : @Env _ _ w.types δ Γ) :
    letI := w.types
    ¬ (matrix L Q r).eval w.runtime δ ρ = true :=
  Proofs.invalid L Q r δ ρ

open Directives.Linker

/-- Match the typed sentence, including the observed full quantifier.
Two beta passes remove the matcher and its bound-variable applications.
The proof uses the certified symbol equations and never executes the claim. -/
def refute? (w : World) (on : w.rules.isSome) (f : Resolved w) :
    (q : Sentence w.frag) → Option (PLift (¬ q.holds (Development.runtime w)))
  | ⟨1, 0, Γ, u⟩ => do
    let _ := w.types
    let .app (.global r) _ := u.erase | none
    let L := Recursion.Ranked.library w on
    let Q ← Recursion.Ranked.full w ⟨_, r.sym, fun k => (r.args k).subst (fun _ => .bool)⟩
    let v := matrix (Γ := Γ) L Q f
    let ⟨eq⟩ ← sameSyntaxWith w.symbolEq (beta (beta u)).erase (beta v).erase
    let bit : TyEnv 1 := fun _ => ⟨Bool, false⟩
    let ρ : Env bit Γ := fun x => x.elim0
    have same : v.eval w.runtime bit ρ = u.eval w.runtime bit ρ := by
      erw [← eval_beta w.runtime bit ρ v, ← Term.erase_injective eq,
        eval_beta w.runtime bit ρ (beta u), eval_beta w.runtime bit ρ u]
    return ⟨fun ok => invalid L Q f bit ρ (same.trans (ok bit ρ))⟩
  | _ => none

/-- Return a refutation of the named obligation in the development itself. -/
def refuted? {t reg start fs} (b : Build t reg start fs)
    (on : b.world.rules.isSome) (f : Resolved b.world) :
    Option {q : Shallow.NamedObligation b ["Sorting", "insertBy_1"] // ¬ q.Holds} :=
  match h : b.obligation? ["Sorting", "insertBy_1"] with
  | none => none
  | some c => (refute? b.world on f c.sentence).map fun proof => ⟨⟨c, h⟩, proof.down⟩

end Silmaril.Logic.Lem.Library.Lists.Sorting.Check
