module

public import Silmaril.Logic.Lem.Library.Lists.Index.Continuation
public import Silmaril.Logic.Lem.Library.Lists.Extra.Thms
import Silmaril.Proofs.Logic.Lem.Library.Lists.Index.Comparison
import Silmaril.Proofs.Logic.Lem.Library.Lists.Index.Link

/-! # Indexing in the parsed list libraries and the two target selections -/

public section
namespace Silmaril.Logic.Lem.Library.Lists.Index
open Core Elaboration Recursion.Spine
attribute [local irreducible] project Index.origin linked

variable (isa : Bool)

theorem imports_ok : Standard.linkSources (Extra.Literal.target isa) _ (some Standard.fullPredicates) =
    .ok (project isa) :=
  by unfold project; exact imports.standardWith_ok _

/-- The Standard continuation returns the very runtime and public names
used to read the two symbols. Its first definition is the compiled recursion. -/
theorem linked_ok : ∃ (q : Compiled (arms isa))
    (ok : (Elaboration.linkAfter (project isa).prepared.hooks (project isa).development files.val).toOption.isSome),
    let d := files.resume (project isa) ok
    Standard.linkAfter (project isa) _ = .ok d ∧
      d.development.world = finalWorld isa (body isa q) ∧
      d.development.exports = (linked isa (body isa q)).val.exports :=
  Proofs.linked_ok isa

/-- Values at the canonical names in the actual returned development. -/
theorem exported_values : ∃
    (ok : (Elaboration.linkAfter (project isa).prepared.hooks (project isa).development files.val).toOption.isSome),
    let d := files.resume (project isa) ok
    Standard.linkAfter (project isa) _ = .ok d ∧
    ∃ (i : Shallow.Value d.development ["List", "index"] ⟨1, indexType⟩)
      (j : Shallow.Value d.development ["List_extra", "nth"] ⟨1, nthType⟩),
      i.key = ["List", "index"] ∧ j.key = ["List_extra", "nth"] ∧
      ∀ (δ : TyEnv 1) (xs : List (δ 0).carrier) (n : Nat),
        i.apply δ xs n = rep isa δ xs[n]? ∧ j.apply δ xs n = xs[n]?.getD (δ 0).point :=
  Proofs.exported_values isa

/-- With the preceding imports fixed, the translated recursive equations
determine the fresh interpretation at every assignment. -/
theorem targets_iff (N : @Model (types isa) (decl indexType)) :
    letI := types isa
    (arms isa).Targets (world isa).lists ((runtime isa).sum N) ↔ N = solution isa := by
  obtain ⟨q, _⟩ := linked_ok isa
  exact Proofs.targets_iff isa q N

variable (q : Compiled (arms isa)) (δ : TyEnv 1)

theorem index_value : index isa (body isa q) δ = fun xs n => rep isa δ xs[n]? :=
  Proofs.index_value isa q δ

theorem nth_value : nth isa (body isa q) δ = Extra.nth (δ 0).point :=
  Proofs.nth_value isa q δ

/-- Agreement after identifying Maybe with Option is equivalent to the three LemExtraDefs.index clauses. -/
theorem isabelle_index (g : List (δ 0).carrier → Nat → Option (δ 0).carrier) :
    (∀ xs n, index isa (body isa q) δ xs n = rep isa δ (g xs n)) ↔
      (∀ n, g [] n = none) ∧ (∀ x xs, g (x :: xs) 0 = some x) ∧
        (∀ x xs n, g (x :: xs) (n+1) = g xs n) :=
  Proofs.isabelle_index isa q δ g

set_option maxRecDepth 10000 in
theorem after {v : World} (e : Extension (finalWorld isa (body isa q)) v) :
    let M := v.runtimeAt (e.types_eq.trans (finalTypes isa (body isa q)))
    M ⟨1, indexType⟩ (e.hom ⟨1, indexType⟩ (indexRef isa (body isa q)).symbol) δ =
        (fun (xs : List (δ 0).carrier) (n : Nat) => rep isa δ xs[n]?) ∧
      M ⟨1, nthType⟩ (e.hom ⟨1, nthType⟩ (nthRef isa (body isa q)).symbol) δ = Extra.nth (δ 0).point := by
  have h := e.runtimeAt_reduct (finalTypes isa (body isa q))
  exact ⟨(congrFun (congrFun (congrFun h _) (indexRef isa (body isa q)).symbol) δ).trans (index_value isa q δ),
    (congrFun (congrFun (congrFun h _) (nthRef isa (body isa q)).symbol) δ).trans (nth_value isa q δ)⟩

/-- Pointwise form of the source's index_list_eq. -/
theorem index_list_eq (xs ys : List (δ 0).carrier) :
    (∀ n, index isa (body isa q) δ xs n = index isa (body isa q) δ ys n) ↔ xs = ys := by
  rw [index_value]
  exact ⟨fun h => List.ext_getElem? (fun i => (rep isa δ).injective (h i)), fun h => h ▸ fun _ => rfl⟩

variable (xs : List (δ 0).carrier) (n : Nat)

theorem index_is_none : index isa (body isa q) δ xs n = rep isa δ none ↔ xs.length ≤ n := by
  simp [index_value]

/-- Converse as well as the forward implication of the source's nth_index. -/
theorem nth_index :
    index isa (body isa q) δ xs n = rep isa δ (some (nth isa (body isa q) δ xs n)) ↔ n < xs.length := by
  rw [index_value, nth_value]
  by_cases h : n < xs.length <;> simp [h, Extra.nth]

theorem in_bounds (h : n < xs.length) : nth isa (body isa q) δ xs n = xs[n] := by
  rw [nth_value]
  exact Extra.nth_eq _ _ _ h

theorem out_of_bounds (h : xs.length ≤ n) : nth isa (body isa q) δ xs n = (δ 0).point := by
  simp [nth_value, Extra.nth, h]

/-- HOL4 EL takes the index first and iterates TL, including TL []. -/
theorem hol4_iff (hd : List (δ 0).carrier → (δ 0).carrier) (cons : ∀ x tail, hd (x :: tail) = x) :
    nth isa (body isa q) δ xs n = Extra.el hd n xs ↔ n < xs.length ∨ hd [] = (δ 0).point := by
  rw [nth_value, Proofs.el_total hd cons]
  by_cases h : n < xs.length <;> simp [h, Extra.nth, eq_comm]

/-- The two Isabelle clauses leave a separate choice at each residual index. -/
theorem isabelle_iff (g : List (δ 0).carrier → Nat → (δ 0).carrier)
    (zero : ∀ x tail, g (x :: tail) 0 = x) (succ : ∀ x tail i, g (x :: tail) (i+1) = g tail i) :
    nth isa (body isa q) δ xs n = g xs n ↔ n < xs.length ∨ g [] (n - xs.length) = (δ 0).point := by
  rw [nth_value, Proofs.isabelle_total g zero succ xs n]
  by_cases h : n < xs.length <;> simp [h, Extra.nth, eq_comm]

example : nth isa (body isa q) (fun _ => ⟨Bool, true⟩) [false] 0 = false := by
  erw [nth_value]
  rfl

example : nth isa (body isa q) (fun _ => ⟨Bool, true⟩) [false] 7 ≠ Extra.el (Extra.head false) 7 [false] := by
  erw [nth_value]
  exact Extra.no_free_choice

end Silmaril.Logic.Lem.Library.Lists.Index
