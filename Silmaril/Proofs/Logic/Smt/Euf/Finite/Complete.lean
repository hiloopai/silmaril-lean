module

public import Silmaril.Logic.Smt.Euf.Finite.Defs
import Silmaril.Logic.Egg.Core.Thms

public section

namespace Silmaril.Proofs.Logic.Smt.Euf.Finite

open Silmaril.Logic.Smt
open Silmaril.Logic.Smt.Euf
open Silmaril.Logic.Smt.Euf.Finite
open Silmaril.Logic.Egg
open Silmaril.Logic.Institution.Examples

variable {U : Type} {A : Uflia.Signature U}

theorem root_mem {s : Uflia.SortCode U} : ∀ (t : Term A s), (⟨s, t⟩ : Node A) ∈ subterms t
  | .var i => i.elim0
  | .app _ _ => List.mem_cons_self

private theorem subterms_subset {s : Uflia.SortCode U} :
    ∀ (t : Term A s) {x : Node A}, x ∈ subterms t → subterms x.2 ⊆ subterms t
  | .var i, _, _ => i.elim0
  | .app (n := n) op args, x, hx => by
    rw [subterms, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact fun _ h => h
    · obtain ⟨i, hi, hxi⟩ := List.mem_flatMap.mp hx
      intro y hy
      rw [subterms, List.mem_cons]
      exact Or.inr (List.mem_flatMap.mpr ⟨i, hi, subterms_subset (args i) hxi hy⟩)

theorem endpoints_mem {p : Problem A} {e : Atom A} (he : e ∈ p.equalities ++ p.disequalities) :
    (endpoints e).1 ∈ support p ∧ (endpoints e).2 ∈ support p :=
  ⟨List.mem_flatMap.mpr ⟨e, he, List.mem_append_left _ (root_mem e.lhs)⟩,
    List.mem_flatMap.mpr ⟨e, he, List.mem_append_right _ (root_mem e.rhs)⟩⟩

private theorem child_mem {p : Problem A} {n : Nat} {w : Fin n → Uflia.SortCode U}
    {s : Uflia.SortCode U} {op : A.operations n w s} {args : ∀ i, Term A (w i)}
    (h : (⟨s, .app op args⟩ : Node A) ∈ support p) (i : Fin n) :
    (⟨w i, args i⟩ : Node A) ∈ support p := by
  obtain ⟨e, he, h⟩ := List.mem_flatMap.mp h
  have harg : (⟨w i, args i⟩ : Node A) ∈ subterms (.app op args) := by
    rw [subterms, List.mem_cons]
    exact Or.inr (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, root_mem (args i)⟩)
  refine List.mem_flatMap.mpr ⟨e, he, ?_⟩
  exact (List.mem_append.mp h).elim
    (fun hl => List.mem_append_left _ (subterms_subset e.lhs hl harg))
    (fun hr => List.mem_append_right _ (subterms_subset e.rhs hr harg))

/-- The properties needed to extend the table relation to an algebra.
Congruence is required only when both result applications occur in the support. -/
structure Closed (p : Problem A) (r : Node A → Node A → Prop) : Prop where
  refl : ∀ {a}, a ∈ support p → r a a
  symm : ∀ {a b}, r a b → r b a
  trans : ∀ {a b c}, r a b → r b c → r a c
  assume : ∀ e ∈ p.equalities, r (endpoints e).1 (endpoints e).2
  congr : ∀ {n w s} (op : A.operations n w s) (a b : ∀ i, Term A (w i)),
    (⟨s, .app op a⟩ : Node A) ∈ support p → (⟨s, .app op b⟩ : Node A) ∈ support p →
    (∀ i, r ⟨w i, a i⟩ ⟨w i, b i⟩) → r ⟨s, .app op a⟩ ⟨s, .app op b⟩

private def row (r : Node A → Node A → Prop) (a : Node A) : Set (Node A) := {b | r a b}

private theorem row_eq {p : Problem A} {r : Node A → Node A → Prop}
    (closed : Closed p r) {a b} (h : r a b) : row r a = row r b :=
  Set.ext fun _ => ⟨closed.trans (closed.symm h), closed.trans h⟩

private theorem related_of_row_eq {p : Problem A} {r : Node A → Node A → Prop}
    (closed : Closed p r) {a b} (hb : b ∈ support p) (h : row r a = row r b) : r a b :=
  show b ∈ row r a from h.symm ▸ closed.refl hb

private def Represented (p : Problem A) (r : Node A → Node A → Prop)
    {n : Nat} {w : Fin n → Uflia.SortCode U} {s : Uflia.SortCode U}
    (op : A.operations n w s) (values : Fin n → Set (Node A)) : Prop :=
  ∃ args : ∀ i, Term A (w i), (⟨s, .app op args⟩ : Node A) ∈ support p ∧
    ∀ i, row r ⟨w i, args i⟩ = values i

-- Extend the finite operation table by a default row on unrepresented inputs.
private noncomputable def algebra (p : Problem A) (r : Node A → Node A → Prop) :
    Core.Model (signature A) where
  carrier _ := Set (Node A)
  op {_ _ s} op values := by
    classical
    exact if h : Represented p r op values then row r ⟨s, .app op h.choose⟩ else ∅

private theorem app_eval {p : Problem A} {r : Node A → Node A → Prop}
    (closed : Closed p r) {n : Nat} {w : Fin n → Uflia.SortCode U} {s : Uflia.SortCode U}
    (op : A.operations n w s) (args : ∀ i, Term A (w i))
    (h : (⟨s, .app op args⟩ : Node A) ∈ support p) :
    (algebra p r).op op (fun i => row r ⟨w i, args i⟩) = row r ⟨s, .app op args⟩ := by
  have rep : Represented p r op (fun i => row r ⟨w i, args i⟩) := ⟨args, h, fun _ => rfl⟩
  simp only [algebra, dite_eq_left rep]
  apply row_eq closed (closed.congr op rep.choose args rep.choose_spec.1 h ?_)
  exact fun i => related_of_row_eq closed (child_mem h i) (rep.choose_spec.2 i)

private theorem eval_row {p : Problem A} {r : Node A → Node A → Prop}
    (closed : Closed p r) : ∀ {s : Uflia.SortCode U} (t : Term A s),
    (⟨s, t⟩ : Node A) ∈ support p → t.eval (Γ := Fin.elim0) (algebra p r) Fin.elim0 = row r ⟨s, t⟩
  | _, .var i, _ => i.elim0
  | _, .app op args, h => by
    change (algebra p r).op op (fun i => (args i).eval (Γ := Fin.elim0) (algebra p r) Fin.elim0) = _
    rw [funext (fun i => eval_row closed (args i) (child_mem h i)), app_eval closed op args h]

/-- Every global Egg explanation between represented endpoints is already in
the finite table. The auxiliary Egg algebra has unrestricted carriers. -/
theorem related_of_closure {p : Problem A} {r : Node A → Node A → Prop}
    (closed : Closed p r) {s : Uflia.SortCode U} {a b : Term A s}
    (ha : (⟨s, a⟩ : Node A) ∈ support p) (hb : (⟨s, b⟩ : Node A) ∈ support p)
    (h : Closure p.equalities a b) : r ⟨s, a⟩ ⟨s, b⟩ := by
  have rulesHold : ∀ rule ∈ rules p.equalities, rule.Holds (algebra p r) := by
    intro rule hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    intro ρ _
    have hρ : ρ = Fin.elim0 := funext fun i => i.elim0
    subst ρ
    have mem := endpoints_mem (List.mem_append_left p.disequalities he)
    change e.lhs.eval (Γ := Fin.elim0) (algebra p r) Fin.elim0 = e.rhs.eval (Γ := Fin.elim0) (algebra p r) Fin.elim0
    rw [eval_row closed _ mem.1, eval_row closed _ mem.2]
    exact row_eq closed (closed.assume e he)
  have eq := Core.explanation_sound (Δ := Fin.elim0) (algebra p r) Fin.elim0 rulesHold
    (fun _ hmem => False.elim hmem) h
  rw [eval_row closed a ha, eval_row closed b hb] at eq
  exact related_of_row_eq closed hb eq

end Silmaril.Proofs.Logic.Smt.Euf.Finite
