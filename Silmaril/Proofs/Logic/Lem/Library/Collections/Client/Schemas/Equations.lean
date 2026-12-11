module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Equations.Defs
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas
import Silmaril.Logic.Lem.Sugar.Operators.Thms

/-! # Display equations in the final world -/

public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Proofs.Equations
open Recursion (emptyEnv)
open Core Elaboration Schemas.Literals Schemas.Equations

variable {w : World} {a : Ty 0} (L : LogicLib w) (k : Codec w)

theorem valid (op : Closed w (Recursion.Ranked.cmp a)) (eq : Recursion.Ranked.Equality w op)
    (x y : Closed w a) (e : value x = value y) :
    (equation op x y).holds (Development.runtime w) := by
  let _ := w.types
  intro δ ρ
  change TyEnv 0 at δ
  change Env δ Fin.elim0 at ρ
  cases Subsingleton.elim δ (Fin.elim0 : TyEnv 0)
  cases Subsingleton.elim ρ (emptyEnv Fin.elim0)
  exact (eq _ _).mpr e

open Proofs.Literals (naturals)

private theorem mem_display (h : Carriers w.types) (xs : Items w) (n : Nat) :
    n ∈ h.elts naturals Var (value (display L k xs)) ↔ ∃ x ∈ xs, value x = n :=
  Literals.displayed h Fin.elim0 (fun i => i.elim0) L k xs n

private theorem ext (h : Carriers w.types) (x y : SetTerm w)
    (e : h.elts naturals Var (value x) = h.elts naturals Var (value y)) :
    value x = value y :=
  (h.pred naturals Var).injective ((Sets.equal_iff _ _).mpr e)

theorem same (h : Carriers w.types) (xs ys : Items w) (f : xs ⊆ ys) (g : ys ⊆ xs) :
    value (display L k xs) = value (display L k ys) := by
  apply ext h
  ext n
  erw [mem_display, mem_display]
  exact ⟨fun ⟨x, hx, e⟩ => ⟨x, f hx, e⟩, fun ⟨y, hy, e⟩ => ⟨y, g hy, e⟩⟩

variable {D : TypeModel} (h : Carriers D)

theorem empty_eq (u : Symbol w .empty) (ok : Realized .empty ((h.executable .hol none .empty).get rfl) w.frame)
    (a : Ty 0) (d : Closed w .bool) :
    value (empty u a d) = value (blank k a) := by
  have e : w.types = D := ok.choose
  subst D
  let _ := w.types
  have eval := eq_of_heq ((ref u a).eval_term rfl w.runtime Fin.elim0 (emptyEnv Fin.elim0))
  simp only [empty, blank, value, Term.value, Term.eval]
  erw [eval, law u ok, k.write_eq]
  rfl

theorem picked (c : Symbol w .choose) (hc : ∃ off, Realized .choose (h.choose off) w.frame)
    (d : Closed w .bool) (x : Closed w .nat) :
    value (pick c d (display L k [x])) = value x := by
  obtain ⟨off, ok⟩ := hc
  have e : w.types = D := ok.choose
  subst D
  let _ := w.types
  have eval := eq_of_heq ((ref c .nat).eval_term rfl w.runtime Fin.elim0 (emptyEnv Fin.elim0))
  simp only [Schemas.Literals.pick, value, Term.value, Term.eval]
  erw [eval, law c ok]
  let s := value (display L k [x])
  have ne : (h.elts naturals Var s).Nonempty :=
    ⟨value x, (mem_display L k h [x] _).mpr ⟨x, .head _, rfl⟩⟩
  obtain ⟨y, hy, eq⟩ := (mem_display L k h [x] _).mp (h.choose_mem naturals s off ne)
  cases List.mem_singleton.mp hy
  exact eq.symm

theorem united (u : Symbol w .union) (ok : Realized .union (Binary.union.value h) w.frame)
    (d : Closed w .bool) (xs ys : Items w) :
    value (union u d (display L k xs) (display L k ys)) = value (display L k (xs ++ ys)) := by
  have e : w.types = D := ok.choose
  subst D
  let _ := w.types
  have eval := eq_of_heq ((ref u .nat).eval_term rfl w.runtime Fin.elim0 (emptyEnv Fin.elim0))
  apply ext h
  simp only [union, value, Term.value, Term.eval]
  erw [eval, law u ok, h.union_eq .hol none]
  ext n
  erw [Set.mem_union, mem_display, mem_display, mem_display]
  simp only [List.mem_append, or_and_right, exists_or]

theorem inserted (u : Symbol w .insert) (ok : Realized .insert h.insert w.frame)
    (d : Closed w .bool) (x : Closed w .nat) (xs : Items w) :
    value (Schemas.Equations.insert u d x (display L k xs)) = value (display L k (x :: xs)) := by
  have e : w.types = D := ok.choose
  subst D
  let _ := w.types
  have eval := eq_of_heq ((ref u .nat).eval_term rfl w.runtime Fin.elim0 (emptyEnv Fin.elim0))
  apply ext h
  simp only [Schemas.Equations.insert, value, Term.value, Term.eval]
  erw [eval, law u ok, h.insert_eq]
  ext n
  erw [Set.mem_union, Set.mem_singleton_iff, mem_display, mem_display]
  simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]
  exact or_congr_left eq_comm

theorem listed (u : Symbol w .fromList) (ok : Realized .fromList h.fromList w.frame)
    (d : Closed w .bool) (xs : Items w) :
    value (fromList L u d xs) = value (display L k xs) := by
  have e : w.types = D := ok.choose
  subst D
  let _ := w.types
  have eval := eq_of_heq ((ref u .nat).eval_term rfl w.runtime Fin.elim0 (emptyEnv Fin.elim0))
  apply ext h
  simp only [fromList, value, Term.value, Term.eval]
  erw [eval, law u ok, h.fromList_eq, Sugar.eval_literal]
  ext n
  erw [mem_display L k h xs n]
  exact List.mem_map

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Proofs.Equations
