module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Enumeration.Conversions
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas

public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Enumeration.Proofs
open Core Elaboration Literals Equations
variable {w : World} (L : LogicLib w) (k : Codec w) (h : Carriers w.types)

theorem display_spec (xs : Items w) :
    Sets.Enumerates (h.elts nums Var (value (display L k xs))) (numbers xs).dedup := by
  refine ⟨List.nodup_dedup (numbers xs), fun n => ?_⟩
  have mem := Schemas.Proofs.Literals.displayed h Fin.elim0 (fun i => i.elim0) L k xs n
  change Nat at n
  exact (List.mem_dedup (α := Nat)).trans (List.mem_map.trans mem.symm)

theorem literal_eq (xs : Items w) : value (literal L xs) = numbers xs :=
  letI := w.types
  Sugar.eval_literal L Fin.elim0 _ xs

theorem ordered_eq (f : Conversion h) (z : Closed w .bool) (D : Closed w (ord .nat))
    (method : (value D).2.2.1 = natLe) (xs ys : Items w)
    (perm : (numbers ys).Perm (numbers xs).dedup) (sorted : (numbers ys).Pairwise (· ≤ ·)) :
    value (orderedList f.val z D (display L k xs)) = value (literal L ys) := by
  let x := value (display L k xs)
  have en := display_spec L k h xs
  have fin := Sets.enumerates_iff.mp ⟨_, en⟩
  have rel : Lists.Sorting.R natLe = (· ≤ ·) := by funext a b; exact propext decide_eq_true_iff
  have total : Std.Total (Lists.Sorting.R natLe) := by rw [rel]; infer_instance
  have trans : IsTrans Nat (Lists.Sorting.R natLe) := by rw [rel]; infer_instance
  have anti : Std.Antisymm (Lists.Sorting.R natLe) := by rw [rel]; infer_instance
  have eq := f.property nums (value z) (value D) x fin natLe method total trans anti
  refine eq.trans (?_ : Sets.ordered fin natLe = value (literal L ys))
  rw [literal_eq]
  apply Eq.symm
  apply (Ordered.ordered_unique (q := natLe) fin (fun _ _ _ => rfl)).mp
  refine ⟨⟨perm.nodup_iff.mpr en.1, fun a => perm.mem_iff.trans (en.2 a)⟩, ?_⟩
  rwa [rel]

private theorem alternatives_eq (P : ListBasis w) (xss : List (Items w)) (ys : List Nat) :
    ys ∈ h.elts Fin.elim0 (.list .nat) (value (alternatives L k P xss)) ↔ ys ∈ xss.map numbers := by
  let _ := w.types
  change h.pred Fin.elim0 (.list .nat) (value (alternatives L k P xss)) ys = true ↔ _
  unfold alternatives
  simp only [value, Term.value, Term.eval]
  erw [k.write_eq, Equiv.apply_symm_apply, Sugar.eval_setLiteral]
  simp only [List.mem_map]
  constructor
  · rintro ⟨_, ⟨ts, mem, rfl⟩, eq⟩
    exact ⟨ts, mem, (literal_eq L ts).symm.trans eq⟩
  · rintro ⟨ts, mem, eq⟩
    exact ⟨_, ⟨ts, mem, rfl⟩, (literal_eq L ts).trans eq⟩

theorem member_valid {A : TypeModel} (g : Carriers A) (m : Symbol w .member)
    (ok : Realized .member (Schemas.member g) w.frame)
    (P : ListBasis w) (z : Closed w .bool) (x : Closed w (.list .nat)) (xss : List (Items w))
    (mem : value x ∈ xss.map numbers) :
    (formula (test m (.list .nat) z x (alternatives L k P xss))).holds (Development.runtime w) := by
  have eq : w.types = A := ok.choose
  subst A
  let _ := w.types
  intro δ ρ
  change TyEnv 0 at δ
  change Env δ Fin.elim0 at ρ
  cases Subsingleton.elim δ (Fin.elim0 : TyEnv 0)
  cases Subsingleton.elim ρ (Recursion.emptyEnv Fin.elim0)
  change value (test m (.list .nat) z x (alternatives L k P xss)) = true
  simp only [test, value, Term.value, Term.eval]
  erw [eq_of_heq ((ref m (.list .nat)).eval_term rfl w.runtime Fin.elim0 _), Schemas.Proofs.law m ok]
  exact (alternatives_eq L k g P xss _).mpr mem

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Enumeration.Proofs
