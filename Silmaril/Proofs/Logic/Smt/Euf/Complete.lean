module

public import Silmaril.Logic.Smt.Euf.Defs
import Silmaril.Proofs.Logic.Smt.Euf.Sound

public section

namespace Silmaril.Proofs.Logic.Smt.Euf

open Silmaril.Logic.Smt.Euf
open Silmaril.Logic.Smt
open Silmaril.Logic.Egg
open Silmaril.Logic.Institution.Examples

variable {U : Type} {A : Uflia.Signature U}
variable {equalities : List (Atom A)}

private theorem instantiate_ground : ∀ {s : Uflia.SortCode U} (t : Term A s),
    Core.Pattern.instantiate (fun i => i.elim0) t = t
  | _, .var i => i.elim0
  | _, .app op args => congrArg (EQ.Term.app op) (funext fun i => instantiate_ground (args i))

theorem closure_assume {e : Atom A} (he : e ∈ equalities) :
    Closure equalities e.lhs e.rhs := by
  let rule : Core.Rule (signature A) := ⟨0, Fin.elim0, [], e⟩
  have hr : rule ∈ rules equalities := List.mem_map_of_mem he
  have derived := Core.Explanation.rewrite (Δ := Fin.elim0)
    (rules := {r | r ∈ rules equalities}) (premises := ∅) rule hr
    (fun i => i.elim0) (fun _ h => False.elim (List.not_mem_nil h))
  simpa only [rule, instantiate_ground] using derived

private def termSetoid (equalities : List (Atom A)) (s : Uflia.SortCode U) : Setoid (Term A s) where
  r := Closure equalities
  iseqv := ⟨.refl, .symm, .trans⟩

private abbrev Class (equalities : List (Atom A)) (s : Uflia.SortCode U) :=
  Quotient (termSetoid equalities s)

-- The extra point inhabits even an empty term quotient. Operations with an
-- argument at this point, or at an interpreted sort, use the default output.
private def carriers (equalities : List (Atom A)) : Uflia.Carriers U :=
  ⟨fun u => Option (Class equalities (.user u)), fun _ => ⟨none⟩⟩

private def readClass (equalities : List (Atom A)) :
    (s : Uflia.SortCode U) → (carriers equalities).value s → Option (Class equalities s)
  | .bool, _ => none
  | .int, _ => none
  | .user _, c => c

private def writeClass (equalities : List (Atom A)) :
    (s : Uflia.SortCode U) → Option (Class equalities s) → (carriers equalities).value s
  | .bool, _ => false
  | .int, _ => 0
  | .user _, c => c

private theorem read_write_user {s : Uflia.SortCode U} (hs : ∃ u, s = .user u)
    (c : Option (Class equalities s)) :
    readClass equalities s (writeClass equalities s c) = c := by
  obtain ⟨u, rfl⟩ := hs
  rfl

private noncomputable def applyClasses (equalities : List (Atom A))
    {n : Nat} {w : Fin n → Uflia.SortCode U} {s : Uflia.SortCode U}
    (op : A.operations n w s) (args : ∀ i, Option (Class equalities (w i))) :
    Option (Class equalities s) := by
  classical
  exact if h : ∀ i, (args i).isSome then
    some (Quotient.mk _ (.app op fun i => ((args i).get (h i)).out))
  else none

private theorem applyClasses_mk {n : Nat} {w : Fin n → Uflia.SortCode U} {s : Uflia.SortCode U}
    (op : A.operations n w s) (args : ∀ i, Term A (w i)) :
    applyClasses equalities op (fun i => some (Quotient.mk _ (args i))) =
      some (Quotient.mk _ (.app op args)) := by
  have hrep (i : Fin n) : Closure equalities (Quotient.mk (termSetoid equalities (w i)) (args i)).out
      (args i) := @Quotient.exact _ (termSetoid equalities (w i)) _ _ (Quotient.out_eq _)
  simpa [applyClasses] using
    congrArg some (Quotient.sound (Core.Explanation.congr op _ args hrep))

private noncomputable def quotientModel (equalities : List (Atom A)) : Uflia.Model A where
  carriers := carriers equalities
  operation {_ w s} op args :=
    writeClass equalities s (applyClasses equalities op (fun i => readClass equalities (w i) (args i)))

private theorem read_eval : ∀ {s : Uflia.SortCode U} (t : Term A s), Term.UsesUserSorts t →
    readClass equalities s ((quotientModel equalities).eval (Term.toSmt t)) = some (Quotient.mk _ t)
  | _, .var i, _ => i.elim0
  | _, .app op args, ht => by
    obtain ⟨hs, hu⟩ := ht
    change readClass equalities _ (writeClass equalities _
      (applyClasses equalities op (fun i =>
        readClass equalities _ ((quotientModel equalities).eval (Term.toSmt (args i)))))) = _
    rw [read_write_user hs, funext (fun i => read_eval (args i) (hu i)), applyClasses_mk]

private theorem root_user : ∀ {s : Uflia.SortCode U} (t : Term A s), Term.UsesUserSorts t →
    ∃ u, s = .user u
  | _, .var i, _ => i.elim0
  | _, .app _ _, ht => ht.1

theorem exists_model_eval_eq_iff_closure (equalities : List (Atom A)) :
    ∃ M : Uflia.Model A, ∀ (e : Atom A), e.UsesUserSorts →
      (M.eval (Term.toSmt e.lhs) = M.eval (Term.toSmt e.rhs) ↔ Closure equalities e.lhs e.rhs) := by
  refine ⟨quotientModel equalities, ?_⟩
  rintro ⟨s, a, b⟩ ⟨ha, hb⟩
  obtain ⟨u, rfl⟩ := root_user a ha
  have ha' := read_eval (equalities := equalities) a ha
  have hb' := read_eval (equalities := equalities) b hb
  change (quotientModel equalities).eval (Term.toSmt a) = _ at ha'
  change (quotientModel equalities).eval (Term.toSmt b) = _ at hb'
  rw [ha', hb']
  exact Option.some_inj.trans
    ⟨@Quotient.exact _ (termSetoid equalities (.user u)) _ _,
      @Quotient.sound _ (termSetoid equalities (.user u)) _ _⟩

theorem sat_of_not_collapsed {p : Problem A} (pure : p.UsesUserSorts)
    (consistent : ¬ p.Collapsed) : p.toSmt.Sat := by
  obtain ⟨M, eq⟩ := exists_model_eval_eq_iff_closure p.equalities
  refine ⟨M, fun φ hφ => ?_⟩
  rcases List.mem_append.mp hφ with h | h
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    exact (atom_holds_iff M e).mpr
      ((eq e (pure e (List.mem_append_left _ he))).mpr (closure_assume he))
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    exact (disequality_holds_iff M e).mpr fun same =>
      consistent ⟨e, he, (eq e (pure e (List.mem_append_right _ he))).mp same⟩

end Silmaril.Proofs.Logic.Smt.Euf
