module

public import Silmaril.Logic.Lem.Recursion.Examples.Out10.Checked
public import Silmaril.Logic.Lem.Recursion.Nominal.Standard
public import Silmaril.Logic.HOL4.FromLem.Family.Definition
public import Silmaril.Logic.Lem.ToIsabelle.Indreln

/-! # Limits of the induced HOL4 and Isabelle/HOL interpretations of Out10 -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Examples.Out10
open Core Indreln
open HOL4.FromLem.Family (Vocabulary read read_eq)

variable {D : TypeModel} {F : Fragment} {a : Ty 0} {w : Elaboration.World}

noncomputable def readIsabelle (M : Model F) (u : Term F Fin.elim0 a) : Val Fin.elim0 a :=
  (ToIsabelle.nativeEquiv D Fin.elim0 a).symm (ToIsabelle.value (ToIsabelle.encodeTable M) u Fin.elim0)

theorem readIsabelle_eq (M : Model F) (u : Term F Fin.elim0 a) :
    readIsabelle M u = u.value M Fin.elim0 := by
  rw [readIsabelle, ToIsabelle.value_eq, ToIsabelle.decodeTable_encodeTable, Equiv.symm_apply_apply]

/-- Binding `tsubst_term` in the generated models preserves the counterexample. -/
theorem Captures.targets {z : Symbols w} {x y : Name w.types} (h : Captures z x y)
    (v : Vocabulary 0) (stem : String) :
    letI := w.types
    let u := Binders.global z.subst.sym
    ¬ PreservesFree z (read v u stem w.runtime Fin.elim0) ∧ ¬ PreservesFree z (readIsabelle w.runtime u) := by
  let _ := w.types
  simp only [read_eq, readIsabelle_eq, Term.value, Nominal.read_global]
  exact ⟨h.refutes, h.refutes⟩

def HasSelector (T : TypeModel) (R : Value T → Value T → Bool) : Prop :=
  ∃ f : Value T → Value T, ∀ x, R x (f x) = true

theorem Exact.noSelector {z : Symbols w} {r : Named w "reduce" reduction} (e : Exact z r)
    (h : NoTotal (block z)) : ¬ HasSelector w.types (r.value Fin.elim0) :=
  fun ⟨f, ok⟩ => h ⟨f, fun x => (e x (f x)).mp (ok x)⟩

private theorem predicate_eq {z : Symbols w} {r : Named w "reduce" reduction} (e : Exact z r) :
    letI := w.types
    (Compile.declaration (block z) 0).value (Compile.model w.runtime) Fin.elim0 = r.value Fin.elim0 := by
  let _ := w.types
  exact funext fun x => funext fun y => Bool.eq_iff_iff.mpr
    ((Compile.eval_declaration w.runtime Fin.elim0 (block z) 0 (fun j => if j = 0 then x else y)).trans (e x y).symm)

/-- The compiled least predicate on both targets agrees at *all*
inputs with the resolved public value, including the capturing step. -/
theorem Exact.targets {z : Symbols w} {r : Named w "reduce" reduction} (e : Exact z r)
    (v : Vocabulary 0) (stem : String) :
    letI := w.types
    let M := Compile.model w.runtime
    let u := Compile.declaration (block z) 0
    read v u stem M Fin.elim0 = r.value Fin.elim0 ∧ readIsabelle M u = r.value Fin.elim0 := by
  let _ := w.types
  simp only [read_eq, readIsabelle_eq]
  exact ⟨predicate_eq e, predicate_eq e⟩

private theorem fails {B : Block w.frag sig} (h : NoTotal B) :
    letI := w.types
    ¬ HasSelector w.types ((Compile.declaration B 0).value (Compile.model w.runtime) Fin.elim0) := by
  let _ := w.types
  rintro ⟨f, ok⟩
  exact h ⟨f, fun x => (Compile.eval_declaration w.runtime Fin.elim0 B 0 _).mp (ok x)⟩

/-- Translate the generated least-predicate body. No relation is assumed
in its parent model. Use on the original reindexed block in `Site.realized`. -/
theorem NoTotal.targets {B : Block w.frag sig} (h : NoTotal B) (v : Vocabulary 0) (stem : String) :
    letI := w.types
    let u := Compile.declaration B 0
    let M := Compile.model w.runtime
    ¬ HasSelector w.types (read v u stem M Fin.elim0) ∧ ¬ HasSelector w.types (readIsabelle M u) := by
  let _ := w.types
  simp only [read_eq, readIsabelle_eq]
  exact ⟨fails h, fails h⟩

end Silmaril.Logic.Lem.Recursion.Examples.Out10
