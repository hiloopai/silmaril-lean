module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Defs

/-! # Reading the quantifiers, class projections and the unused binder -/

public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas
open Elaboration Core CrossTarget
variable {ss : Sources} {t : Surface.Target} (d : Standard.Linked t ss)
variable {w : World} {n m : Nat} {Γ : Ctx n m} (e : Exports w)

namespace Proofs

open Standard.VerifiedTargets Directives

theorem recover {x : Sentence (world d).frag} {y : Term (world d).frag Γ .bool}
    (h : form d x = form d y.close) :
    ∃ u : Term (world d).frag Γ .bool, x = u.close ∧ Compound.Agree rfl u y := by
  rcases x with ⟨n',m',Ξ,p⟩
  dsimp only [form, Term.close] at h
  obtain ⟨rfl, rfl, eq, same⟩ := Sentence.mk.inj h
  cases eq_of_heq eq
  refine ⟨p,rfl,?_⟩
  let _ := (world d).types
  intro δ ρ
  have ht := congrArg (fun u : Term (world d).frag _ .bool => u.eval (world d).runtime δ ρ) (eq_of_heq same)
  rw [Linker.eval_beta, Linker.eval_beta,
    unfold_eval _ (Development.adaptedModel d.development).property,
    unfold_eval _ (Development.adaptedModel d.development).property,
    Inline.eval_rules _ _ _ (Agreement.Selected.null_eq (world d)),
    Inline.eval_rules _ _ _ (Agreement.Selected.null_eq (world d))] at ht
  exact ht

variable (δ : TyEnv n) (ρ : @Env _ _ w.types δ Γ)
theorem every_iff (a : Ty n) (u : Term w.frag (Γ.push a) .bool) :
    letI := w.types
    (every e a u).eval w.runtime δ ρ = true ↔ ∀ x, u.eval w.runtime δ (ρ.push x) = true := by
  let _ := w.types
  unfold every
  simp only [Term.eval, Term.eval_map, w.dataLaw e.on]
  exact Sugar.eval_all δ ρ e.Q (fun x => u.eval w.runtime δ (ρ.push x))

open HOL4.FromLem.Basic.Lowering.Comparator
theorem cmp_iff (a : Ty n) (x y : @Val _ w.types δ a) :
    letI := w.types
    (cmp e a).eval w.runtime δ ρ x y = true ↔ x = y := by
  let _ := w.types
  let k : Indreln.Binders.Ren (n := n) Fin.elim0 Γ := fun i => i.elim0
  have hh : (cmp e a).eval w.runtime δ ρ = (candidate a w e.eq.val false true).value w.runtime δ := by
    have h := Indreln.Binders.eval_rename w.runtime δ (candidate a w e.eq.val false true) k ρ
    exact h.trans (congrArg _ (show k.pull ρ = (fun i => i.elim0) from funext fun i => i.elim0))
  have eq : (candidate a w e.eq.val false true).value w.runtime δ =
      (method a w e.eq.val false).value w.runtime δ :=
    Classes.Dictionary.project_pack _ δ (fun i => i.elim0) w.data (w.dataLaw e.on)
      (ts := fun _ : Fin 2 => (scheme a).body) (fun i => method a w e.eq.val (i == 1)) 0
  rw [hh, eq]
  exact HOL4.FromLem.Basic.structural_true e.eq.property.1 e.eq.property.2 δ (fun i => i.elim0) x y

theorem mono_eq {k a} (u : Export w k ⟨0,a⟩) {Γ : Ctx 0 m} (ρ : @Env _ _ w.types Fin.elim0 Γ) :
    letI := w.types
    (mono u).eval w.runtime Fin.elim0 ρ = w.runtime _ u.val Fin.elim0 := by
  let _ := w.types
  exact eq_of_heq (Ref.eval_term _ _ _ _ _)

theorem closed_iff (u : Closed w.frag .bool) :
    u.close.holds (Development.runtime w) ↔ @Term.value _ w.types _ _ w.runtime u Fin.elim0 = true := by
  let _ := w.types
  change (∀ (δ : TyEnv 0) ρ, u.eval w.runtime δ ρ = true) ↔ _
  refine ⟨fun h => h _ _, fun h δ ρ => ?_⟩
  cases Subsingleton.elim δ Fin.elim0
  cases (show ρ = (fun i => i.elim0) from funext fun i => i.elim0)
  exact h

theorem integer_iff : (integer e).close.holds (Development.runtime w) ↔ (functions e).law .integer := by
  let _ := w.types
  rw [closed_iff]
  unfold integer Term.value
  rw [every_iff]
  refine forall_congr' fun x => ?_
  simp only [Term.eval, mono_eq]
  exact cmp_iff e _ _ _ _ _
theorem unbounded_iff : (unbounded e).close.holds (Development.runtime w) ↔ (functions e).law .unbounded := by
  let _ := w.types
  rw [closed_iff]
  unfold unbounded Term.value
  rw [every_iff]
  refine forall_congr' fun x => ?_
  simp only [Term.eval, mono_eq]
  exact cmp_iff e _ _ _ _ _

theorem padded_iff : (padded e).close.holds (Development.runtime w) ↔ (functions e).law .length := by
  let _ := w.types
  rw [closed_iff]
  unfold padded Term.value
  rw [every_iff]
  refine forall_congr' fun k => ?_
  rw [every_iff]
  refine forall_congr' fun x => ?_
  simp only [Term.eval]
  exact cmp_iff e _ _ _ _ _

theorem packed_iff : (packed e).close.holds (Development.runtime w) ↔ (functions e).law .nothing := by
  let _ := w.types
  rw [closed_iff]
  unfold packed Term.value
  rw [every_iff]
  refine forall_congr' fun x => ?_
  simp only [Term.eval]
  exact (Sugar.eval_binary (operators e) _ _ .equiv _ _).trans Bool.eq_iff_iff.symm

theorem bool_value (s : Bool) :
    letI := w.types
    (boolEq e).eval w.runtime δ ρ s = (· == s) := by
  let _ := w.types
  unfold boolEq
  rw [Classes.Dictionary.project_pack _ _ _ _ (w.dataLaw e.on)]
  funext t
  apply Bool.eq_iff_iff.mpr
  exact (Sugar.eval_binary (operators e) _ _ .equiv s t).trans (Bool.eq_iff_iff.symm.trans (eq_comm.trans beq_iff_eq.symm))

theorem trimmed_at (δ : TyEnv 1) (ρ : @Env _ _ w.types δ γ) :
    letI := w.types
    let f := functions e
    (trimmed e).eval w.runtime δ ρ = true ↔
      f.write (f.read (ρ 0, ρ 1)) = (ρ 0, f.rev (f.skip (fun x => x == (show Bool from ρ 0)) (f.rev (ρ 1)))) := by
  let _ := w.types
  unfold trimmed
  simp only [Term.eval, Term.eval_map, w.dataLaw e.on]
  let f := functions e
  let g (p : Bool → Bool) := f.write (f.read (ρ 0, ρ 1)) = (ρ 0, f.rev (f.skip p (f.rev (ρ 1))))
  have h := (congrArg g (bool_value e δ ρ (ρ 0))).to_iff
  refine Iff.trans ?_ h
  let v : TyEnv 0 := fun i => (Fin.elim0 i : Ty 1).denote δ
  change (cmp e signed).eval w.runtime δ ρ
    (w.runtime _ e.write.val v (w.runtime _ e.read.val v (ρ 0,ρ 1)))
    (ρ 0, f.rev (f.skip ((boolEq e).eval w.runtime δ ρ (ρ 0)) (f.rev (ρ 1)))) = true ↔ _
  rw [Subsingleton.elim v Fin.elim0]
  exact cmp_iff e δ ρ signed _ _

theorem trimmed_iff : (trimmed e).close.holds (Development.runtime w) ↔ (functions e).law .trim := by
  let _ := w.types
  constructor
  · intro h s xs
    let δ : TyEnv 1 := fun _ => ⟨Bool,false⟩
    let ρ : Env δ γ := Fin.cases s (Fin.cases xs (Fin.cases false (fun j => j.elim0)))
    exact (trimmed_at e δ ρ).mp (h δ ρ)
  · intro h δ ρ
    exact (trimmed_at e δ ρ).mpr (h _ _)

theorem matrix_iff (a : Law) :
    (matrix e a).holds (Development.runtime w) ↔ (functions e).law a :=
  match a with
  | .length => padded_iff e
  | .nothing => packed_iff e
  | .integer => integer_iff e
  | .trim => trimmed_iff e
  | .unbounded => unbounded_iff e

variable {l r : World}

theorem project_eq {D} (a : l.types = D) (b : r.types = D)
    (h : ∀ k ∈ signature, Common l r k) (u : Exports l) (v : Exports r) :
    project u (l.runtimeAt a) = project v (r.runtimeAt b) := by
  have tr {w : World} {D} (z : w.types = D) {s} (c : w.frag.Const s) :
      HEq (w.runtimeAt z s c) (w.runtime s c) := by cases z; rfl
  have agree {k} {s : Scheme} (x : Export l k s) (y : Export r k s) (mem : k ∈ signature) (δ) :
      l.runtimeAt a _ x.val δ = r.runtimeAt b _ y.val δ :=
    congrFun (eq_of_heq ((tr a _).trans ((h k mem x y).trans (tr b _).symm))) δ
  unfold project
  congr 1 <;> apply agree <;> decide

end Proofs

end Silmaril.Logic.Lem.Library.Word.Schemas
