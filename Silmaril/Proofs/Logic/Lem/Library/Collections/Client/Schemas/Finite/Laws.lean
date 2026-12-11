module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Laws.Defs
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas.Finite.Choice
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas.Finite.Sound
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas

public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Laws.Proofs
open Core Elaboration Literals Equations Choice
open Choice.Proofs (ident)
variable {w : World} (L : LogicLib w) (Q : Full w) (k : Codec w) (h : Carriers w.types)
  {e : Structural L Q} {key : Key} {f : SetEqual L Q e} (g : Factory L Q f key)
  (on : w.rules.isSome)

section
variable {d : Nat} {Γ : Ctx 1 d} (δ : TyEnv 1) (ρ : @Env _ _ w.types δ Γ)

private theorem every_iff {u : Ty 1} (x : Term w.frag (Γ.push u) .bool) :
    letI := w.types
    (every L Q x).eval w.runtime δ ρ = true ↔ ∀ v, x.eval w.runtime δ (ρ.push v) = true := by
  let _ := w.types
  unfold every
  erw [Sugar.eval_all, Finite.Proofs.bind_eq]
  rfl

private theorem lifted {a : Ty 0} (x : Closed w a) :
    letI := w.types
    HEq ((liftClosed x).eval w.runtime δ ρ) (value x) := by
  let _ := w.types
  unfold liftClosed
  erw [Indreln.Binders.eval_rename]
  have step := Directives.Inline.eval_instantiate w.runtime δ (Fin.elim0 : Fin 0 → Ty 1) x
    (Θ := Fin.elim0) (fun i => i.elim0) (Indreln.Binders.Ren.pull (fun i => i.elim0) ρ)
    (Recursion.emptyEnv _) (fun i => i.elim0)
  have same (θ : TyEnv 0) : HEq (x.value w.runtime θ) (value x) := by
    rw [Subsingleton.elim θ (Fin.elim0 : TyEnv 0)]
  exact step.trans (same _)

include on in
private theorem equal_iff (z : Term w.frag Γ .bool) (x y : Term w.frag Γ Pred) :
    letI := w.types
    (equal L Q g z x y).eval w.runtime δ ρ = true ↔
      h.elts δ Var (x.eval w.runtime δ ρ) = h.elts δ Var (y.eval w.runtime δ ρ) := by
  let _ := w.types
  simp only [equal, Term.eval]
  erw [Term.eval_map, w.dataLaw on, ident, g.agrees]
  simp only [factory, Term.value, Term.eval, Term.eval_map, w.dataLaw on]
  erw [ident]
  change w.runtime _ f.sym δ _ _ _ = true ↔ _
  erw [set_equal, ← (h.pred δ Var).injective.eq_iff, Sets.equal_iff]
  rfl

end

variable {D : TypeModel} (j : Carriers D)

include on in
theorem subsetEq_valid (s : Symbol w .subset) (law : Realized .subset j.subset w.frame) :
    (subsetEq L Q g s).holds (Development.runtime w) := by
  have hd : w.types = D := law.choose
  subst D
  let _ := w.types
  intro δ ρ
  change TyEnv 1 at δ
  change Env δ setsCtx at ρ
  apply (Sugar.eval_binary L δ ρ .equiv _ _).mpr
  change _ ↔ _
  erw [equal_iff L Q j g on, Sugar.eval_binary L δ ρ .conj]
  simp only [Term.eval, inst]
  erw [eq_of_heq ((Ref.mk _ s.sym Ty.param).eval_term (Ty.subst_id _) w.runtime δ ρ), Schemas.Proofs.law s law]
  change j.elts δ Var (ρ 1) = j.elts δ Var (ρ 2) ↔
    j.subset δ (ρ 1) (ρ 2) = true ∧ j.subset δ (ρ 2) (ρ 1) = true
  erw [j.subset_iff, j.subset_iff, le_antisymm_iff]

include h on in
theorem filterEmpty_valid (F : Filter L k Q) :
    (filterEmpty L Q k g F).holds (Development.runtime w) := by
  let _ := w.types
  intro δ ρ
  change TyEnv 1 at δ
  change Env δ dictCtx at ρ
  apply (every_iff L Q δ ρ _).mpr
  intro P
  erw [equal_iff L Q h g on]
  simp only [Term.eval]
  erw [ident, filter_spec, k.write_eq]
  unfold Carriers.elts
  erw [Equiv.apply_symm_apply]; simp [Sets.elements]

include on in
theorem filterInsert_valid (F : Filter L k Q) (i : Symbol w .insert) (law : Realized .insert j.insert w.frame) :
    (filterInsert L Q k g F i).holds (Development.runtime w) := by
  have hd : w.types = D := law.choose
  subst D
  let _ := w.types
  intro δ ρ
  change TyEnv 1 at δ
  change Env δ filterCtx at ρ
  apply (equal_iff L Q j g on δ ρ _ _ _).mpr
  erw [Sugar.eval_branch]
  simp only [Term.eval, inst]
  erw [ident, eq_of_heq ((Ref.mk _ i.sym Ty.param).eval_term (Ty.subst_id _) w.runtime δ ρ), Schemas.Proofs.law i law]
  let P : (δ 0).carrier → Bool := ρ 3
  let x : (δ 0).carrier := ρ 1
  let fil : Val δ Pred → Val δ Pred := w.runtime _ F.sym δ (ρ 0) P
  change j.elts δ Var (fil (j.insert δ x (ρ 2))) =
    j.elts δ Var (if P x then j.insert δ x (fil (ρ 2)) else fil (ρ 2))
  have eq (s : Val δ Pred) : j.elts δ Var (fil s) = {y ∈ j.elts δ Var s | P y = true} :=
    filter_spec j L k Q δ _ _ s F
  erw [eq, j.insert_eq]
  by_cases yes : P x = true
  · erw [ite_eq_left yes, j.insert_eq, eq]; ext y; simp only [Set.mem_ofPred_eq, Set.mem_union]; grind
  · erw [ite_eq_right yes, eq]; ext y; simp only [Set.mem_ofPred_eq, Set.mem_union]; grind

theorem subsetDef_valid (s : Symbol w .subset) (sl : Realized .subset j.subset w.frame)
    (m : Symbol w .member) (ml : Realized .member (Schemas.member j) w.frame)
    (cmp : Closed w (Basic.cmpTy .bool)) (C : Recursion.Ranked.Equality w cmp) :
    (subsetDef L Q s m cmp).holds (Development.runtime w) := by
  have hd : w.types = D := sl.choose
  subst D
  let _ := w.types
  intro δ ρ
  change TyEnv 1 at δ
  change Env δ dictCtx at ρ
  apply (every_iff L Q δ ρ _).mpr
  intro x
  apply (every_iff L Q δ _ _).mpr
  intro y
  simp only [Term.eval, inst]
  erw [eq_of_heq (lifted δ _ cmp), C, eq_of_heq ((Ref.mk _ s.sym Ty.param).eval_term (Ty.subst_id _) w.runtime δ _),
    Schemas.Proofs.law s sl]
  apply Bool.eq_iff_iff.mpr
  erw [every_iff]
  change j.subset δ x y = true ↔ _
  erw [j.subset_iff]
  refine forall_congr' fun v => ?_
  erw [Sugar.eval_binary L δ _ .imp]
  simp only [Term.eval]
  erw [eq_of_heq ((Ref.mk _ m.sym Ty.param).eval_term (Ty.subst_id _) w.runtime δ _), Schemas.Proofs.law m ml]
  rfl

variable (u : Symbol w .size) (ok : ∃ off, Realized .size (j.size off) w.frame)
  (cmp : Closed w (Basic.cmpTy .nat)) (C : Recursion.Ranked.Equality w cmp) (n : Closed w .nat)

include ok C on in
theorem nullSize_valid (no : Null L Q k g) (N : value n = (0 : Nat)) :
    (nullSize L Q k g u cmp n no).holds (Development.runtime w) := by
  obtain ⟨off,law⟩ := ok
  have hd : w.types = D := law.choose
  subst D
  let _ := w.types
  intro δ ρ
  change TyEnv 1 at δ
  change Env δ dictCtx at ρ
  apply (every_iff L Q δ ρ _).mpr
  intro x
  apply (Sugar.eval_binary L δ _ .imp _ _).mpr
  intro empty
  simp only [Term.eval] at empty
  erw [ident, null_spec j on] at empty
  change j.elts δ Var x = ∅ at empty
  simp only [Term.eval, inst]
  erw [eq_of_heq (lifted δ _ cmp), eq_of_heq (lifted δ _ n), C, N,
    eq_of_heq ((Ref.mk _ u.sym Ty.param).eval_term (Ty.subst_id _) w.runtime δ _), Schemas.Proofs.law u law]
  apply j.size_eq δ x off (xs := [])
  rw [empty]
  simp [Sets.Enumerates]

include ok C in
theorem singletonSize_valid (s : One L k Q) (N : value n = (1 : Nat)) :
    (singletonSize L Q k u cmp n s).holds (Development.runtime w) := by
  obtain ⟨off,law⟩ := ok
  have hd : w.types = D := law.choose
  subst D
  let _ := w.types
  intro δ ρ
  change TyEnv 1 at δ
  change Env δ dictCtx at ρ
  apply (every_iff L Q δ ρ _).mpr
  intro x
  simp only [Term.eval, inst]
  erw [eq_of_heq (lifted δ _ cmp), eq_of_heq (lifted δ _ n), C, N,
    eq_of_heq ((Ref.mk _ u.sym Ty.param).eval_term (Ty.subst_id _) w.runtime δ _), Schemas.Proofs.law u law, ident]
  apply j.size_eq δ (w.runtime _ s.sym δ (ρ 0) x) off (xs := [x])
  erw [one_spec]
  simp [Sets.Enumerates]
  exact fun _ => Iff.rfl

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Laws.Proofs
