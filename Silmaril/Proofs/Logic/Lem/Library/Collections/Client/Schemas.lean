module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Literals
import Silmaril.Logic.Lem.Sugar.Operators.Thms

/-! # Recover the collection symbols and evaluate the named laws -/

public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Proofs
open Core Elaboration
variable {D : TypeModel} {w : World}

private theorem inst_eval {d} {o : Op} {Γ : Ctx o.profile.plain.arity d}
    (u : Symbol w o) (δ : TyEnv o.profile.plain.arity) (ρ : @Env _ _ w.types δ Γ) :
    letI := w.types
    (inst u).eval w.runtime δ ρ = w.runtime o.profile.lower u.sym δ :=
  letI := w.types
  eq_of_heq (Ref.eval_term ⟨_, u.sym, Ty.param⟩ (Ty.subst_id _) w.runtime δ ρ)

theorem law {o : Op} (u : Symbol w o) {f : o.Value w.types} (ok : Realized o f w.frame)
    (δ : TyEnv o.profile.plain.arity) : w.runtime o.profile.lower u.sym δ = lift o f δ := by
  obtain ⟨_, c, found, eq⟩ := ok
  have h : u.sym = c := eq_of_heq (Sigma.mk.inj (Option.some.inj (u.named.symm.trans found))).2
  rw [h]
  exact eq δ

theorem refl_valid (h : Carriers D) (s : Symbol w .subset)
    (ok : Realized .subset h.subset w.frame) :
    (reflexive s).holds ⟨w.types, w.runtime⟩ := by
  have e : w.types = D := ok.choose
  subst D
  let _ := w.types
  intro δ ρ
  change TyEnv 1 at δ
  change Env δ (context Pred) at ρ
  change (inst s).eval w.runtime δ ρ (ρ 0) (ρ 1) (ρ 1) = true
  erw [inst_eval s δ ρ, law s ok δ]
  change h.subset δ (ρ 1) (ρ 1) = true
  exact (h.subset_iff ..).mpr (Set.Subset.rfl)

variable (h : Carriers D)

theorem univ_valid (m : Symbol w .member) (u : Symbol w .universal)
    (a : Realized .member (member h) w.frame)
    (b : Realized .universal (univ h) w.frame) :
    (universal m u).holds ⟨w.types, w.runtime⟩ := by
  have e : w.types = D := a.choose
  subst D
  let _ := w.types
  intro δ ρ
  change TyEnv 1 at δ
  change Env δ (context Var) at ρ
  change (inst m).eval w.runtime δ ρ (ρ 0) (ρ 1) ((inst u).eval w.runtime δ ρ (ρ 0)) = true
  erw [inst_eval m δ ρ, inst_eval u δ ρ, law m a δ, law u b δ]
  change h.pred δ Var ((h.pred δ Var).symm (fun _ => true)) (ρ 1) = true
  exact congrFun ((h.pred δ Var).apply_symm_apply _) (ρ 1)

theorem irrefl_valid (L : LogicLib w) (z : Symbol w .proper)
    (ok : Realized .proper h.proper w.frame) :
    (irreflexive L z).holds ⟨w.types, w.runtime⟩ := by
  have e : w.types = D := ok.choose
  subst D
  let _ := w.types
  intro δ ρ
  change TyEnv 1 at δ
  change Env δ (context Pred) at ρ
  apply (Sugar.eval_neg L δ ρ _).mpr
  change ¬ (inst z).eval w.runtime δ ρ (ρ 0) (ρ 1) (ρ 1) = true
  erw [inst_eval z δ ρ, law z ok δ]
  exact fun p => lt_irrefl _ ((h.proper_iff ..).mp p)

private theorem connect {n d} {Γ : Ctx n d} (L : LogicLib w) (δ : TyEnv n) (ρ : @Env _ _ w.types δ Γ)
    (op : Sugar.Connective) (a b : Term w.frag Γ .bool) :
    letI := w.types
    (Term.app (.app (L.binary op) a) b).eval w.runtime δ ρ = true ↔
      op.holds (a.eval w.runtime δ ρ = true) (b.eval w.runtime δ ρ = true) :=
  letI := w.types
  Sugar.eval_binary L δ ρ op _ _

theorem strict_valid (L : LogicLib w) (s : Symbol w .subset) (z : Symbol w .proper)
    (a : Realized .subset h.subset w.frame) (b : Realized .proper h.proper w.frame) :
    (strict L s z).holds ⟨w.types, w.runtime⟩ := by
  have e : w.types = D := a.choose
  subst D
  let _ := w.types
  intro δ ρ
  change TyEnv 1 at δ
  change Env δ setsCtx at ρ
  apply (connect L δ ρ .equiv _ _).mpr
  erw [connect L δ ρ .conj, Sugar.eval_neg L δ ρ]
  change (inst z).eval w.runtime δ ρ (ρ 0) (ρ 1) (ρ 2) = true ↔
    (inst s).eval w.runtime δ ρ (ρ 0) (ρ 1) (ρ 2) = true ∧
      ¬ (inst s).eval w.runtime δ ρ (ρ 0) (ρ 2) (ρ 1) = true
  erw [inst_eval s δ ρ, inst_eval z δ ρ, law s a δ, law z b δ]
  change h.proper δ (ρ 1) (ρ 2) = true ↔ h.subset δ (ρ 1) (ρ 2) = true ∧ ¬ h.subset δ (ρ 2) (ρ 1) = true
  erw [h.proper_iff, h.subset_iff, h.subset_iff]
  exact lt_iff_le_not_ge

theorem pointwise_valid (L : LogicLib w) (o : Binary) (z : Symbol w o.op) (m : Symbol w .member)
    (a : Realized o.op (o.value h) w.frame) (b : Realized .member (member h) w.frame) :
    (pointwise L o z m).holds ⟨w.types, w.runtime⟩ := by
  have e : w.types = D := a.choose
  subst D
  let _ := w.types
  intro δ ρ
  change TyEnv 1 at δ
  change Env δ memberCtx at ρ
  apply (connect L δ ρ .equiv _ _).mpr
  cases o
  all_goals
    simp only [Binary.formula, Sugar.Connective.holds]
    erw [connect L δ ρ]
    try erw [Sugar.eval_neg L δ ρ]
    simp only [Binary.apply, Term.eval, Sugar.Connective.holds]
    erw [inst_eval m δ ρ, inst_eval z δ ρ, law m b δ, law z a δ]
  · change ρ 1 ∈ h.elts δ Var (Binary.union.value h δ (ρ 2) (ρ 3)) ↔ _
    erw [h.union_eq .hol none]
    rfl
  · change ρ 1 ∈ h.elts δ Var (Binary.inter.value h δ (ρ 2) (ρ 3)) ↔ _
    erw [h.inter_eq .hol none]
    rfl
  · change ρ 1 ∈ h.elts δ Var (Binary.diff.value h δ (ρ 2) (ρ 3)) ↔ _
    erw [h.diff_eq .hol none]
    rfl

variable {t : Surface.Target} (p : Standard.Prepared t) {r : Rules} {fs : List Surface.File}
    (b : DevelopmentWith r p.types fs)

theorem ordered (p : Standard.Prepared .hol) (arb : Ordered.Arbitrary)
    (b : DevelopmentWith (Ordered.policy p arb) p.types fs) : Imports p b := by
  intro o ne has
  obtain ⟨j, mem, found⟩ := List.any_eq_true.mp has
  unfold installs at found
  split at found
  · obtain ⟨hk, rfl⟩ := of_decide_eq_true found
    obtain ⟨_, f, _, supplied, value⟩ := Ordered.installed p arb b mem hk
    exact ⟨f, (Ordered.unchanged p arb ne).symm.trans supplied, value⟩
  · cases found

variable {p b} (resolved : Imports p b)
include resolved in
private theorem recover {o : Op} {f : o.Value p.types} (ne : o ≠ .ordered)
    (job : b.files.jobs.any (installs o)) (value : p.collections o = some f) :
    Realized o f b.world.frame := by
  obtain ⟨g, eq, has⟩ := resolved o ne job
  cases Option.some.inj (value.symm.trans eq)
  exact has

include resolved in
private theorem mathematical {o : Op} {f : o.Value p.types} (ne : o ≠ .ordered)
    (job : b.files.jobs.any (installs o)) (absent : p.carriers.executable t p.results? o = none)
    (given : ∀ v, p.carriers.mathematical t p.results? v o = some f) :
    Realized o f b.world.frame := by
  apply recover resolved ne job
  cases h : p.collections? with
  | some m => rw [p.collections_eq h]; exact given _
  | none =>
    obtain ⟨_, eq, _⟩ := resolved o ne job
    rw [p.collections_none h, absent] at eq
    cases eq

include resolved in
theorem subset (job : b.files.jobs.any (installs .subset)) :
    Realized .subset p.carriers.subset b.world.frame :=
  mathematical resolved (by decide) job rfl (fun _ => rfl)

include resolved in
theorem proper (job : b.files.jobs.any (installs .proper)) :
    Realized .proper p.carriers.proper b.world.frame :=
  mathematical resolved (by decide) job rfl (fun _ => rfl)

include resolved in
theorem insert_slot (job : b.files.jobs.any (installs .insert)) :
    Realized .insert p.carriers.insert b.world.frame :=
  mathematical resolved (by decide) job rfl (fun _ => rfl)

include resolved in
theorem fromList_slot (job : b.files.jobs.any (installs .fromList)) :
    Realized .fromList p.carriers.fromList b.world.frame :=
  mathematical resolved (by decide) job rfl (fun _ => rfl)

include resolved in
theorem empty_slot (job : b.files.jobs.any (installs .empty)) :
    Realized .empty ((p.carriers.executable .hol none .empty).get rfl) b.world.frame :=
  recover resolved (by decide) job (p.collections_preserves rfl)

include resolved in
theorem binary (o : Binary) (job : b.files.jobs.any (installs o.op)) :
    Realized o.op (o.value p.carriers) b.world.frame := by
  cases o <;> exact recover resolved (by decide) job (p.collections_preserves rfl)

include resolved in
theorem membership (job : b.files.jobs.any (installs .member)) :
    Realized .member (member p.carriers) b.world.frame :=
  recover resolved (by decide) job (p.collections_preserves rfl)

include resolved in
theorem univ_slot (job : b.files.jobs.any (installs .universal)) :
    Realized .universal (univ p.carriers) b.world.frame :=
  recover resolved (by decide) job (p.collections_preserves rfl)

open Directives.Linker in
theorem aligned {n d} {Γ Δ : Ctx n d} {a : Term w.frag Γ .bool} {b : Term w.frag Δ .bool}
    (h : ∀ i, Γ i = Δ i) (ok : (beta a).erase = (beta b).erase) (M : Interpretation w.frag) :
    (Sentence.mk n d Γ a).holds M ↔ (Sentence.mk n d Δ b).holds M := by
  cases funext h
  have hab := Term.erase_injective ok
  unfold Sentence.holds
  simp only [← eval_beta M.terms _ _ a, hab, eval_beta]

namespace Literals
open Schemas.Literals
variable (h : Carriers w.types) (δ : TyEnv 0) (ρ : @Env 0 0 w.types δ Fin.elim0)
    (L : LogicLib w) (k : Codec w)

private theorem tested (m : Symbol w .member) (ok : Realized .member (member h) w.frame)
    (a : Ty 0) (d : Closed w .bool) (x : Closed w a) (s : Closed w (set a)) :
    letI := w.types
    (test m a d x s).eval w.runtime δ ρ = true ↔ x.eval w.runtime δ ρ ∈ h.elts δ a (s.eval w.runtime δ ρ) := by
  let _ := w.types
  have eval := eq_of_heq ((ref m a).eval_term rfl w.runtime δ ρ)
  unfold test
  simp only [Term.eval]
  erw [eval, law m ok]
  rfl

theorem displayed (xs : List (Closed w .nat)) (n : Nat) :
    letI := w.types
    n ∈ h.elts δ .nat ((display L k xs).eval w.runtime δ ρ) ↔ ∃ x ∈ xs, x.eval w.runtime δ ρ = n := by
  let _ := w.types
  change h.pred δ .nat (k.write.eval w.runtime δ ρ ((characteristic L k xs).eval w.runtime δ ρ)) n = true ↔ _
  erw [k.write_eq]
  change h.pred δ .nat ((h.pred δ .nat).symm _) n = true ↔ _
  erw [Equiv.apply_symm_apply]
  cases xs with
  | nil => simp [characteristic, Term.eval]
  | cons x xs => exact Sugar.eval_setLiteral L δ ρ k.naturals (x :: xs) n

variable (g : Carriers D)

theorem universal (m : Symbol w .member) (u : Symbol w .universal)
    (hm : Realized .member (member g) w.frame) (hu : Realized .universal (univ g) w.frame)
    (a : Ty 0) (dm du : Closed w .bool) (x : Closed w a) :
    (formula (test m a dm x (allSet u a du))).holds (Development.runtime w) := by
  have e : w.types = D := hm.choose
  subst D
  let _ := w.types
  intro δ ρ
  change TyEnv 0 at δ
  change Env δ Fin.elim0 at ρ
  apply (tested g δ ρ m hm a dm x _).mpr
  have eval := eq_of_heq ((ref u a).eval_term rfl w.runtime δ ρ)
  simp only [allSet, Term.eval]
  erw [eval, law u hu]
  change g.pred δ a ((g.pred δ a).symm (fun _ => true)) _ = true
  exact congrFun ((g.pred δ a).apply_symm_apply _) _

theorem memberOf (m : Symbol w .member) (hm : Realized .member (member g) w.frame)
    (dm : Closed w .bool) (xs : List (Closed w .nat)) (x : Closed w .nat) (hit : x ∈ xs) :
    (formula (test m .nat dm x (display L k xs))).holds (Development.runtime w) := by
  have e : w.types = D := hm.choose
  subst D
  let _ := w.types
  intro δ ρ
  exact (tested g δ ρ m hm ..).mpr ((displayed g δ ρ L k xs _).mpr ⟨x, hit, rfl⟩)

@[expose] def naturals : TyEnv 1 := fun _ => ⟨Nat, 0⟩

theorem inclusion (z : Symbol w .subset) (hz : Realized .subset g.subset w.frame)
    (dz : Closed w .bool) (xs ys : List (Closed w .nat)) (sub : xs ⊆ ys) :
    (formula (included z dz (display L k xs) (display L k ys))).holds (Development.runtime w) := by
  have e : w.types = D := hz.choose
  subst D
  let _ := w.types
  intro δ ρ
  change TyEnv 0 at δ
  change Env δ Fin.elim0 at ρ
  have eval := eq_of_heq ((ref z .nat).eval_term rfl w.runtime δ ρ)
  change (included z dz (display L k xs) (display L k ys)).eval w.runtime δ ρ = true
  simp only [included, Term.eval]
  erw [eval, law z hz]
  apply (g.subset_iff naturals ..).mpr
  intro n hx
  obtain ⟨x, ok, eq⟩ := (displayed g δ ρ L k xs n).mp hx
  exact (displayed g δ ρ L k ys n).mpr ⟨x, sub ok, eq⟩

theorem choice (m : Symbol w .member) (c : Symbol w .choose)
    (hm : Realized .member (member g) w.frame) (hc : ∃ off, Realized .choose (g.choose off) w.frame)
    (dm dc : Closed w .bool) (xs : List (Closed w .nat)) (ne : xs ≠ []) :
    (formula (test m .nat dm (pick c dc (display L k xs)) (display L k xs))).holds (Development.runtime w) := by
  have e : w.types = D := hm.choose
  subst D
  let _ := w.types
  obtain ⟨off, hc⟩ := hc
  intro δ ρ
  change TyEnv 0 at δ
  change Env δ Fin.elim0 at ρ
  apply (tested g δ ρ m hm .nat dm _ _).mpr
  have eval := eq_of_heq ((ref c .nat).eval_term rfl w.runtime δ ρ)
  simp only [Schemas.Literals.pick, Term.eval]
  erw [eval, law c hc]
  apply g.choose_mem naturals _ off
  cases xs with
  | nil => exact (ne rfl).elim
  | cons x xs =>
    exact ⟨x.eval w.runtime δ ρ, (displayed g δ ρ L k (x :: xs) _).mpr ⟨x, .head _, rfl⟩⟩

theorem choose_slot {t : Surface.Target} {p : Standard.Prepared t} {r : Rules} {fs : List Surface.File}
    {b : DevelopmentWith r p.types fs} (resolved : Imports p b) (job : b.files.jobs.any (installs .choose)) :
    ∃ off, Realized .choose (p.carriers.choose off) b.world.frame := by
  obtain ⟨f, eq, law⟩ := resolved .choose (by decide) job
  cases h : p.collections? with
  | none =>
    rw [p.collections_none h] at eq
    cases eq
  | some m =>
    rw [p.collections_eq h] at eq
    obtain ⟨off,_, hf⟩ := Option.map_eq_some_iff.mp eq
    exact ⟨off, hf.symm ▸ law⟩

end Literals
end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Proofs
