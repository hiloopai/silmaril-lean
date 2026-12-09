module

public import Silmaril.Logic.Temporal.TLA.AlphaRenaming.Hidden.Defs
public import Silmaril.Logic.Temporal.TLA.Thms

public section

namespace Silmaril.Proofs.Logic.Temporal.TLA.AlphaRenaming.Hidden

open Silmaril.Logic.Temporal.TLA
open Silmaril.Logic.Temporal.TLA.AlphaRenaming.Hidden
open Resolution DataElab DataElab.Temporal
open Surface (Ident Quantifier)

universe u

variable {V : Type u} {signature : ExternalSignature}

/-! ## Binding a spelling -/

theorem assign_self {α : Type u} (f : Ident → α) (a : Ident) (x : α) : assign f a x a = x := by
  simp [assign]

theorem assign_ne {α : Type u} (f : Ident → α) {a b : Ident} (h : b ≠ a) (x : α) : assign f a x b = f b := by
  simp [assign, h]

theorem assign_comm {α : Type u} (f : Ident → α) {a b : Ident} (h : a ≠ b) (x y : α) :
    assign (assign f a x) b y = assign (assign f b y) a x := by
  funext c
  by_cases ha : c = a <;> by_cases hb : c = b <;> simp_all [assign]

theorem assign_assign {α : Type u} (f : Ident → α) (a : Ident) (x y : α) : assign (assign f a x) a y = assign f a y := by
  funext c
  by_cases ha : c = a <;> simp [assign, ha]

/-! ## Pass to reference: the lowered formula denotes the reference formula -/

theorem expr_lower_eval (I : Interpretation V signature) (ρ : RigidEnv V) (w : Witnesses V) (env : Env)
    (e : Expr) (site : Site) (s t : State V) :
    (e.lower (signature := signature) env site).eval I.data I.booleans I.external ⟨ρ, s⟩ w t =
      e.eval I.booleans (fun n => (env n).read ρ s) (fun n => (env n).read ρ t) := by
  induction e generalizing site s with
  | name n => cases h : env n <;> simp [Expr.lower, Expr.eval, h, Ref.term, Ref.read, Term.eval]
  | bool b => cases b <;> simp [Expr.lower, Expr.eval, Term.eval]
  | prime e ih => simp only [Expr.lower, Expr.eval, Term.eval]; exact ih _ t
  | eq l r ihl ihr => simp [Expr.lower, Expr.eval, Term.eval, ihl, ihr]

theorem act_lower_evalIn (I : Interpretation V signature) (ρ : RigidEnv V) (w : Witnesses V) {S : Type u}
    (read : S → State V) (env : Env) (p : Act) (site : Site) (s t : S) :
    (p.lower (signature := signature) env site).evalIn I ρ w read s t =
      p.eval I.booleans (env.valuation ρ read s) (env.valuation ρ read t) := by
  induction p generalizing site with
  | data e =>
    simp only [Act.lower, Predicate.evalIn, Expr.scoped, ScopedExpr.eval, Act.eval]
    exact expr_lower_eval I ρ w env e site (read s) (read t)
  | conj l r ihl ihr => simp only [Act.lower, Predicate.evalIn, Act.eval, ihl, ihr]

/-- Under the binder, the extended state reads the binder's spelling at the new
coordinate and every other spelling as before, because no other spelling reads
that coordinate. -/
theorem valuation_extend (env : Env) (ρ : RigidEnv V) {S : Type u} (read : S → State V) (binder : Ident)
    (c : BindingId) (apart : ∀ spelling, spelling ≠ binder → env spelling ≠ .flexible c) :
    Env.valuation (assign env binder (.flexible c)) ρ (extendState read c) =
      fun z => assign (env.valuation ρ read z.1) binder z.2 := by
  funext z m
  by_cases hm : m = binder
  · subst hm
    simp [Env.valuation, assign, Ref.read, extendState]
  · have other := apart m hm
    simp only [Env.valuation, assign, hm, ite_false]
    cases he : env m with
    | flexible id =>
      have : id ≠ c := fun h => other (by rw [he, h])
      simp [Ref.read, extendState, this]
    | rigid id => rfl

theorem fml_lower_toFormulaIn (I : Interpretation V signature) (ρ : RigidEnv V) (w : Witnesses V)
    (coord : Site → BindingId) (F : Fml) (env : Env) (site : Site) (adm : F.Admissible env coord site)
    {S : Type u} (read : S → State V) :
    (F.lower env coord site).toFormulaIn I ρ w read = F.denote I.booleans (env.valuation ρ read) := by
  induction F generalizing env site S with
  | state p =>
    simp only [Fml.lower, Form.toFormulaIn, Fml.denote, Predicate.actionIn, act_lower_evalIn]
  | conj l r ihl ihr =>
    simp only [Fml.lower, Form.toFormulaIn, Form.binaryFormula, Fml.denote, ihl _ _ adm.1, ihr _ _ adm.2]
  | implies l r ihl ihr =>
    simp only [Fml.lower, Form.toFormulaIn, Form.binaryFormula, Fml.denote, ihl _ _ adm.1, ihr _ _ adm.2]
  | always p ih => simp only [Fml.lower, Form.toFormulaIn, Fml.denote, ih _ _ adm]
  | boxAction action subscript =>
    simp only [Fml.lower, Form.toFormulaIn, Fml.denote]
    congr 1
    · funext s t
      simp only [Predicate.actionIn, act_lower_evalIn]
    · funext s
      simp only [Observation.evalIn, List.map, Expr.scoped, ScopedExpr.eval, expr_lower_eval]
      rfl
  | hidden kind binder body ih =>
    have inner := ih _ _ adm.2 (extendState read (coord (child site (.binder 0))))
    rw [valuation_extend env ρ read binder _ adm.1] at inner
    cases kind <;> simp only [Fml.lower, Form.toFormulaIn, Fml.denote, inner]

/-! ## Spelling: a fresh rename lowers to the same form -/

theorem expr_lower_bind_not_mem (env : Env) {m : Ident} (r : Ref) (e : Expr) (hm : m ∉ e.names)
    (site : Site) : e.lower (signature := signature) (assign env m r) site = e.lower env site := by
  induction e generalizing site with
  | name n =>
    have : n ≠ m := fun h => hm (by simp [Expr.names, h])
    simp [Expr.lower, assign_ne env this]
  | bool => rfl
  | prime e ih => simp only [Expr.lower, ih hm]
  | eq l r ihl ihr =>
    simp only [Expr.names, List.mem_append, not_or] at hm
    simp only [Expr.lower, ihl hm.1, ihr hm.2]

theorem act_lower_bind_not_mem (env : Env) {m : Ident} (r : Ref) (p : Act) (hm : m ∉ p.names)
    (site : Site) : p.lower (signature := signature) (assign env m r) site = p.lower env site := by
  induction p generalizing site with
  | data e => simp only [Act.lower, Expr.scoped, expr_lower_bind_not_mem env r e hm]
  | conj l r ihl ihr =>
    simp only [Act.names, List.mem_append, not_or] at hm
    simp only [Act.lower, ihl hm.1, ihr hm.2]

theorem fml_lower_bind_not_mem (coord : Site → BindingId) {m : Ident} (r : Ref) (F : Fml) (hm : m ∉ F.names)
    (env : Env) (site : Site) :
    F.lower (signature := signature) (assign env m r) coord site = F.lower env coord site := by
  induction F generalizing env site with
  | state p => simp only [Fml.lower, act_lower_bind_not_mem env r p hm]
  | conj l r' ihl ihr | implies l r' ihl ihr =>
    simp only [Fml.names, List.mem_append, not_or] at hm
    simp only [Fml.lower, ihl hm.1, ihr hm.2]
  | always p ih => simp only [Fml.lower, ih hm]
  | boxAction action subscript =>
    simp only [Fml.names, List.mem_append, not_or] at hm
    simp only [Fml.lower, Expr.scoped, act_lower_bind_not_mem env r action hm.1,
      expr_lower_bind_not_mem env r subscript hm.2]
  | hidden kind binder body ih =>
    simp only [Fml.names, List.mem_cons, not_or] at hm
    simp only [Fml.lower]
    rw [assign_comm env hm.1, ih hm.2]

theorem expr_lower_rename (env : Env) {old new : Ident} (r : Ref) (e : Expr) (fresh : new ∉ e.names)
    (site : Site) :
    (e.rename old new).lower (signature := signature) (assign env new r) site = e.lower (assign env old r) site := by
  induction e generalizing site with
  | name n =>
    by_cases h : n = old
    · simp [Expr.rename, Expr.lower, h, assign_self]
    · have : n ≠ new := fun e => fresh (by simp [Expr.names, e])
      simp [Expr.rename, Expr.lower, h, assign_ne env this, assign_ne env h]
  | bool => rfl
  | prime e ih => simp only [Expr.rename, Expr.lower, ih fresh]
  | eq l r' ihl ihr =>
    simp only [Expr.names, List.mem_append, not_or] at fresh
    simp only [Expr.rename, Expr.lower, ihl fresh.1, ihr fresh.2]

theorem act_lower_rename (env : Env) {old new : Ident} (r : Ref) (p : Act) (fresh : new ∉ p.names)
    (site : Site) :
    (p.rename old new).lower (signature := signature) (assign env new r) site = p.lower (assign env old r) site := by
  induction p generalizing site with
  | data e => simp only [Act.rename, Act.lower, Expr.scoped, expr_lower_rename env r e fresh]
  | conj l r' ihl ihr =>
    simp only [Act.names, List.mem_append, not_or] at fresh
    simp only [Act.rename, Act.lower, ihl fresh.1, ihr fresh.2]

theorem fml_lower_rename (coord : Site → BindingId) {old new : Ident} (r : Ref) (F : Fml)
    (fresh : new ∉ F.names) (env : Env) (site : Site) :
    (F.rename old new).lower (signature := signature) (assign env new r) coord site =
      F.lower (assign env old r) coord site := by
  induction F generalizing env site with
  | state p => simp only [Fml.rename, Fml.lower, act_lower_rename env r p fresh]
  | conj l r' ihl ihr | implies l r' ihl ihr =>
    simp only [Fml.names, List.mem_append, not_or] at fresh
    simp only [Fml.rename, Fml.lower, ihl fresh.1, ihr fresh.2]
  | always p ih => simp only [Fml.rename, Fml.lower, ih fresh]
  | boxAction action subscript =>
    simp only [Fml.names, List.mem_append, not_or] at fresh
    simp only [Fml.rename, Fml.lower, Expr.scoped, act_lower_rename env r action fresh.1,
      expr_lower_rename env r subscript fresh.2]
  | hidden kind binder body ih =>
    simp only [Fml.names, List.mem_cons, not_or] at fresh
    have binderNew : binder ≠ new := Ne.symm fresh.1
    by_cases h : binder = old
    · subst h
      simp only [Fml.rename, ite_true, Fml.lower, assign_assign, assign_comm env binderNew.symm,
        fml_lower_bind_not_mem coord r body fresh.2]
    · simp only [Fml.rename, h, ite_false, Fml.lower, assign_comm env binderNew.symm,
        assign_comm env (Ne.symm h), ih fresh.2]

theorem fml_lower_renameBinder (coord : Site → BindingId) (env : Env) (site : Site) (kind : Quantifier)
    {old new : Ident} (body : Fml) (fresh : new ∉ body.names) :
    (Fml.hidden kind new (body.rename old new)).lower (signature := signature) env coord site =
      (Fml.hidden kind old body).lower env coord site := by
  simp only [Fml.lower, fml_lower_rename coord _ body fresh]

/-! ## Declaration identity: site coordinates are admissible -/

theorem child_moduleId (site : Site) (step : Step) : (child site step).moduleId = site.moduleId := rfl

theorem child_length (site : Site) (step : Step) :
    (child site step).path.length = site.path.length + 1 := by
  simp [child]

theorem admissible_declared (F : Fml) (env : Env) (site : Site)
    (below : ∀ spelling path, env spelling = .flexible (.declared ⟨site.moduleId, path⟩) →
      path.length ≤ site.path.length) :
    F.Admissible env .declared site := by
  induction F generalizing env site with
  | state | boxAction => trivial
  | conj l r ihl ihr | implies l r ihl ihr =>
    refine ⟨ihl _ _ fun m p h => ?_, ihr _ _ fun m p h => ?_⟩ <;>
      · rw [child_length]; exact Nat.le_succ_of_le (below m p h)
  | always p ih => exact ih _ _ fun m p h => by rw [child_length]; exact Nat.le_succ_of_le (below m p h)
  | hidden kind binder body ih =>
    refine ⟨fun m _ h => ?_, ih _ _ fun m p h => ?_⟩
    · have := below m _ h
      simp at this
      omega
    · rw [child_length]
      by_cases hm : m = binder
      · subst hm
        rw [assign_self] at h
        cases h
        exact Nat.le_of_eq (child_length site _)
      · rw [assign_ne env hm] at h
        exact Nat.le_succ_of_le (below m p h)

/-! ## Instantiation is the pullback along the substitution's state map -/

theorem holds_existsFlex_map {S T : Type u} (g : T → S) (p : Formula (T × V)) (q : Formula (S × V))
    (h : ∀ τ, p.Holds τ 0 ↔ q.Holds (τ.map fun z => (g z.1, z.2)) 0) (σ : Behavior T) (n : Nat) :
    (Formula.existsFlex p).Holds σ n ↔ (Formula.existsFlex q).Holds (σ.map g) n := by
  show hide (fun τ => p.Holds τ 0) (σ.suffix n) ↔ hide q.Sat ((σ.suffix n).map g)
  rw [← hide_map_iff g (Formula.sat_stutterInvariant q)]
  exact exists_congr fun τ => and_congr_right fun _ => h τ

theorem denote_map (B : Booleans V) (F : Fml) {S T : Type u} (val : S → Ident → V) (g : T → S)
    (σ : Behavior T) (n : Nat) :
    (F.denote B fun t => val (g t)).Holds σ n ↔ (F.denote B val).Holds (σ.map g) n := by
  induction F generalizing S T n with
  | state | boxAction => exact Iff.rfl
  | conj l r ihl ihr => exact and_congr (ihl val g σ n) (ihr val g σ n)
  | implies l r ihl ihr =>
    exact not_congr (and_congr (ihl val g σ n) (not_congr (ihr val g σ n)))
  | always p ih => exact forall_congr' fun j => imp_congr_right fun _ => ih val g σ j
  | hidden kind binder body ih =>
    have inner := fun τ => ih (fun z : S × V => assign (val z.1) binder z.2)
      (fun z : T × V => (g z.1, z.2)) τ 0
    cases kind with
    | «forall» =>
      exact not_congr (holds_existsFlex_map g
        (Formula.neg (body.denote B fun z : T × V => assign (val (g z.1)) binder z.2))
        (Formula.neg (body.denote B fun z : S × V => assign (val z.1) binder z.2))
        (fun τ => not_congr (inner τ)) σ n)
    | «exists» => exact holds_existsFlex_map g _ _ inner σ n

theorem lower_instance (I : Interpretation V signature) (ρ : RigidEnv V) (coord : Site → BindingId)
    (F : Fml) (site : Site) (host home : Env) (g : State V → State V)
    (hostAdm : F.Admissible host coord site) (homeAdm : F.Admissible home coord site)
    (agree : ∀ spelling s, (host spelling).read ρ s = (home spelling).read ρ (g s)) (σ : Behavior (State V)) :
    ((F.lower host coord site).toFormula I ρ).Sat σ ↔ ((F.lower home coord site).toFormula I ρ).Sat (σ.map g) := by
  unfold Form.toFormula Form.toFormulaWith
  rw [fml_lower_toFormulaIn I ρ _ coord F host site hostAdm, fml_lower_toFormulaIn I ρ _ coord F home site homeAdm]
  have : host.valuation ρ id = fun s => home.valuation ρ id (g s) :=
    funext fun s => funext fun m => agree m s
  rw [this]
  exact denote_map I.booleans F _ g σ 0

end Silmaril.Proofs.Logic.Temporal.TLA.AlphaRenaming.Hidden
