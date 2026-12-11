module

public import Silmaril.Logic.Lem.Reconstruction.Language.Groups.Lowering
import Silmaril.Logic.Lem.Datatype.Operators.Transport
import Silmaril.Logic.Lem.Directives.Inline.Thms

namespace Silmaril.Logic.Lem.Reconstruction.Language.Groups.Proofs
open Core Elaboration Indreln.Binders
open Pattern (Locals)

variable {n k : Nat} {F : Fragment} {D : TypeModel} {g : Store} {s : Scope}
  {sp : Surface.Span} {ts : Surface.Targets} {a : Ty n}
  (M : @Model D F) (δ : TyEnv n)

private theorem eval_abstract (l ds : Locals n) (t : Term F (push l ds).ctx a)
    (ρ : Env δ l.ctx) (xs : Env δ ds.ctx) :
    Curried.uncurry δ ds.ctx a ((abstract l ds t).eval M δ ρ) xs = t.eval M δ (pushEnv ρ ds xs) := by
  induction ds generalizing l with
  | nil => rfl
  | cons d ds ih => exact ih (d :: l) t (ρ.push (xs 0)) (fun j => xs j.succ)

private theorem eval_outward {l : Locals n} {ls} {Γ : Ctx n ls.length}
    (p : Pattern.Linker.SameScope l ls Γ) (t : Term F l.ctx a) (ρ : Env δ Γ) :
    (p.outward t).eval M δ ρ = t.eval M δ (p.env δ ρ) := by
  rw [← p.eval_inward, p.in_out]

private theorem eval_restore {Γ : Ctx n k} {ds : Locals n} (refs : Refs F ds Γ)
    (t : Term F Γ (Ty.arrows ds.ctx a)) (xs : Env δ ds.ctx) :
    Curried.uncurry δ ds.ctx a ((restore refs t).value M δ) xs =
      Curried.uncurry δ ds.ctx a (t.eval M δ (fun i => Curried.uncurry δ ds.ctx _ ((refs i).value M δ) xs)) xs := by
  let empty : Ctx n 0 := Fin.elim0
  let ρ : Env δ empty := fun i => i.elim0
  have args : (fun j => ((inner empty ds.ctx).var j).eval M δ (extend ρ xs)) = xs :=
    funext fun j => (eval_rename M δ (.var j) (inner empty ds.ctx) (extend ρ xs)).trans (congrFun (pull_inner δ ρ xs) j)
  have peer (i) : (Term.apps (rename (outer empty ds.ctx) (refs i)) (inner empty ds.ctx).var).eval M δ (extend ρ xs) =
      Curried.uncurry δ ds.ctx (Γ i) ((refs i).value M δ) xs := by
    erw [Term.eval_apps, args, eval_rename, pull_outer]
    rfl
  unfold restore Term.value
  erw [Classes.eval_abstractArgs, Term.eval_apps, args, Directives.Inline.eval_subst, funext peer]
  rfl

private theorem eval_cast {Γ : Ctx n k} {b : Ty n} (e : a = b) (u : Term F Γ b) (ρ : Env δ Γ) :
    e ▸ ((e.symm ▸ u : Term F Γ a).eval M δ ρ) = u.eval M δ ρ := by cases e; rfl

private theorem congr_app {α β γ : Type} {f : α → γ} {g : β → γ} {x : α} {y : β}
    (e : HEq f g) (i : HEq x y) : f x = g y := by cases i; cases e; rfl

namespace Recursive
variable {bs : List Binding} {h : Recursive g s bs} {v : h.header.Index}
  {M : @Model D F} {O : @Pattern.Observations D} {R : Pattern.Resolver M h.params.length}
  (b : h.Decisions v R) (refs : Refs F (h.header.dicts v) (h.header.types v))
  {ops : PatternOps D} {u : (h.plan (sp := sp) (ts := ts)).Value (D := D)}
  (law : b.Agrees ops u)

include law

private theorem value (δ : TyEnv h.params.length) (ds : Env δ (h.header.dicts v).ctx)
    (i : Fin h.rows.names.length) (args : Env δ (h.inputs v i)) :
    Curried.uncurry δ _ _ (h.arrow v i ▸
      (Curried.uncurry δ _ _ ((b.sides refs i).2.value M δ) ds)) args =
    (h.patterns v i).select (ops δ) (h.rhs u v δ i)
      (h.env v δ (h.header.apply v δ (fun j => (refs j).value M δ) ds) ds)
      (Pattern.Expression.pack δ (h.inputs v i) args) ((h.result v i).denote δ).point := by
  obtain ⟨p, children⟩ := law δ i
  have same := congr_app (Patterns.Arms.selects p (h.result v i)).symm children
  unfold Recursive.Decisions.sides
  erw [eval_restore, eval_outward, eval_abstract, Recursive.Decisions.term, eval_cast,
    Recursive.Decisions.decision, Pattern.Source.functionCode_select, same]
  rfl

public theorem targets (covers : h.Hits ops v) :
    Recursion.ClosedTargets (b.sides refs) M ↔
    ∀ δ ds, h.Equations ops u v δ (h.header.apply v δ (fun i => (refs i).value M δ) ds) ds := by
  rw [Recursion.closedTargets_iff]
  constructor
  · intro ok δ ds i args
    obtain ⟨j, ρ, hit⟩ := covers δ (h.header.apply v δ (fun i => (refs i).value M δ) ds) ds i args
    refine ⟨j, ρ, hit, ?_⟩
    have e := (value b refs law δ ds i args).trans (Patterns.Arms.select_eq hit _ _)
    rw [← ok i δ] at e
    exact e.symm
  · intro ok i δ
    have inner (ds) (args) := ok δ ds i args
    have each (ds : Env δ (h.header.dicts v).ctx) :
        Curried.uncurry δ _ _ ((b.sides refs i).2.value M δ) ds =
          Curried.uncurry δ _ _ ((refs i).value M δ) ds := by
      have eq (args : Env δ (h.inputs v i)) :
          Curried.uncurry δ _ _ (h.arrow v i ▸ Curried.uncurry δ _ _ ((b.sides refs i).2.value M δ) ds) args =
          Curried.uncurry δ _ _ (h.arrow v i ▸ Curried.uncurry δ _ _ ((refs i).value M δ) ds) args := by
        obtain ⟨j, ρ, hit, rhs⟩ := inner ds args
        exact ((value b refs law δ ds i args).trans (Patterns.Arms.select_eq hit _ _)).trans rhs
      have e := congrArg (Curried.curry δ (h.inputs v i) (h.result v i)) (funext eq)
      rw [Datatype.curry_uncurry, Datatype.curry_uncurry] at e
      exact eq_of_heq ((eqRec_heq _ _).symm.trans ((heq_of_eq e).trans (eqRec_heq _ _)))
    have e := congrArg (Curried.curry δ (h.header.dicts v).ctx (h.header.types v i)) (funext each)
    rw [Datatype.curry_uncurry, Datatype.curry_uncurry] at e
    exact e.symm

end Recursive

namespace Relations
open Indreln.Source.Positive (toCore toSource)

private theorem uncast {d l} {Δ : Ctx n d} (eq : d = l)
    (t : Term F (eq ▸ Δ) a) (ρ : Env δ Δ) :
    (toCore eq t).eval M δ ρ = t.eval M δ (toSource eq ρ) := by cases eq; rfl

private theorem inward {l : Locals n} {ls} {Γ : Ctx n ls.length}
    (p : Pattern.Linker.SameScope l ls Γ) (t : Term F Γ a) (ρ : Env δ l.ctx) :
    (p.inward t).eval M δ ρ = t.eval M δ (Pattern.Source.toScope p δ ρ) := by
  rw [← p.eval_inward]
  simp only [Pattern.Linker.SameScope.env, Pattern.Source.toScope, cast_cast, cast_eq]

private theorem closed_term {d} {Γ : Ctx n d} (t : Term F Fin.elim0 a) (ρ : Env δ Γ) :
    (rename (fun j => j.elim0) t).eval M δ ρ = t.value M δ := by
  rw [eval_rename, Term.value]
  exact congrArg _ (funext fun i => i.elim0)

variable {ms : List Surface.Relation} {rs : List Surface.Rule} {h : Relations g s ms rs}
  {v : h.header.Index} {b : h.Code v F} {M : @Model D F} {δ : TyEnv h.params.length}
  {u : (h.plan (sp := sp) (ts := ts)).Value (D := D)} (ok : b.Agrees M δ u)
  (Y : Indreln.Relations D (h.sig v) δ)
include ok

private theorem value (x : Indreln.Source.Coverage.Slot rs) (ρ : Env δ (h.rule v x.1).locals) :
    (b.operand x).eval M δ (extend (Indreln.characteristic Y) ρ) =
    h.value u v x δ (h.env v δ (b.dicts M δ) Y x.1 ρ) := by
  unfold Relations.Code.operand
  erw [uncast, eval_outward, Term.eval_apps, eval_abstract, inward, ok x]
  simp only [closed_term]
  rfl

private theorem enabled (i : Fin rs.length) (ρ : Env δ (h.rule v i).locals) :
    (b.rule i).enabled M δ Y ρ ↔ h.Enabled u v δ (b.dicts M δ) Y i ρ :=
  Iff.of_eq (congrArg (fun f : Bool => f = true) (value ok Y ⟨i, none⟩ ρ))

private theorem result (i : Fin rs.length) (ρ : Env δ (h.rule v i).locals) :
    (b.rule i).result M δ Y ρ = h.result u v δ (b.dicts M δ) Y i ρ := by
  apply congrArg (Sigma.mk (h.rule v i).member)
  exact funext fun j => value ok Y ⟨i, some (j.cast (h.rule v i).arity.symm)⟩ ρ

public theorem closed :
    Indreln.Positive.Closed M δ b.clauses Y ↔ h.Closed u v δ (b.dicts M δ) Y := by
  constructor
  · intro c i ρ on
    rw [← result ok Y i ρ]
    exact c _ (List.mem_ofFn.mpr ⟨i, rfl⟩) ρ ((enabled ok Y i ρ).mpr on)
  · intro c r mem
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
    intro ρ on
    change ((b.rule i).result M δ Y ρ).holds Y
    rw [result ok Y i ρ]
    exact c i ρ ((enabled ok Y i ρ).mp on)

end Relations

namespace Destructure
variable {O : @Pattern.Observations D}

private theorem transfer {l l' : Locals n} (e : l = l') (m : Option (@Env _ _ D δ l.ctx))
    (ρ : Env δ l'.ctx) :
    (e ▸ m : Option (Env δ l'.ctx)) = some ρ ↔ m = some (e.symm ▸ ρ : Env δ l.ctx) := by
  cases e; rfl

private theorem chain {l m r : Locals n} (e : l = m) (f : m = r) (ρ : @Env _ _ D δ l.ctx) :
    (e.trans f ▸ ρ : Env δ r.ctx) = (f ▸ (e ▸ ρ : Env δ m.ctx) : Env δ r.ctx) := by
  cases e; cases f; rfl

private theorem projection {p : Pattern.Pat M a} {t : Pattern.Closed F a} {l : Locals n}
    (e : p.scope [] = l) {ρ : Env δ (p.scope []).ctx}
    (hit : p.Matches δ (t.value M δ) [] (fun i => i.elim0) ρ) (i : Fin l.length) :
    ((e ▸ Pattern.Linker.project p t : (j : Fin l.length) → Term F Fin.elim0 (l.ctx j)) i).value M δ =
      (e ▸ ρ : Env δ l.ctx) i := by
  cases e
  exact p.eval_feed (l := []) δ t (.var i) _ ρ hit

variable {b : Binding} {h : Destructure g s ts b} {M : @Model D F}
  {p : Pattern.Pat M h.type} {term : Pattern.Closed F h.type} {ops : PatternOps D}
  {u : (h.plan (sp := sp)).Value (D := D)} {N : Model h.publish.frag}

public theorem iff_hits (pat : ∀ δ, Patterns.Implements (ops δ) h.pat.tree p)
    (init : ∀ δ, term.value M δ = u (0 : Fin 1) () δ (fun i => i.elim0))
    (eq : p.scope [] = h.bound) (saved : h.Published p term eq N) :
    h.Means ops N u ↔ Pattern.Linker.Hits p term := by
  let e : h.bound ++ [] = p.scope [] := (List.append_nil _).trans eq.symm
  constructor
  · intro yes δ
    obtain ⟨ρ, hit, _⟩ := yes δ
    refine ⟨e ▸ ρ, (Patterns.Binds.match_iff (pat δ) e _ _ _).mp ?_⟩
    rw [init, hit]
    exact (transfer δ e _ _).mpr (congrArg some (chain δ e e.symm ρ))
  · intro yes δ
    obtain ⟨ρ, hit⟩ := yes δ
    have m := (Patterns.Binds.match_iff (pat δ) e _ _ _).mpr hit
    refine ⟨e.symm ▸ ρ, ?_, ?_⟩
    · rw [← init]
      exact (transfer δ e _ _).mp m
    · intro i
      obtain ⟨f, key⟩ := saved i
      refine ⟨f, (congrFun key δ).trans ?_⟩
      have env : (eq ▸ ρ : Env δ h.bound.ctx) = (List.append_nil h.bound ▸ e.symm ▸ ρ : Env δ h.bound.ctx) :=
        chain δ e.symm (List.append_nil h.bound) ρ
      exact (projection M δ eq hit i).trans (congrFun env i)

end Destructure

public theorem realized {v : Store} {t d p plan} (r : Rule t g s d p v plan) {ops : PatternOps D}
    {A : @Model D g.frag} {B : Model v.frag} {X : Model (Qualified.fragment g)} {Y : Model (Qualified.fragment v)}
    {u : plan.Value (D := D)} (ok : r.Realized ops A B X Y u) : r.Means ops A B X Y u := by
  cases r with
  | pattern h _ =>
    obtain ⟨_, _, _, _, _, eq, pat, init, saved, hit⟩ := ok
    exact (Destructure.iff_hits pat init eq saved).mpr hit
  | recursive h _ =>
    intro ν η
    obtain ⟨_, _, _, _, b, refs, seen, agree, hits, sol⟩ := ok ν
    exact ⟨_, seen η, ((Recursive.targets b refs agree hits).mp sol) η⟩
  | relations h _ _ =>
    refine ⟨?_, ok.1⟩
    intro ν η
    obtain ⟨xs, seen, interp⟩ := ok.2 ν η
    refine ⟨xs, seen, ?_⟩
    intro ds
    obtain ⟨_, M, b, dict, agree, mono, observed⟩ := interp ds
    have eq := funext fun i => (observed i).trans (Indreln.Positive.Compile.value_eq M η b.clauses mono i)
    rw [eq, Indreln.relations_characteristic, ← dict]
    simp only [← Relations.closed agree]
    exact Indreln.Positive.isLeast _ _ _ mono

end Silmaril.Logic.Lem.Reconstruction.Language.Groups.Proofs
