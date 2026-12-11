module

public import Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Defs

/-! # A written curried body with separately checked arms -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written.Curried
open Core Reconstruction Reconstruction.Expression
open Elaboration (World Scope Premise DeclPremise)
open Spine.Ordered.Guarded (Args)

namespace Arguments
variable {n k : Nat} {I : TypeModel} {δ : TyEnv n} {t : Ty n}

/-- The formal slots here use application order. Each arm has its own
lexical context, including the recursive name and any pattern binders. -/
def ctx : {k : Nat} → {t : Ty n} → Args k t → Ctx n k
  | _, _, .done _ => Fin.elim0
  | _, _, .next a q => (ctx q).push a

def result : {k : Nat} → {t : Ty n} → Args k t → Ty n
  | _, _, .done a => a
  | _, _, .next _ q => result q

def apply : {k : Nat} → {t : Ty n} → (q : Args k t) → Val δ t → Env δ (ctx q) → Val δ (result q)
  | _, _, .done _, f, _ => f
  | _, _, .next _ q, f, ρ => apply q (f (ρ 0)) (fun i => ρ i.succ)

theorem injective (q : Args k t) : Function.Injective (apply (I := I) (δ := δ) q) := by
  induction q with
  | done => exact fun _ _ h => congrFun h (emptyEnv δ)
  | next a q ih =>
    exact fun f g h => funext fun (x : Val δ a) =>
      ih (a₁ := f x) (a₂ := g x) (funext fun (ρ : Env δ (ctx q)) => congrFun h (ρ.push x))

end Arguments

variable {w : World} {s : Scope} {ps : List String} {t : Ty ps.length} {b : Source.Binding}

abbrev Rows (w : World) (ps : List String) := List (Premise w.frag ps)
def sites (rows : Rows w ps) (i : Fin rows.length) := site (rows.get i)
abbrev Values {I : TypeModel} (rows : Rows w ps) (δ : TyEnv ps.length) :=
  (i : Fin rows.length) → (sites rows i).Value δ

/-- A row dispatcher is parametric in all row values and the oracle.
Only the specific dispatchers indexed by a checked source rule can
authorize an installation. -/
structure Dispatch (w : World) (ps : List String) (t : Ty ps.length) where
  rows : Rows w ps
  step : ∀ {I : TypeModel} (δ : TyEnv ps.length), Values (I := I) rows δ → Val δ t → Val δ t

variable (d : Dispatch w ps t)

def Dispatch.premises (s : Scope) := d.rows.map (DeclPremise.mk s.visible ps)

structure Parts (s : Scope) (d : Dispatch w ps t) where
  forms : Forms ps
  code : Handler forms (Site.Code w.frag)
  ok : Condition forms w.frag
  licensed : Licensed w s.visible code ok
  part : ∀ i : Fin d.rows.length, let c := d.rows.get i
    Read.Result w s.visible code ok c.locals c.ctx c.node c.term

/-- The arity is the number of written formals plus any implicit
dictionary. A functional result retains its remaining arrows. -/
structure Parameters (b : Source.Binding) (implicitNames : List String) (t : Ty ps.length) where
  formals : List String
  original : ∃ f pats, b.head = .function f pats ∧ pats.mapM Spine.binder = some formals
  distinct : (Source.name b :: formals).Nodup
  args : Args (implicitNames ++ formals).length t

variable {pre : List String} (q : Parameters (ps := ps) b pre t)

def Parameters.site : Site ps :=
  ⟨pre ++ q.formals, Arguments.ctx q.args, b.body.val, Arguments.result q.args⟩

inductive Branch (q : Parameters (ps := ps) b pre t) (d : Dispatch w ps t) : Forms ps where
  | rows : Branch q d q.site (sites d.rows)

variable {I : TypeModel} (δ : TyEnv ps.length)

def Branch.meaning (f : Val δ t) : Handler (Branch q d) (Site.Value δ)
  | _, _, _, .rows, cs => Arguments.apply q.args (d.step δ cs f)

def Dispatch.unfold (M : Model w.frag) (f : Val δ t) :=
  d.step δ (fun i => (d.rows.get i).term.eval M δ) f

def Dispatch.Equations (M : Model w.frag) (T : Model (Spine.decl t)) : Prop :=
  ∀ δ, let f := T _ .fresh δ
    f = d.unfold δ M f

variable {d} (r : Parts s d)

def Parts.context : Whole.Context :=
  ⟨ps, q.site.locals, q.site.ctx, q.site.type, Forms.sum (Branch q d) r.forms⟩

def Parts.tree : (r.context q).Tree w s.visible b.body.val :=
  .form (.inl (.rows (q := q) (d := d))) (fun i => (r.part i).tree.mapForms Forms.right)

/-- All candidate assignments, type instances and actual arguments.
The semantics invokes the child trees, without inspecting emitted terms. -/
def Parts.Equation (M : Model w.frag) (m : ∀ δ, Handler r.forms (Site.Value δ))
    (T : Model (Spine.decl t)) : Prop :=
  ∀ δ, let f := T _ .fresh δ
    Arguments.apply q.args f = (r.tree q).denote M δ (Handler.sum (Branch.meaning d q δ f) (m δ))

end Silmaril.Logic.Lem.Recursion.Source.Written.Curried
