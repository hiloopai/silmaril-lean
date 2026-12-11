module

public import Silmaril.Logic.Lem.Recursion.Spine.Search.Adapter
public import Silmaril.Logic.Lem.Recursion.Spine.Search.Thms
public import Silmaril.Logic.Lem.Recursion.Clauses.Written.Contract

/-! # A written search with an open guard, a candidate and an explicit miss -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Search.Written
open Core Elaboration Reconstruction
open Recursion.Clauses.Written (Lexicon Meanings)
open Expression (Forms Handler)
variable {t : Surface.Target} {w v : World} {s : Scope} {b : Source.Binding}
  {e : Extension w v} {I : TypeModel}

/-- The recursive match needs only the written layout and the lexical
constructor scheme. Its guard can use any other expression profile. -/
structure Subject (known : Elaboration.Key → Scheme → Prop) (ns : Namespace) (b : Source.Binding) where
  layout : Layout ns b
  a : Ty 0
  k : Ty 0
  v : Ty 0
  ctor : ∃ key, ns.constructorAt (components layout.ctor) = some key ∧ known key ⟨0, .arr k (.arr v a)⟩

namespace Subject
variable {known : Elaboration.Key → Scheme → Prop} {ns : Namespace} (g : Subject known ns b) (δ : TyEnv 0)

abbrev oracle := type g.a g.k g.v
abbrev ctx := ((one g.oracle).push (.list g.a)).push g.k
def root : Expression.Site [] :=
  ⟨[g.layout.query, g.layout.xs, Source.name b], g.ctx, b.body.val, g.v⟩
def child : Expression.Site [] :=
  ⟨[g.layout.key, g.layout.query], (one g.k).push g.k, g.layout.test.val, .bool⟩

/-- Layout.rows fixes both patterns, the successful variable and both
recursive calls, each on the bound tail at the unchanged query. -/
inductive Match (g : Subject known ns b) : Forms [] where
  | rows : Match g g.root (fun _ : Fin 1 => g.child)

variable (make : @Val _ I δ (.arr (.prod g.k g.v) g.a))
  (miss : Val δ g.k → Val δ g.v)

/-- One source step. Test the constructor image, then the guard.
Both remaining nonempty cases delegate to the candidate. -/
noncomputable def step (test : @Expression.Site.Value [] I δ g.child)
    (f : Val δ g.oracle) (xs : List (Val δ g.a)) (q : Val δ g.k) : Val δ g.v :=
  open Classical in
  match xs with
  | [] => miss q
  | x :: rest =>
    if hit : ∃ y z, x = make (z, y) ∧ test (((emptyEnv δ).push q).push z) = true then hit.choose
    else f rest q

noncomputable def dispatch : Handler g.Match (@Expression.Site.Value [] I δ)
  | _, _, _, .rows, cs, ρ => g.step δ make miss (cs 0) (ρ (2 : Fin 3)) (ρ (1 : Fin 3)) (ρ (0 : Fin 3))

end Subject

structure Reading (t : Surface.Target) (e : Extension w v) (s : Scope) (b : Source.Binding) where
  lex : Lexicon w t
  enabled : (Search.rules lex.prepared.patterns t).Included lex.host
  origin : Origin lex.prepared.patterns w.frame s b
  test : lex.Result s [] [origin.layout.key, origin.layout.query] ((one origin.k).push origin.k)
    origin.layout.test.val origin.plan.compare
  exported : Source.Written.Inputs.Definition (sc := origin.scheme) e (s.key (Source.name b)) origin.plan.body

namespace Reading
variable (g : Reading t e s b) (δ : TyEnv 0)

abbrev subject : Subject (Expression.registered w.lookup) s.visible b where
  layout := g.origin.layout
  a := g.origin.a
  k := g.origin.k
  v := g.origin.v
  ctor := by
    obtain ⟨key, k, h⟩ := Option.bind_eq_some_iff.mp (Option.map_bind .. ▸ g.origin.binds)
    exact ⟨key, k, h⟩

abbrev oracle := type g.origin.a g.origin.k g.origin.v

def context : Whole.Context :=
  ⟨[], g.subject.root.locals, g.subject.ctx, g.origin.v, Forms.sum g.subject.Match (g.lex.forms s [])⟩

def tree : g.context.Tree w s.visible b.body.val :=
  .form (.inl (.rows (g := g.subject))) (fun _ => g.test.tree.mapForms Forms.right)

theorem lowers : g.origin.premise.Lowered (w := w) :=
  g.test.lowers (g.lex.licensed s [])

def Equation (miss : Val δ g.origin.k → Val δ g.origin.v) (M : @Model I w.frag)
    (m : Meanings g.lex s [] I) (f : Val δ g.oracle) : Prop :=
  ∀ xs q, f xs q = g.tree.denote (ps := []) M δ
    (Handler.sum (g.subject.dispatch δ (g.origin.plan.make.value M δ) miss) (m δ))
    ((((emptyEnv δ).push (a := g.oracle) f).push (a := .list g.origin.a) xs).push q)

open Indreln.Binders in
/-- The two ordered, nonempty cases. Both sides use the installed
recursive symbol, including the call on the tail. No nil equation. -/
def sides (_ : Unit) :
    let T := Pattern.Closed v.frag (.arr g.origin.a g.oracle)
    T × T :=
  let xs : Term v.frag (stepCtx g.origin.a) (.list g.origin.a) :=
    .app (.app ((Lists.cons _).map (w.lists.comp e.hom)) (.var 1)) (.var 0)
  let f := global (Γ := stepCtx g.origin.a) g.exported.symbol
  let step := Ordered.weaken (Δ := stepCtx g.origin.a) (g.origin.plan.step.map e.hom)
  (.lam (.lam (.app f xs)), .lam (.lam (.app (.app step (.var 1)) (.app f (.var 0)))))

end Reading
end Silmaril.Logic.Lem.Recursion.Spine.Search.Written
