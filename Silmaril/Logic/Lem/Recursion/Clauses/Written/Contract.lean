module

public import Silmaril.Logic.Lem.Recursion.Clauses.Written.Defs

/-! # Equations at the original operands, including the recursive locals -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Clauses.Written
open Core Elaboration Reconstruction Expression
open Source.Written (decl)
open Source.Written.Curried (singleton singletonTrees)
variable {w v : World} {t : Surface.Target} {s : Scope} {ts : Surface.Targets} {loc : Surface.Span}
  {b : Source.Binding} {e : Extension w v} {I : TypeModel}

abbrev Meanings (l : Lexicon w t) (s : Scope) (ps : List String) (D : TypeModel) :=
  (δ : TyEnv ps.length) → Handler (l.forms s ps) (@Site.Value ps D δ)

def Assumptions (l : Lexicon w t) (s : Scope) (ps : List String) (M : @Model I w.frag)
    (m : Meanings l s ps I) : Prop :=
  M.reduct w.data = Data.model ∧ M.reduct w.lists = Lists.model ∧
    ∀ δ, Realizes M δ (l.code s ps) (l.ready s ps) (m δ)

theorem designated (l : Lexicon w t) (ps : List String) :
    Assumptions l s ps w.runtime (l.meaning s ps) :=
  let on : w.rules.isSome := by simp [l.on]
  ⟨w.dataLaw on, w.listsLaw on, l.realizes s ps⟩

def Single.Equation (g : Single t e s b) (M : Model w.frag) (m : Meanings g.lex s [] I)
    (δ : TyEnv 0) (f : Val δ g.type) : Prop :=
  f = g.full.tree.denote (ps := []) M δ (m δ) ((emptyEnv δ).push f)

/-- The peer sees the same two candidates. Both list cases use the
original pattern binders. No compiled fold occurs in these equations. -/
def Three.Equations (g : Three t e s) (M : Model w.frag) (m : Meanings g.lex s [] I)
    (δ : TyEnv 0) (f : Val δ (fn g.a g.b)) (h : Val δ g.peer) : Prop :=
  let ρ := ((emptyEnv δ).push (a := fn g.a g.b) f).push (a := g.peer) h
  h = g.other.tree.denote (ps := []) M δ (m δ) ρ ∧
    f [] = g.zero.tree.denote (ps := []) M δ (m δ) ρ ∧
    ∀ (x : Val δ g.a) (xs : List (Val δ g.a)), f (x :: xs) =
      g.more.tree.denote (ps := []) M δ (m δ) (((((emptyEnv δ).push x).push (a := .list g.a) xs).push f).push h)

inductive Contract (t : Surface.Target) : Whole.Contract where
  | single {w v : World} {e : Extension w v} {s loc ts b} (g : Single t e s b) (active : selected t ts) :
      Contract t e s (decl loc ts [b]) (publication [b]) (singleton b (context g.operand.body))
  | three {w v : World} {e : Extension w v} {s loc ts} (g : Three t e s) (active : selected t ts) :
      Contract t e s (decl loc ts g.rows.bindings) (publication g.rows.bindings) g.entries.plan

def Single.installation (g : Single t e s b) (active : selected t ts) :
    Whole.Installation (Contract t) e s (decl loc ts [b]) (publication [b]) :=
  ⟨_, .single g active, singletonTrees g.operand.body.tree⟩

def Three.installation (g : Three t e s) (active : selected t ts) :
    Whole.Installation (Contract t) e s (decl loc ts g.rows.bindings) (publication g.rows.bindings) :=
  ⟨_, .three g active, g.entries.trees⟩

def Single.Solves (g : Single t e s b) (N : Interpretation v.frag) : Prop :=
  letI := N.types
  let M := N.terms.reduct e.hom
  N.terms _ g.exported.symbol = g.code.value M ∧
    ∀ m, Assumptions g.lex s [] M m → ∀ δ f, g.Equation M m δ f ↔ f = N.terms _ g.exported.symbol δ

def Three.Solves (g : Three t e s) (N : Interpretation v.frag) : Prop :=
  letI := N.types
  let M := N.terms.reduct e.hom
  N.terms _ g.first.symbol = (g.compiled.body w.data w.lists).value M ∧
    N.terms _ g.second.symbol = g.group.peer.value M ∧
    ∀ m, Assumptions g.lex s [] M m →
      (∀ δ, g.Equations M m δ (N.terms _ g.first.symbol δ) (N.terms _ g.second.symbol δ)) ∧
      ClosedTargets (g.group.sides e.hom (w.lists.comp e.hom) g.first.symbol g.second.symbol) N.terms

inductive Aligned (t : Surface.Target) {w v : World} {e : Extension w v} {s : Scope} (N : Interpretation v.frag) :
    {d : Surface.Decl} → {p : Publication} → Whole.Installation (Contract t) e s d p → Prop where
  | single {loc : Surface.Span} {ts : Surface.Targets} {b : Source.Binding} (g : Single t e s b) (ok : selected t ts) :
      g.Solves N → Aligned t N (g.installation (loc := loc) ok)
  | three {loc : Surface.Span} {ts : Surface.Targets} (g : Three t e s) (ok : selected t ts) :
      g.Solves N → Aligned t N (g.installation (loc := loc) ok)

def meaning (t : Surface.Target) : Standard.Denotation.Whole.Meaning (Contract t) := fun x N => Aligned t N x

end Silmaril.Logic.Lem.Recursion.Clauses.Written
