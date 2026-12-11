module

public import Silmaril.Logic.Lem.Reconstruction.Language.Scope
import Silmaril.Proofs.Logic.Lem.Reconstruction.Language.Scopes

/-! # Reconstruction with lexical pattern guards at every depth -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language
open Core Elaboration Expression

variable {g : Store} {ns : Namespace} {ps ls : List String} {X : Forms ps}
    {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode} {a : Ty ps.length}

/-- Keep the same extension, original expression, full context and result type. -/
theorem Store.judges_iff :
    Judges g ns ps X ls Γ e a ↔ Nonempty {t : Tree g.lookup ns ps X ls Γ e a // Scoped t} :=
  ⟨Proofs.makeScoped, fun ⟨t, h⟩ => Proofs.judges t h⟩

variable {c : Demand} {d : Surface.Decl} {p : Plan d} {s : Scope}

theorem Demand.judges_iff : c.Judges g ns e ↔ Nonempty (c.Term g ns e) := Store.judges_iff

theorem Demand.Judges.typed (h : c.Judges g ns e) : c.Typed g ns e := by
  obtain ⟨t⟩ := Demand.judges_iff.mp h
  exact Demand.typed_iff.mpr ⟨t.val⟩

/-- Recover all occurrences, including every permitted size assignment. -/
theorem Plan.judges_iff : p.Judges g s ↔ Nonempty (p.Terms g s) :=
  ⟨fun h => ⟨fun i ν => Classical.choice (Demand.judges_iff.mp (h i ν))⟩,
   fun ⟨ts⟩ i ν => Demand.judges_iff.mpr ⟨ts i ν⟩⟩

theorem Plan.Judges.typed (h : p.Judges g s) : p.Typed g s := fun i ν => (h i ν).typed

/-- For a registered nominal constructor the domains and result are one
specialization of its declaration. In particular, arity is invariant. -/
theorem Patterns.Constructor.specialization {p : Surface.Path} {k n m c ws vs} {a : Ty m}
    {ds : List (Ty n)} {us : List (Ty m)}
    (known : g.known k ⟨n, ds.foldr Ty.arr (.named c ws vs)⟩)
    (read : Patterns.Constructor ns g.values p k us a) :
    ∃ σ : Fin n → Ty m,
      us = ds.map (·.subst σ) ∧ a = (Ty.named c ws vs).subst σ :=
  Proofs.specialization known read

/-- A visible nullary constructor cannot introduce a fresh variable,
even with an alternative instantiation of its type parameters. -/
theorem Variable.nullary {x k n c ws ts} (free : x ∉ ls) (resolved : ns.constructorAt [x] = some k)
    (known : g.known k ⟨n, .named c ws ts⟩) : ¬ Variable g ns ls x :=
  Proofs.nullary free resolved known

variable {sizes : List (String × Nat)} {foreign : Bool} {r : Ty ps.length}
    {x : Surface.Name} {arg : Surface.Pattern} {args : List Surface.Pattern}
    {values : List (Key × Scheme)} {notes : Patterns.Notes}
    {b : Surface.Binding Surface.Expr} {body : Surface.Expr} {k : Key}

/-- In the fixed language, *every* scoped reading of a visible constructor
let uses the single original pattern row and its own continuation scope. -/
theorem Scoped.constructor_let {t : Tree g.lookup ns ps (forms g ns ps sizes foreign) ls Γ (.letIn b body) r}
    (ok : Scoped t) (head : b.head = .function x args) (ctor : ns.constructorAt [x.val] = some k) :
    ∃ (l : Pattern.Locals ps.length) (a : Ty ps.length) (s : Pattern.Linker.SameScope l ls Γ)
      (A : Patterns.Arms ns ps sizes l a [((Patterns.localBinding ns b).1, body)] g.values g.ordinary) (cs : _),
      t = .form (.inl (Patterns.Form.input s (.letIn b body) A)) cs :=
  Proofs.constructor_let ok head ctor

/-- The annotation applies to the initializer in the preceding scope. -/
theorem Patterns.localBinding_constructor (head : b.head = .function x args) (ctor : ns.constructorAt [x.val] = some k) :
    Patterns.localBinding ns b = (⟨x.span, .app ⟨x, []⟩ args⟩, annotate b.annotation b.body) :=
  Proofs.ctor_input head ctor

/-- Recover every payload pattern in source order. All see the same
outer scope, which cannot shadow the applied constructor. -/
theorem Patterns.Reads.applied_constructor {t : Patterns.Tree a} (head : b.head = .function x (arg :: args))
    (ctor : ns.constructorAt [x.val] = some k)
    (read : Patterns.Reads ns values ps sizes ls (Patterns.localBinding ns b).1 t notes) :
    x.val ∉ ls ∧ ∃ (ts : Ctx ps.length (args.length+1)) (pats : ∀ i, Patterns.Tree (ts i)),
      Patterns.Constructor ns values ⟨x, []⟩ k (List.ofFn ts) a ∧
      (∀ i, Patterns.Reads ns values ps sizes ls ((arg :: args).get i) (pats i) notes) ∧
      t = .via (.ctor k a _) (.packed ts pats) :=
  Proofs.applied_constructor head ctor read

/-- The alternative pattern rule for a local function keeps the annotation
inside the parameter binders, just as `bindingRhs` does. -/
theorem Patterns.localBinding_function (head : b.head = .function x args) (no : ns.constructorAt [x.val] = none) :
    Patterns.localBinding ns b = (⟨x.span, .app ⟨x, []⟩ []⟩, curry args (annotate b.annotation b.body)) :=
  Proofs.named_input head no

/-- Only the function name enters the continuation, even via the pattern rule. -/
theorem Patterns.Reads.local_function {t : Patterns.Tree a} (head : b.head = .function x args)
    (no : ns.constructorAt [x.val] = none)
    (read : Patterns.Reads ns values ps sizes ls (Patterns.localBinding ns b).1 t notes) :
    t = .bind x.val :=
  Proofs.function_bind head no read

/-- An applied constructor must specialize to exactly this many arguments
and the initializer must have its nominal result type in the original context. -/
theorem Judges.applied_constructor (ok : Judges g ns ps (forms g ns ps sizes foreign) ls Γ (.letIn b body) r)
    (head : b.head = .function x (arg :: args)) (ctor : ns.constructorAt [x.val] = some k) :
    x.val ∉ ls ∧ ∃ (a : Ty ps.length) (ts : Ctx ps.length (args.length+1)),
      Patterns.Constructor ns g.values ⟨x, []⟩ k (List.ofFn ts) a ∧
      Judges g ns ps (forms g ns ps sizes foreign) ls Γ (annotate b.annotation b.body).val a :=
  Proofs.judges_ctor ok head ctor

variable {D : TypeModel} {O : @Pattern.Observations D} {F : Fragment} {M : Model F}
  {R : Pattern.Resolver M ps.length} {src : Surface.Expr} {rows : Pattern.Expression.Rows}

/-- Any implementation sharing the input and rows (as required by
`Patterns.Aligned.input`) agrees on the role of a nonempty let head. -/
theorem Patterns.Input.resolver_role (head : b.head = .function x (arg :: args))
    (h : Patterns.Input ns (.letIn b body) src rows)
    (i : Pattern.Linker.Input R (.letIn b body) src rows) :
    (R.head? ⟨x, []⟩).isSome = (ns.constructorAt [x.val]).isSome :=
  Proofs.resolver_role head h i

end Silmaril.Logic.Lem.Reconstruction.Language
