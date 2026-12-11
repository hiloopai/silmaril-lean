module

public import Silmaril.Logic.Lem.Reconstruction.Language.Scope

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Proofs
open Core Elaboration Expression

variable {g : Store} {ns : Namespace} {ps ls : List String} {X : Forms ps}
    {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode} {a : Ty ps.length}

theorem judges (t : Tree g.lookup ns ps X ls Γ e a) (h : Scoped t) :
    Judges g ns ps X ls Γ e a := by
  induction t with
  | global r free res found =>
    exact .global r.args free res (by rw [← Store.registered, registered, found]; rfl) h
  | form op _ ih => exact .form op (fun i => ih i (h i))
  | var free loc => exact .var free loc
  | bool => exact .bool
  | paren _ ih => exact .paren (ih h)
  | block _ ih => exact .block (ih h)
  | typed ann _ ih => exact .typed ann (ih h)
  | binop _ ih => exact .binop (ih h)
  | cons _ ih => exact .cons (ih h)
  | app _ _ i j => exact .app (i h.1) (j h.2)
  | lam d dom _ ih => exact .lam h.1 d dom (ih h.2)
  | letIn rhs _ _ i j => exact .letIn h.1 rhs (i h.2.1) (j h.2.2)
  | ite _ _ _ i j k => exact .ite (i h.1) (j h.2.1) (k h.2.2)
  | pair _ _ i j => exact .pair (i h.1) (j h.2)
  | tuple _ _ i j => exact .tuple (i h.1) (j h.2)
  | nil => exact .nil
  | list _ _ i j => exact .list (i h.1) (j h.2)

theorem makeScoped (h : Judges g ns ps X ls Γ e a) :
    Nonempty {t : Tree g.lookup ns ps X ls Γ e a // Scoped t} := by
  induction h with
  | @global ls Γ p k s args free res known allowed =>
    let z : g.frag.Const s := ⟨k, known⟩
    exact ⟨.global ⟨s, z, args⟩ free res (Store.symbol z), allowed⟩
  | form op _ ih =>
    let cs := fun i => Classical.choice (ih i)
    exact ⟨.form op (fun i => (cs i).val), fun i => (cs i).property⟩
  | var free loc => exact ⟨.var free loc, trivial⟩
  | bool => exact ⟨.bool, trivial⟩
  | paren _ ih => obtain ⟨t, ht⟩ := ih; exact ⟨.paren t, ht⟩
  | block _ ih => obtain ⟨t, ht⟩ := ih; exact ⟨.block t, ht⟩
  | typed ann _ ih => obtain ⟨t, ht⟩ := ih; exact ⟨.typed ann t, ht⟩
  | binop _ ih => obtain ⟨t, ht⟩ := ih; exact ⟨.binop t, ht⟩
  | cons _ ih => obtain ⟨t, ht⟩ := ih; exact ⟨.cons t, ht⟩
  | lam free d dom _ ih => obtain ⟨t, ht⟩ := ih; exact ⟨.lam d dom t, free, ht⟩
  | app _ _ i j =>
    obtain ⟨t, ht⟩ := i; obtain ⟨u, hu⟩ := j; exact ⟨.app t u, ht, hu⟩
  | letIn free rhs _ _ i j =>
    obtain ⟨t, ht⟩ := i; obtain ⟨u, hu⟩ := j; exact ⟨.letIn rhs t u, free, ht, hu⟩
  | ite _ _ _ i j k =>
    obtain ⟨t, ht⟩ := i; obtain ⟨u, hu⟩ := j; obtain ⟨v, hv⟩ := k
    exact ⟨.ite t u v, ht, hu, hv⟩
  | pair _ _ i j =>
    obtain ⟨t, ht⟩ := i; obtain ⟨u, hu⟩ := j; exact ⟨.pair t u, ht, hu⟩
  | tuple _ _ i j =>
    obtain ⟨t, ht⟩ := i; obtain ⟨u, hu⟩ := j; exact ⟨.tuple t u, ht, hu⟩
  | nil => exact ⟨.nil, trivial⟩
  | list _ _ i j =>
    obtain ⟨t, ht⟩ := i; obtain ⟨u, hu⟩ := j; exact ⟨.list t u, ht, hu⟩

theorem specialization {p : Surface.Path} {k n m c ws vs} {a : Ty m}
    {ds : List (Ty n)} {us : List (Ty m)}
    (known : g.known k ⟨n, ds.foldr Ty.arr (.named c ws vs)⟩)
    (read : Patterns.Constructor ns g.values p k us a) :
    ∃ σ : Fin n → Ty m,
      us = ds.map (·.subst σ) ∧ a = (Ty.named c ws vs).subst σ := by
  obtain ⟨_, ⟨d, zs, ys, rfl⟩, sch, reg | ⟨missing, _⟩, σ, eq⟩ := read
  · cases Option.some.inj (known.symm.trans reg)
    refine ⟨σ, ?_⟩
    change Fin n → Ty m at σ
    change (ds.foldr Ty.arr (.named c ws vs)).subst σ = us.foldr Ty.arr (.named d zs ys) at eq
    clear known reg
    induction ds generalizing us with
    | nil => cases us with
      | nil => exact ⟨rfl, eq.symm⟩
      | cons => cases eq
    | cons u ds ih => cases us with
      | nil => cases eq
      | cons v us =>
        obtain ⟨rfl, h⟩ := Ty.arr.inj eq
        obtain ⟨rfl, he⟩ := ih h
        exact ⟨rfl, he⟩
  · cases known.symm.trans missing

theorem nullary {x k n c ws ts} (free : x ∉ ls) (resolved : ns.constructorAt [x] = some k)
    (known : g.known k ⟨n, .named c ws ts⟩) : ¬ Variable g ns ls x := by
  rintro (localName | absent | ⟨j, _, _, _, read⟩)
  · exact free localName
  · cases resolved.symm.trans absent
  · cases Option.some.inj (resolved.symm.trans read.1)
    obtain ⟨_, bad, _⟩ := specialization (ds := []) known read
    cases bad

variable {sizes : List (String × Nat)} {foreign : Bool} {r : Ty ps.length}
    {x : Surface.Name} {arg : Surface.Pattern} {args : List Surface.Pattern}
    {values : List (Key × Scheme)} {notes : Patterns.Notes}
    {b : Surface.Binding Surface.Expr} {body : Surface.Expr} {k : Key}

theorem constructor_let {t : Tree g.lookup ns ps (forms g ns ps sizes foreign) ls Γ (.letIn b body) r}
    (ok : Scoped t) (head : b.head = .function x args) (ctor : ns.constructorAt [x.val] = some k) :
    ∃ (l : Pattern.Locals ps.length) (a : Ty ps.length) (s : Pattern.Linker.SameScope l ls Γ)
      (A : Patterns.Arms ns ps sizes l a [((Patterns.localBinding ns b).1, body)] g.values g.ordinary) (cs : _),
      t = .form (.inl (Patterns.Form.input s (.letIn b body) A)) cs := by
  cases t with
  | letIn =>
    have bad := ok.1
    simp [Named, head, ctor] at bad
  | form op cs =>
    rcases op with pat | ((atom | vec) | recd | bind) | qual
    · cases pat with
      | input s p A => cases p; exact ⟨_, _, s, A, cs, rfl⟩
      | function _ _ params _ => cases params
    · cases atom
    · cases vec
    · cases recd with | split h => cases h
    · cases bind
    · cases qual

theorem ctor_input (head : b.head = .function x args) (ctor : ns.constructorAt [x.val] = some k) :
    Patterns.localBinding ns b = (⟨x.span, .app ⟨x, []⟩ args⟩, annotate b.annotation b.body) := by
  simp [Patterns.localBinding, Pattern.Expression.localBindingWith, head, components, ctor]

theorem applied_constructor {t : Patterns.Tree a} (head : b.head = .function x (arg :: args))
    (ctor : ns.constructorAt [x.val] = some k)
    (read : Patterns.Reads ns values ps sizes ls (Patterns.localBinding ns b).1 t notes) :
    x.val ∉ ls ∧ ∃ (ts : Ctx ps.length (args.length+1)) (pats : ∀ i, Patterns.Tree (ts i)),
      Patterns.Constructor ns values ⟨x, []⟩ k (List.ofFn ts) a ∧
      (∀ i, Patterns.Reads ns values ps sizes ls ((arg :: args).get i) (pats i) notes) ∧
      t = .via (.ctor k a _) (.packed ts pats) := by
  rw [ctor_input head ctor] at read
  cases read with
  | ctor ts pats free existsCtor children =>
    cases Option.some.inj (ctor.symm.trans existsCtor.1)
    exact ⟨free rfl, ts, pats, existsCtor, children, rfl⟩

theorem named_input (head : b.head = .function x args) (no : ns.constructorAt [x.val] = none) :
    Patterns.localBinding ns b = (⟨x.span, .app ⟨x, []⟩ []⟩, curry args (annotate b.annotation b.body)) := by
  simp [Patterns.localBinding, Pattern.Expression.localBindingWith, head, components, no]

theorem function_bind {t : Patterns.Tree a} (head : b.head = .function x args)
    (no : ns.constructorAt [x.val] = none)
    (read : Patterns.Reads ns values ps sizes ls (Patterns.localBinding ns b).1 t notes) :
    t = .bind x.val := by
  rw [named_input head no] at read
  cases read with
  | bind _ => rfl
  | constant _ c => cases no.symm.trans c.1

theorem judges_ctor (ok : Judges g ns ps (forms g ns ps sizes foreign) ls Γ (.letIn b body) r)
    (head : b.head = .function x (arg :: args)) (ctor : ns.constructorAt [x.val] = some k) :
    x.val ∉ ls ∧ ∃ (a : Ty ps.length) (ts : Ctx ps.length (args.length+1)),
      Patterns.Constructor ns g.values ⟨x, []⟩ k (List.ofFn ts) a ∧
      Judges g ns ps (forms g ns ps sizes foreign) ls Γ (annotate b.annotation b.body).val a := by
  obtain ⟨t, ht⟩ := makeScoped ok
  obtain ⟨l, a, s, A, cs, rfl⟩ := constructor_let ht head ctor
  obtain ⟨free, ts, _, sig, _⟩ := applied_constructor head ctor (A.pat 0).reads
  refine ⟨s.names ▸ free, a, ts, sig, ?_⟩
  have rhs := judges (cs 0) (ht 0)
  change Judges _ _ _ _ (l.map Prod.fst) (Pattern.Linker.scope l).val (Patterns.localBinding ns b).2.val a at rhs
  cases s.names
  have eq := eq_of_heq (Sigma.mk.inj ((Pattern.Linker.scope l).property.types.symm.trans s.types)).2
  rwa [ctor_input head ctor, eq] at rhs

variable {D : TypeModel} {O : @Pattern.Observations D} {F : Fragment} {M : Model F}
  {R : Pattern.Resolver M ps.length} {src : Surface.Expr} {rows : Pattern.Expression.Rows}

theorem resolver_role (head : b.head = .function x (arg :: args))
    (h : Patterns.Input ns (.letIn b body) src rows)
    (i : Pattern.Linker.Input R (.letIn b body) src rows) :
    (R.head? ⟨x, []⟩).isSome = (ns.constructorAt [x.val]).isSome := by
  have pat : rows = [((Pattern.Expression.localBinding R b).1, body)] := by cases i; rfl
  cases h
  have same := congrArg Prod.fst (List.cons.inj pat).1
  cases visible : (ns.constructorAt [x.val]).isSome <;> cases resolved : (R.head? ⟨x, []⟩).isSome <;>
    first | rfl | simp [Patterns.localBinding, Pattern.Expression.localBinding,
      Pattern.Expression.localBindingWith, components, head, visible, resolved] at same

end Silmaril.Logic.Lem.Reconstruction.Language.Proofs
