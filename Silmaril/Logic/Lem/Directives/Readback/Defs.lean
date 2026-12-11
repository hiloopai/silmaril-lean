module

public import Silmaril.Logic.Lem.Directives.Readback.Sites
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Operations.Thms

/-! # From original native representations to typed readback proposals -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Readback
open Core Elaboration Standard.VerifiedTargets

variable {t : Surface.Target} {reg w fs} {b : Build t reg w fs}

/-- Keep the exact span, operands, preceding lexical scope and selected job. -/
structure Site (b : Build t reg w fs) where
  scope : Scope
  decl : Surface.Decl
  pub : Publication
  job : Job.install scope decl pub ∈ b.files.jobs
  selected : native? decl.val = some t

theorem Site.original (s : Site b) : (s.scope.path, s.decl) ∈ sites fs (· == t) := by
  obtain ⟨f, hf, n, hn, _, src, pre, _, _, _, eq, _⟩ := b.install_site s.job
  have mem := CrossTarget.declarations_mem hf hn src (x := s.decl) (eq.symm ▸ List.mem_append_right pre (List.mem_cons_self ..))
  exact List.mem_filter.mpr ⟨mem, by simp [s.selected]; cases t <;> rfl⟩

/-- A partial dictionary for one output environment. Keys are kernel names,
types are tags of the kernel reader. Neither entry grants a semantic law. -/
structure Names where
  term : Surface.Target → String → Ty 0 → Option Key := fun _ _ _ => none
  ty : Surface.Target → String → Option String := fun _ _ => none

variable {F : Fragment} (q : Names) (I : Emitted.ImportsTable F)

/-- The nearest formal is index zero. Applications preserve their actual
order, even when equal-typed formals are repeated, ignored or exchanged. -/
inductive Written (t : Surface.Target) (names : List String) :
    {d : Nat} → Surface.ExprNode → Core.Linked F 0 d → Prop where
  | token {d text x} : q.term t text x.type = some (I.name x) →
      I.find (I.name x) x.type = some x → Written t names (.backend text) (.global (d := d) x)
  | arg {d x} (i : Fin d) : names[i.val]? = some x.val → Written t names (.ident ⟨x, []⟩) (.var i)
  | app {d f x} {a b : Core.Linked F 0 d} :
      Written t names f.val a → Written t names x.val b → Written t names (.app f x) (.app a b)
  | paren {d x} {a : Core.Linked F 0 d} : Written t names x.val a → Written t names (.paren x) a

inductive Abstracts (t : Surface.Target) (rhs : Surface.ExprNode) :
    {d : Nat} → List String → List Surface.Name → Core.Linked F 0 d → Prop where
  | body {d names} {a : Core.Linked F 0 d} : Written q I t names rhs a → Abstracts t rhs names [] a
  | bind {d names x xs A} {a : Core.Linked F 0 (d + 1)} :
      Abstracts t rhs (x.val :: names) xs a → Abstracts t rhs names (x :: xs) (.lam A a)

/-- Special formats and empty RHSs have no rule here. -/
inductive Replaces (t : Surface.Target) (ns : Namespace) (k : Key) (sig : Scheme) :
    Surface.DeclNode → Core.Linked F 0 0 → Prop where
  | body {id xs e v} : ns.Resolves (components id) k →
      operandsOK .function (arity sig.body) xs (.replacement e) →
      Linker.formalsOK ns (xs.map variablePattern) → Abstracts q I t e.val [] xs v →
      Replaces t ns k sig (.directive (.termRep t .function id xs (.replacement e))) v
  | infixOp {id fx text v} : ns.Resolves (components id) k →
      Written q I t [] (.backend text) v →
      Replaces t ns k sig (.directive (.termRep t .function id [] (.operator fx text))) v

/-- A candidate for this ground instance, retaining even phantom arguments.
The native coordinate B may differ from the source coordinate A. -/
structure TermUse (b : Build t reg w fs) (A : Ty 0) {B : Ty 0} (out : Term F Fin.elim0 B) where
  site : Site b
  key : Key
  ref : Ref b.world.frag 0
  found : b.world.lookup key = some ⟨ref.scheme, ref.sym⟩
  type : ref.type = A
  written : Replaces q I t site.scope.visible key ref.scheme site.decl.val out.erase

/-- Ordinary type parameters in source order. With no formals a bare
backend constructor takes the implicit arguments (as in Either). -/
def typeArg : Surface.Ty → Option String
  | ⟨_, .var x⟩ => some x
  | _ => none

structure TypeUse (b : Build t reg w fs) (A B : Ty 0) (fields : Emitted.Fields) where
  site : Site b
  id : Surface.Path
  xs : List Surface.Param
  loc : Surface.Span
  text : String
  args : List Surface.Ty
  exactDecl : site.decl.val = .directive (.typeRep t id xs ⟨loc, .backend text args⟩)
  params : List String
  explicitArgs : Linker.typeFormals xs = some params
  distinct : params.Nodup
  order : args.map typeArg = params.map some
  head : TypeCtor
  known : site.scope.visible.typeAt (components id) = some head
  ordinary : head.numArity = 0
  count : params = [] ∨ params.length = head.arity
  instanceArgs : Fin head.arity → Ty 0
  subject : A = .named head Datatype.Adapter.anchor instanceArgs
  tag : String
  name : q.ty t text = some tag
  applied : fields = tag :: (List.ofFn instanceArgs).flatMap Emitted.typeFields
  decoded : Emitted.readType fields.length fields = some (B, [])

end Silmaril.Logic.Lem.Directives.Readback
