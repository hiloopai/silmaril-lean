module

public import Silmaril.Logic.Lem.Elaboration.Scope.Defs

/-! # Implicit set binders in the pinned Lem syntax -/

public section
namespace Silmaril.Logic.Lem.Sugar.Source
open Surface

private def patternNames (src : Pattern) : List String :=
  match src with
  | ⟨_, .wild⟩ | ⟨_, .lit _⟩ => []
  | ⟨_, .add x _⟩ => [x.val]
  | ⟨_, .app p []⟩ => [p.root.val]
  | ⟨_, .alias p x⟩ => x.val :: patternNames p
  | ⟨_, .typed p _⟩ | ⟨_, .paren p⟩ => patternNames p
  | ⟨_, .cons p q⟩ => patternNames p ++ patternNames q
  | ⟨_, .app _ ps⟩ | ⟨_, .tuple ps⟩ | ⟨_, .list ps⟩
  | ⟨_, .vector ps⟩ | ⟨_, .vectorConcat ps⟩ => ps.flatMap patternNames
  | ⟨_, .record fs⟩ => fs.flatMap fun f => patternNames f.2
termination_by sizeOf src
decreasing_by
  all_goals first
    | decreasing_tactic
    | have := List.sizeOf_lt_of_mem ‹f ∈ fs›; cases f; simp_all; omega

private def without (bound names : List String) := names.filter fun x => x ∉ bound

mutual

/-- Syntactic candidates in the element. A nested implicit set closes its
own names. Qualified expressions contribute their root, as in Lem's id_vars. -/
def candidates (src : Expr) : List String :=
  match src with
  | ⟨_, .backend _⟩ | ⟨_, .lengthVar _⟩ | ⟨_, .lit _⟩ => []
  | ⟨_, .ident p⟩ => [p.root.val]
  | ⟨_, .app p q⟩ | ⟨_, .cons p q⟩ => candidates p ++ candidates q
  | ⟨_, .binop p op q⟩ => op.val :: (candidates p ++ candidates q)
  | ⟨_, .typed p _⟩ | ⟨_, .paren p⟩ | ⟨_, .block p⟩
  | ⟨_, .field p _⟩ | ⟨_, .access p ..⟩ => candidates p
  | ⟨_, .tuple es⟩ | ⟨_, .list es⟩ | ⟨_, .set es⟩ | ⟨_, .vector es⟩ => es.flatMap candidates
  | ⟨_, .ite p q r⟩ => candidates p ++ candidates q ++ candidates r
  | ⟨_, .lambda ps e⟩ => without (ps.flatMap patternNames) (candidates e)
  | ⟨_, .letIn ⟨.value p, _, e⟩ body⟩ => candidates e ++ without (patternNames p) (candidates body)
  | ⟨_, .letIn ⟨.function x ps, _, e⟩ body⟩ =>
    without (ps.flatMap patternNames) (candidates e) ++ without [x.val] (candidates body)
  | ⟨_, .record s fs⟩ => optionalNames s ++ fs.flatMap fun f => candidates f.2
  | ⟨_, .cases s arms⟩ =>
    optionalNames s ++ arms.flatMap fun f => without (patternNames f.1) (candidates f.2)
  | ⟨_, .quant _ bs e⟩ => binderNames bs (candidates e)
  | ⟨_, .comprehension false _ [] _⟩ => []
  | ⟨_, .comprehension _ e bs p⟩ => binderNames bs (candidates e ++ candidates p)
  | ⟨_, .doBlock _ bs e⟩ => doNames bs (candidates e)
termination_by sizeOf src
decreasing_by
  all_goals first
    | decreasing_tactic
    | have := List.sizeOf_lt_of_mem ‹f ∈ fs›; cases f; simp_all; omega
    | have := List.sizeOf_lt_of_mem ‹f ∈ arms›; cases f; simp_all; omega

private def optionalNames (s : Option Expr) : List String :=
  match s with | none => [] | some e => candidates e
termination_by sizeOf s

/-- Domains see earlier binders only. -/
def binderNames (bs : List (Binder Expr)) (body : List String) : List String :=
  match bs with
  | [] => body
  | .name x :: rest => without [x.val] (binderNames rest body)
  | .list p e :: rest | .set p e :: rest =>
    candidates e ++ without (patternNames p) (binderNames rest body)
termination_by sizeOf bs

private def doNames (bs : List (Pattern × Expr)) (body : List String) : List String :=
  match bs with
  | [] => body
  | (p, e) :: rest => candidates e ++ without (patternNames p) (doNames rest body)
termination_by sizeOf bs
end

/-- Enumerate distinct, unshadowed names in lexical order, like NameSet.elements.
The predicate is intentionally absent. -/
@[expose] def implicitNames (ns : Elaboration.Namespace) (locals : List String) (elem : Expr) : List String :=
  let xs := (candidates elem).filter fun x => x ∉ locals && (ns.values.lookup x).isNone
  xs.eraseDups.mergeSort (· ≤ ·)

@[expose] def setBinders (ns : Elaboration.Namespace) (locals : List String) (elem : Expr)
    (bs : List (Binder Expr)) : List (Binder Expr) :=
  if bs.isEmpty then (implicitNames ns locals elem).map fun x => .name ⟨elem.span, x⟩ else bs

end Silmaril.Logic.Lem.Sugar.Source
