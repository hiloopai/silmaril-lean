module

public import Silmaril.Cerberus.Bmc.CoreAdapter.Defs
public import Silmaril.Cerberus.Core.Dynamics.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.ConcreteSelection

open Core CoreAdapter Preexec Core.Dynamics

abbrev TypedPure := Pexpr Codec.wireModel BaseType Sym
abbrev TypedBody := Expr Codec.wireModel Unit BaseType Sym
abbrev Leaves := Path → Core.Action Codec.wireModel Unit BaseType Sym → Option Leaf

/-- Annotation erasure for the concrete predicate evaluator, independently of
symbol bindings, guard construction, or the body adapter. -/
inductive Erases : TypedPure → PE → Prop where
  | true_ (ann : List Annot) : Erases (.mk ann .boolean (.val .true)) (.mk ann () (.val .true))
  | false_ (ann : List Annot) : Erases (.mk ann .boolean (.val .false)) (.mk ann () (.val .false))
  | sym (ann : List Annot) (s : Sym) : Erases (.mk ann .boolean (.sym s)) (.mk ann () (.sym s))
  | not {ann : List Annot} {p : TypedPure} {p' : PE} :
      Erases p p' → Erases (.mk ann .boolean (.not p)) (.mk ann () (.not p'))
  | if_ {ann : List Annot} {c p q : TypedPure} {c' p' q' : PE} :
      Erases c c' → Erases p p' → Erases q q' →
      Erases (.mk ann .boolean (.if_ c p q)) (.mk ann () (.if_ c' p' q'))

/-- Evaluate a checked Boolean fragment in an ordinary concrete Core environment. -/
def Evaluates (file : Program) (fuel : Nat) (env : Env) (p : TypedPure) (v : Bool) : Prop :=
  ∃ p', Erases p p' ∧ evalUpdate ∅ fuel file p' env = .ok (boolean v)

/-- List the action IDs at selected occurrences. Only let RHSs and predicates
are evaluated. Sequences discard their results, parallel traverses both children,
and pure results and action payloads have no interpretation here. -/
inductive Collects (leaf : Leaves) (file : Program) (fuel : Nat) :
    Env → Path → TypedBody → List ActionId → Prop where
  | pure {env : Env} {p : Path} {ann : List Annot} {pe : TypedPure} :
      Collects leaf file fuel env p (.mk ann (.pure pe)) []
  | action {env : Env} {p : Path} {ann : List Annot} {pol : Core.Polarity}
      {act : Core.Action Codec.wireModel Unit BaseType Sym} {a : Leaf} :
      supportedAction act = true → leaf p act = some a →
      Collects leaf file fuel env p (.mk ann (.action (.mk pol act))) [a.id]
  | branch {env : Env} {p : Path} {ann : List Annot} {pe : TypedPure}
      {x y : TypedBody} {takeThen : Bool} {xs : List ActionId} :
      Evaluates file fuel env pe takeThen →
      Collects leaf file fuel env (child p (if takeThen then 0 else 1)) (if takeThen then x else y) xs →
      Collects leaf file fuel env p (.mk ann (.if_ pe x y)) xs
  | weak {env : Env} {p : Path} {ann pann : List Annot} {ty : BaseType}
      {x y : TypedBody} {xs ys : List ActionId} :
      Collects leaf file fuel env (child p 0) x xs → Collects leaf file fuel env (child p 1) y ys →
      Collects leaf file fuel env p (.mk ann (.wseq (.mk pann (.base (none, ty))) x y)) (xs ++ ys)
  | strong {env : Env} {p : Path} {ann pann : List Annot} {ty : BaseType}
      {x y : TypedBody} {xs ys : List ActionId} :
      Collects leaf file fuel env (child p 0) x xs → Collects leaf file fuel env (child p 1) y ys →
      Collects leaf file fuel env p (.mk ann (.sseq (.mk pann (.base (none, ty))) x y)) (xs ++ ys)
  | par {env : Env} {p : Path} {ann : List Annot} {x y : TypedBody} {xs ys : List ActionId} :
      Collects leaf file fuel env (child p 0) x xs → Collects leaf file fuel env (child p 1) y ys →
      Collects leaf file fuel env p (.mk ann (.par [x, y])) (xs ++ ys)
  | let_ {env : Env} {p : Path} {ann pann : List Annot} {s : Sym} {pe : TypedPure}
      {x : TypedBody} {val : Bool} {bs : Core.Dynamics.Bindings} {xs : List ActionId} :
      Evaluates file fuel env pe val →
      matchPattern (.mk pann (.base (some s, .boolean))) (boolean val) = some bs →
      Collects leaf file fuel (extendEnv bs env) (child p 0) x xs →
      Collects leaf file fuel env p (.mk ann (.let_ (.mk pann (.base (some s, .boolean))) pe x)) xs
  | bound {env : Env} {p : Path} {ann : List Annot} {x : TypedBody} {xs : List ActionId} :
      Collects leaf file fuel env (child p 0) x xs →
      Collects leaf file fuel env p (.mk ann (.bound x)) xs

end Silmaril.Cerberus.Bmc.ConcreteSelection
