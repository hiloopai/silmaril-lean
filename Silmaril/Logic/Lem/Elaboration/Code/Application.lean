module

public import Silmaril.Logic.Lem.Elaboration.Expression.Check

/-! # Retaining quantified parameters at a closed application -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration
open Core

/-- Each missing slot is an independent parameter of the new declaration.
Substitution checks the entire domain, including repeated occurrences. -/
structure Forwards {n m} (domain : Ty n) (input : Ty 0) (args : Fin n → Ty m) : Prop where
  domain_eq : domain.subst args = input.subst Fin.elim0
  arity : (remaining domain).length = m
  fresh : ∀ i, args ((remaining domain).get i) = .param (i.cast arity)

/-- A direct application of a registered function with phantom parameters.
The written argument is checked at a ground type. The full instance
vector occurs in the actual linked application. -/
def AppliedScheme (w : World) (ns : Namespace) (e : Surface.ExprNode)
    (sig : Signature) (body : Linked w.frag sig.params.length 0) : Prop :=
  ∃ (span : Surface.Span) (p : Surface.Path) (x : Surface.Expr) (key : Key)
    (r : Ref w.frag sig.params.length) (a b : Ty r.scheme.arity) (input : Ty 0) (u : Linked w.frag sig.params.length 0),
    e = .app ⟨span,.ident p⟩ x ∧ ns.Resolves (components p) key ∧ w.lookup key = some ⟨_,r.sym⟩ ∧
    r.scheme.body = .arr a b ∧ remaining r.scheme.body ≠ [] ∧ Forwards a input r.args ∧
    sig.result = b.subst r.args ∧ Lowers w ns sig.params [] Fin.elim0 x.val (a.subst r.args) u ∧
    body = .app (.global r) u

def forwardArgs? {n} (domain : Ty n) (input : Ty 0) (m : Nat) :
    Option {args : Fin n → Ty m // Forwards domain input args} := do
  let xs := remaining domain
  let .isTrue ar := (inferInstance : Decidable (xs.length = m)) | none
  let actual := input.subst (Fin.elim0 : Fin 0 → Ty m)
  let slot := fun i => match xs.finIdxOf? i with
    | some j => some (Ty.param (j.cast ar))
    | none => argumentAt i domain actual
  let .isTrue filled := (inferInstance : Decidable (∀ i, (slot i).isSome)) | none
  let args := rigidArgs fun i => (slot i).get (filled i)
  let .isTrue eq := (inferInstance : Decidable (domain.subst args = actual)) | none
  let .isTrue retains := (inferInstance : Decidable (∀ i, args (xs.get i) = .param (i.cast ar))) | none
  return ⟨args,eq,ar,retains⟩

def Phantom.declines (fuel : Nat) (w : World) (hook : GroupExpressionHook w) (ns : Namespace)
    (ps : List String) (node : Surface.Expr) (hint : Option (Ty ps.length)) : Bool :=
  (hook ns ps (synthGroup w hook ns ps fuel) [] Fin.elim0 (.empty _) node hint none).isNone

/-- This is a declaration boundary only. Honor reservations and hooks
on both the application and its head, and recheck the argument under
the new parameters. Grouped types need a separate source key. -/
def appliedScheme? (fuel : Nat) (w : World) (hook : GroupExpressionHook w) (ns : Namespace) :
    (e : Surface.Expr) → Option ((sig : Signature) ×
      {t : Checked w ns sig.params [] Fin.elim0 e.val sig.result // AppliedScheme w ns e.val sig t.term.erase})
  | ⟨span,.app ⟨loc,.ident p⟩ x⟩ => do
    let ⟨k,hk⟩ ← (ns.resolve loc (components p)).toOption
    match found : w.lookup k with
    | none => none
    | some ⟨s,c⟩ => do
      let .isTrue hidden := (inferInstance : Decidable (remaining s.body ≠ [])) | none
      match fn : s.body with
      | .arr a b => do
        let head : Surface.Expr := ⟨loc,.ident p⟩
        let src : Surface.Expr := ⟨span,.app head x⟩
        guard (!w.rules.any (fun r => r.reserved ns src.val || r.reserved ns head.val))
        let declines := Phantom.declines (fuel - 1) w hook ns
        guard (declines [] src none && declines [] head none)
        let t ← (synthUsing w hook ns [] (fuel - 1) [] Fin.elim0 x none).toOption
        let ps := inferredNames (remaining a).length
        let ⟨args,all⟩ ← forwardArgs? a t.1 ps.length
        let sig : Signature := ⟨ps,b.subst args⟩
        let r := Ref.mk s c args
        guard (TupleShape.clear s.body && TupleShape.clear r.type)
        guard (declines ps src (some sig.result) && declines ps head (some r.type))
        have eq : r.type = .arr (a.subst args) sig.result := by simp only [r, Ref.type, fn, Ty.subst, sig]
        let u ← (checkBodyGroup (fuel - 1) w hook ns ⟨ps,a.subst args⟩ x).toOption
        let v : Checked w ns ps [] Fin.elim0 head.val (.arr (a.subst args) sig.result) :=
          ⟨r.term eq, by rw [r.erase_term eq]; exact eq ▸ Lowers.global r rfl hk found⟩
        let body : Checked w ns ps [] Fin.elim0 src.val sig.result :=
          ⟨.app v.term u.term, .app v.lowers u.lowers⟩
        return ⟨sig,body,loc,p,x,k,r,a,b,t.1,u.term.erase,rfl,hk,found,fn,hidden,all,rfl,u.lowers,
          congrArg (fun f => Linked.app f u.term.erase) (r.erase_term eq)⟩
      | _ => none
  | _ => none

namespace Phantom

/-- The reserved-node check is in `resolveExpr`. At each source node,
also respect the expression hooks, including an explicit refusal. This
route handles ungrouped global applications in a closed scope. -/
def ordinary (w : World) (ns : Namespace) (hook : GroupExpressionHook w) (ps : List String) :
    Nat → Surface.Expr → {a : Ty ps.length} → Term w.frag Fin.elim0 a → Bool
  | 0, _, _, _ => false
  | k+1, e, a, t => Id.run do
    -- Only the arguments hidden in global references may vary. Recover
    -- the ground visible type to consult hooks in the original scope too.
    let ⟨0, ground⟩ := (Inference.instantiate (n := 0) ⟨_, a⟩ 0).scheme | return false
    let unhandled := declines k w hook ns
    return TupleShape.clear a && unhandled [] e none && unhandled [] e (some ground) &&
      unhandled ps e none && unhandled ps e (some a) &&
      match e.val, t with
      | .paren x, t | .block x, t => ordinary w ns hook ps k x t
      | .ident _, .global r => TupleShape.clear r.scheme.body
      | .lit (.bool _), .bool _ => true
      | .app f x, .app u v => ordinary w ns hook ps k f u && ordinary w ns hook ps k x v
      | _, _ => false

/-- Check the complete joint instance, even at an occurrence whose
result type alone could not determine its arguments. -/
def application? (fuel : Nat) (w : World) (hook : GroupExpressionHook w)
    (ns : Namespace) (e : Surface.Expr) : Option ((sig : Signature) ×
      {t : Checked w ns sig.params [] Fin.elim0 e.val sig.result // Forwarded w ns e.val sig.params t.term.erase}) := do
  let u ← resolveExpr w ns fuel [] e
  guard (u.val matches .app ..)
  match ok : Inference.infer (n := 0) Fin.elim0 u.val with
  | none => none
  | some p => do
    let ps := inferredNames p.residuals.length
    let .isTrue nonempty := (inferInstance : Decidable (ps ≠ [])) | none
    have ar : p.residuals.length = ps.length := by simp [ps, inferredNames]
    let ρ : Nat → Ty ps.length := ar ▸ Inference.Pattern.quantify p.residuals
    let l := p.link Fin.elim0 ρ
    let .isTrue held := (inferInstance : Decidable (slots l = List.ofFn Ty.param)) | none
    let a := Inference.Pattern.decode Fin.elim0 ρ p.type
    match typed : l.check Fin.elim0 a with
    | none => none
    | some t => do
      guard (ordinary w ns hook ps fuel e t)
      have eq := (Linked.check_eq_some_iff t).mp typed
      have erased : Inference.forget t.erase = u.val := eq ▸ (Inference.infer_sound ok Fin.elim0 ρ).1
      have src : Resolved w ns [] e.val (Inference.forget t.erase) := erased.symm ▸ u.property
      let body : Checked w ns ps [] Fin.elim0 e.val a := ⟨t, src.lowers t.erase_typed rfl⟩
      return ⟨⟨ps,a⟩, body, src, nonempty, eq ▸ held, p, erased ▸ ok, ar, eq⟩

/-- A Boolean application with hidden instances remains a schema.
The outer statement has no added term binders or dictionaries. -/
def claim? (fuel : Nat) (w : World) (hook : GroupExpressionHook w)
    (ns : Namespace) (e : Surface.Expr) : Option (ClaimBody w ns e.val) :=
  match application? fuel w hook ns e with
  | some ⟨⟨ps,.bool⟩,t,h⟩ => some (.schema [] ⟨ps, Fin.elim0⟩ e.val (.phantom t h) t)
  | _ => none

end Phantom

end Silmaril.Logic.Lem.Elaboration
