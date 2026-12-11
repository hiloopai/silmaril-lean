module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Callback
import Silmaril.Proofs.Logic.Lem.Recursion.Nominal.Mutual.Written.Labels

/-! # Realization and licensing by the existing first-match pattern policy -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Labels
open Core Elaboration Reconstruction.Expression Pattern.Linker
variable {ns : Namespace} {w : World} {I : TypeModel} {P : Profile}

theorem licensed {r : Elaboration.Rules} {t D} (on : w.rules = some r)
    (inc : (rulesWith P t D).Included r) :
    Licensed w ns (X := Form ns) (code w) (ok P w) :=
  Proofs.licensed on inc

/-- The value law also holds in models other than the resolver's runtime. -/
theorem realizes (M : @Model I w.frag) (data : M.reduct w.data = Data.model) (δ : TyEnv 0) :
    Realizes (X := Form ns) M δ (code w) (ok P w) (meaning δ) :=
  Proofs.realizes M data δ

def bound? {O : @Pattern.Observations I} {F} {M : @Model I F} (R : @Pattern.Resolver I O F M 0)
    (l : Pattern.Locals 0) (p : Surface.Pattern) (x : String) (a : Ty 0) :
    Option (PLift (Bound R l p x a)) :=
  match h : R.resolve l p a with
  | .ok ⟨.bind y, _⟩ => if eq : y = x then some ⟨by cases eq; exact h⟩ else none
  | _ => none

/-- Use the common elaborator to propose a term for the child and
check the resulting lambda against the guide. The joint reader still
has to reconstruct the body at the proposed term. -/
def propose (lib : Imports w.frame) (h : P.Evidence w.frame) (go : Recur w ns []) :
    Read.Proposer w (X := Form ns) (code w) (ok P w)
  | ⟨ls, Γ, .lambda [⟨loc, .tuple [p,q]⟩] e, .arr (.prod a b) r⟩, t =>
    match hx : Traversal.binder ns p, hy : Traversal.binder ns q with
    | some x, some y =>
      if ne : y ≠ x then
        let outer := Pattern.Linker.locals ls Γ
        let l := outer.val
        let inner := (y,b) :: (x,a) :: l
        let R := P.resolver h lib ns []
        let arities := Pattern.Expression.Rows.arities [(⟨loc, .tuple [p,q]⟩, e)]
        match bound? R l p x a, bound? R l q y b, Pattern.TupleArity.check loc arities with
        | some left, some right, .ok arity =>
          match (go _ (scope inner).val e (some r)).bind (requireType e.span r) with
          | .error _ => none
          | .ok body =>
            let tag := Form.pair (loc := loc) (a := a) (b := b) (r := r) (e := e) l outer.property hx hy ne
            let cs := fun _ : Fin 1 => body.term
            match Directives.Linker.sameSyntaxWith w.symbolEq (code w tag cs).erase t.erase with
            | none => none
            | some eq => some ⟨1, _, tag, cs, Term.erase_injective eq.down, lib, h, left.down, right.down, arity.down⟩
        | _, _, _ => none
      else none
    | _, _ => none
  | _, _ => none

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Labels
