module

public import Silmaril.Logic.Lem.Elaboration.Resolve.Check

/-! # Independent type arguments of closed Lem applications -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration
open Core

/-- The parameters not determined by matching this type, in declaration order. -/
def remaining {n} (a : Ty n) : List (Fin n) :=
  let used := (Inference.instantiate (n := 0) ⟨n,a⟩ 0).vars
  (List.finRange n).filter fun i => !used.contains i.val

namespace Phantom

/-- Arguments absent from their global's scheme body, in source traversal
order. Repeated references to the same name contribute separate slots. -/
def slots {F n} : {d : Nat} → Linked F n d → List (Ty n)
  | _, .global r => (remaining r.scheme.body).map r.args
  | _, .app f x => slots f ++ slots x
  | _, .lam _ t => slots t
  | _, _ => []

/-- Require every residual of joint inference to be accounted for by
exactly one hidden global argument. No visible ambiguity is admitted. -/
def Forwarded (w : World) (ns : Namespace) (e : Surface.ExprNode)
    (ps : List String) (body : Linked w.frag ps.length 0) : Prop :=
  Resolved w ns [] e (Inference.forget body) ∧ ps ≠ [] ∧ slots body = List.ofFn Ty.param ∧
    ∃ p : Inference.Result w.frag 0 0, Inference.infer Fin.elim0 (Inference.forget body) = some p ∧
      ∃ h : p.residuals.length = ps.length, body = p.link Fin.elim0 (h ▸ Inference.Pattern.quantify p.residuals)

end Phantom
end Silmaril.Logic.Lem.Elaboration
