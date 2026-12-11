module

public import Silmaril.Logic.Lem.Numeric.Vector.Church.Defs
import Silmaril.Logic.Lem.Core.Curried.Thms
import Silmaril.Proofs.Logic.Lem.Numeric.Vector.Church

/-! # Positional semantics on canonical selector encodings -/

public section
namespace Silmaril.Logic.Lem.Numeric.Vector.Church
open Core
variable {T : TypeModel} {n d : Nat} {Γ : Ctx n d}
  {a : Core.Ty n} {w k : Nat} (δ : TyEnv n) (ρ : @Env _ _ T δ Γ)
  (xs : Fin w → @Val _ T δ a)

theorem decode_encode :
    decode a w δ (encode a w δ xs) = xs := by
  let _ := T
  exact funext fun i => Curried.uncurry_curry δ (items a w) a (fun ys => ys i) xs

theorem eval_project (i : Fin w) :
    letI := T
    encode a w δ xs ((project a w i).eval (noGlobals T) δ ρ) = xs i :=
  Proofs.eval_project δ ρ xs i

theorem project_eq (i : Fin w) :
    letI := T
    (project a w i).eval (noGlobals T) δ ρ = Curried.curry δ (items a w) a (fun ys => ys i) :=
  Proofs.project_eq δ ρ i

theorem eval_empty :
    letI := T
    (empty a).eval (noGlobals T) δ ρ = encode a 0 δ Fin.elim0 := rfl

theorem eval_cons (x : @Val _ T δ a) :
    letI := T
    (cons a w).eval (noGlobals T) δ ρ x (encode a w δ xs) = encode a (w+1) δ (Fin.cases x xs) := rfl

theorem eval_literal (ts : Fin w → Term pure Γ a) :
    letI := T
    (literal a w ts).eval (noGlobals T) δ ρ = encode a w δ (fun i => (ts i).eval (noGlobals T) δ ρ) :=
  Proofs.eval_literal δ ρ ts

/-- A projection sees the decoded coordinate even on a noncanonical input. -/
theorem get_any (v : @Val _ T δ (code a w)) (i : Fin w) :
    letI := T
    (get a w i).eval (noGlobals T) δ ρ v = decode a w δ v i :=
  congrArg v (project_eq δ (ρ.push v) i)

theorem eval_get (i : Fin w) :
    letI := T
    (get a w i).eval (noGlobals T) δ ρ (encode a w δ xs) = xs i :=
  eval_project δ (ρ.push (encode a w δ xs)) xs i

/-- Gathering always returns a canonical encoding. -/
theorem gather_any (v : @Val _ T δ (code a w)) (f : Fin k → Fin w) :
    letI := T
    (gather a w k f).eval (noGlobals T) δ ρ v = encode a k δ (decode a w δ v ∘ f) := by
  let _ := T
  simp only [gather, Term.eval, eval_literal, project_eq]; rfl

theorem eval_gather (f : Fin k → Fin w) :
    letI := T
    (gather a w k f).eval (noGlobals T) δ ρ (encode a w δ xs) = encode a k δ (xs ∘ f) := by
  let _ := T
  rw [gather_any, decode_encode]

/-- Equality of functions on the full target carrier. The intermediate
gather normalizes even an arbitrary functional input. -/
theorem getGather_eq (f : Fin k → Fin w) (i : Fin k) :
    letI := T
    (getGather a w f i).eval (noGlobals T) δ ρ = (get a w (f i)).eval (noGlobals T) δ ρ := by
  funext v
  simp only [getGather, Term.eval, get_any]
  erw [gather_any, decode_encode]; rfl

end Silmaril.Logic.Lem.Numeric.Vector.Church
