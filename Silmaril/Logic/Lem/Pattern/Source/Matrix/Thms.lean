module

public import Silmaril.Logic.Lem.Pattern.Source.Matrix.Defs
import Silmaril.Proofs.Logic.Lem.Pattern.Source.Matrix

/-! # Inverting ordered rows independently of their tests and fallback -/

public section
namespace Silmaril.Logic.Lem.Pattern.Source.Matrix
open Core Linker Reconstruction.Expression
variable {D : TypeModel} {O : @Observations D} {F : Fragment} {M : Model F}
  {n d : Nat} {Γ : Ctx n d} {l : Locals n} {a r : Ty n}

theorem branches_branch (ops : Includes M Data.model) (c : Term F Γ .bool) (y z : Term F Γ r) :
    branches? (branch ops c y z) = some (y,z) :=
  Proofs.branches_branch ops c y z

/-- The binder receives the entire initializer in the outer scope. -/
theorem boundInput_bind (R : Resolver M n) (pat : Surface.Pattern) (name : String) (u : Term F l.ctx a)
    (body : Term F (l.ctx.push a) r) (miss : Term F l.ctx r) {lin}
    (resolved : R.resolve l pat a = .ok ⟨.bind name, lin⟩) :
    boundInput? R pat (branch R.data (.bool true) (.app (.lam body) u) miss) = some ⟨a,u⟩ := by
  simp [boundInput?, branches_branch, resolved]

theorem head_feed (p : Pat M a) (x : Term F Γ a) (f : Term F Γ (p.arrows r)) :
    head? p (p.feed x f) = some f :=
  Proofs.head_feed p x f

theorem body_close (p : Pat M a) (l : Locals n) (v : Term F (p.scope l).ctx r) :
    body? p l (p.close l v) = some v :=
  Proofs.body_close p l v

theorem outcomes_compileWith (ops : Includes M Data.model)
    (lift : {b : Ty n} → Term F l.ctx b → Term F Γ b) (x : Term F Γ a)
    (miss : Term F Γ r) (cs : List (Clause M l a r)) (acc : Array (Term F Γ r)) :
    outcomes? cs.length (compileWith ops lift x miss cs).value acc =
      some (acc ++ (cs.map fun c => c.pat.feed x (lift (c.pat.close l c.body))).toArray) :=
  Proofs.outcomes_compileWith ops lift x miss cs acc

/-- Recover the closed branch at its original index, even if an earlier
row shadows it. The lift can insert the packed parameter of a function. -/
theorem head_compileWith (ops : Includes M Data.model)
    (lift : {b : Ty n} → Term F l.ctx b → Term F Γ b) (x : Term F Γ a)
    (miss : Term F Γ r) (cs : List (Clause M l a r)) (i : Fin cs.length) :
    let c := cs.get i
    ((outcomes? cs.length (compileWith ops lift x miss cs).value).bind (·[i.val]?)).bind
      (head? c.pat) = some (lift (c.pat.close l c.body)) := by
  dsimp only
  rw [outcomes_compileWith]
  simp [head_feed]

/-- Without relocation the exact open body is recovered in the row's
original scope, including unused or shadowing binders. -/
theorem body_compile (ops : Includes M Data.model) (x : Term F l.ctx a)
    (miss : Term F l.ctx r) (cs : List (Clause M l a r)) (i : Fin cs.length) :
    let c := cs.get i
    (((outcomes? cs.length (compile ops x miss cs).value).bind (·[i.val]?)).bind
      (head? c.pat)).bind (body? c.pat l) = some c.body := by
  dsimp only
  rw [compile, head_compileWith, Option.bind_some, body_close]

end Silmaril.Logic.Lem.Pattern.Source.Matrix
