module

public import Silmaril.Logic.Lem.Pattern.Source.Matrix.Defs

public section
namespace Silmaril.Logic.Lem.Pattern.Source.Matrix.Proofs
open Core Linker Reconstruction.Expression
variable {D : TypeModel} {O : @Observations D} {F : Fragment} {M : Model F}
  {n d : Nat} {Γ : Ctx n d} {l : Locals n} {a r : Ty n}

theorem branches_branch (ops : Includes M Data.model) (c : Term F Γ .bool) (y z : Term F Γ r) :
    branches? (branch ops c y z) = some (y,z) := by
  simp [branch, branches?, Read.argument?]

theorem head_feed (p : Pat M a) (x : Term F Γ a) (f : Term F Γ (p.arrows r)) :
    head? p (p.feed x f) = some f := by
  induction p generalizing r with
  | wild => rfl
  | bind => simp [head?, Pat.feed, Read.argument?]; rfl
  | via v p ih => exact ih _ _
  | both p q hp hq =>
    simp only [head?, Pat.feed, hq]; exact hp _ _

theorem body_close (p : Pat M a) (l : Locals n) (v : Term F (p.scope l).ctx r) :
    body? p l (p.close l v) = some v := by
  induction p generalizing l r with
  | wild => rfl
  | bind => rfl
  | via v p ih => exact ih _ _
  | both p q hp hq =>
    simp only [body?, Pat.close, hp]; exact hq _ _

theorem outcomes_compileWith (ops : Includes M Data.model)
    (lift : {b : Ty n} → Term F l.ctx b → Term F Γ b) (x : Term F Γ a)
    (miss : Term F Γ r) (cs : List (Clause M l a r)) (acc : Array (Term F Γ r)) :
    outcomes? cs.length (compileWith ops lift x miss cs).value acc =
      some (acc ++ (cs.map fun c => c.pat.feed x (lift (c.pat.close l c.body))).toArray) := by
  induction cs generalizing acc with
  | nil => simp [outcomes?]
  | cons c cs ih =>
    simp only [List.length_cons, compileWith, outcomes?, branches_branch]
    change outcomes? cs.length (compileWith ops lift x miss cs).value (acc.push _) = _
    rw [ih]
    simp

end Silmaril.Logic.Lem.Pattern.Source.Matrix.Proofs
