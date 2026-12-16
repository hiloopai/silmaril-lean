module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Indexed.Renaming

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive.Indexed.Proofs

open Silmaril.MLIR CategoryTheory

variable {O U V : Pure.OpSignature} (f : OpMap O U) (g : OpMap U V)
  {Γ R : Ctx} {k : Kind} {rs : List Shape}

theorem rename_id : rename (O := O) (fun o => o) = 𝟙 (signature O) := by
  unfold rename
  congr 1
  funext a p o
  cases o <;> rfl

theorem rename_comp : rename (O := O) (U := V) (fun o => g (f o)) = rename f ≫ rename g := by
  unfold rename
  congr 1
  funext a p o
  cases o <;> rfl

private theorem node_map (op : Symbol O (profile (.input Γ) (.computation k) rs))
    (xs : Children O rs) (ys : Children U rs) (h : ∀ i, (xs i).map (rename f) = ys i) :
    (node op xs).map (rename f) = node (Symbol.map f op) ys :=
  congrArg (node (Symbol.map f op)) (funext h)

theorem quote_map (c : Block O Γ k) : (quote c).map (rename f) = quote (c.map f) := by
  induction c with
  | done t => apply node_map; exact fun i => i.elim0
  | letOp op xs d ih =>
    apply node_map
    exact Fin.cases ih (fun i => i.elim0)
  | letIf t a b d ha hb hd =>
    apply node_map
    exact Fin.cases ha (Fin.cases hb (Fin.cases hd (fun i => i.elim0)))
  | letWhile a t b d ha ht hb hd =>
    apply node_map
    exact Fin.cases ha (Fin.cases ht (Fin.cases hb (Fin.cases hd (fun i => i.elim0))))

private theorem observe_map (c : Block O Γ (.yield R)) :
    (observe c).map (rename f) = observe (c.map f) := by
  refine congrArg₂ (fun (x : Body U (Γ, .yield R)) bs => Institution.Term.app
    (S := signature U) (Symbol.observe R) (fun _ => x) bs 0) (quote_map f c) ?_
  exact funext fun i => i.elim0

theorem equation_map (c d : Block O Γ (.yield R)) :
    (equation c d).map (rename f) = equation (c.map f) (d.map f) :=
  congrArg₂ (Institution.Equation.mk (S := signature U) 1 1 (single (.input Γ)) (single (.observations R)))
    (funext fun _ => observe_map f c) (funext fun _ => observe_map f d)

end Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive.Indexed.Proofs
