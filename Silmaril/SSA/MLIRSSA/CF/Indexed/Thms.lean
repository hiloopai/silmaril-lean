module

public import Silmaril.SSA.MLIRSSA.CF.Indexed.Defs
import Silmaril.Proofs.SSA.MLIRSSA.CF.Indexed.Expansion

/-! Exact expansion through every block and the recursive where-table. -/

public section

namespace Silmaril.MLIRSSA.CF.Indexed

open MLIR.Arith (Width Env)
open MLIR.Pure (OpSignature Operands Eval)
open MLIR.CF (Block)
open _root_.SSA.Indexed (Dialect Region Flat)
open _root_.SSA.Indexed.MLIR (Layout)

variable {O : OpSignature} {D E : List (List Width)} {I R Γ A : List Width}
  {X : SSA.Ctx (vocab O)} {d e : Dialect}

theorem arguments_expand (s : Layout d) (ρ : Refs O Γ X) (vs : Operands Γ A) :
    (arguments s ρ vs).expand = (args ρ vs).tm :=
  Proofs.MLIRSSA.CF.Indexed.arguments_expand s ρ vs

theorem body_expand (s : Layout d) (ρ : Refs O Γ X) (b : Block O (Label D) Γ R) :
    (body s ρ b).expand = (lower ρ b).2.rgn :=
  Proofs.MLIRSSA.CF.Indexed.body_expand s ρ b

theorem successor_expand (s : Layout d) (g : Graph O D I R) (l : Label D A) :
    (successor s g l).expand = succBlock g l :=
  Proofs.MLIRSSA.CF.Indexed.successor_expand s g l

theorem emit_expand (s : Layout d) (g : Graph O D I R) : (emit s g).expand = lexical g :=
  Proofs.MLIRSSA.CF.Indexed.emit_expand s g

theorem tree_expand (d : Dialect) (g : Graph O D I R) : (tree d g).expand = lexical g := by
  cases d <;> simp only [tree, emit_expand, Region.expand_quote]

theorem flat_expand (d : Dialect) (g : Graph O D I R) : (flat d g).expand = ordinary g := by
  rw [flat, Region.flat, Flat.expand_quote, tree_expand]
  rfl

theorem tree_returns (d : Dialect) (ev : Eval O) (g : Graph O D I R) (x : Env I)
    (v : (interp ev).ty (SSA.lty [layout R]).erase) :
    v ∈ (interp ev).interpL (tree d g).expand.tr (initial ev x) ↔
      ∃ n y, g.run ev n x = some y ∧ v = resultTag ev y := by
  rw [tree_expand, lexical_returns]

/-- A tree-to-flat certificate in the shared quotient by provable region equality.
The graphs may have different block counts, labels and spelling profiles. -/
theorem validate_provable (ev : Eval O) (g : Graph O D I R) (h : Graph O E I R)
    (cert : SSA.Indexed.Provable.tree (tree d g) = SSA.Indexed.Provable.graph (flat e h)) :
    returns ev g = returns ev h := by
  rw [flat, SSA.Indexed.Provable.graph_flat, SSA.Indexed.Provable.tree, SSA.Indexed.Provable.tree,
    tree_expand, tree_expand] at cert
  exact validate_eqv ev (Quotient.exact cert)

end Silmaril.MLIRSSA.CF.Indexed
