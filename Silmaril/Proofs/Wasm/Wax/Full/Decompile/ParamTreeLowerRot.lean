module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLowerAt.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLowerK.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreePipeline.Defs

@[expose] public section

/-! # Proofs: `Task.lowerTree` with rotations, through the constant-tree embedding

`OpTree.toC` embeds an operator tree as a literal-free constant tree. It keeps the Wax expression
(`wax_toC`) and the lowered code (`tcode_toC`). So `ctreeAst t e.toC = treeAst t e` and
`ctreeLowered t e.toC = treeLowered t e`, and `lowerCTree_of` gives `Task.lowerTree t e`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.TreeLowerRotP

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

theorem wax_toC (t : Silmaril.Wasm.IntType) : ∀ e : OpTree, (e.toC : CTree t).wax = e.wax
  | .param _ => rfl
  | .bin o a b => by simp only [OpTree.toC, CTree.wax, OpTree.wax, wax_toC t a, wax_toC t b]

theorem tcode_toC (t : Silmaril.Wasm.IntType) : ∀ e : OpTree, (e.toC : CTree t).tcode = e.tcode t
  | .param _ => rfl
  | .bin o a b => by simp only [OpTree.toC, CTree.tcode, OpTree.tcode, tcode_toC t a, tcode_toC t b]

theorem treeAst_toC (t : Silmaril.Wasm.IntType) (e : OpTree) : ctreeAst t e.toC = treeAst t e := by
  rw [ctreeAst_eq_bound, treeAst_eq_boundModuleAst, wax_toC]

theorem treeLowered_toC (t : Silmaril.Wasm.IntType) (e : OpTree) :
    ctreeLowered t e.toC = treeLowered t e := by
  simp only [ctreeLowered, treeLowered, tcode_toC]

theorem lowerTree_of_depth (t : Silmaril.Wasm.IntType) (e : OpTree)
    (hd : (e.toC : CTree t).toK.elabDepth ≤ 99998) : Task.lowerTree t e := by
  intro p hp
  have h := lowerCTree_of t e.toC hd p (by rw [treeAst_toC]; exact hp)
  rwa [treeLowered_toC] at h

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.TreeLowerRotP
