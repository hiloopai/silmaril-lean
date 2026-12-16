module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Defs

/-! # Structural nesting of while regions -/

@[expose] public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive

open Silmaril.MLIR

variable {O : Pure.OpSignature} {Γ R : Ctx} {k : Kind}

/-- Count simultaneously nested while bodies and tests. A loop in
the setup or continuation is a sibling of the current one. -/
def Block.depth : {Γ : Ctx} → {k : Kind} → Block O Γ k → Nat
  | _, _, .done _ => 0
  | _, _, .letOp _ _ d => d.depth
  | _, _, .letIf _ a b c => max (max a.depth b.depth) c.depth
  | _, _, .letWhile a t b d => max (max a.depth d.depth) (max t.depth b.depth + 1)

theorem depth_plain (b : Pure.Code O k.Term Γ) : (plain k b).depth = 0 := by
  induction b <;> simp only [plain, Block.depth, *]

theorem depth_arm (a : SCF.IfWhile.Arm O Γ R) : (fromArm a).depth ≤ 1 := by
  cases a <;> simp [fromArm, Block.depth, depth_plain]

theorem depth_embed (q : SCF.IfWhile.Program O Γ R) : (embed q).depth ≤ 1 := by
  unfold embed
  rw [Block.depth, depth_plain]
  exact max_le (max_le (depth_arm _) (depth_arm _)) (Nat.zero_le _)

end Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive
