module

public import Silmaril.SSA.BlockSyntax.Examples

/-! # Denotation and exact expansion of quoted blocks -/

public section

namespace Silmaril.SSA.BlockSyntax.Examples

open Silmaril.MLIR.Arith (Width)
open _root_.SSA (Sig)

theorem squareSum_denote (w : Width) (x y : BitVec w.val) :
    (squareSum w).denote (.cons x (.cons y .nil)) = (x + y) * (x + y) := rfl

theorem fallback_eq (S : Sig) (A B : S.Ty) :
    fallback S A B = .let_ (.case (.var .z) (.var .z) (.var (.s (.s .z)))) (.var .z) := rfl

theorem swap_eq (S : Sig) (A B : S.Ty) :
    swap S A B = .letpair (.var .z) (.let_ (.pair (.var .z) (.var (.s .z))) (.var .z)) := rfl

end Silmaril.SSA.BlockSyntax.Examples
