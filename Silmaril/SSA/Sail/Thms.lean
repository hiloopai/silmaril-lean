module

public import Silmaril.SSA.Sail.Defs
import Silmaril.Proofs.SSA.Sail.Correctness

/-! # Sail bitvector dialect: lowering correctness

The lowering `Block.toLambdaSSA` has exactly the source block's typed
interface and denotation.  The concrete 64-bit examples show the dialect
working at Tiny-x86 register widths (REMS Tiny x86,
229bd8448937042baa51b0a2d14bc437929b0dce).
-/

public section

namespace Silmaril.Sail.BitVec

open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA

variable {Γ : List Width} {w : Width}

/-- The lowered block has a single exit with the declared result type. -/
theorem Block.toLambdaSSA_hasType (block : Block Γ w) :
    Region.HasType (Γ.map Ty.base) block.toLambdaSSA [.base w] :=
  Proofs.Sail.BitVec.toLambdaSSA_hasType block

/-- For every typed input, the lowered block exits at label 0 with
    exactly the source block's direct denotation. -/
theorem Block.toLambdaSSA_eval_iff (block : Block Γ w) (env : Env Γ)
    (label : Nat) (out : Value Atom) :
    Semantics.Region.Eval instr env.toLambdaSSA block.toLambdaSSA () label out () ↔
      label = 0 ∧ out = word (block.denote env) :=
  Proofs.Sail.BitVec.toLambdaSSA_eval_iff block env label out

/-! ### Concrete 64-bit examples (Tiny x86 width) -/

/-- The add-then-xor block computes `(x + y) ⊕ z` for 64-bit inputs. -/
theorem ex_add_xor_denote (x y z : BitVec w64.val) :
    ex_add_xor.denote (Env.cons x (Env.cons y (Env.cons z .nil))) =
      (x + y) ^^^ z := rfl

/-- The LambdaSSA lowering of `ex_add_xor` exits at label 0 with
    the add-then-xor result for every 64-bit input. -/
theorem ex_add_xor_toLambdaSSA_eval (x y z : BitVec w64.val) :
    Semantics.Region.Eval instr
      (Env.cons x (Env.cons y (Env.cons z .nil))).toLambdaSSA
      ex_add_xor.toLambdaSSA () 0 (word (w := w64) ((x + y) ^^^ z)) () :=
  (Block.toLambdaSSA_eval_iff ex_add_xor _ 0 _).mpr ⟨rfl, rfl⟩

/-- The concat block packs two 32-bit halves into a 64-bit word. -/
theorem ex_concat_denote (hi lo : BitVec w32.val) :
    ex_concat.denote (Env.cons hi (Env.cons lo .nil)) =
      BitVec.append hi lo := rfl

end Silmaril.Sail.BitVec

end
