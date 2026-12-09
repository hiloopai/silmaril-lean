module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Graph.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Semantics.ITree.Defs

/-! # The raw erased interaction interpreter of LetIter

`runTm instr env t` runs a LetIter term over erased runtime values and a raw
interaction primitive, in the conventions of `Interaction.term`: bound
variable `i` reads `env i`, binders push with `extend`, a shape mismatch
diverges, and `iter a b` is the actual weak interaction-tree iterator, with
`inl` exiting and `inr` continuing. No typing is involved.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LambdaSSA.Semantics (Env extend)
open LambdaSSA.Semantics.Interaction (Primitive)
open Silmaril.Elgot.ITree (Tree diverge iterate)

variable {F : Type → Type} {Φ α : Type}

/-- Classify a loop-body result: `inl` exits, `inr` continues, anything else
diverges. -/
def loopResult : Silmaril.Isotope.Value α → Tree F (Silmaril.Isotope.Value α ⊕ Silmaril.Isotope.Value α)
  | .inl x => pure (.inl x)
  | .inr s => pure (.inr s)
  | _ => diverge

/-- Run a LetIter term with no free names. -/
noncomputable def runTm (instr : Primitive F Φ α) : {n : Nat} → Env α →
    LetIter.LocallyNameless.Tm Empty Φ n → Tree F (Silmaril.Isotope.Value α)
  | _, _, .fv x => nomatch x
  | _, env, .bv i => pure (env i.val)
  | _, env, .op f a => runTm instr env a >>= instr f
  | _, env, .let₁ a b => runTm instr env a >>= fun v => runTm instr (extend env v) b
  | _, _, .unit => pure .unit
  | _, env, .pair a b => runTm instr env a >>= fun x => runTm instr env b >>= fun y => pure (.pair x y)
  | _, env, .let₂ a b => runTm instr env a >>= fun
    | .pair x y => runTm instr (extend (extend env x) y) b
    | _ => diverge
  | _, env, .inl a => runTm instr env a >>= fun v => pure (.inl v)
  | _, env, .inr a => runTm instr env a >>= fun v => pure (.inr v)
  | _, env, .case e l r => runTm instr env e >>= fun
    | .inl v => runTm instr (extend env v) l
    | .inr v => runTm instr (extend env v) r
    | _ => diverge
  | _, env, .abort a => runTm instr env a >>= fun _ => diverge
  | _, env, .iter a b => runTm instr env a >>=
      iterate (fun s => runTm instr (extend env s) b >>= loopResult)

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
