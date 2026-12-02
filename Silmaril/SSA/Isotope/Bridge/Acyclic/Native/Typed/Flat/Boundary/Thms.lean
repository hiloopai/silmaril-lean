module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Typed.Flat.Boundary.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Typed.Flat.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.Native.Typed.Flat.Boundary

/-! # Whole raw trees are finer than validity

The converse of `entryEndpoint_validAt_of_tree_eq` is false for this raw
representation:
- `valid`: the two endpoints are valid (their compiled terms are
  repaired-equal: the reply has type `unit`);
- `trees_ne`: under every choice-induced primitive and every environment,
  the packed raw trees of the original erased programs differ. The raw
  event continuation accepts any erased reply; at the malformed reply
  `inl ()`, `passT` exits with it and `litT` with `()`.

Typed-reply observations (`RawChoice.obs`) do agree, by
`entryEndpoint_validAt_iff_obs`.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.Boundary

open LetCase.Structural.Finite.Stop.PureAtom (Choice)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (choicePrimitive RAtom)
open LambdaSSA.Semantics.Interaction (Event region)
open Silmaril.Elgot.ITree (Tree)

theorem pass_term : (compileReachable wp rp).toLetCase.1 = .inl (.op UOp.k .unit) := pass_term_proof

theorem lit_term : (compileReachable wl rl).toLetCase.1 = .let₁ (.op UOp.k .unit) (.inl .unit) :=
  lit_term_proof

theorem valid : (entryEndpoint wp rp).ValidAt (false : Bool) (entryEndpoint wl rl) := valid_proof

theorem trees_ne (ch : Choice Unit UOp) (env : LambdaSSA.Semantics.Env (RAtom Unit UOp)) :
    (region (choicePrimitive (false : Bool) ch) env passT.erase >>= fun out =>
      pure (Region.packedExitValue out.1 out.2) :
        Tree (Event UOp (RAtom Unit UOp)) (_root_.Silmaril.Isotope.Value (RAtom Unit UOp))) ≠
    (region (choicePrimitive (false : Bool) ch) env litT.erase >>= fun out =>
      pure (Region.packedExitValue out.1 out.2)) :=
  trees_ne_proof ch env

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.Boundary
