module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Taint.Inline.Transfer.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.TaintTransfer

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Taint

open Core CoreAdapter

/-- Renamed tuple and case patterns assign the same entire transformed
set to each binder, with the same overwrite order. -/
theorem Transfer.bind (t : Transfer) (e : Env) (xs : Atoms) (pat : Pattern Sym) :
    bind (t.env e) (t.atoms xs) pat = t.env (bind e xs pat) :=
  bindMapProof t e xs pat

/-- For the full supported pure comparison grammar, transporting atoms
commutes with the occurrence-expanded computation, including every local
binder update and missing-name failure. The occurrence expansion must be
fixed independently of the taint environment. -/
theorem Transfer.pure (t : Transfer) (expand : Path → TypedProfile.Pure → Option TypedProfile.Pure)
    (n : Nat) (p : Path) (e : Env) (pe : TypedProfile.Pure) :
    pureWith expand n p (t.env e) pe = (pureWith expand n p e pe).map t.output :=
  pureMapProof t expand n p e pe

/-- Isolate one load's contribution (optionally relabeling it). A clean
operand stays clean; duplicate occurrences of the watched atom still
contribute exactly one atom. -/
def Transfer.watch (fromI toI : Nat) : Transfer where
  atoms xs := if fromI ∈ xs then [toI] else []
  empty := by simp
  join := watchJoinProof fromI toI

/-- Each of the two checked comparison scaffolds joins an effect operand
with a clean integer literal, then binds their union into the tuple
pattern. The continuation is evaluated with those actual binder updates;
there is no taint on the literal itself and no componentwise split. -/
theorem walk_literal_pair (s : Scope) (exp : Path → Path → TypedProfile.Pure → Option TypedProfile.Pure)
    (n : Nat) (p : Path) (e : Env) (a b c pa : List Annot) (pat : Pattern Sym) (k : Int)
    (l r : Body) (x y : Output)
    (hl : walkWith s exp (n+2) (child (child p 0) 0) e l = some x)
    (hr : walkWith s exp (n+3) (child p 1) (bind x.env (union (union [] x.atoms) []) pat) r = some y) :
    let lit : Body := .mk c (.pure (.mk pa (.loaded .integer) (.val (.loaded (.specified (.integer k))))))
    walkWith s exp (n+4) p e (.mk a (.wseq pat (.mk b (.unseq [l,lit])) r)) =
      some ⟨y.env,y.atoms,append x.deps y.deps⟩ :=
  literalPairProof s exp n p e a b c pa pat k l r x y hl hr

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Taint
