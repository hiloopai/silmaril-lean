module

public import Silmaril.SSA.BlockSyntax.Hoare
public import Silmaril.SSA.BlockSyntax.Concurrent.Thms

/-!
# Open CSL annotations for Neel Krishnaswami's concurrent regions

These quotations use the native safety judgments. They retain the
thread's owned tokens and the exit label's obligation-sensitive meaning.
-/

public meta section

namespace Silmaril.SSA.BlockSyntax

open _root_.SSA.Ref

/-- State the native partial judgment of an open thread. -/
scoped macro "csl_open_partial%" t:ssaTriple : term => do
  let (p, c, q) ← expandTriple t
  `(CValidReg $q $c $p)

/-- State the native total judgment, including the obligations at each exit. -/
scoped macro "csl_open_total%" t:ssaTriple : term => do
  let (p, c, q) ← expandTriple t
  `(CValidRegT $q $c $p)

end Silmaril.SSA.BlockSyntax
