module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerPrefix.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesLowerPrefix

/-! # The lowering driver's prefix on the `ktreesAst` profile, at the parser's locations

This is the first stage of the lowering obligation `Task.lowerKTrees fs`. That obligation is about
every module `SameUpToLoc` to `ktreesAst fs`, because the pipeline lowers the freshly parsed AST.

**The parsed module's shape** (`ktreesAstAt_of_sameUpToLoc`). Every such module is
`ktreesAstAt fs T0 T1 Ls` (`KTreesLowerPrefix.Defs`): both type fields and every function field,
with every location free, one location record per function (`Ls.length = fs.length`), and
bodies that relocate to the trees' expressions (`BodiesOk`).

**The driver prefix.** These stages of production `Lower.lowerModuleAll` do not read the bodies,
and they hold at every location:
* `expandSplices_ktreesAstAt`: no splice, so the module is unchanged.
* `flattenConditionals_ktreesAstAt` and `flattenSelected_ktreesAstAt`: no conditional field.
* `collectEnv_ktreesAstAt`: the environment `kEnvAt`, which has:
  - the types `t_0` and `t_1` at the parsed locations, and the synthesized `<string>`;
  - one recursion group each;
  - function `f_i`'s signature `(T, T) → T` at its own width, in order
    (`kEnvAt_functions_eq`). Direct-call elaboration reads these.
* `checkModule_ktreesAstAt`: the module checks pass, **given distinct export names**. This is the
  first lowering stage that needs that premise. `checkModule` decodes each export attribute's
  bytes back to a `String` (`Lower.exports`, by `String.fromUTF8?`, which round-trips:
  `exports_kfnAt`) and rejects a repeated name.

**Not covered.** Elaboration and lowering of the bodies, the field passes, and the post-pass. These
are the later stages of `Task.lowerKTrees`. No production code is changed.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **The parsed module's shape**, at the parser's locations. -/
theorem ktreesAstAt_of_sameUpToLoc (fs : List (String × KFn)) {p : Module Loc}
    (h : SameUpToLoc p (ktreesAst fs)) :
    ∃ T0 T1 Ls, p = ktreesAstAt fs T0 T1 Ls ∧ Ls.length = fs.length ∧ BodiesOk fs Ls :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerPrefix.ktreesAstAt_of_sameUpToLoc fs h

variable (fs : List (String × KFn)) (T0 T1 : KTyLocs) (Ls : List KFnLocs)

theorem expandSplices_ktreesAstAt :
    Lower.expandSplices (ktreesAstAt fs T0 T1 Ls) = .ok (ktreesAstAt fs T0 T1 Ls) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerPrefix.expandSplices_at fs T0 T1 Ls

theorem flattenConditionals_ktreesAstAt :
    Lower.flattenConditionals (ktreesAstAt fs T0 T1 Ls) = ktreesAstAt fs T0 T1 Ls :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerPrefix.flattenConditionals_at fs T0 T1 Ls

theorem flattenSelected_ktreesAstAt (sel : Lower.Selection) :
    Lower.flattenSelected sel (ktreesAstAt fs T0 T1 Ls) = ktreesAstAt fs T0 T1 Ls :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerPrefix.flattenSelected_at fs T0 T1 Ls sel

theorem collectEnv_ktreesAstAt :
    Lower.collectEnv (ktreesAstAt fs T0 T1 Ls) = .ok (kTypesAt T0 T1, kEnvAt fs T0 T1 Ls) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerPrefix.collectEnv_at fs T0 T1 Ls

theorem kEnvAt_functions_eq (hlen : Ls.length = fs.length) :
    (kEnvAt fs T0 T1 Ls).functions =
      fs.zipIdx.map fun x => (Convert.funcName x.2, kSig x.1.2.1) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerPrefix.kEnvAt_functions fs T0 T1 Ls hlen

/-- **The module checks**, given distinct export names. -/
theorem checkModule_ktreesAstAt (hlen : Ls.length = fs.length) (hnd : (fs.map Prod.fst).Nodup) :
    Lower.Check.checkModule (ktreesAstAt fs T0 T1 Ls) = .ok () :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerPrefix.checkModule_at fs T0 T1 Ls hlen hnd

/-- The export attribute decodes back to the export name. -/
theorem exports_kfnAt (f name : String) (lv sp : Loc) :
    Lower.exports f
      [{ name := "export", value := some (.mk (.string none name.toUTF8.toList) lv {}),
         guard := none, span := sp }] = .ok [name] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerPrefix.exports_kfnAt f name lv sp

end Silmaril.Wasm.Wax.Full.Decompile.Param
