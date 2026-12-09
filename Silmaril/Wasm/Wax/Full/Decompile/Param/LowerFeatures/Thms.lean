module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs

/-! # The lowering driver's feature checks on the constant template

After `collectEnv` (`Param/LowerDriver/Thms.lean`), `Lower.lowerModuleAll` checks the
custom-descriptors and compact-import-section features. For `constAst b`, for every `b`, the
production definitions give, for **any** command-line settings:

* `declaresCustomDescriptors_constAst`, `usesCustomDescriptors_constAst`: the module neither
  declares nor uses custom descriptors;
* `customDescriptorsOn_constAst`: so custom descriptors are on exactly when the command line
  turns them on;
* `checkFeatures_constAst`: the custom-descriptors gate passes, whatever the declared flag
  passed by the driver (here `false`), the command-line `off` flag and the enabled flag;
* `checkCompactImports_constAst`, `compactImportsOn_constAst`: the module does not declare
  compact imports, so the conflict check passes and compact imports follow the command line.

Equations by unfolding the production definitions, checked by the kernel; no evaluation
premise. The stages after these (`cfgOf`, `Reuse.sigsOf`, `lowerFields`, body lowering,
`Elab.run`) are not stated here.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

theorem declaresCustomDescriptors_constAst (b : BitVec 32) :
    Lower.declaresCustomDescriptors (constAst b) = false := by
  with_unfolding_all rfl

theorem usesCustomDescriptors_constAst (b : BitVec 32) :
    Lower.Check.usesCustomDescriptors (constAst b) = false := by
  with_unfolding_all rfl

theorem customDescriptorsOn_constAst (b : BitVec 32) (opts : Lower.ModuleOptions) :
    Lower.customDescriptorsOn (constAst b) opts =
      ((opts.features.reverse.find? (·.1 == .customDescriptors)).map (·.2)).getD false := by
  simp [Lower.customDescriptorsOn, declaresCustomDescriptors_constAst]

theorem checkFeatures_constAst (b : BitVec 32) (cliOff enabled : Bool) :
    Lower.Check.checkFeatures (constAst b) (Lower.declaresCustomDescriptors (constAst b)) cliOff
      enabled = .ok () := by
  simp [Lower.Check.checkFeatures, declaresCustomDescriptors_constAst,
    usesCustomDescriptors_constAst]; rfl

theorem checkCompactImports_constAst (b : BitVec 32) (features : List (Full.Feature × Bool)) :
    Lower.DeclaredFeatures.checkCompactImports (constAst b) features = .ok () := by
  with_unfolding_all rfl

theorem compactImportsOn_constAst (b : BitVec 32) (cliCompact : Bool) :
    Lower.DeclaredFeatures.compactImportsOn (constAst b) cliCompact = cliCompact := by
  with_unfolding_all cases cliCompact <;> rfl

end Silmaril.Wasm.Wax.Full.Decompile.Param
