module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Projection.Scoped.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardValue.Defs

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer.Scoped

/-- The remaining action and inline supplies, without an arbitrary branch
assignment. The specified read itself is supplied independently. -/
structure GuardInputs where
  tables : Tables
  globalEmit : CoreAdapter.Path → Option Nat
  underLimit : Bool
  pureExpand : CoreAdapter.Path → CoreAdapter.Path → TypedProfile.Pure → Option TypedProfile.Pure

/-- Compose the guarded preexec producer with the recognized reader's
single condition. Other effect paths/condition keys are not admitted. -/
@[expose] def buildFromRead {p loc marker ci source raw budget rows}
    (c : Spine p loc marker ci source raw budget rows) (a : GuardInputs) (fuel : Nat)
    (lo hi : Int) (load : GuardBinding.Semantics.Loaded) : Option (Result p fuel source) := do
  let s ← GuardValue.site c.readerPath c.reader
  let b ← s.value lo hi load
  build c ⟨a.tables,a.globalEmit,s.at b,a.underLimit,a.pureExpand⟩ fuel

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer.Scoped
