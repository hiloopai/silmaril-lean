module

public import Silmaril.SSA.LoopConversion.Backup.Defs
public import Silmaril.SSA.LoopConversion.Alternatives.Defs

/-! A finite but arbitrarily large choice of writes to a standard SC heap. -/

@[expose] public section
namespace SSA.Designated.SC.Std.PrivateStore

variable {A : Type} [DecidableEq A] [Infinite A]

/-- Write any one number from zero through the upper bound, inclusive. -/
noncomputable def putUpTo : ℕ → Label (A := A) loc loc
  | 0 => put 0
  | n + 1 => LoopConversion.Labels.choose (putUpTo n) (put (n + 1))

end SSA.Designated.SC.Std.PrivateStore
