module

public import Silmaril.SSA.StandardLazyBack.Quiet.Defs
public import Silmaril.SSA.LazyStopOrigin.Defs

/-! Independent comparison with the stop-only restriction of Neel
Krishnaswami's historical observer. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.StandardLazyBack.Learned

open Pool Quiet SepAlg
open scoped ProdAlg

attribute [local instance] StandardLazyBack.Quiet.resourceAlg

noncomputable section

/-- Add just the stop check, keeping the same underlying two-name observer. -/
abbrev stopOnly := StopOrigin.guarded M sem (liberal 2) D
  (fun x => x.free) resume (fun _ => False)

/-- A single thread at key 0 with no resources or run token. -/
abbrev one (c : Thread) : Config := Cfg.one Tbl.nil 0 c emp none

end
end SSA.StandardLazyBack.Learned
