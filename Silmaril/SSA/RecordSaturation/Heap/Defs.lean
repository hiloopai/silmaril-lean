module

public import Silmaril.SSA.RecordSaturation.Defs
public import Silmaril.SSA.HeapTypicality.Blocks.Defs

/-! The same real syntax test as typed C2, also applicable to labels. -/

@[expose] public section

namespace SSA.RecordSaturation

open SSA.Std Silmaril.SSA.AssertionCompleteness

/-- Exclude recursion and scheduler choice. All four heap instructions are allowed. -/
abbrev Straight {Γ : Ctx sig} {l : sig.LTy} {p : sig.CTy} (v : LTm sig Γ l p) :=
  fragment False (fun f => f ≠ SEOp.ch) v

end SSA.RecordSaturation
