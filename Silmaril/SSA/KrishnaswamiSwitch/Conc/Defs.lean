module

public import Silmaril.SSA.KrishnaswamiDetRuns.Conc.SoundRunsOrder.Thms

/-!
# Meanings of a concurrent judgement

Neel Krishnaswami, *ssa-v2*, revision `945d621412185caf8742b5dff0f7ac512a6180b3`.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/krishnaswami-switch.md`.

The plain names use run effects. The other readings remain distinct.
-/

@[expose] public section

namespace SSA.V945d6214

/-! ## Effects on the run order -/

abbrev Ref.CJudg.Eff := @SSA.V4b3f8f5b.Ref.CJudg.EffR
abbrev Ref.CJudg.Safe := @SSA.Ref.CJudg.SafeRuns
abbrev Ref.CJudg.Sem := @SSA.V4b3f8f5b.Ref.CJudg.SemOrder
abbrev Ref.CJudg.SemIn := @SSA.V4b3f8f5b.Ref.CJudg.SemInOrder
abbrev Ref.CJudg.Valid := @SSA.V4b3f8f5b.Ref.CJudg.ValidOrder

/-! ## Threadwise safety and segment effects -/

abbrev Ref.CJudg.EffSeg := @SSA.Designated.Ref.CJudg.Eff
abbrev Ref.CJudg.SafeByThread := @SSA.Designated.Ref.CJudg.Safe
abbrev Ref.CJudg.SemInSeg := @SSA.Specified.Ref.CJudg.SemIn
abbrev Ref.CJudg.SemSeg := @SSA.Designated.Ref.CJudg.Sem
abbrev Ref.CJudg.ValidSeg := @SSA.Designated.Ref.CJudg.Valid

/-! ## Run validity and segment effects -/

abbrev Ref.CJudg.SemInRunsSeg := @SSA.Designated.Ref.CJudg.SemInRuns
abbrev Ref.CJudg.SemRunsSeg := @SSA.Designated.Ref.CJudg.SemRuns
abbrev Ref.CJudg.ValidRunsSeg := @SSA.Ref.CJudg.ValidRuns

end SSA.V945d6214
