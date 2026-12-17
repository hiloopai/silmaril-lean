module

public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqFalseOrder.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqPoolHolesRuns.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EraseEq.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EraseSound.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.SoundPoolRuns.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.SoundRuns.Thms
public import Silmaril.SSA.KrishnaswamiStep2.RA.AdequacyRuns.Thms
public import Silmaril.SSA.KrishnaswamiStep2.RA.Atomic.RelabelRuns.Thms
public import Silmaril.SSA.KrishnaswamiStep2.RA.Atomic.StageEff.Thms
public import Silmaril.SSA.KrishnaswamiStep2.RA.SafetyInstOrder.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.DetOrder.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.EqPoolHolesR.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.EqPoolHolesRuns.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.Example.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.ExampleLock.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.LePool.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.LeTEq.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.SoundOrderEq.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.UnitDeadlock.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.UnitPred.Thms

/-!
# The acquire₁ switch

Neel Krishnaswami, *ssa-v2*, `ff77e9047eafd3ef8dc127ac841d28152639861d`.
Use `SSA.Vff77e904` for the new judgement and effect algebras. The standard
run theorem is `SC.Std.CDerOn.sound_std`. See
`docs/ssa/ssa-v2/krishnaswami-step2.md` and `NOTICES/KrishnaswamiSSA`.
-/
