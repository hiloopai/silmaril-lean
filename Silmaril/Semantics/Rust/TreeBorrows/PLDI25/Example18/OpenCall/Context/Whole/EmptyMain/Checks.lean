module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.Thms

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain

/-- Both installed programs return unit from empty main on the original pool semantics. -/
theorem empty_main_returns :
    ∃ scheduleT scheduleS lastT lastS,
      Concurrent.PoolSteps (Entry.Scheduled.Step (program true)) start scheduleT lastT ∧
      Concurrent.PoolSteps (Entry.Scheduled.Step (program false)) start scheduleS lastS ∧
      lastT.threads[0]? = some (.inr (.val [])) ∧ lastS.threads[0]? = some (.inr (.val [])) := by
  obtain ⟨scheduleT, lastT, runT, atT⟩ := target_returns
  obtain ⟨scheduleS, lastS, runS, atS⟩ := match_return runT atT
  exact ⟨scheduleT, scheduleS, lastT, lastS, runT, runS, atT, atS⟩

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain
