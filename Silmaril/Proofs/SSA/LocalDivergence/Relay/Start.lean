module

public import Silmaril.SSA.LocalDivergence.Relay.Start.Defs
public import Silmaril.SSA.LocalDivergence.Relay.Sem.Thms

/-! Initial resources and names in Neel Krishnaswami's pool calculus.
See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section
namespace SSA.LocalDivergence.Relay.Proofs
open Nom Pool SepAlg
open scoped ProdAlg

theorem startOk : Pool.Start still params startTbl seed (handling wire 0 false) none () := by
  have h : Pool.Start still params Tbl.nil seed (handling wire 0 false) none () :=
    start_still (by simp [supp_emp]) (by simp [params]) (by simp [params])
  refine { h with tbl := Tbl.supports_lkIns h.tbl (by simp [params]) ?_ }
  intro π _
  simp

theorem startFits (c : Code Unit) : Fits sem (start c) (still.part ()) := by
  let σ : Config Unit := Cfg.closed seed c (payload .idle)
  have hf : FitsAt sem σ emp (payload .idle) :=
    fitsAt_closed (join_emp (payload .idle))
  have ha : TAct sem σ.toTbl (payload .idle) (.newlock wire .channel (payload .idle))
      startTbl (handling wire 0 false) := by
    refine TAct.newlock _ _ _ (precise _) rfl ⟨.idle, rfl⟩ (join_emp _) ?_
    rw [handling, fraction_zero]
    exact join_comm (join_emp _)
  have hs := ha.fitsAt_thr trivial hf (FMap.val_single_self seed (c, payload .idle)) c
  change Fits sem ((Cfg.one startTbl seed c (payload .idle) none).setThr seed c
    (handling wire 0 false)) emp at hs
  rw [Cfg.one_setThr] at hs
  exact hs

end SSA.LocalDivergence.Relay.Proofs
