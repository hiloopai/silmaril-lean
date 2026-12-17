module

public import Silmaril.Proofs.SSA.NativeRATotal.Schedule
import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolAdequacyR.Thms
import Silmaril.SSA.Refinement.ClosedOver.Thms

/-! Transport of native progress down Neel Krishnaswami's SC order.
The upper run is reconstructed at the given physical history and view. -/

public section
namespace SSA.NativeRATotal.Proofs

open Pool Nom SepAlg RAV
open scoped Pointwise ProdAlg

variable {A W F X Mem : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [NomSepAlg A W] [NomSepAlg A Mem] [Nominal A F] [∀ k, Nominal A (S.Arg k)]
  [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} (R : Over M Mem) {sem : F → Set (Part A W F)}
  {c d : Tree (thrSigF A F S).R X} {D : Finset A} {w : W} {V : RA.View A} {m : Mem}

theorem progress_le (le : LeRet M sem D c d (w, emp)) (cur : R.CurAt V w m) :
    let lower := (St.init c.forget, Views.init V)
    let upper := (St.init d.forget, Views.init V)
    (RPoolDiverges R.MR lower m → RPoolDiverges R.MR upper m) ∧
      ((∀ a w, M.step a w ≠ some ∅) → RPoolDeadlocks9BA R.MR lower m → RPoolDeadlocks9BA R.MR upper m) := by
  obtain ⟨g, j⟩ := cur.sub_erase
  let p : Part A W F := (w, emp)
  let b : Part A W F := (g, emp)
  obtain ⟨i, U, sub, root, own, idle⟩ := reservation D p b
  have fit : FitsAt sem (Cfg.one Tbl.nil i c p none) b (R.erase m, emp) := fitsAt_one (join_comm j)
  have safe := Refinement.ClosedOver.not_faults le.valid' cur
  constructor
  · intro div
    exact rpoolDiverges_of_diverges R safe (V4b3f8f5b.SC.Pool.LeR.diverges_closed_runs
      R.sc_w1 R.sc_equivariant (le.mono sub) fit root idle own (div.diverges R))
  · intro nb dead
    exact (rpoolDeadlocks_iff_blocked R safe).2 (V4b3f8f5b.SC.Pool.LeR.blocked_closed_runs
      R.sc_w1 R.sc_equivariant nb (le.mono sub) fit root idle own (dead.blocked R))

variable {Pre : Set W} {Q : Set (X × Part A W F)}

theorem total_of_le (nb : ∀ a w, M.step a w ≠ some ∅)
    (h : ∀ w ∈ Pre, ∃ D, LeRet M sem D c d (w, emp) ∧
      ValidRuns M sem (fun _ => Q) (fun _ => ∅) D d (w, emp))
    (upper : RPoolTripleTotalV R.MR (St.init d.forget) (R.upPre Pre) (plusR (R.upQ (fun _ => Q) ∅))) :
    RPoolTripleTotalV R.MR (St.init c.forget) (R.upPre Pre) (plusR (R.upQ (fun _ => Q) ∅)) := by
  constructor
  · apply Refinement.ClosedOver.poolTripleV (sem := sem)
    intro w hw
    obtain ⟨D, le, v⟩ := h w hw
    exact ⟨D, LeR.validRuns R.sc_w1 (fun _ _ _ _ _ _ h => h) le v⟩
  · intro V p g m hp hj
    obtain ⟨D, le, _⟩ := h _ hp.1
    obtain ⟨div, dead⟩ := progress_le R le ⟨p, Sub.of_join_left hj, rfl, hp.2⟩
    obtain ⟨nd, nb'⟩ := upper.2 V p g m hp hj
    exact ⟨fun d => nd (div d), fun b => nb' (dead nb b)⟩

end SSA.NativeRATotal.Proofs
