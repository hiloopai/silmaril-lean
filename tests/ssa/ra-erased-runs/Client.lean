module

import Silmaril.SSA.RAErasedRuns.Thms
import Silmaril.SSA.RunCong.Closed.Examples.Thms

/-! Neel Krishnaswami's G1. Strengthen a contract, then run it on the history heap. -/

namespace SSA.RAErasedRuns.Example

open Designated Designated.Ref Designated.SC Designated.SC.Std
open RunEffects.TotalInvariant Nom SepAlg
open scoped ProdAlg

private noncomputable abbrev R : RAV.Over (model ℕ).Mt (RAV.Mem ℕ) := RAV.overT ℕ
local instance : SepAlg (Tok ℕ T.Fml) := NomSepAlg.toSepAlg ℕ
local instance : SepAlg (LPart ℕ (Heap ℕ) T.Fml) := NomSepAlg.toSepAlg ℕ

-- The one-way use of the outer equation transfers the serial effects to the fork/join.
private theorem strengthened : (raRuns R T).ValidReg target parallel start := by
  have h := region_of_le (L := post) (δ := Fx.one) (u := parallel) (r := serial) (P := pre) R (fun γ q hq D he hp =>
    (RunEffects.Judgment.standard equation γ q hq D he hp).2.2.1) (standard R linear)
  exact partial_inv R h.1 h.2 trivial (fun _ => independent) Fx.one

private theorem atCell (l : ℕ) :
    (raRuns R T).ValidAt (target.at (.unit, l)) (supp ((.unit, l) : (model ℕ).env Γ))
      (parallel.den (.unit, l)) (start.sat (.unit, l)) :=
  strengthened (.unit, l)

example : ¬ (raPart R T).ValidReg target parallel start := (g1 R).2

-- Every raw exit keeps the frame. Some representative returns a main part
-- current for its final view whose erasure is exactly the original zero cell.
private theorem framed (l : ℕ) {p f m m' : RAV.Mem ℕ} {V V' : RA.View ℕ} {B : Finset ℕ}
    (hp : R.erase p = Heap.single l (.num 0)) (hj : Join p f m) (hc : R.Cur V p)
    (exit : RAV.RPoolExitsV R.MR (St.init (parallel.den (.unit, l)).forget, RAV.Views.init V)
      m B () V' m') :
    Sub f m' ∧ ∃ B₁ V₁ m₁ pm, Res.mk B ((), V', m') = Res.mk B₁ ((), V₁, m₁) ∧
      Sub pm m₁ ∧ V ≤ V₁ ∧ R.Cur V₁ pm ∧ R.erase pm = Heap.single l (.num 0) := by
  have input : ((R.erase p, emp), Obs.obs ⊤ ∅) ∈ start.sat (.unit, l) := by
    rw [hp]
    exact admits l
  have v := runs R (atCell l) input
  obtain ⟨keep, B₁, x, V₁, m₁, _, pm, _, _, τ, eq, _, _, out, main, up, cur, _, O, post⟩ :=
    Refinement.ClosedOver.exits_frame v hj hc exit ∅
  cases x
  refine ⟨keep, B₁, V₁, m₁, pm, eq, (Sub.of_join_left main).trans (Sub.of_join_left out), up, cur, ?_⟩
  exact congrArg (fun q : Part ℕ (Heap ℕ) T.Fml => q.1) (exact_cell post)

-- There really is an exit on every such input, even with a stale idle frame.
private theorem outcome (l : ℕ) {V : RA.View ℕ} {m : RAV.Mem ℕ}
    (current : R.CurAt V (Heap.single l (.num 0)) m) :
    ¬ RAV.RPoolFaults R.MR (St.init (parallel.den (.unit, l)).forget, RAV.Views.init V) m ∧
      Refinement.ClosedOverPlus.closed R (parallel.den (.unit, l)) V m =
        some {some (some (Res.mk ∅ ((), R.erase m)))} := by
  obtain ⟨nofault, sc⟩ := closed R (atCell l) (admits l) current
  refine ⟨nofault, sc.trans ?_⟩
  have hpre : (RunEffects.TotalInvariant.cell l 0, Obs.obs ⊤ ∅) ∈ pre.sat (.unit, l) := by
    obtain ⟨q, _, h, rfl, j⟩ := admits l
    rw [join_func j (join_emp q)]
    exact h.1
  have eq := RunEffects.Judgment.standard equation (.unit, l) _ hpre _
    Finset.subset_union_left Finset.subset_union_right
  have ret : serial.den (.unit, l) = Tree.ret () := by
    rw [serial, den_seq_wk]
    exact Tree.ret_bind _ _
  obtain ⟨_, frame⟩ := current.sub_erase
  have hj := join_comm frame
  have same := (Pool.EquivRet.outPlus_closed_runs R.sc_equivariant R.sc_noInvent mt_not_blocked eq.2.2 hj).1
  rw [ret] at same
  have cmp := RunCong.Closed.Examples.n6_equiv (Finset.mem_singleton_self l)
  exact same.trans ((cmp.outPlus_closed_runs R.sc_equivariant R.sc_noInvent mt_not_blocked hj).1.symm.trans
    (RunCong.Closed.Examples.n6_outPlus hj))

example (l : ℕ) :
    let h := Heap.single l (Val.num 0)
    Refinement.ClosedOverPlus.closed R (parallel.den (.unit, l)) (R.vlift h) (R.lift h) =
      some {some (some (Res.mk ∅ ((), h)))} := by
  intro h
  have hc := R.curAt_of_whole (R.cur_lift h) (Sub.of_join_left (join_emp (R.erase (R.lift h))))
  rw [R.erase_lift] at hc
  rw [(outcome l hc).2, R.erase_lift]

end SSA.RAErasedRuns.Example
