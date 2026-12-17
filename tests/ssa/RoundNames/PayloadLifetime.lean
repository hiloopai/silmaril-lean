module

import Silmaril.SSA.RoundNames.PayloadSwap.Thms
import Silmaril.SSA.RoundNames.CachedName.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolLawHeld.Thms

/-! On Neel Krishnaswami's SC heap, one acquire/release restores the
exact initial payload. The held cursor still proves a private receipt. -/

open SSA SSA.Pool SSA.Nom SSA.SepAlg SSA.Pool.RoundNames SSA.Pool.RoundNames.Receipt
open SSA.Pool.RoundNames.Receipt.Cache
open scoped Pointwise ProdAlg

local instance : SepAlg Resource := NomSepAlg.toSepAlg Nat
local instance : SepAlg (Tok Nat Formula) := NomSepAlg.toSepAlg Nat

private abbrev test := collect.test reserve
private noncomputable abbrev here := collect.atPos reserve 0
private noncomputable abbrev lockCycle := acquireN 1 (releaseN 1 finish)
private noncomputable abbrev begin := initial (.name 4) lockCycle
private abbrev cached (T : PayloadSwap.Table Nat) := PayloadSwap.Holds T (.lock 1) invariant (cache (.name 4))

private theorem acquire_release :
    cached begin.toTbl ∧ ∃ s t y z,
    Logged machine Std.Fml.sem test [] [s] (reserve, begin, here) y ∧ ¬ cached y.2.1.toTbl ∧
    Logged machine Std.Fml.sem test [] [t] y z ∧ cached z.2.1.toTbl ∧ s.took Std.Fml.sem 4 := by
  have out : Join (Std.statePart (Heap.single 3 (.num 0))) key (output (.num 0)) :=
    ⟨join_emp _, join_comm (join_emp _)⟩
  have start : cached begin.toTbl := rfl
  have hit : begin.pool.val 0 = some (lockCycle, output (.num 0)) := rfl
  obtain ⟨whole, fit⟩ := fits (.name 4) lockCycle
  obtain ⟨_, _, part, _, _, take⟩ := fit.acquire hit (cm := LCell.full false invariant) rfl out start
  obtain ⟨_, held, was, _⟩ := Held.of_acquire take fit.good
  cases was.symm.trans start
  have st := Step.acquire (M := machine) (g := frame) (κ := fun _ => releaseN 1 finish) hit take
  let mid := (begin.withTbl (begin.toTbl.lkIns 1 (invariant, .held))).setThr 0 (releaseN 1 finish) part
  let D := reserve ∪ supp (cache (.name 4)) ∪ supp whole.1
  have first := Logged.step (Logged.refl (E := test) (reserve, begin, here)) fit st (Finset.disjoint_empty_left _)
  have hereHeld : mid.lk.val 1 = some (invariant, .held) := rfl
  have gap : ¬ cached mid.toTbl := fun h => by cases hereHeld.symm.trans h
  have hw : 4 ∈ supp (cache (.name 4)) := by
    rw [PayloadSwap.payload_support (PayloadSwap.holds_good fit.good start), PayloadSwap.formula_names]
    decide
  obtain ⟨actor, h, received⟩ := PayloadSwap.changed_took first (by simp) start hw gap
  have ready : mid.pool.val 0 = some (releaseN 1 finish, part) := rfl
  have exit := Step.release (M := machine) (g := frame) (κ := fun _ => finish) ready (held.release hereHeld)
  have last := Logged.step (Logged.refl (E := test) (D, mid, here)) (st.fits ⟨_, fit⟩).choose_spec
    exit (Finset.disjoint_empty_left _)
  rw [List.mem_singleton.mp h] at received
  exact ⟨start, _, _, _, _, first, gap, last, rfl, received⟩
