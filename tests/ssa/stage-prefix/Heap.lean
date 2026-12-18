module

import Silmaril.SSA.StagePrefix.Thms
import all tests.ssa.«stage-link».Suffix
import all tests.ssa.«stage-link».Binding
import all tests.ssa.«stage-link».Boundary

/-! Both branches on the StageLink fixture in Neel Krishnaswami's standard heap.
The auxiliary marking is false. Quiet moves of the base observer are marked. -/

namespace SSA.Pool.StagePrefix.Example
open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.Pool.StageLink.Binding
open scoped ProdAlg
noncomputable section
local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

abbrev initial : Finset ℕ × Cfg ℕ S (Heap ℕ) (Std.Fml ℕ) Z × L.Q :=
  (D, pending, .inl StageLink.Binding.before)
abbrev H := L.gate (fun _ => False)
abbrev P := before M Std.Fml.sem H
abbrev shut := flagged initial false
abbrev ready := flagged initial true

theorem quiet : (sys M Std.Fml.sem L).move initial true initial := by
  have base : lib.move old ∅ ∅ .quiet true old :=
    .inr ⟨.env ⟨rfl, rfl, rfl, rfl⟩ (fun _ e => nomatch e) rfl pre.libProd, rfl, rfl⟩
  have prod : BigJoin (old.pool.part (lib.part old)) old.pool.slots emp := by
    change BigJoin (old.pool.part (SSA.SC.Pool.stripTok ∅ (emp : R))) old.pool.slots emp
    rw [SSA.SC.Pool.stripTok_empty]
    exact pre.libProd
  have act : L.move initial.2.2 ∅ ∅ .quiet true initial.2.2 := by
    refine ⟨.inr (.inr ⟨.quiet, .quiet, ?_, rfl, rfl, rfl, rfl, ?_, rfl⟩),
      Finset.disjoint_empty_left _, Finset.disjoint_empty_left _, Finset.empty_subset _,
      fun _ _ e => nomatch e⟩
    · exact .env base (fun _ e => nomatch e) rfl prod
    · change D = D ∪ ∅ ∪ ∅
      rw [Finset.union_empty, Finset.union_empty]
  have part : L.part initial.2.2 = emp := LzSt.shown_start _ _ _
  have fits : FitsAt Std.Fml.sem pending (L.part initial.2.2) emp := part.symm ▸ fit
  have m : (sys M Std.Fml.sem L).move initial true
      (D ∪ ∅ ∪ supp (emp : Heap ℕ), pending, initial.2.2) :=
    EMove.mk (part := L.part) (q := initial.2.2) (q' := initial.2.2)
      (mv := fun q b n l q' => L.move q b n l true q')
      fits act (.quiet rfl) ⟨_, fits⟩ (Finset.disjoint_empty_left _)
  simpa only [supp_emp, Finset.union_empty] using m

theorem tick (b : Bool) : P.move (flagged initial b) true ready := by
  have same : KeepsFeedback pending pending := fun _ _ _ h => FMap.mem_dom_iff.mpr ⟨_, h⟩
  have m := (gate_move_iff (b := b) (ok := fun _ => False)).mpr ⟨quiet, .inr (.inr same)⟩
  rw [Bool.or_true] at m
  exact ⟨m, rfl⟩

theorem stays : P.Inf shut := by
  have endless : P.Inf ready := ⟨(· = ready), rfl, by
    rintro _ rfl
    exact ⟨ready, ready, .refl _, tick true, rfl⟩⟩
  exact .of_move (tick false) endless

theorem noKey : ¬ KeepsFeedback pending cleared := by
  intro h
  have ht := h 0 () emp (by simp [pending, Cfg.putOut])
  exact Finset.notMem_erase _ _ ht

theorem tooSoon (acc : Bool) : ¬ (sys M Std.Fml.sem H).move shut acc (flagged src acc) := by
  intro h
  have m := (gate_move_iff (b := false)).mp h
  rcases m.2 with bad | bad | k
  · cases bad
  · exact bad
  · exact noKey k

theorem takes : (sys M Std.Fml.sem H).move ready false (flagged src true) :=
  gate_move_iff.mpr ⟨collectMove, .inl rfl⟩

theorem suffix : (sys M Std.Fml.sem H).Inf (flagged src true) :=
  (gate_open (fun _ => False)).inf rfl StageLink.Binding.marked

theorem both : P.Inf shut ∧ P.move shut true ready ∧
    (sys M Std.Fml.sem H).move ready false (flagged src true) ∧
    (sys M Std.Fml.sem H).Inf (flagged src true) :=
  ⟨stays, tick false, takes, suffix⟩

theorem entry : (sys M Std.Fml.sem H).Inf shut :=
  .of_move (tick false).1 (.of_reach (.move takes) suffix)

example : StageLink.Apart pending old := by
  have hf := pre.free_of_part laws.back.named (SSA.SC.Pool.stripTok_empty _).symm
  exact (keep laws.back.w1 laws.back.noInv laws.back.pers laws.back.named
    (show AtStart (E := E) shut from rfl) (.move (tick false)) pre hf).2.2.2 separate

end
end SSA.Pool.StagePrefix.Example
