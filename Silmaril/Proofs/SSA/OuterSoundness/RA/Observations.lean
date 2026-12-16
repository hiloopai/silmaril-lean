module

public import Silmaril.SSA.OuterSoundness.RA.Defs
public import Silmaril.SSA.Krishnaswami.Thread.PoolAdequacy.Thms

/-! # From Krishnaswami's closed pool observations to RA executions -/

public section

namespace SSA.OuterSoundness.RA

open Nom SepAlg RAModelBridge
open scoped ProdAlg

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {root : A} {m : Memory A} {h g : Heap A} {c d : Config A X}

theorem Proofs.pool {a b : (Std.thr A).Tr X} (e : Entry root m h g)
    (eq : Pool.Equiv (Std.model A).Mt (Std.thr A).sem (insert root (supp m.heap)) a b (h, emp)) :
    Agreement root (startAt root a m) (startAt root b m) := by
  have ca := safeD_certified e.wf e.split e.sees eq.1.safe
  have cb := safeD_certified e.wf e.split e.sees eq.1.safe'
  have hg : supp (𝔸 := A) h ∪ supp g ⊆ insert root (supp m.heap) := by
    rw [← Heap.w1 _ _ _ e.split]
    exact Finset.subset_insert _ _
  have ha := Finset.union_subset_left hg
  have hb := Finset.union_subset_right hg
  have same := Pool.Equiv.out_closed Std.mt_equivariant Std.mt_noInvent Heap.w1 eq ha hb e.split
  have back := Pool.Equiv.out_closed Std.mt_equivariant Std.mt_noInvent Heap.w1 eq.symm ha hb e.split
  refine ⟨ca, cb, ?_, ?_, (out_eq ca).trans (same.1.trans (out_eq cb).symm)⟩
  · exact mt (faults_iff ca.1 (fun _ _ hr => certified_current (run_certified ca hr))).mp same.2
  · exact mt (faults_iff cb.1 (fun _ _ hr => certified_current (run_certified cb hr))).mp back.2

theorem Proofs.returns (eq : Agreement root c d) (o : Res A (X × Heap A)) :
    Returns root c o ↔ Returns root d o := by
  have he := eq.outcomes
  rw [out, out, ite_eq_right eq.safe, ite_eq_right eq.safe'] at he
  have h := Set.ext_iff.mp (Option.some.inj he) (some o)
  simpa only [Set.mem_ofPred_eq, Option.some.injEq, reduceCtorEq, and_false, or_false, Returns] using h

theorem Proofs.diverges (eq : Agreement root c d) : Diverges root c ↔ Diverges root d := by
  have he := eq.outcomes
  rw [out, out, ite_eq_right eq.safe, ite_eq_right eq.safe'] at he
  have h := Set.ext_iff.mp (Option.some.inj he) none
  simpa using h

theorem Proofs.spinReturns_iff (s : Spin.State A X) (o : Res A (X × Heap A)) :
    SpinReturns root s o ↔ Returns root s.decode o := by
  constructor
  · rintro ⟨B, x, d, hr, rfl⟩
    exact ⟨B, x, d.decode, Spin.exits_iff.mp ⟨d, hr, rfl⟩, rfl⟩
  · rintro ⟨B, x, d, hr, rfl⟩
    obtain ⟨f, he, rfl⟩ := Spin.exits_iff.mpr hr
    exact ⟨B, x, f, he, rfl⟩

end SSA.OuterSoundness.RA
