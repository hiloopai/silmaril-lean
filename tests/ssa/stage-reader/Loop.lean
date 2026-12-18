module

import Silmaril.SSA.StageReader.Thms
import Silmaril.SSA.StagePrefix.Gate.Thms
import all tests.ssa.«stage-valid».Feedback
import all tests.ssa.«stage-valid».Fork
import all tests.ssa.«stage-link».Binding
import all tests.ssa.«stage-link».Suffix

/-! A nonempty family of gated boundaries on Neel Krishnaswami’s standard heap. -/

namespace SSA.Pool.StageReader.Client

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.Pool.StageLink.Binding
open SSA.Pool.StageLink.Binding renaming body → original
open SSA.Pool.StageValid.Client.Fork
open scoped Pointwise ProdAlg
noncomputable section

local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

abbrev real := Cfg.one Tbl.nil 0 (Tree.dagger original 0) (emp : R) none
abbrev pub := Cfg.one Tbl.nil 0 (Tree.dagger publicBody ()) (emp : R) none
abbrev origin : Finset ℕ × Cfg ℕ S (Heap ℕ) (Std.Fml ℕ) Y × E.Q := (D, pub, ())

private theorem back : BackHyp M Std.Fml.sem E (id : Y → Y) Heap.dom ∅ :=
  StandardLazyBack.backHyp laws.back.named (fun _ _ => rfl)

private theorem first : Start E D Tbl.nil 0 emp none () :=
  ⟨back.named.mono (Finset.empty_subset _), Finset.mem_singleton_self _, Tbl.supports_nil,
    by simp [supp_emp], (fun _ h => nomatch h), fun _ _ => rfl⟩

private theorem zero : Supports (↑D : Set ℕ) (0 : ℕ) := fun _ h => h 0 (Finset.mem_singleton_self _)

private theorem inside : (0, emp) ∈ J D := ⟨True.intro, by simp [supp_emp]⟩

private theorem realFit : FitsAt Std.Fml.sem real emp emp := fitsAt_one (join_emp emp)

private theorem originalMarks : Infs M Std.Fml.sem E D real () := by
  let u : Finset ℕ × Cfg ℕ S (Heap ℕ) (Std.Fml ℕ) Y × E.Q := (D, real, ())
  have m : (sys M Std.Fml.sem E).move u true (D ∪ ∅ ∪ supp (emp : Heap ℕ), real, ()) :=
    EMove.mk (part := E.part) (q := ()) (q' := ()) realFit ⟨rfl, rfl, rfl, rfl⟩ (.quiet rfl)
      ⟨_, realFit⟩ (Finset.disjoint_empty_left _)
  simp only [supp_emp, Finset.union_empty] at m
  refine ⟨(· = u), rfl, ?_⟩
  rintro _ rfl
  exact ⟨u, u, .refl _, m, rfl⟩

/-- The original loop exits with a name. The public body starts with a fork. -/
theorem boundary : Next M Std.Fml.sem E Heap.dom J₀ post ∅ ∅ original publicBody read
    D Tbl.nil 0 0 emp none old 1 origin pub :=
  initial hyp subset_rfl hj back (Finset.empty_subset _) zero inside first ⟨_, realFit⟩ originalMarks

abbrev H := L.gate fun _ => False

private theorem tick {K sn : Finset ℕ} {σ : Cfg ℕ S (Heap ℕ) (Std.Fml ℕ) Z}
    {o : SSA.SC.Pool.LibSt ℕ S (Heap ℕ) (Std.Fml ℕ) Y E.Q}
    (ok : PreStart M Std.Fml.sem E ∅ (StageLink.Rs ∅ J original read) F K σ (lib.part o) o sn)
    (fits : Fits Std.Fml.sem σ (lib.part o)) (flag : Bool) :
    let u : RunState := (K, σ, .inl (LzSt.start S Y (lib.part o) o sn))
    (StagePrefix.before M Std.Fml.sem H).move (StagePrefix.flagged u flag) true (StagePrefix.flagged u true) := by
  intro u
  let g := lib.part o
  let x := LzSt.start S Y g o sn
  have base : lib.move o ∅ ∅ .quiet true o :=
    .inr ⟨.env ⟨rfl, rfl, rfl, rfl⟩ (fun _ e => nomatch e) rfl ok.libProd, rfl, rfl⟩
  have prod : BigJoin (x.pool.part g) x.pool.slots g := by
    have slots : x.pool.slots = {Slot.rest, Slot.env} := by
      dsimp only [x, LzSt.start, Cfg.slots, Tbl.nil]
      simp only [FMap.dom_empty, Finset.image_empty, Finset.union_empty, Finset.insert_empty]
    rw [slots]
    exact .insert (by simp) (BigJoin.singleton _ _) (join_comm (join_emp _))
  have act : L.move (.inl x) ∅ ∅ .quiet true (.inl x) := by
    refine ⟨.inr (.inr ⟨.quiet, .quiet, .env base (fun _ h => nomatch h) rfl prod,
      rfl, rfl, rfl, rfl, ?_, rfl⟩), Finset.disjoint_empty_left _, Finset.disjoint_empty_left _,
      Finset.empty_subset _, fun _ _ h => nomatch h⟩
    change sn = sn ∪ ∅ ∪ ∅
    rw [Finset.union_empty, Finset.union_empty]
  obtain ⟨w, hw⟩ := fits
  have shown : L.part (.inl x) = lib.part o := LzSt.shown_start _ _ _
  have fr : FitsAt Std.Fml.sem σ (L.part (.inl x)) w := shown.symm ▸ hw
  have mv : (sys M Std.Fml.sem L).move u true (K ∪ ∅ ∪ supp w.1, σ, .inl x) :=
    EMove.mk (part := L.part) (q := .inl x) (q' := .inl x) fr act (.quiet rfl)
      ⟨_, fr⟩ (Finset.disjoint_empty_left _)
  rw [Finset.union_empty, Finset.union_eq_left.mpr (StageValid.whole_subset ok hw)] at mv
  have stay : StagePrefix.KeepsFeedback σ σ := fun _ _ _ h => FMap.mem_dom_iff.mpr ⟨_, h⟩
  have gate := (StagePrefix.gate_move_iff (b := flag) (ok := fun _ => False)).mpr ⟨mv, .inr (.inr stay)⟩
  rw [Bool.or_true] at gate
  exact ⟨gate, rfl⟩

/-- Two rounds work at every boundary of this particular marked quiet observer.
The gate can open even when the principal is never scheduled. -/
theorem progress : BatchProgress M Std.Fml.sem E Heap.dom J₀ post ∅ ∅ original publicBody read D 0 origin := by
  intro K T a p tk o π s m _ _ _ _ next
  refine ⟨2, by decide, ?_⟩
  have ok := pre_rounds (by decide : 0 < 2) next.ready hyp.hcs'
  obtain ⟨w, hw⟩ := next.stage.fit
  have ticks := tick ok ⟨w, fitsAt_one_cast hw⟩
  have one := (ticks false).1
  have again := (ticks true).1
  refine Sys.Inf.of_move one ⟨(· = _), rfl, ?_⟩
  rintro _ rfl
  exact ⟨_, _, .refl _, again, rfl⟩

/-- The full conditional comparison applies to two different loop bodies. -/
theorem publicMarks : (sys M Std.Fml.sem E).Inf origin :=
  loop_inf hyp subset_rfl hj back (Finset.empty_subset _) zero inside first ⟨_, realFit⟩ originalMarks progress

end
end SSA.Pool.StageReader.Client
