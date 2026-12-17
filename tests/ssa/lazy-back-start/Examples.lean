module

import Silmaril.SSA.KrishnaswamiLazyBackStart.Thms
import Silmaril.SSA.KrishnaswamiLazyBackOk.Thms
import Silmaril.SSA.KrishnaswamiDec16.Conc.Mach.Thms
import Silmaril.SSA.KrishnaswamiDec16.Std.HeapAlongSteps.Thms
import Silmaril.SSA.Krishnaswami.Model.Heap.Algebra.Thms
import Silmaril.SSA.KrishnaswamiDec16.Std.Thr.Thms
import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridge.Thms

/-! Independent client of Neel Krishnaswami's SC entry theorem. The rest
has a thread returning a stand-in. The source has a peer with a known
name outside the rest's history. See NOTICES/KrishnaswamiSSA. -/

namespace SSA.V2e3b0cdc.SC.Pool.Examples

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok_empty markHeld_empty)
open _root_.SSA.V292a0645.SC.Pool
open scoped ProdAlg
noncomputable section

abbrev S := (Std.modelD16 ℕ).sig
abbrev M := (Std.modelD16 ℕ).Mt
abbrev sem := (Std.thrD16 ℕ).sem
abbrev R := Part ℕ (Heap ℕ) (Std.Fml ℕ)
local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

abbrev E : SSA.Pool.Env ℕ (Heap ℕ) (Std.Fml ℕ) (Val ℕ) where
  Q := R
  part q := q
  move _ _ _ _ _ _ := False

abbrev Rs (_ : Unit) (_ : R) (_ : Tree (thrSigF ℕ (Std.Fml ℕ) S).R (Val ℕ)) := True
abbrev L := Env.lazyOf M sem E ∅ Rs
abbrev liberal := SSA.SC.Pool.Env.liberal M sem E (fun _ => False)
abbrev old := LibSt.start S (Val ℕ) (emp : R) (emp : R)
abbrev source : Cfg ℕ S (Heap ℕ) (Std.Fml ℕ) Unit := Cfg.one Tbl.nil 3 (.ret ()) emp none
abbrev rest : Cfg ℕ S (Heap ℕ) (Std.Fml ℕ) (Val ℕ) := Cfg.one Tbl.nil 0 (.ret (.name 1)) emp none
abbrev x : LzSt ℕ S (Heap ℕ) (Std.Fml ℕ) (Val ℕ) (LibSt ℕ S (Heap ℕ) (Std.Fml ℕ) (Val ℕ) E.Q) :=
  ⟨rest, emp, old, {1}, ∅, [], {0, 1}, emp⟩
abbrev D : Finset ℕ := {0, 1, 3}
abbrev owns (h : Heap ℕ) := h.dom

private theorem named : L.Named ∅ := by
  have hn : E.Named ∅ := ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ h => h.elim,
    fun _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ h => h.elim⟩
  have pers := Ref.ModelD16.mt_persAct (I := Std.modelD16 ℕ) Std.localActD16 Heap.w1
  have lib : liberal.Named ∅ :=
    SSA.SC.Pool.Env.Named.liberal Heap.w1 pers Std.mt_equivariantD16 Std.mt_noInventD16
      (Std.thrD16 ℕ).sem_smul hn (fun _ _ _ h => h)
  exact Env.Named.lazy Heap.w1 pers Std.mt_equivariantD16 Std.mt_noInventD16
    (Std.thrD16 ℕ).sem_smul (fun _ _ _ _ _ _ => trivial) lib (fun _ _ _ h => h) (fun _ _ _ => rfl)

private theorem se (s : Finset ℕ) : Supports (↑s : Set ℕ) (emp : R) :=
  fun π _ => NomSepAlg.smul_emp π

private theorem si : Supports (↑(∅ : Finset ℕ) : Set ℕ) old.pool :=
  Cfg.supports_iff.mpr ⟨Tbl.supports_nil, FMap.supports_empty, FMap.supports_empty,
    se _, FMap.supports_empty⟩

private theorem so : Supports (↑(∅ : Finset ℕ) : Set ℕ) old :=
  LibSt.supports_iff.mpr ⟨si, se _, se _, Finset.empty_subset _, Finset.empty_subset _⟩

private theorem ss : Supports (↑({3} : Finset ℕ) : Set ℕ) source := by
  refine Cfg.supports_iff.mpr ⟨Tbl.supports_nil, FMap.supports_single (by simp)
    (supports_pair ?_ (se _)), FMap.supports_empty, se _, FMap.supports_empty⟩
  intro π _
  rw [Tree.smul_ret]

private theorem sr : Supports (↑({0, 1} : Finset ℕ) : Set ℕ) rest := by
  refine Cfg.supports_iff.mpr ⟨Tbl.supports_nil, FMap.supports_single (by simp)
    (supports_pair ?_ (se _)), FMap.supports_empty, se _, FMap.supports_empty⟩
  intro π h
  rw [Tree.smul_ret, Val.smul_name, h 1 (by simp)]

private theorem known : Known L D source (.inl x) := by
  have hx : Supports (↑D : Set ℕ) x := LzSt.supports_iff.mpr
    ⟨sr.mono (by simp [D]), se _, so.mono (by simp), by decide, Finset.empty_subset _,
      by simp, by decide, se _⟩
  exact ⟨named.mono (Finset.empty_subset _), ss.mono (by simp [D]),
    fun π h => congrArg Sum.inl (hx π h)⟩

private theorem displayed : x.shown = emp := by
  simp [LzSt.shown, rest, Cfg.one, Tbl.nil, markHeld_empty, stripTok_empty]

/-- The known name 3 need not be in the history. Both pools contain a thread. -/
theorem entry : BackStart M sem E owns ∅ Rs D source x ∧ 3 ∈ D ∧ 3 ∉ x.seen := by
  refine ⟨?_, by decide, by decide⟩
  have prod : BigJoin (old.pool.part emp) old.pool.slots emp := by
    refine SSA.V35c1ddb8.BigJoin.of_all_emp ?_
    intro j hj
    simp [Cfg.slots, old, LibSt.start, Tbl.nil] at hj
    rcases hj with rfl | rfl <;> rfl
  have hfit : FitsAt sem source emp emp := fitsAt_one (join_emp emp)
  have hrest : FitsAt sem rest emp emp := fitsAt_one (join_emp emp)
  have hshown : Disjoint (supp (𝔸 := ℕ) x.shown.2) x.wait := by
    rw [displayed]
    have hs : supp (𝔸 := ℕ) (emp : R).2 ⊆ (∅ : Finset ℕ) :=
      supp_subset (fun π _ => congrArg Prod.snd (NomSepAlg.smul_emp (W := R) π))
    rw [Finset.subset_empty.mp hs]
    exact Finset.disjoint_empty_left _
  have hprod : BigJoin (rest.part (SSA.SC.Pool.stripTok ∅ (emp : R))) rest.slots emp := by
    rw [stripTok_empty]
    exact hrest.1
  refine' { known := known, fit := by rw [displayed]; exact ⟨emp, hfit⟩,
            libProd := prod, prodOk := hprod, shWait := hshown, seenPool := sr,
            libFix := ⟨∅, subset_rfl, so, Finset.empty_subset _, Finset.disjoint_empty_left _⟩,
            conf := ⟨{3}, ss, by decide⟩, libConf := ⟨∅, si, se _, Finset.disjoint_empty_left _⟩, .. }
  all_goals simp [x, rest, source, old, LibSt.start, owns, Cfg.one, Tbl.nil, tokOne, part_emp]
  exact Finset.notMem_empty _

/-- Both lists are admissible. The free-set equation rules out a
single target observer state satisfying the conclusion for both. -/
theorem separateLists :
    PrAt [] x ∧ PrAt [(1, 2)] x ∧
    ¬ ∃ o : liberal.Q, ∀ bs : List (ℕ × ℕ), PrAt bs x →
      o.free = x.env.free ∪ ((bs.map Prod.snd).toFinset \ D) := by
  have h₀ : PrAt [] x := by
    refine ⟨[], rfl, ?_⟩
    constructor <;> simp
  have h₁ : PrAt [(1, 2)] x := by
    refine ⟨[(1, 2)], rfl, ?_⟩
    constructor <;> simp
  refine ⟨h₀, h₁, ?_⟩
  rintro ⟨o, ho⟩
  have bad := (ho [] h₀).symm.trans (ho [(1, 2)] h₁)
  have h := congrArg (fun s : Finset ℕ => 2 ∈ s) bad
  simp [old, LibSt.start, D] at h

/-- At both lists the author theorem constructs a fitting, known target,
provided the machine laws are supplied. The observer states must differ. -/
theorem twoTargets (fz : Unit → Val ℕ) (H : BackHyp M sem E fz owns ∅) :
    ∃ (σ₀ σ₁ : Cfg ℕ S (Heap ℕ) (Std.Fml ℕ) (Val ℕ)) (o₀ o₁ : liberal.Q),
      LzBackT M sem E fz [] ⟨∅⟩ D source x.shown x D σ₀ o₀ ∧ Known liberal D σ₀ o₀ ∧
      LzBackT M sem E fz [(1, 2)] ⟨∅⟩ D source x.shown x (D ∪ {2}) σ₁ o₁ ∧
      Known liberal (D ∪ {2}) σ₁ o₁ ∧ o₀ ≠ o₁ := by
  obtain ⟨σ₀, o₀, rel₀, kn₀, free₀⟩ := entry.1.target H rfl separateLists.1
  obtain ⟨σ₁, o₁, rel₁, kn₁, free₁⟩ := entry.1.target H rfl separateLists.2.1
  refine ⟨σ₀, σ₁, o₀, o₁, by simpa using rel₀, by simpa using kn₀,
    by simpa using rel₁, by simpa using kn₁, ?_⟩
  intro e
  rw [e, free₁] at free₀
  have h := congrArg (fun s : Finset ℕ => 2 ∈ s) free₀
  simp [old, LibSt.start, D] at h

end
end SSA.V2e3b0cdc.SC.Pool.Examples
