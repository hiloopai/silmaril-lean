module

import Silmaril.SSA.KrishnaswamiPoolLazySeen.Thms
import Silmaril.SSA.KrishnaswamiUnifPrefix.Thread.PoolLazy.Thms
import Silmaril.SSA.KrishnaswamiDec16.Conc.Mach.Thms
import Silmaril.SSA.KrishnaswamiDec16.Std.HeapAlongSteps.Thms
import Silmaril.SSA.Krishnaswami.Model.Heap.Algebra.Thms
import Silmaril.SSA.KrishnaswamiDec16.Std.Thr.Thms
import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridge.Thms

/-! Independent clients of Neel Krishnaswami's lazy environments at dc3d3179 and 93091d3d.
See NOTICES/KrishnaswamiSSA. -/

namespace SSA.V93091d3d.SC.Pool.Examples

open _root_.SSA.Pool Nom SepAlg
open scoped ProdAlg
noncomputable section

abbrev S := (Std.modelD16 ℕ).sig
abbrev M := (Std.modelD16 ℕ).Mt
abbrev sem := (Std.thrD16 ℕ).sem
abbrev R := Part ℕ (Heap ℕ) (Std.Fml ℕ)
local instance : SepAlg R := NomSepAlg.toSepAlg ℕ
abbrev E := SSA.Pool.Env.still (Val ℕ) (emp : R)
abbrev State := LzSt ℕ S (Heap ℕ) (Std.Fml ℕ) (Val ℕ) E.Q
abbrev Label := MvLbl ℕ (Heap ℕ) (Std.Fml ℕ) Unit
abbrev Code := Tree (thrSigF ℕ (Std.Fml ℕ) S).R (Val ℕ)
abbrev start (sn : Finset ℕ) : State := LzSt.start S (Val ℕ) emp .unit sn
abbrev pending (sn : Finset ℕ) : State := { start sn with wait := {1} }
abbrev reply (i : ℕ) : Label := .cont i () emp none

private theorem startSupport (sn : Finset ℕ) : Supports (↑sn : Set ℕ) (start sn) := by
  refine LzSt.supports_iff.mpr ⟨?_, fun π _ => NomSepAlg.smul_emp π, fun _ _ => rfl,
    Finset.empty_subset _, Finset.empty_subset _, by simp [start, LzSt.start], subset_rfl⟩
  exact Cfg.supports_iff.mpr
    ⟨Tbl.supports_iff.mpr ⟨FMap.supports_empty, FMap.supports_empty⟩, FMap.supports_empty,
      FMap.supports_empty, fun π _ => NomSepAlg.smul_emp π, FMap.supports_empty⟩

private theorem given (i : ℕ) : (reply i).given = {i} := by
  change {i} ∪ (supp () ∪ (supp (emp : R) ∪ supp (none : Option (Std.Fml ℕ)))) = {i}
  rw [SSA.supp_unit, NomSepAlg.supp_emp, supp_none]
  simp

private theorem names (i : ℕ) : (reply i).names = {i} := given i

/-- The erased state and a state that has never seen 4 can bind 1 to 4.
Remembering 4 blocks every binding chain at the same label. -/
theorem firstDisclosure :
    LzBd (pending {1}) (reply 4) ((pending {1}).bind 1 4) ∧
    SSA.SC.Pool.LzBd (pending {1, 4}).forget (reply 4) ((pending {1, 4}).forget.bind 1 4) ∧
    ∀ y, ¬ LzBd (pending {1, 4}) (reply 4) y := by
  have h : Supports (↑({1} : Finset ℕ) : Set ℕ) (pending {1}) := by
    obtain ⟨a, b, c, _, d, e, f⟩ := LzSt.supports_iff.mp (startSupport {1})
    exact LzSt.supports_iff.mpr ⟨a, b, c, subset_rfl, d, e, f⟩
  have bd : LzBd (pending {1}) (reply 4) ((pending {1}).bind 1 4) :=
    .one (by simp) (by rw [given]; simp) ⟨{1}, h, by simp⟩ (by rw [names]; simp)
  refine ⟨bd, bd.forget, ?_⟩
  intro y bad
  obtain ⟨a, ha, hn⟩ := bad.exists_fresh
  rw [given, Finset.mem_singleton] at ha
  exact hn (.inl (by simp [ha, start, LzSt.start]))

abbrev next : Code := Tree.ret (.name 4)
abbrev allowed (_ : Unit) (_ : R) (_ : Code) := True
abbrev source := start {0, 4}
abbrev target : State :=
  ⟨(source.pool.setThr 0 next emp).putTok 0 none, emp, .unit, ∅ ∪ {1}, ∅, [],
    source.seen ∪ {1} ∪ (reply 0).names⟩
abbrev observer (H : Finset ℕ) := Env.rest M sem E {0} (fun _ => H) allowed (fun _ => False)

/-- Resumption can use a name found only in the history, independently of the fresh stand-in. -/
theorem resumeSeen : (observer ∅).move source {1} {1} (reply 0) false target := by
  refine ⟨.inl ⟨?_, Bool.noConfusion, Finset.disjoint_empty_right _⟩,
    Finset.disjoint_empty_right _, by rw [names]; simp⟩
  refine LzThr.resume (u := next) (Finset.notMem_empty _) (Finset.notMem_empty _) trivial ?_ ?_
  · intro s _ hs
    have h4 : 4 ∈ s := LzSt.seen_subset hs (by simp)
    apply Tree.supports_ret_iff.mpr
    apply supports_iff_supp.mpr
    rw [Val.supp_name]
    simp [h4]
  · have fit : FitsAt sem (Cfg.one Tbl.nil 0 next emp none) emp emp := fitsAt_one (join_emp emp)
    have e : (source.pool.setThr 0 next emp).putTok 0 none = Cfg.one Tbl.nil 0 next emp none := by
      simp only [source, start, LzSt.start, Cfg.setThr, Cfg.putTok, Cfg.one, tokOne]
      congr 1
      apply FMap.ext_val
      funext i
      simp [FMap.erase, FMap.empty]
    rw [← e] at fit
    exact fit.prod

/-- A hidden label disables this move. Inherited permissions cannot change wait. -/
theorem hiddenReply : ¬ (observer {0}).move source {1} {1} (reply 0) false target := by
  rintro ⟨(⟨_, _, hd⟩ | ⟨_, hb, _⟩ | ⟨_, _, _, _, hw, _⟩), _⟩
  · exact Finset.disjoint_left.mp hd (by rw [names]; exact Finset.mem_singleton_self 0)
      (Finset.mem_singleton_self 0)
  · exact Finset.singleton_ne_empty 1 hb
  · simp [source, start, LzSt.start] at hw

/-- The same fixed set need not suffice in dc3d3179. -/
theorem historicalRefusal :
    ¬ (SSA.SC.Pool.Env.rest M sem E {0} allowed (fun _ => False)).move
      source.forget {1} {1} (reply 0) false target.forget := by
  rintro ⟨(⟨ht, _⟩ | ⟨_, hb, _⟩ | ⟨_, _, _, _, hw, _⟩), _⟩
  · generalize hy : target.forget = y at ht
    cases ht with
    | out hr _ _ _ => exact hr.not_cont
    | resume _ _ _ hs _ =>
      have h := hs {0} subset_rfl ((LzSt.supports_forget_iff _ _).mp (startSupport {0})).1
      have eq := congrArg (fun a => a.pool.pool.val 0) hy
      simp only [LzSt.forget, Cfg.putTok, Cfg.setThr, FMap.val_insert_self] at eq
      rw [← (Prod.mk.inj (Option.some.inj eq)).1] at h
      have sub := supports_iff_supp.mp (Tree.supports_ret_iff.mp h)
      rw [Val.supp_name, given] at sub
      simpa using sub (Finset.mem_singleton_self 4)
  · exact Finset.singleton_ne_empty 1 hb
  · simp [LzSt.forget, source, start, LzSt.start] at hw

abbrev Outside := Cfg ℕ S (Heap ℕ) (Std.Fml ℕ) Unit
abbrev returned : Outside := Cfg.oneRet Tbl.nil 0 () emp none
abbrev cleared : Outside := (returned.dropOut 0).dropTok 0

/-- As an actual system move, this consumes an outside result, with 1 fresh
for the known set and the whole heap. Both fitting checks are required. -/
theorem enabledReply :
    (sys M sem (observer ∅)).move ({0, 4}, returned, source) false
      ({0, 4} ∪ {1}, cleared, target) := by
  have part : (observer ∅).part source = emp := rest_part_start (M := M) (sem := sem)
    (E := E) (G := {0}) (hid := fun _ => ∅) (Rs := allowed) (F := fun _ => False) .unit {0, 4}
  have part' : (observer ∅).part target = emp := part
  have one : FitsAt sem (Cfg.one Tbl.nil 0 next emp none) emp emp := fitsAt_one (join_emp emp)
  have before : FitsAt sem returned emp emp := by
    refine ⟨BigJoin.of_emp ?_, one.agree, one.good, Finset.disjoint_empty_left _⟩
    intro j hj
    simp [returned, Cfg.oneRet, Cfg.slots, Tbl.nil, tokOne] at hj
    rcases hj with rfl | rfl | rfl <;> rfl
  have after : FitsAt sem cleared emp emp := by
    refine ⟨BigJoin.of_emp ?_, one.agree, one.good, Finset.disjoint_empty_left _⟩
    intro j hj
    simp [cleared, returned, Cfg.oneRet, Cfg.slots, Tbl.nil, tokOne, Cfg.dropTok, Cfg.dropOut] at hj
    rcases hj with rfl | rfl <;> rfl
  have mv : Move sem returned emp (reply 0) cleared emp :=
    .cont (FMap.val_single_self ..) (join_emp emp) (join_emp emp)
  have fresh : Disjoint ({1} : Finset ℕ) ({0, 4} ∪ supp (emp : Heap ℕ)) := by
    simp [NomSepAlg.supp_emp]
  have h : (sys M sem (observer ∅)).move ({0, 4}, returned, source) false
      ({0, 4} ∪ {1} ∪ supp (emp : Heap ℕ), cleared, target) := by
    refine EMove.mk (z := emp) (l := reply 0) ?_ resumeSeen ?_ ?_ fresh
    · rw [part]; exact before
    · rw [part, part']; exact mv
    · rw [part']; exact ⟨emp, after⟩
  simpa only [NomSepAlg.supp_emp, Finset.union_empty] using h

abbrev lazyObserver := Env.lazy M sem E {0} (fun _ => ∅) allowed (fun _ => False)

/-- The enabled reply also runs between ordinary states of the lazy layer. -/
theorem lazyReply :
    (sys M sem lazyObserver).move ({0, 4}, returned, .inl source) false
      ({0, 4} ∪ {1}, cleared, .inl target) := by
  have lift : ∀ (a b : Finset ℕ × Outside × State),
      (sys M sem (observer ∅)).move a false b →
      (sys M sem lazyObserver).move (a.1, a.2.1, .inl a.2.2) false (b.1, b.2.1, .inl b.2.2) := by
    intro a b h
    cases h with
    | mk hf he hm hf' hd => exact EMove.mk hf he hm hf' hd
  exact lift _ _ enabledReply

abbrev root : Outside := Cfg.one Tbl.nil 0 (Tree.ret ()) emp none

/-- Initialize with both fixed and remembered names. Publishing the real root's
return and resuming it reaches the new observer state. -/
theorem initializedReply :
    Start lazyObserver {0, 4} Tbl.nil 0 emp none (.inl source) ∧
    (sys M sem lazyObserver).Reach ({0, 4}, root, .inl source)
      ({0, 4} ∪ {1}, cleared, .inl target) := by
  have pers := Ref.ModelD16.mt_persAct (I := Std.modelD16 ℕ) Std.localActD16 Heap.w1
  have named : lazyObserver.Named {0} :=
    Env.Named.lazy Heap.w1 pers Std.mt_equivariantD16 Std.mt_noInventD16 (Std.thrD16 ℕ).sem_smul
      (fun _ _ _ _ _ _ => trivial) (SSA.Pool.Env.still_named (by simp [NomSepAlg.supp_emp]))
      (fun _ _ _ h => h) (fun _ _ _ => (Finset.map_empty _).symm)
  constructor
  · exact ⟨named.mono (by simp), by simp, Tbl.supports_nil, by simp [NomSepAlg.supp_emp],
      fun _ h => (nomatch h), fun π hp => congrArg Sum.inl (startSupport {0, 4} π hp)⟩
  · have part : lazyObserver.part (.inl source) = emp := rest_part_start (M := M) (sem := sem)
      (E := E) (G := {0}) (hid := fun _ => ∅) (Rs := allowed) (F := fun _ => False) .unit {0, 4}
    have fit : FitsAt sem root (lazyObserver.part (.inl source)) emp := by
      rw [part]
      exact fitsAt_one (join_emp emp)
    have step : Step M sem root (lazyObserver.part (.inl source)) 0 ∅ ∅ returned := by
      rw [show returned = (root.dropThr 0).putOut 0 () emp from
        (Cfg.one_dropThr_putOut Tbl.nil 0 (Tree.ret ()) emp emp none ()).symm]
      exact .ret (FMap.val_single_self ..)
    have h := EStep.mk (part := lazyObserver.part) (q := .inl source) (D := {0, 4})
      fit step (Finset.disjoint_empty_left _)
    change (sys M sem lazyObserver).step ({0, 4}, root, .inl source)
      ({0, 4} ∪ ∅ ∪ supp (emp : Heap ℕ), returned, .inl source) at h
    rw [NomSepAlg.supp_emp, Finset.union_empty, Finset.union_empty] at h
    exact .tail (.single (.inl h)) (.inr ⟨false, lazyReply⟩)

end
end SSA.V93091d3d.SC.Pool.Examples
