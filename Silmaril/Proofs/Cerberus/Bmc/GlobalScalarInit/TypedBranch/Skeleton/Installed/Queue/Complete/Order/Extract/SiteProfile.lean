module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Defs
public import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Geometry

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Proofs
open Packet Relations Event WitnessSmt InstalledOrder

variable {s : Bodies} {d : SiteBodies} {fs : Table} {c : Extension} {rs : Rows} {u : View}

private theorem inside (g : Geometry s d c u) (w r : Rank)
    (hw : u.fixed.active w = true) (hr : u.fixed.active r = true) :
    eval c (insideT s d w r) = true := by
  obtain ⟨_,base,last⟩ := (g w).2 hw
  have low := ((g r).2 hr).2.1
  change (decide ((s.addr.eval c (symbol w) e0).index ≤ (s.addr.eval c (symbol r) e0).index) &&
    decide ((s.addr.eval c (symbol r) e0).index ≤ (d.high.eval c (symbol w) e0).index)) = true
  rw [base,last,low]
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (Int.le_refl _),decide_eq_true (by dsimp; omega)⟩

private theorem location (g : Geometry s d c u) (i j : Rank)
    (hi : u.fixed.active i = true) (hj : u.fixed.active j = true) :
    eval c (locationT s d i j) = true := by
  unfold locationT
  split <;> split
  · apply (Complete.equality .addr _ _).mpr
    exact ((g i).2 hi).2.1.trans ((g j).2 hj).2.1.symm
  · exact inside g j i hj hi
  · exact inside g i j hi hj
  · exact Bool.or_eq_true_iff.mpr (.inl (inside g j i hj hi))

private theorem ordinary (g : Geometry s d c u) (i j : Rank)
    (hi : u.fixed.active i = true) (hj : u.fixed.active j = true) :
    rankPO i j = (decide (i.val ≠ 0) && decide (i < j)) := by
  have off : (i == 4 && j == 5) = false := by
    cases h : (i == 4 && j == 5) with
    | false => rfl
    | true =>
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
      obtain rfl := eq_of_beq a
      obtain rfl := eq_of_beq b
      rw [(g 4).1] at hi
      rw [(g 5).1] at hj
      change d.branch.eval c e0 e0 = true at hi
      change (!d.branch.eval c e0 e0) = true at hj
      simp [hi] at hj
  simp [rankPO,off]

private theorem aswEdge (a : ProfileAdmits s d fs) (p : project fs c = some u) (i j : Rank) :
    eval c (rel d.asw i j) = u.fixed.structural .asw i j := by
  have h := (projected p i).2 j
  have asw := lookupIn (extendsBindings a.order.inventory a.sites) c (aswTerm d i j)
  simp only [edge,asw,Bind.bind,Option.bind_eq_some_iff,Option.bind_some,Pure.pure] at h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,eq⟩ := h
  exact congrArg Edge.asw (Option.some.inj eq)

private theorem bitEq {x y : T} (ok : eval c (.eq x y) = true) : eval c x = eval c y :=
  (Complete.equality .bool _ _).mp ok

theorem oneSlot (h : Sites s d fs c) (p : project fs c = some u) :
    Profile u.fixed 0 := by
  have g := geometry h p
  refine ⟨by decide,fun i => ?_,fun i j hi hj => ?_⟩
  · have row := siteRows h p i
    refine ⟨row.thread,?_,fun lt => ?_⟩
    · rw [row.form]
      split <;> simp
    · rw [(g i).1,row.writes]
      have mandatory : ∀ (b : Bool) (k : Rank), k.val < 2 →
          mask b (symbol k) = true ∧ writer k = true := by decide +kernel
      exact mandatory _ _ lt
  · have po := bitEq (siteTruth h (by simp [siteFamilies]) (po_at s d i j))
    have asw := bitEq (siteTruth h (by simp [siteFamilies]) (asw_at s d i j))
    have loc := bitEq (siteTruth h (by simp [siteFamilies]) (loc_at s d i j))
    have pair := edges h.admitted.order p i j
    rw [pair.po] at po
    rw [aswEdge h.admitted p] at asw
    rw [pair.loc] at loc
    exact ⟨loc.trans (location g i j hi hj),asw,po.trans (ordinary g i j hi hj)⟩

theorem structureOf (a : ProfileAdmits s d fs) (link : attachedSites rs = true)
    (sat : Satisfied fs c (selectSites rs)) (p : project fs c = some u) :
    Profile u.fixed 0 ∧ Geometry s d c u := by
  rw [(of_decide_eq_true link).2] at sat
  exact ⟨oneSlot ⟨a,sat⟩ p,geometry ⟨a,sat⟩ p⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Proofs
