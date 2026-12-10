module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Defs
public import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Projection
public import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.SiteTerms

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Proofs
open Packet Relations Event WitnessSmt InstalledOrder

variable {s : Bodies} {d : SiteBodies} {fs : Table} {c : Extension} {rs : Rows} {u : View}

structure Sites (s : Bodies) (d : SiteBodies) (fs : Table) (c : Extension) : Prop where
  admitted : ProfileAdmits s d fs
  sat : Satisfied fs c siteFamilies.flatten

variable (h : Sites s d fs c)
include h

theorem siteSat (family : rs ∈ siteFamilies) : Satisfied fs c rs :=
  fun r m => h.sat r (List.mem_flatten.mpr ⟨rs,family,m⟩)

theorem siteTruth {k : Nat} {x : T} (family : rs ∈ siteFamilies)
    (ok : siteAt s d rs k = some x) : eval c x = true := by
  have ext : Extends (d.table ++ s.table) fs := by
    apply extendsBindings h.admitted.order.inventory
    rw [List.map_append,List.map_append,h.admitted.sites,h.admitted.order.bindings]
  exact atTruthIn (k := k) ext (siteSat h family) ok

theorem siteRows (p : project fs c = some u) (i : Rank) : RowFacts s c u i :=
  staticRows h.admitted.order (siteSat h (by simp [siteFamilies]))
    (siteSat h (by simp [siteFamilies])) p i

omit h in
private theorem ptrEq {x y : Term .ptr} (v : eval c (.eq x y) = true) :
    eval c x = eval c y := (Complete.equality .ptr _ _).mp v

theorem enabledYes (live : eval c d.branch = true) :
    eval c (.eq (.call₀ d.ptr4) (.call₀ d.ptr2)) = true ∧
    eval c (.eq (.call₀ d.arg4) (.unary .specified (.lit 23))) = true := by
  have yes : siteAt s d pointerLinks 2 = some (.disj (.neg (.call₀ d.branch))
      (.conj (.eq (.call₀ d.ptr4) (.call₀ d.ptr2))
        (.eq (.call₀ d.arg4) (.unary .specified (.lit 23))))) := by resolve_refl
  have v := siteTruth h (.head _) yes
  change ((!eval c d.branch) || (eval c (.eq (.call₀ d.ptr4) (.call₀ d.ptr2)) && _)) = true at v
  rw [live,Bool.not_true,Bool.false_or] at v
  exact Bool.and_eq_true_iff.mp v

theorem enabledNo (live : eval c d.branch = false) :
    eval c (.eq (.call₀ d.ptr5) (.call₀ d.ptr2)) = true ∧
    eval c (.eq (.call₀ d.arg5) (.unary .specified (.lit 31))) = true := by
  have no : siteAt s d pointerLinks 1 = some (.disj (.call₀ d.branch)
      (.conj (.eq (.call₀ d.ptr5) (.call₀ d.ptr2))
        (.eq (.call₀ d.arg5) (.unary .specified (.lit 31))))) := by resolve_refl
  have v := siteTruth h (.head _) no
  change (eval c d.branch || (eval c (.eq (.call₀ d.ptr5) (.call₀ d.ptr2)) && _)) = true at v
  rw [live,Bool.false_or] at v
  exact Bool.and_eq_true_iff.mp v

/-- Invert both full guarded conjunctions. Only the enabled arm
supplies its pointer equality. Do not constrain the other pointer. -/
private theorem points (a : Event) (live : mask (eval c d.branch) a = true) :
    eval c (sitePointer s d a) = .allocated 1 (eval c d.origin) := by
  have read6 : siteAt s d pointerLinks 0 = some (.eq (.call₀ s.ptr6) (.call₀ d.ptr2)) := by
    resolve_refl
  have read3 : siteAt s d pointerLinks 3 = some (.eq (.call₀ s.ptr3) (.call₀ d.ptr2)) := by
    resolve_refl
  have start : siteAt s d pointerLinks 4 =
      some (.eq (.call₀ d.ptr1) (.ptr (.lit 1) (.call₀ d.origin))) := by resolve_refl
  have next : siteAt s d pointerLinks 5 = some (.eq (.call₀ d.ptr2) (.call₀ d.ptr1)) := by
    resolve_refl
  have mem : pointerLinks ∈ siteFamilies := .head _
  have p1 := ptrEq (siteTruth h mem start)
  have p2 := (ptrEq (siteTruth h mem next)).trans p1
  cases a with
  | e0 => rfl
  | e1 => exact p1
  | e2 => exact p2
  | e3 => exact (ptrEq (siteTruth h mem read3)).trans p2
  | e6 => exact (ptrEq (siteTruth h mem read6)).trans p2
  | e4 => exact (ptrEq (enabledYes h live).1).trans p2
  | e5 =>
    change (!eval c d.branch) = true at live
    rw [Bool.not_eq_true'] at live
    exact (ptrEq (enabledNo h live).1).trans p2

theorem geometry (p : project fs c = some u) : Geometry s d c u := by
  intro i
  obtain ⟨act,lo,hi⟩ := fields_at s d i
  have m : u.fixed.active i = mask (eval c d.branch) (symbol i) := by
    have v : eval c (live s i) = eval c (gate d (symbol i)) :=
      (Complete.equality .bool _ _).mp (siteTruth h (by simp [siteFamilies]) act)
    rw [← (siteRows h p i).active,v]
    cases symbol i <;> rfl
  refine ⟨m,fun active => ?_⟩
  have ptr := points h (symbol i) (m ▸ active)
  have addr : eval c (addrT s d i) = eval c d.origin := by
    change c.pnvi.getAddr (eval c (sitePointer s d (symbol i))) = _
    rw [ptr]
    rfl
  have base : eval c (lowT s i) = eval c (addrT s d i) :=
    (Complete.equality .addr _ _).mp (siteTruth h (by simp [siteFamilies]) lo)
  have last : eval c (highT d i) = ⟨(eval c (addrT s d i)).index + 3⟩ :=
    (Complete.equality .addr _ _).mp (siteTruth h (by simp [siteFamilies]) hi)
  rw [addr] at last
  exact ⟨ptr,base.trans addr,last⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Proofs
