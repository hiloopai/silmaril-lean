module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Defs
public import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Values
public import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.SiteProfile

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Proofs
open Packet Relations Event WitnessSmt InstalledOrder

variable {s : Bodies} {d : SiteBodies} {fs : Table} {c : Extension} {rs : Rows} {u : View}

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem profileAttached : attachedProfile allRows = true := by
  refine Bool.and_eq_true_iff.mpr ⟨valuesAttached,decide_eq_true ⟨Complete.certified.2.2.1,?_⟩⟩
  resolve_refl

theorem profileCoverage (link : attachedProfile rs = true) :
    (selectProfile rs).map Prod.fst = profileSlots ∧ profileSlots.Pairwise (· < ·) ∧
    (selectProfile rs).length = 476 ∧ (selectSites rs).length = 188 := by
  have labels := (of_decide_eq_true (Bool.and_eq_true_iff.mp link).2).1
  have exactSlots : (selectProfile rs).map Prod.fst = profileSlots := by
    simp only [selectProfile,selectLinks,selectLimits,List.map_append,List.map_take,
      List.map_drop,labels]
    resolve_refl
  have sites := (of_decide_eq_true (Bool.and_eq_true_iff.mp link).2).2
  refine ⟨exactSlots,?_,?_,?_⟩
  · simp only [profileSlots,List.pairwise_append,List.mem_append,List.mem_range'_1,
      List.mem_cons,List.not_mem_nil,or_false]
    repeat' first
      | apply And.intro
      | exact List.pairwise_lt_range'
      | (intro a ha b hb; omega)
      | decide +kernel
  · rw [← List.length_map (f := Prod.fst),exactSlots]
    decide +kernel
  · rw [sites]
    decide +kernel

theorem restrictProfile (sat : Satisfied fs c rs) : Satisfied fs c (selectProfile rs) := by
  intro r hr
  apply sat
  simp only [selectProfile,selectLinks,selectLimits,List.mem_append] at hr
  repeat' first | exact List.mem_of_mem_drop (List.mem_of_mem_take hr) | rcases hr with hr|hr

theorem supports (sat : Satisfied fs c (selectProfile rs)) :
    Satisfied fs c (selectSites rs) ∧ Satisfied fs c (selectValues rs) := by
  constructor <;> intro r hr <;> apply sat
  · simp only [selectProfile,selectSites,List.mem_append] at hr ⊢
    grind only
  · simp only [selectProfile,selectValues,select,List.mem_append] at hr ⊢
    grind only

theorem transport (a : ProfileAdmits s d fs) (link : attachedProfile rs = true)
    (sat : Satisfied fs c (selectProfile rs)) (p : project fs c = some u) :
    Profile u.fixed 0 ∧ Equations u.fixed u.choices u.layers ∧
    (∀ i, u.fixed.active i = true → (u.fixed.kind i).isRead = true →
      Cat.RC11.LatestWrite (u.fixed.env u.choices) i (u.choices.rf i)) ∧
    (script u.fixed).Holds (encode u.choices) := by
  obtain ⟨vl,sl⟩ := Bool.and_eq_true_iff.mp link
  obtain ⟨ss,vs⟩ := supports sat
  have shape := (structureOf a sl ss p).1
  have eqs := extract a.order (Bool.and_eq_true_iff.mp vl).1 (toOrder vs) p
  exact ⟨shape,eqs,fun _ on rd => InstalledOrder.latest shape eqs on rd,
    holds a.order vl vs p shape⟩

private def loadSites : Option SiteBodies := do
  return ⟨← body "asw!151" .bool,
    ← body "addr_max!158" .addr,
    ← body "base_addr_1!138" .addr,
    ← body "_488_545!106" .bool,
    ← body "_509_511!72" .ptr,
    ← body "?_483!71" .ptr,
    ← body "_502_546!107" .ptr,
    ← body "_504_558!119" .ptr,
    ← body "_503_547!108" .lint,
    ← body "_505_559!120" .lint⟩

private theorem foundSites : loadSites.isSome = true := by decide +kernel

theorem profileAdmitted : ∃ s d, ProfileAdmits s d model := by
  obtain ⟨s,a⟩ := admitted
  refine ⟨s,loadSites.get foundSites,a,?_⟩
  resolve_refl

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Proofs
