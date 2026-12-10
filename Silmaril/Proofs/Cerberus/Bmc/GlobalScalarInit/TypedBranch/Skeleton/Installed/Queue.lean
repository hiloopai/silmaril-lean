module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Packet

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Proofs

open Silmaril.Logic.Smt Packet

private theorem decoded_mem {ds : Rows} {fs : Table}
    (h : ds.mapM (fun d => definition d.2) = some fs) {d} (hd : d ∈ ds) :
    ∃ f ∈ fs, definition d.2 = some f := by
  induction ds generalizing fs with
  | nil => contradiction
  | cons r rs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨xs,hxs,h⟩ := Option.bind_eq_some_iff.mp h
    change some (x :: xs) = some fs at h
    cases h
    rcases List.mem_cons.mp hd with rfl | hm
    · exact ⟨x,.head _,hx⟩
    obtain ⟨f,hf,eq⟩ := ih hxs hm
    exact ⟨f,.tail _ hf,eq⟩

private theorem resolves {fs : Table} {n f}
    (h : (fs.map Prod.fst).Nodup) (hm : (n,f) ∈ fs) : fs.lookup n = some f := by
  induction fs with
  | nil => contradiction
  | cons r rs ih =>
    obtain ⟨k,b⟩ := r
    rw [List.map_cons,List.nodup_cons] at h
    rcases List.mem_cons.mp hm with eq | mem
    · cases eq
      simp
    · have ne : n ≠ k := by
        intro e
        subst k
        exact h.1 (List.mem_map.mpr ⟨_,mem,rfl⟩)
      simp [List.lookup_cons,beq_eq_false_iff_ne.mpr ne,ih h.2 mem]

theorem preserves {ds : Rows} {fs : Table} (h : interpret ds = some fs) :
    Preserves fs ds := by
  obtain ⟨defs,body,h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · rename_i unique
    cases h
    intro d hd
    obtain ⟨⟨n,f⟩,mem,ok⟩ := decoded_mem body hd
    have found := resolves unique (.tail _ mem)
    refine ⟨n,f,ok,found,?_⟩
    intro c x y p
    unfold invoke
    rw [found]
    rcases f with ⟨k,s,b⟩
    cases k <;> rfl
  · contradiction

theorem sound {fs : Table} {c : Extension} {rs : Rows} (h : check fs c rs = true) :
    AllTrue fs c rs := by
  intro r hr
  exact (Option.any_eq_true _ _).mp (List.all_eq_true.mp h r hr)

theorem attached {get : Nat → Option SE} {rs : Rows} (h : matchesRows get rs = true) :
    Attached get rs := by
  rintro ⟨i,x⟩ hr
  exact of_decide_eq_true (List.all_eq_true.mp h (i,x) hr)

theorem inventory :
    roots.map Prod.fst = slots ∧ slots.Pairwise (· < ·) ∧ slots.length = 525 ∧
    outside.length = 1189 ∧ ∀ i, i ∈ outside ↔ i < 1714 ∧ i ∉ slots := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · decide +kernel
  · simp only [slots,List.pairwise_append,
      List.mem_append,List.mem_range'_1]
    repeat' first | apply And.intro | exact List.pairwise_lt_range' | (intro a ha b hb; omega)
  · simp [slots]
  · simp [outside]
  · intro i
    simp only [outside,slots,List.mem_append,List.mem_range,List.mem_range'_1]
    omega

set_option maxRecDepth 4096 in
theorem interpreted : interpret display = some table := by
  have h : (interpret display).isSome = true := by decide +kernel
  unfold table
  cases e : interpret display with
  | none => simp [e] at h
  | some fs => rfl

set_option maxRecDepth 4096 in
theorem satisfied : AllTrue table chosen roots :=
  sound (by decide +kernel)

theorem accepted {ins gen defs} {t : Tape} (h : attach ins gen defs = some t) :
    Accepted ins gen defs t := by
  unfold attach at h
  split at h
  · rename_i ok
    simp only [Bool.and_eq_true] at ok
    have hits := attached ok.2
    refine ⟨ok.1.1.1,h,hits,attached ok.1.2,attached ok.1.1.2,?_⟩
    intro i hi
    rw [← inventory.1] at hi
    obtain ⟨⟨j,r⟩,mem,rfl⟩ := List.mem_map.mp hi
    have found := hits _ mem
    exact ⟨r,found,satisfied _ mem⟩
  · contradiction

set_option maxRecDepth 4096 in
theorem observations :
    readout table chosen = some observed ∧ readout table counter = some observed := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem counterexample :
    ¬ AllTrue table counter fields := by
  have no : check table counter fields = false := by decide +kernel
  intro h
  have yes : check table counter fields = true := List.all_eq_true.mpr fun r hr =>
    (Option.any_eq_true _ _).mpr (h r hr)
  rw [no] at yes
  contradiction

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Proofs
