module

public import Silmaril.Cerberus.Bmc.Preexec.ActionMap.Writes.Defs

public section

namespace Silmaril.Cerberus.Bmc.Preexec.ActionMap.Writes

@[local simp] private theorem rolesAdd (m : Map) (a : Entry) (i : Nat) :
    roles (add m a) i = if i = a.role.id then some a.role else roles m i := by
  simp [add, roles]; split <;> rfl

theorem installOutsideProof (m : Map) (xs : List Entry) (i : Nat)
    (h : i ∉ xs.map (fun a => a.role.id)) : roles (install m xs) i = roles m i := by
  induction xs generalizing m with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    change roles (install (add m a) xs) i = roles m i
    rw [ih _ h.2, rolesAdd, ite_eq_right h.1]

theorem installMemProof (m : Map) (xs : List Entry) (a : Entry) (h : a ∈ xs)
    (nd : (xs.map (fun a => a.role.id)).Nodup) : roles (install m xs) a.role.id = some a.role := by
  induction xs generalizing m with
  | nil => simp at h
  | cons a' xs ih =>
    simp only [List.map_cons, List.nodup_cons] at nd
    change roles (install (add m a') xs) a.role.id = some a.role
    rcases List.mem_cons.mp h with rfl | h
    · rw [installOutsideProof _ _ _ nd.1, rolesAdd, ite_eq_left rfl]
    · exact ih _ h nd.2

theorem installCongrProof (m m' : Map) (xs : List Entry) (h : roles m = roles m') :
    roles (install m xs) = roles (install m' xs) := by
  induction xs generalizing m m' with
  | nil => exact h
  | cons a xs ih =>
    apply ih
    funext i
    simp [h]

private theorem installSame (m : Map) (xs : List Entry)
    (h : ∀ a ∈ xs, roles m a.role.id = some a.role) : roles (install m xs) = roles m := by
  induction xs generalizing m with
  | nil => rfl
  | cons a xs ih =>
    have addEq : roles (add m a) = roles m := by
      funext i
      rw [rolesAdd]
      split
      · rename_i same
        rw [same, h a (by simp)]
      · rfl
    exact (ih _ (by rw [addEq]; exact fun b hb => h b (List.mem_cons_of_mem _ hb))).trans addEq

private theorem readCovered (m : Map) (xs : List Nat)
    (h : ∀ i ∈ xs, ∃ a, roles m i = some a ∧ a.id = i) :
    ∃ es, xs.mapM m = some es ∧ ∀ e ∈ es, roles m e.role.id = some e.role := by
  induction xs with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨a,ha,hkey⟩ := h x (by simp)
    have hx : ∃ e, m x = some e ∧ e.role = a := Option.map_eq_some_iff.mp ha
    obtain ⟨e,he,rfl⟩ := hx
    obtain ⟨es,hs,good⟩ := ih (fun _ hi => h _ (List.mem_cons_of_mem _ hi))
    refine ⟨e::es,by simp [List.mapM_cons,he,hs],?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · rwa [hkey]
    · exact good y hy

theorem stepIdsProof (m : Map) (strong : Bool) (ls rs : List Nat)
    (h : ∀ i ∈ ls ++ rs, ∃ a, roles m i = some a ∧ a.id = i) :
    ∃ m', stepIds m strong ls rs = some m' ∧ roles m' = roles m := by
  obtain ⟨l,el,good⟩ := readCovered m ls (fun _ hi => h _ (List.mem_append_left _ hi))
  obtain ⟨rr,er,_⟩ := readCovered m rs (fun _ hi => h _ (List.mem_append_right _ hi))
  by_cases hs : strong
  · let promoted := l.map fun a => {a with positive := true}
    refine ⟨install m promoted, by simp [stepIds,el,er,hs,promoted],installSame _ _ ?_⟩
    intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    exact good a ha
  · exact ⟨m,by simp [stepIds,el,er,hs],rfl⟩

theorem runRolesProof (c : Cache) (m : Map) (reads : List Read)
    (h : ∀ r ∈ reads, ∃ ls rs, c r.leftUid = some ls ∧ c r.rightUid = some rs ∧
      ∀ i ∈ ls ++ rs, ∃ a, roles m i = some a ∧ a.id = i) :
    ∃ m', run c m reads = some m' ∧ roles m' = roles m := by
  induction reads generalizing m with
  | nil => exact ⟨m,rfl,rfl⟩
  | cons r reads ih =>
    obtain ⟨ls,rs,hl,hr,covered⟩ := h r (by simp)
    obtain ⟨mid,hm,hrm⟩ := stepIdsProof m r.strong ls rs covered
    have hs : step c m r = some mid := by simpa [step,hl,hr] using hm
    obtain ⟨m',hout,heq⟩ := ih mid (by rw [hrm]; exact fun r hmem => h r (List.mem_cons_of_mem _ hmem))
    refine ⟨m',?_,heq.trans hrm⟩
    simp [run,List.foldlM_cons,hs,show reads.foldlM (step c) mid = some m' from hout]

end Silmaril.Cerberus.Bmc.Preexec.ActionMap.Writes
