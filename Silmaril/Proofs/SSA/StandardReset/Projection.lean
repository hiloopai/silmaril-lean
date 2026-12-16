module

public import Silmaril.Proofs.SSA.StandardReset.Actions

/-! Projection to the standard heap in Neel Krishnaswami's original machine.
Only the auxiliary machine and the projection are new. -/

@[expose] public noncomputable section

namespace SSA.StandardReset.Proofs
open Ref Nom SepAlg
open scoped Pointwise

variable {X : Type} [Nominal ℕ X]

theorem result_projects {a w i D x v} (h : Res.mk D (x,v) ∈ outcomes a (.at w i)) :
    ∃ r O, v = .at r (next a i) ∧ I.M.step a w = some O ∧ Res.mk D (x,r) ∈ O := by
  obtain ⟨u,k,F,O,y,r,eq,ho,hx,he⟩ := h
  obtain ⟨rfl,rfl⟩ := World.at.inj eq
  obtain ⟨v,hv,eq⟩ := projectRes he
  exact ⟨v,O,hv,ho,eq.symm ▸ hx⟩

theorem step_projects {c c' : I.T X} {w i D v} (s : aux.Step c (.at w i) D c' v) :
    ∃ r j, v = .at r j ∧ I.M.Step c w D c' r := by
  obtain ⟨a,f,O,x,eq,h,hx,hs,ha,hD,hc⟩ := s
  obtain rfl := Option.some.inj h
  obtain ⟨r,O,rfl,h,hx⟩ := result_projects hx
  exact ⟨_,_,rfl,a,f,O,x,eq,h,hx,by simpa only [supp_prod,world_supp] using hs,
    ha,by rwa [world_supp] at hD,hc⟩

theorem step_lifts {c c' : I.T X} {w D r} (s : I.M.Step c w D c' r) (i) :
    ∃ j, aux.Step c (.at w i) D c' (.at r j) := by
  obtain ⟨a,f,O,x,eq,h,hx,hs,ha,hD,hc⟩ := s
  exact ⟨next a i,a,f,_,x,eq,rfl,⟨w,i,D,O,x,r,rfl,h,hx,rfl⟩,
    by simpa only [supp_prod,world_supp] using hs,ha,by rwa [world_supp],hc⟩

theorem exits_lift {c : I.T X} {w D x r} (h : I.M.Exits c w D x r) (i) :
    ∃ j, aux.Exits c (.at w i) D x (.at r j) := by
  induction h generalizing i with
  | ret => exact ⟨i, .ret _ _⟩
  | step s _ ih =>
    obtain ⟨j,e⟩ := step_lifts s i
    obtain ⟨k,t⟩ := ih j
    exact ⟨k,.step e t⟩

theorem divergence_lifts {c : I.T X} {w} (h : I.M.Diverges c w) (i) :
    aux.Diverges c (.at w i) := by
  refine ⟨fun c v => ∃ w i, v = .at w i ∧ I.M.Diverges c w,⟨w,i,rfl,h⟩,?_⟩
  rintro _ _ ⟨w,i,rfl,h⟩
  obtain b|⟨D,c,r,s,h⟩ := h.unfold
  · exact .inl b
  obtain ⟨j,e⟩ := step_lifts s i
  exact .inr ⟨D,c,_,e,r,j,rfl,h⟩

theorem exits_project {c : I.T X} {w i D x v} (s : aux.Exits c (.at w i) D x v) :
    ∃ r j, v = .at r j ∧ I.M.Exits c w D x r := by
  generalize e : World.at w i = z at s
  induction s generalizing w i with
  | ret => exact ⟨_,_,e.symm,.ret _ _⟩
  | step h _ ih =>
    obtain ⟨_,_,hv,hs⟩ := step_projects (e.symm ▸ h)
    obtain ⟨r,j,hk,hh⟩ := ih hv.symm
    exact ⟨r,j,hk,.step hs hh⟩

theorem divergence_projects {c : I.T X} {w i} (s : aux.Diverges c (.at w i)) :
    I.M.Diverges c w := by
  refine ⟨fun c w => ∃ i, aux.Diverges c (.at w i),⟨i,s⟩,?_⟩
  rintro _ _ ⟨i,h⟩
  obtain b|⟨D,c,v,s,h⟩ := h.unfold
  · exact .inl b
  obtain ⟨r,j,rfl,k⟩ := step_projects s
  exact .inr ⟨D,c,r,k,j,h⟩

theorem post_support {J : Set (X × W)} {s : Set ℕ} (h : Supports s J) :
    Supports s (post J) := by
  have perm (π : FinPerm ℕ) (e : π • J = J) (z : X × World) (hz : z ∈ post J) :
      π • z ∈ post J := by
    obtain ⟨x,v⟩ := z
    obtain ⟨a,g,w,i,ha,hj,he⟩ := hz
    change v = .at w i at he
    subst v
    refine ⟨π • a,π • g,π • w,i,?_,NomSepAlg.join_smul π hj,rfl⟩
    change π • (x,a) ∈ J
    rw [←e]
    exact Set.smul_mem_smul_set ha
  intro π hp
  apply Set.Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    exact perm π (h π hp) z hz
  · intro z hz
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    exact perm π⁻¹ (by rw [←h π hp,inv_smul_smul,h π hp]) z hz

theorem triple {c : I.T X} {P J} (h : I.M.Triple c P J) :
    aux.Triple c (pre P) (post J) := by
  rintro _ ⟨p,g,w,i,hp,hj,rfl⟩ f v (⟨e,_⟩|⟨rfl,rfl⟩)
  · cases e
  refine ⟨safe _ _,?_⟩
  intro D x v e
  obtain ⟨r,j,rfl,he⟩ := exits_project e
  obtain ⟨F,y,q,u,eq,_,⟨s,hs,hd⟩,hj,hq⟩ := (h p hp g w hj).2 _ _ _ he
  refine ⟨F,y,.at u j,.at u j,liftRes eq j,?_,⟨s,post_support hs,hd⟩,join_emp _,?_⟩
  · rw [emp_supp]; exact Finset.disjoint_empty_right _
  · exact ⟨q,g,u,j,hq,hj,rfl⟩

theorem enabled {a w i O} (h : I.M.step a w = some O) (ho : O.Nonempty) :
    (outcomes a (.at w i)).Nonempty := by
  obtain ⟨o,ho⟩ := ho
  obtain ⟨D,⟨x,r⟩,rfl,_⟩ := Res.exists_rep_disjoint o ∅
  exact ⟨_,w,i,D,O,x,r,rfl,h,ho,rfl⟩

theorem reaches_project {c c' : I.T X} {w i v} (s : aux.Reaches c (.at w i) c' v) :
    ∃ r j, v = .at r j ∧ I.M.Reaches c w c' r := by
  generalize e : World.at w i = z at s
  induction s generalizing w i with
  | refl => exact ⟨_,_,e.symm,.refl _ _⟩
  | step h _ ih =>
    obtain ⟨_,_,hv,hs⟩ := step_projects (e.symm ▸ h)
    obtain ⟨r,j,hk,hh⟩ := ih hv.symm
    exact ⟨r,j,hk,.step hs hh⟩

theorem total {c : I.T X} {P J} (h : I.M.TripleTotal c P J) :
    aux.TripleTotal c (pre P) (post J) := by
  refine ⟨triple h.1,?_⟩
  rintro _ ⟨p,g,w,i,hp,hj,rfl⟩ _ _ (⟨e,_⟩|⟨_,rfl⟩)
  · cases e
  obtain ⟨nd,nb⟩ := h.2 p hp g w hj
  refine ⟨fun hd => nd (divergence_projects hd),?_⟩
  rintro ⟨c',v,a,k,s,rfl,he⟩
  obtain ⟨r,j,rfl,sv⟩ := reaches_project s
  cases ho : I.M.step a r with
  | none => exact (h.1 p hp g w hj).1 ⟨_,_,_,_,sv,rfl,ho⟩
  | some O =>
    have hO : O ≠ ∅ := fun e => nb ⟨_,_,_,_,sv,rfl,e ▸ ho⟩
    have hh := enabled (i := j) ho (Set.nonempty_iff_ne_empty.mpr hO)
    rw [show outcomes _ _ = ∅ from Option.some.inj he] at hh
    exact Set.not_nonempty_empty hh

theorem typed {m : Mode} {c : I.T X} {P J} (h : I.M.TripleM m c P J) :
    aux.TripleM m c (pre P) (post J) := by
  cases m
  · exact triple h
  · exact total h

end SSA.StandardReset.Proofs
