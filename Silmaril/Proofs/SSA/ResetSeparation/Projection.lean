module

public import Silmaril.Proofs.SSA.ResetSeparation.Simulation

/-! Projection to the visible token in Neel Krishnaswami's original machine.
Only the auxiliary machine and the projection are new. -/

@[expose] public noncomputable section

namespace SSA.ResetSeparation.Proofs
open Ref Nom SepAlg
open scoped Pointwise

variable {X : Type} [Nominal ℕ X]

theorem projectRes {D F : Finset ℕ} {x y : X} {w v i}
    (h : Res.mk D (x,v) = Res.mk F (y,World.at w i)) :
    v = .at w i ∧ Res.mk D (x,w) = Res.mk F (y,w) := by
  obtain ⟨π,he,h⟩ := Res.mk_eq_mk.mp h
  refine ⟨congrArg Prod.snd he,Res.mk_eq_mk.mpr ⟨π,?_,?_⟩⟩
  · exact Prod.ext (show π • x = y from congrArg Prod.fst he) rfl
  · simpa only [supp_prod, world_supp, token_supp] using h

theorem liftRes {D F : Finset ℕ} {x y : X} {w v : Token}
    (h : Res.mk D (x,w) = Res.mk F (y,v)) (i) :
    Res.mk D (x,World.at w i) = Res.mk F (y,World.at v i) := by
  obtain ⟨π,he,h⟩ := Res.mk_eq_mk.mp h
  have eq : w = v := congrArg Prod.snd he
  subst v
  refine Res.mk_eq_mk.mpr ⟨π,Prod.ext (show π • x = y from congrArg Prod.fst he) rfl,?_⟩
  simpa only [supp_prod, world_supp, token_supp] using h

theorem nominal_erase {w : Token} (hw : w ≠ .empty) :
    I.M.step erase w = some {Res.mk ∅ (PUnit.unit,Token.empty)} := by
  change orFault (exhaleSet ((Q (Γ := [U])).fam .unit) w) = _
  have hd : ((Q (Γ := [U])).fam .unit).Determinate := precise (Γ := []) .unit
  rw [exhaleSet_eq hd (e := .unit) (join_comm (join_emp w)) hw w1, orFault_singleton]
  rfl

theorem nominal_fill {T : sig.Ty} {x : I.ty T} (hx : supp (𝔸 := ℕ) x = ∅)
    {r : Token} (hr : r ≠ .empty) :
    Res.mk ∅ (x,r) ∈ inhaleSet ((Q (Γ := [T])).fam .unit) .empty := by
  refine ⟨x,r,r,hr,join_comm (join_emp _),?_,?_⟩
  · rw [token_supp]; exact Finset.disjoint_empty_right _
  · rw [supp_prod, token_supp, hx, Finset.empty_union, Finset.empty_sdiff]

theorem act_projects {a w i x r j} (h : act a w i x r j) :
    ∃ O, I.M.step a w = some O ∧ Res.mk ∅ (x,r) ∈ O := by
  rcases h with ⟨rfl,h,rfl,_⟩|⟨rfl,rfl,h,_⟩|⟨rfl,rfl,h,_⟩
  · exact ⟨_,nominal_erase h,rfl⟩
  · exact ⟨_,rfl,nominal_fill (T := U) (Std.supp_punit x) h⟩
  · exact ⟨_,rfl,nominal_fill (T := Bit) (Std.supp_choice x) h⟩

theorem result_projects {a w i D x v} (h : Res.mk D (x,v) ∈ outcomes a (.at w i)) :
    ∃ r j O, v = .at r j ∧ I.M.step a w = some O ∧ Res.mk D (x,r) ∈ O := by
  obtain ⟨u,k,y,r,j,eq,h⟩ := h
  obtain ⟨rfl,rfl⟩ := World.at.inj eq
  rcases h with ⟨ha,he⟩|⟨_,_,_,_,F,O,ho,hx,he⟩
  · obtain ⟨O,ho,hx⟩ := act_projects ha
    obtain ⟨e,k⟩ := projectRes he
    exact ⟨r,j,O,e,ho,k.symm ▸ hx⟩
  · obtain ⟨e,k⟩ := projectRes he
    exact ⟨r,j,O,e,ho,k.symm ▸ hx⟩

theorem step_projects {c c' : I.T X} {w i D v} (s : aux.Step c (.at w i) D c' v) :
    ∃ r j, v = .at r j ∧ I.M.Step c w D c' r := by
  obtain ⟨a,f,O,x,eq,h,hx,hs,ha,_,hc⟩ := s
  obtain rfl := Option.some.inj h
  obtain ⟨r,j,O,hr,h,hx⟩ := result_projects hx
  refine ⟨r,j,hr,a,f,O,x,eq,h,hx,?_,ha,?_,hc⟩
  · simpa only [supp_prod,token_supp,world_supp] using hs
  · rw [token_supp]; exact Finset.disjoint_empty_right _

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

theorem post_support {J : Set (X × Token)} {s : Set ℕ} (h : Supports s J) (g : Token) :
    Supports s (post g J) := by
  intro π hp
  ext ⟨x,v⟩
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  change v ∈ pre g {z | (π⁻¹ • x,z) ∈ J} ↔ v ∈ pre g {z | (x,z) ∈ J}
  have eq : {z | (π⁻¹ • x,z) ∈ J} = {z | (x,z) ∈ J} := by
    ext w
    change (π⁻¹ • (x,w)) ∈ J ↔ (x,w) ∈ J
    rw [← Set.mem_smul_set_iff_inv_smul_mem,h π hp]
  rw [eq]

theorem triple {c : I.T X} {P J} (h : I.M.Triple c P J) (g : Token) :
    aux.Triple c (pre g P) (post g J) := by
  rintro _ ⟨p,w,i,hp,hj,rfl⟩ f v (⟨e,_⟩|⟨rfl,rfl⟩)
  · cases e
  refine ⟨safe _ _,?_⟩
  intro D x v e
  obtain ⟨r,j,rfl,he⟩ := exits_project e
  obtain ⟨F,y,q,u,eq,_,⟨s,hs,hd⟩,hj,hq⟩ := (h p hp g w hj).2 _ _ _ he
  refine ⟨F,y,.at u j,.at u j,liftRes eq j,?_,⟨s,post_support hs g,hd⟩,join_emp _,?_⟩
  · rw [world_supp]; exact Finset.disjoint_empty_right _
  · exact ⟨q,u,j,hq,hj,rfl⟩

/-- Conversion of an unsafe ghost step to blocking affects only untyped paths. -/
theorem enabled {a w i O} (h : I.M.step a w = some O) (ho : O.Nonempty) :
    (outcomes a (.at w i)).Nonempty := by
  by_cases he : a = erase
  · subst a
    have hw : w ≠ .empty := by
      intro e
      subst w
      have z : exhaleSet ((Q (Γ := [U])).fam .unit) .empty = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro _ ⟨_,_,_,hj,hp,_⟩
        exact hp (occupied hj hp).2
      change orFault (exhaleSet ((Q (Γ := [U])).fam .unit) .empty) = some O at h
      simp only [orFault,z,↓reduceIte] at h
      cases h
    exact ⟨_,w,i,.unit,.empty,i,rfl,.inl ⟨(erase_act ..).mpr ⟨hw,rfl,rfl⟩,rfl⟩⟩
  by_cases hf : a = fill
  · subst a
    obtain ⟨k,hk⟩ := reset_exists i
    obtain rfl := Option.some.inj h
    obtain ⟨_,_,_,_,hp,hj,_⟩ := ho
    exact ⟨_,w,i,.unit,.red,k,rfl,.inl ⟨(fill_act ..).mpr
      ⟨(occupied hj hp).1,by decide,hk⟩,rfl⟩⟩
  by_cases hs : a = select
  · subst a
    obtain rfl := Option.some.inj h
    obtain ⟨_,_,_,_,hp,hj,_⟩ := ho
    exact ⟨_,w,i,.inl (),.red,some 0,rfl,.inl ⟨(select_act ..).mpr
      ⟨(occupied hj hp).1,by decide,rfl⟩,rfl⟩⟩
  obtain ⟨o,ho⟩ := ho
  obtain ⟨D,⟨x,r⟩,rfl,_⟩ := Res.exists_rep_disjoint o ∅
  exact ⟨_,w,i,x,r,i,rfl,.inr ⟨he,hf,hs,rfl,D,O,h,ho,rfl⟩⟩

theorem reaches_project {c c' : I.T X} {w i v} (s : aux.Reaches c (.at w i) c' v) :
    ∃ r j, v = .at r j ∧ I.M.Reaches c w c' r := by
  generalize e : World.at w i = z at s
  induction s generalizing w i with
  | refl => exact ⟨_,_,e.symm,.refl _ _⟩
  | step h _ ih =>
    obtain ⟨_,_,hv,hs⟩ := step_projects (e.symm ▸ h)
    obtain ⟨r,j,hk,hh⟩ := ih hv.symm
    exact ⟨r,j,hk,.step hs hh⟩

theorem total {c : I.T X} {P J} (h : I.M.TripleTotal c P J) (g : Token) :
    aux.TripleTotal c (pre g P) (post g J) := by
  refine ⟨triple h.1 g,?_⟩
  rintro _ ⟨p,w,i,hp,hj,rfl⟩ _ _ (⟨e,_⟩|⟨_,rfl⟩)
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
    rw [outcomes,he] at hh
    exact Set.not_nonempty_empty hh

theorem typed {m : Mode} {c : I.T X} {P J} (h : I.M.TripleM m c P J) (g : Token) :
    aux.TripleM m c (pre g P) (post g J) := by
  cases m
  · exact triple h g
  · exact total h g

end SSA.ResetSeparation.Proofs
