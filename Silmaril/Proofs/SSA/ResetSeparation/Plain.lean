module

public import Silmaril.Proofs.SSA.ResetSeparation.Projection

/-! Unmodified actions in the auxiliary test for Neel Krishnaswami's M9. -/

@[expose] public noncomputable section

namespace SSA.ResetSeparation.Proofs
open Ref Nom SepAlg Machine

variable {X : Type} [Nominal ℕ X]

def free (a : A) : Prop := a ≠ fill ∧ a ≠ select

def Plain (c : I.T X) : Prop := Acts free c

theorem free_lift {a} (ha : free a) {w O D x r}
    (h : I.M.step a w = some O) (hx : Res.mk D (x,r) ∈ O) (i) :
    Res.mk D (x,World.at r i) ∈ outcomes a (.at w i) := by
  by_cases e : a = erase
  · subst a
    obtain ⟨_,u,k,y,v,j,eq,⟨act,_⟩|⟨ne,_⟩⟩ := enabled (i := i) h ⟨_,hx⟩
    · obtain ⟨rfl,rfl⟩ := World.at.inj eq
      have hw := ((erase_act ..).mp act).1
      have oo := Option.some.inj (h.symm.trans (nominal_erase hw))
      rw [oo] at hx
      exact ⟨w,i,.unit,.empty,i,rfl,.inl ⟨(erase_act ..).mpr ⟨hw,rfl,rfl⟩,liftRes hx i⟩⟩
    · exact (ne rfl).elim
  exact ⟨w,i,x,r,i,rfl,.inr ⟨e,ha.1,ha.2,rfl,D,O,h,hx,rfl⟩⟩

theorem free_keeps {a} (ha : free a) {w i D x v}
    (h : Res.mk D (x,v) ∈ outcomes a (.at w i)) : ∃ r, v = .at r i := by
  obtain ⟨u,k,y,r,j,eq,h⟩ := h
  obtain ⟨rfl,rfl⟩ := World.at.inj eq
  rcases h with ⟨ha',e⟩|⟨_,_,_,rfl,D,O,_,_,e⟩
  · rcases ha' with ⟨_,_,_,rfl⟩|⟨e,_⟩|⟨e,_⟩
    · exact ⟨r,(projectRes e).1⟩
    · exact (ha.1 e).elim
    · exact (ha.2 e).elim
  · exact ⟨r,(projectRes e).1⟩

theorem Plain.step {c c' : I.T X} {w D r} (p : Plain c) (s : I.M.Step c w D c' r) (i) :
    aux.Step c (.at w i) D c' (.at r i) ∧ Plain c' := by
  obtain ⟨a,f,O,x,rfl,h,hx,hs,ha,_,rfl⟩ := s
  obtain ⟨hf,hf'⟩ := Acts.node p
  refine ⟨⟨a,f,_,x,rfl,rfl,free_lift hf h hx i,?_,ha,?_,rfl⟩,hf' x⟩
  · simpa only [supp_prod,world_supp,token_supp] using hs
  · rw [world_supp]; exact Finset.disjoint_empty_right _

theorem Plain.lift {c : I.T X} {w D x r} (p : Plain c) (s : I.M.Exits c w D x r) (i) :
    aux.Exits c (.at w i) D x (.at r i) := by
  induction s with
  | ret => exact .ret _ _
  | step h _ ih =>
    obtain ⟨hs,hp⟩ := p.step h i
    exact .step hs (ih hp)

theorem Plain.keeps {c : I.T X} (p : Plain c) {w i D x v}
    (s : aux.Exits c (.at w i) D x v) : ∃ r, v = .at r i := by
  generalize e : World.at w i = z at s
  induction s generalizing w with
  | ret => exact ⟨w,e.symm⟩
  | step h _ ih =>
    obtain ⟨a,f,O,y,rfl,ho,hx,_,_,_,rfl⟩ := h
    obtain ⟨hf,hf'⟩ := Acts.node p
    rw [←e] at ho
    obtain rfl := Option.some.inj ho
    obtain ⟨r,hr⟩ := free_keeps hf hx
    exact ih (hf' y) hr.symm

theorem Plain.div {c : I.T X} {w} (p : Plain c) (d : I.M.Diverges c w) (i) :
    aux.Diverges c (.at w i) := by
  refine ⟨fun c v => ∃ w, v = .at w i ∧ Plain c ∧ I.M.Diverges c w,⟨w,rfl,p,d⟩,?_⟩
  rintro _ _ ⟨_,rfl,p,h⟩
  obtain b|⟨D,c,r,s,h⟩ := h.unfold
  · exact .inl b
  obtain ⟨hs,hp⟩ := p.step s i
  exact .inr ⟨D,c,_,hs,r,rfl,hp,h⟩

theorem lift_exitsTo {c : I.T X} {w i B x r} (p : Plain c)
    (h : I.M.ExitsTo c w (Res.mk B (x,r))) : aux.ExitsTo c (.at w i) (Res.mk B (x,World.at r i)) := by
  obtain ⟨D,y,u,hy,eq⟩ := h
  exact ⟨D,y,_,p.lift hy i,liftRes eq i⟩

theorem project_exitsTo {c : I.T X} {w i j B x r}
    (h : aux.ExitsTo c (.at w i) (Res.mk B (x,World.at r j))) : I.M.ExitsTo c w (Res.mk B (x,r)) := by
  obtain ⟨D,y,v,hy,eq⟩ := h
  obtain ⟨u,k,rfl,he⟩ := exits_project hy
  obtain ⟨e,eqv⟩ := projectRes eq
  obtain ⟨rfl,rfl⟩ := World.at.inj e
  exact ⟨_,_,_,he,eqv⟩

theorem plain_agree {c d : I.T X} (hc : Plain c) (hd : Plain d) {w} (nf : ¬ I.M.Faults c w)
    (h : I.M.out c w = I.M.out d w) (i) : aux.out c (.at w i) = aux.out d (.at w i) := by
  obtain ⟨he,hv⟩ := (out_eq_iff'.mp h).2 nf
  refine out_eq_iff'.mpr ⟨iff_of_false (safe _ _) (safe _ _),fun _ => ⟨?_,?_⟩⟩
  · intro o
    constructor
    · rintro ⟨D,x,v,hx,rfl⟩
      obtain ⟨r,rfl⟩ := hc.keeps hx
      exact lift_exitsTo hd ((he _).mp (project_exitsTo ⟨_,_,_,hx,rfl⟩))
    · rintro ⟨D,x,v,hx,rfl⟩
      obtain ⟨r,rfl⟩ := hd.keeps hx
      exact lift_exitsTo hc ((he _).mpr (project_exitsTo ⟨_,_,_,hx,rfl⟩))
  · exact ⟨fun h => hd.div (hv.mp (divergence_projects h)) i,
      fun h => hc.div (hv.mpr (divergence_projects h)) i⟩

end SSA.ResetSeparation.Proofs
