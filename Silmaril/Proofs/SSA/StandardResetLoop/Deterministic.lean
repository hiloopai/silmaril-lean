module

public import Silmaril.SSA.StandardResetLoop.Round.Thms

/-! Singleton framed inputs make both resets nominally pure. -/

@[expose] public noncomputable section

namespace SSA.StandardResetLoop.Proofs

open StandardReset Ref Nom SepAlg Silmaril.SSA.FixIgnores
open scoped Pointwise

open Machine

private theorem opposite {a b c : ℕ} {p v : W} (h : p ∈ cycle a b c)
    (j : Join (Heap.single a (.num 0)) p v) : p = edge b c := by
  obtain ⟨ab,_,_,rfl|rfl|rfl⟩ := h
  · exact (Finset.disjoint_left.mp (Heap.join_iff.mp j).1
      (Heap.mem_dom_of_eq_some (a := a) (v := .num 0) (by simp [Heap.single_val]))
      (Heap.mem_dom_of_eq_some (a := a) (v := .num 0) (by unfold edge; simp [Heap.set_val,Heap.single_val,ab]))).elim
  · rfl
  · exact (Finset.disjoint_left.mp (Heap.join_iff.mp j).1
      (Heap.mem_dom_of_eq_some (a := a) (v := .num 0) (by simp [Heap.single_val]))
      (Heap.mem_dom_of_eq_some (a := a) (v := .num 1) (by unfold edge; simp [Heap.set_val]))).elim

theorem singleton (γ : I.env ctx) (x : I.ty U) : (header.at γ x).Subsingleton := by
  rw [←same_domain]
  rintro u ⟨a,p,rfl,h,j⟩ v ⟨b,q,rfl,k,l⟩
  rw [opposite h j] at j
  rw [opposite k l] at l
  exact join_func j l

variable {Γ : Ctx sig} {T : sig.Ty} {P Q : Assn I (T :: Γ)}

theorem reset_identity (prec : Silmaril.SSA.FixIgnores.Precise Q)
    (un : ∀ γ x, ((inv P Q).at γ x).Subsingleton) :
    AgreeLab (entry Q) .stoup (inv P Q) := by
  intro γ x a p g w j
  have t := entry_total (P := P) Std.equivariant Std.noInvent Heap.w1 Std.w2 prec γ x
  have nf := (t.1 a p g w j).1
  have unique {o} (m : I.M.ExitsTo ((entry Q).den γ x) w o) : o = Res.mk ∅ (x,w) := by
    obtain ⟨_,_,_,e,rfl⟩ := m
    obtain ⟨B,y,v,h,r,b⟩ := e.exists_rep_disjoint (withGhost_equivariant Std.equivariant) (supp (x,w))
    obtain rfl := (entry_remainder Heap.w1 prec h).1
    obtain ⟨a',j',p'⟩ := (ResetReflection.frame_iff (P := P) Heap.w1 prec h).mp ⟨a,j,p⟩
    obtain rfl := un γ _ p' p
    obtain rfl := join_func j' j
    exact r.trans (Res.mk_congr fun n m => iff_of_false
      (fun k => Finset.disjoint_left.mp b k m) (Finset.notMem_empty _))
  have obs : I.M.OutIs ((entry Q).den γ x) w {Res.mk ∅ (x,w)} := by
    refine ⟨nf,(t.2 a p g w j).1,fun o => ⟨unique,?_⟩⟩
    rintro rfl
    obtain ⟨_,_,_,m⟩ := ResetReflection.exit_of_safe Std.equivariant Std.noInvent Heap.w1 Std.w2 prec nf ∅
    exact ⟨_,_,_,m,(unique ⟨_,_,_,m,rfl⟩).symm⟩
  exact obs.out_eq (outIs_ret _ _)

private abbrev jump : RTm I ctx (.prod L L) (.lab L) := .snd .stoup

theorem body_agrees : AgreeLab body (.snd .stoup) header := by
  have uni : ∀ γ x, ((inv held triangle).at γ x).Subsingleton := by rw [same_domain]; exact singleton
  have h := reset_identity StandardReset.precise uni
  rw [same_domain] at h
  intro γ x
  have a := Agree.prefix (withGhost_equivariant Std.equivariant) (withGhost_noInvent Std.noInvent Heap.w1)
    (((entry triangle).funSupports_den γ).apply x) (((RTm.stoup : RTm I ctx L (.lab L)).funSupports_den γ).apply x)
    (jump.funSupports_den γ) (h γ x)
  unfold body
  rw [den_hv]
  change I.M.Agree _ ((Tree.ret x).bind _) _ at a
  rwa [Tree.ret_bind] at a

theorem semantic_effects : ValidLab .part (exits.set Fx.one) body (header.set Fx.one) := by
  have v := Der.sound Std.equivariant Std.noInvent Heap.w1 Std.w2 Std.specs_valid
    (fun _ _ _ _ h => h.elim) rounds.1
  have t : ValidLab .part (exits.set Fx.one) body (header.set Fx.none) := by
    apply validLab_none_iff.mpr
    intro γ x
    rw [LTyR.post_set]
    exact (v γ x).triple
  refine ValidLab.eqEffect Std.equivariant Heap.w1 t rfl (t' := jump) ?_ ?_
  · intro γ x
    rw [LTyR.at_set]
    exact body_agrees γ x
  · exact ValidLab.snd (M₁ := header.set Fx.one) (ValidLab.stoup _ _)

end SSA.StandardResetLoop.Proofs
