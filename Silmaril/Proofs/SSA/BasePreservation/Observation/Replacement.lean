module

public import Silmaril.SSA.BasePreservation.Observation.Defs

/-! Rebuild the fresh exit from the exact allocation postcondition. -/

public section

namespace SSA.BasePreservation.Observation.Proofs

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} (v : Tm sig .pure Γ data)

theorem post_iff (γ : (model N).env Γ) (a : N) (x : (model N).ty result) (w : Heap N) :
    w ∈ (post v).sat ((γ, a), x) ↔ x = (a, (model N).val v γ) ∧ w = Heap.single a ((model N).val v γ) := by
  change (x = (model N).val (.pair (.var .z) (v.wk (B := addr)) : Tm sig .pure (addr :: Γ) result) (γ, a) ∧
    w = Heap.single ((model N).val (.var .z : Tm sig .pure (addr :: Γ) addr) (γ, a))
      ((model N).val (v.wk (B := addr)) (γ, a))) ↔ _
  simp only [Model.val, Model.var, Tm.wk, Model.val_ren]
  rw [(model N).renEnv_wk (A := addr)]

theorem sample_total :
    Der (specs N) (HeapTypicality.effects N)
      (.reg .tot (.arr result (freshExit (post v)) .one) (sample v) .emp Fx.detNb) := by
  let Z : Assn (model N) (addr :: Γ) := Assn.emp.and Assn.fresh
  refine .subEffectReg (ε := Fx.detNb.both (Fx.one.both Fx.one)) ?_ ?_
  · refine .conseq (Der.opFresh (Sg := specs N) (𝓔 := HeapTypicality.effects N)
      (f := .alloc) (ε := Fx.one.both Fx.one) (F := .emp) v .unit rfl ?_) ?_
    · refine .conseq (Der.observe (𝓔 := HeapTypicality.effects N) (ε := Fx.one) (F := Z) v.wk ?_ ?_) ?_
      · exact fun δ => ptValF_functional δ.2
      · refine .conseq (.app .stoup (.pair (.var (.s .z)) (.var .z)) (Fx.one_le _)) ?_
        rintro ⟨⟨γ, a⟩, y⟩ w ⟨⟨p, q, hp, ⟨rfl, hf⟩, hj⟩, he⟩
        obtain rfl := join_func hj (join_emp p)
        change y = (model N).val (v.wk (B := addr)) (γ, a) at he
        change w = Heap.single a ((model N).val (v.wk (B := addr)) (γ, a)) at hp
        rw [Tm.wk, Model.val_ren, Model.renEnv_wk] at he hp
        change w ∈ (freshExit (post v)).sat (γ, (model N).val
          (.pair (.var (.s .z)) (.var .z) : Tm sig .pure (data :: addr :: Γ) result) ((γ, a), y))
        simp only [Model.val, Model.var]
        refine ⟨a, ?_, hf⟩
        change w ∈ (post v).sat ((model N).renEnv Ren.swap ((γ, (a, y)), a))
        rw [Model.renEnv_swap]
        exact (post_iff v γ a _ w).mpr ⟨by rw [he], hp⟩
      · rintro ⟨γ, a⟩ w ⟨⟨p, q, hp, hq, hj⟩, hf⟩
        refine ⟨p, q, ?_, ⟨hq, hf⟩, hj⟩
        change p = Heap.single a ((model N).val (v.wk (B := addr)) (γ, a))
        rw [Tm.wk, Model.val_ren, Model.renEnv_wk]
        exact hp
    · exact fun _ w hw => ⟨w, emp, hw, rfl, join_emp w⟩
  · exact ⟨fun h => h.elim, fun _ => ⟨trivial, trivial, trivial⟩, fun _ => ⟨trivial, trivial, trivial⟩⟩

private theorem peek_subst (σ : Subst Γ Δ) :
    (peek (N := N) (Γ := Γ)).substS σ.lift.lift = peek := by
  refine Assn.ext ?_
  rintro ⟨⟨δ, a⟩, x⟩
  change (peek (Γ := Γ)).sat ((model N).substEnv σ.lift.lift ((δ, a), x)) = _
  rw [Model.substEnv_lift, Model.substEnv_lift]
  rfl

theorem sample_subst (σ : Subst Γ Δ) :
    (sample (N := N) v).subst σ = sample (v.subst σ) := by
  simp only [sample, RTm.subst, peek_subst, Tm.subst, Subst.lift, Tm.wk, Tm.ren, Tm.up_pure]
  rfl

theorem post_subst (σ : Subst Γ Δ) :
    (post (N := N) v).substS σ.lift.lift = post (v.subst σ) := by
  refine Assn.ext ?_
  rintro ⟨⟨δ, a⟩, x⟩
  change (post v).sat ((model N).substEnv σ.lift.lift ((δ, a), x)) = _
  rw [Model.substEnv_lift, Model.substEnv_lift]
  ext w
  rw [post_iff, post_iff, Model.val_subst]

theorem unique_post : NoChoice (post (N := N) v) :=
  ⟨fun _ _ _ _ _ a b => a.2.trans b.2.symm, fun _ _ _ _ _ _ _ _ _ _ a b => a.1.trans b.1.symm⟩

theorem last_subst (σ : Subst Γ Δ) {l : sig.LTy} {L : LTyR (model N) Γ l}
    {F : Assn (model N) Γ} {r : RTm (model N) (result :: Γ) l .reg} {ε ε' : Fx}
    (hl : WithProducers (.reg .part L (.slet (.lam r) (sample v)) (Assn.emp.star F) ε))
    (hr : WithProducers (.reg .part L (statement .emp (post v) r) (Assn.emp.star F) ε')) :
    Step (specs N) (HeapTypicality.effects N) (Der (specs N) (HeapTypicality.effects N)) .replace
      (subst (heapSubst N)
        (.eqReg L (.slet (.lam r) (sample v)) (statement .emp (post v) r) (Assn.emp.star F)) σ) := by
  have el := producer_subst hl σ
  have er := producer_subst hr σ
  simp only [subst, ctx, statement, RTm.subst, csubst, sample_subst, post_subst, subst_skip,
    subst_ren_wk_lift] at el er ⊢
  exact .replace (r.subst σ.lift) (sample_total (v.subst σ)) trivial
    (fun _ _ a _ b => a.trans b.symm) (unique_post (v.subst σ)) (fun x => ⟨x, rfl⟩) el er

theorem replacement :
    Der (specs N) (HeapTypicality.effects N) (equation v) := by
  have h := sample_total (N := N) v
  let L : LTyR (model N) Γ (.arr result) := .arr result .top .one
  let r : RTm (model N) (result :: Γ) (.arr result) .reg := .app .stoup (.var .z)
  have label : Der (specs N) (HeapTypicality.effects N)
      (.lab .part L (.lam r) (.arr result (freshExit (post v)) .one)) :=
    Der.lam (𝓔 := HeapTypicality.effects N) (ε := Fx.one)
      (.conseq (.app .stoup _ (Fx.one_le _)) (fun _ _ _ => trivial))
  have hl := Der.sletReg label (.forgetReg h)
  have hr : Der (specs N) (HeapTypicality.effects N)
      (.reg .part L (statement .emp (post v) r)
        (.star .emp .emp) (Fx.detNb.both (Fx.detNb.both (Fx.none.both Fx.one)))) := by
    refine Der.exhale (𝓔 := HeapTypicality.effects N) (ε := Fx.detNb.both (Fx.none.both Fx.one)) .unit ?_ ?_
    · rintro γ w w₁ p₁ w₂ p₂ a b h₁ h₂ rfl rfl
      exact ⟨Subsingleton.elim a b, (join_func (join_emp _) h₁).trans (join_func h₂ (join_emp _))⟩
    · refine Der.new (𝓔 := HeapTypicality.effects N) (ε := Fx.none.both Fx.one) (Der.inhale (𝓔 := HeapTypicality.effects N) (ε := Fx.one) ?_)
      exact .conseq (.app .stoup _ (Fx.one_le _)) (fun _ _ _ => trivial)
  rw [← SSA.Std.star_emp (.emp (I := model N) (Γ := Γ))] at hl
  have eq := Der.replace r h trivial (fun _ _ a _ b => a.trans b.symm) (unique_post v) (fun x => ⟨x, rfl⟩) hl hr
  rwa [SSA.Std.star_emp] at eq

theorem replacement_subst (σ : Subst Γ Δ) :
    Der (specs N) (HeapTypicality.effects N) (subst (heapSubst N) (equation v) σ) := by
  have h := replacement (N := N) (v.subst σ)
  simp only [subst, equation, statement, RTm.subst, csubst, sample_subst, post_subst,
    subst_skip, subst_ren_wk_lift] at h ⊢
  exact h

theorem replacement_wk (A : sig.Ty) :
    Der (specs N) (HeapTypicality.effects N) (wk A (equation v)) := by
  have h := replacement_subst (N := N) v (Subst.ofRen (Ren.wk (A := A)))
  simpa only [wk, subst, ctx, equation, ← wk_eq_subst, LTyR.substS_ofRen, Assn.substS_ofRen, ← LTyR.wk_eq_ren, ← Assn.wk_eq_ren] using h

end SSA.BasePreservation.Observation.Proofs
