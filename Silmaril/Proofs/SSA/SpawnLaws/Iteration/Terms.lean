module

public import Silmaril.SSA.SpawnLaws.Iteration.Defs
import Silmaril.Proofs.SSA.SpawnLaws.Iteration.Shared
import Silmaril.Proofs.SSA.SpawnLaws.Iteration.Regions

public section

namespace Silmaril.SSA.SpawnLaws.Proofs

open _root_.SSA Nom Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {T : S.CTy}

open SepAlg
attribute [local instance] Machine.instNominalPUnit
variable {L : LTyR I Γ l} {Iₛ : Set W}

theorem share {r : STm I Γ l} {P : Assn I Γ} (safe : ValidS L r P) : Shared Iₛ L r P := by
  intro γ h hh D hd
  refine (safe_share (safe γ h hh D hd)).conseq ?_
  rintro _ _ ⟨a, b, j, post, child⟩
  exact ⟨a, b, j, post, safe_share child⟩

theorem below_safe {r s : STm I Γ l} {P : Assn I Γ} (hr : Below r s)
    (safe : Shared Iₛ L s P) : Shared Iₛ L r P := by
  intro γ h hh D hd
  exact Machine.Sched.RLe.safe monotone_const (supports_mono hd (r.supports_den γ))
    (hr γ) (safe γ h hh D hd)

theorem below_spawn {e e' : STm I Γ (.arr .unit)} {r r' : STm I Γ l}
    (he : Below e e') (hr : Below r r') : Below (.spawn e r) (.spawn e' r') := by
  intro γ
  have fs (t : STm I Γ (.arr .unit)) : Tree.FinSupp 𝔸 (Machine.Sched.close (t.den γ)) :=
    ⟨supp γ, fun π hπ => by rw [Machine.Sched.smul_close, t.supports_den γ π hπ]⟩
  exact (Machine.Sched.RLe.spawnR (fs e) (fs e') (Machine.Sched.RLe.close (he γ))).seqS
    fun _ => hr γ

theorem below_case {A B : S.Ty} (v : Tm S .pure Γ (.sum A B))
    {a a' : STm I (A :: Γ) l} {b b' : STm I (B :: Γ) l}
    (ha : Below a a') (hb : Below b b') : Below (.case v a b) (.case v a' b') := by
  intro γ
  simp only [STm.den]
  cases I.val v γ with
  | inl x => exact ha (γ, x)
  | inr y => exact hb (γ, y)

-- Adapted from Neel Krishnaswami, lean/SSA/Ref/Spawn.lean. The shared
-- predicate is common to all premises and is preserved at every step.
theorem shared_spawn {P F : Assn I Γ} {φ : Fx} {e : STm I Γ (.arr .unit)} {s : STm I Γ l}
    (he : Shared Iₛ (.arr .unit .emp φ) e P) (hs : Shared Iₛ L s F) :
    Shared Iₛ L (.spawn e s) (P.star F) := by
  rintro γ k ⟨h, f, hh, hf, hj⟩ D hD
  have ht : I.M.Safe Iₛ D (Machine.Sched.close (e.den γ)) h (Machine.thPost 𝔸 W) :=
    ((he γ h hh D hD).close monotone_const).conseq fun _ _ hq => hq
  have hsp : I.M.Safe Iₛ D (Machine.Sched.spawnR 𝔸 (Machine.Sched.close (e.den γ))) k
      (Machine.spawnPost I.M Iₛ fun _ => {p : PUnit × W | p.2 = f}) := by
    refine ((Machine.Safe.spawn ht).frame hj).conseq fun D => ?_
    rintro ⟨⟨u, t⟩, k'⟩ ⟨h₀, hj₀, h₁, h₂, hj₁, he₁, hsafe⟩
    obtain rfl : h₁ = emp := he₁
    obtain rfl : h₂ = h₀ := join_func (join_comm (join_emp h₂)) hj₁
    exact ⟨f, h₂, join_comm hj₀, rfl, hsafe⟩
  have hk : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) fun _ : PUnit => s.den γ :=
    fun π hπ _ => s.supports_den γ π hπ
  refine Machine.Safe.seqS I.sch monotone_const hk hD hsp ?_
  rintro D' x h' hDD - rfl
  exact hs γ h' hf D' (hD.trans hDD)

theorem shared_seq {A : S.Ty} {Q : Assn I (A :: Γ)} {P : Assn I Γ} {φ : Fx}
    {s₁ : STm I Γ (.arr A)}
    {s₂ : STm I (A :: Γ) l} (h₁ : Shared Iₛ (.arr A Q φ) s₁ P) (h₂ : Shared Iₛ L.wk s₂ Q) :
    Shared Iₛ L (.seq s₁ s₂) P := fun γ h hh D hD => by
  refine Machine.Safe.seqS I.sch monotone_const (s₂.funSupports_den γ) hD (h₁ γ h hh D hD) ?_
  intro D' x h' hDD hx hm
  have hsupp : supp (𝔸 := 𝔸) ((γ, x) : I.env (A :: Γ)) ⊆ D' := by
    rw [supp_cons]
    exact Finset.union_subset (hD.trans hDD) (Machine.supp_subset_of_supports_ret hx)
  have := h₂ (γ, x) h' hm D' hsupp
  rw [LTyR.post_wk] at this
  exact this

theorem shared_par {A B : S.Ty} {Q₁ : Assn I (A :: Γ)} {Q₂ : Assn I (B :: Γ)}
    {P₁ P₂ F : Assn I Γ} {s₁ : STm I Γ (.arr A)} {s₂ : STm I Γ (.arr B)}
    {s : STm I (B :: A :: Γ) l} {φ₁ φ₂ : Fx} (h₁ : Shared Iₛ (.arr A Q₁ φ₁) s₁ P₁)
    (h₂ : Shared Iₛ (.arr B Q₂ φ₂) s₂ P₂)
    (h : Shared Iₛ L.wk.wk s ((Q₁.wk.star (Q₂.ren Ren.wk.lift)).star F.wk.wk)) :
    Shared Iₛ L (.par s₁ s₂ s) ((P₁.star P₂).star F) := by
  rintro γ k ⟨k₁₂, f, ⟨k₁, k₂, hk₁, hk₂, hj⟩, hf, hjf⟩ D hD
  have hp := (Machine.Safe.joinP I.sch monotone_const monotone_const (h₁ γ k₁ hk₁ D hD)
    (h₂ γ k₂ hk₂ D hD) hj).frameS hf hjf
  refine Machine.Safe.seqS I.sch monotone_const (s.funSupports_den₂ γ) hD hp ?_
  intro D' p h' hDD hp' hm
  have hsupp : supp (𝔸 := 𝔸) (((γ, p.1), p.2) : I.env (B :: A :: Γ)) ⊆ D' := by
    have e : supp (𝔸 := 𝔸) p = supp p.1 ∪ supp p.2 := supp_prod p.1 p.2
    have hp'' := Machine.supp_subset_of_supports_ret hp'
    rw [e] at hp''
    have e' : supp (𝔸 := 𝔸) (((γ, p.1), p.2) : I.env (B :: A :: Γ)) =
        (supp γ ∪ supp p.1) ∪ supp p.2 :=
      (supp_cons (Γ := A :: Γ) ((γ, p.1) : I.env (A :: Γ)) p.2).trans
        (congrArg (· ∪ supp p.2) (supp_cons γ p.1))
    rw [e']
    exact Finset.union_subset (Finset.union_subset (hD.trans hDD)
      (Finset.subset_union_left.trans hp'')) (Finset.subset_union_right.trans hp'')
  have := h ((γ, p.1), p.2) h' (par_post_sub γ p hm) D' hsupp
  rw [LTyR.post_wk, LTyR.post_wk] at this
  exact this

theorem shared_case {A B : S.Ty} {P : Assn I Γ} {v : Tm S .pure Γ (.sum A B)}
    {s₁ : STm I (A :: Γ) l} {s₂ : STm I (B :: Γ) l}
    (h₁ : Shared Iₛ L.wk s₁ (P.wk.and (Assn.inlTop v)))
    (h₂ : Shared Iₛ L.wk s₂ (P.wk.and (Assn.inrTop v))) : Shared Iₛ L (.case v s₁ s₂) P :=
  fun γ h hh D hD => by
    have hs := supp_val v γ
    simp only [STm.den]
    cases hv : I.val v γ with
    | inl a =>
      have e1 : supp (𝔸 := 𝔸) a ⊆ supp γ := by
        rw [hv] at hs
        have e2 : supp (𝔸 := 𝔸) (Sum.inl a : I.ty (.sum A B)) = supp a := supp_inl a
        rwa [e2] at hs
      have := h₁ (γ, a) h ⟨hh, hv⟩ D (by
        rw [supp_cons]
        exact Finset.union_subset hD (e1.trans hD))
      rw [LTyR.post_wk] at this
      exact this
    | inr b =>
      have e1 : supp (𝔸 := 𝔸) b ⊆ supp γ := by
        rw [hv] at hs
        have e2 : supp (𝔸 := 𝔸) (Sum.inr b : I.ty (.sum A B)) = supp b := supp_inr b
        rwa [e2] at hs
      have := h₂ (γ, b) h ⟨hh, hv⟩ D (by
        rw [supp_cons]
        exact Finset.union_subset hD (e1.trans hD))
      rw [LTyR.post_wk] at this
      exact this

theorem shared_iter {A : S.Ty} {J : Assn I (A :: Γ)} {φ : Fx} {v : Tm S .pure Γ A}
    {s : STm I (A :: Γ) (.prod l (.arr A))}
    (h : Shared Iₛ (.prod L.wk (.arr A (J.ren Ren.wk.lift) φ)) s J) :
    Shared Iₛ L (.iter v s) (J.subst v) := fun γ k hk D hD => by
  have hpost : ∀ x : I.ty A,
      (LTyR.prod (L.wk (A := A)) (.arr A (J.ren Ren.wk.lift) φ)).post (γ, x) =
        sumPost (L.post γ) ((LTyR.arr A J φ).post γ) := fun x => by
    rw [LTyR.post_prod, LTyR.post_wk]
    congr 1
    ext q
    show q.2 ∈ J.sat (I.renEnv Ren.wk.lift (((γ, x), q.1) : I.env (A :: A :: Γ))) ↔ _
    rw [I.renEnv_lift, I.renEnv_wk]
    rfl
  have hv : Supports (↑D : Set 𝔸) (Tree.ret (I.val v γ, Tree.fs 𝔸 (Tree.ret PUnit.unit)) :
      I.T (I.ty A × I.Th)) := fun π hπ => by
    rw [Tree.smul_ret]
    show Tree.ret (π • I.val v γ, π • Tree.fs 𝔸 (Tree.ret PUnit.unit)) = _
    rw [Tree.smul_fs, Tree.smul_ret,
      smul_eq_of_fixes_supp fun a ha => hπ a (Finset.mem_coe.2 (hD (supp_val v γ ha)))]
  refine Machine.Safe.iterS I.sch (Q := fun _ => L.post γ) (J := fun _ => (LTyR.arr A J φ).post γ)
    (s.funSupports_den γ) monotone_const monotone_const (fun D' x h' hD' hx hm => ?_) hD hv
    ⟨k, emp, join_emp k, hk, ?_⟩
  · have hsupp : supp (𝔸 := 𝔸) ((γ, x) : I.env (A :: Γ)) ⊆ D' := by
      rw [supp_cons]
      exact Finset.union_subset hD' (Machine.supp_subset_of_supports_ret hx)
    have := h (γ, x) h' hm D' hsupp
    rw [hpost] at this
    exact this
  · show I.M.Safe Iₛ D (Tree.fs 𝔸 (Tree.ret PUnit.unit)).1 emp (Machine.thPost 𝔸 W)
    rw [Machine.fs_ret_val]
    exact Machine.safe_ret_unit _ D

end Silmaril.SSA.SpawnLaws.Proofs
