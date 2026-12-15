module

public import Silmaril.SSA.Krishnaswami.Ref.Spawn.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Spawn.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

attribute [local instance] instNominalPUnit

theorem Sched.proof_smul_iterS (𝒮 : M.Sched) (π : FinPerm 𝔸)
    {c c' : X → Tree S.R ((Y ⊕ X) × Th 𝔸 S)} (h : ∀ x, π • c x = c' (π • x))
    (p : X × Th 𝔸 S) : π • 𝒮.iterS c p = 𝒮.iterS c' (π • p) := by
  have e : (fun x => π • c (π⁻¹ • x)) = c' := funext fun x => by rw [h, smul_inv_smul]
  unfold Sched.iterS
  refine Tree.smul_dagger π (fun p => ?_) p
  rw [Tree.smul_bind, 𝒮.smul_seqS, Tree.smul_ret, e]
  congr 1
  funext q
  show π • turn (π⁻¹ • q) = turn q
  rw [smul_turn, smul_inv_smul]

theorem proof_supp_subset_of_supports_ret {D : Finset 𝔸} {x : X}
    (h : Supports (↑D : Set 𝔸) (Tree.ret x : Tree S.R X)) : supp x ⊆ D :=
  supp_subset fun π hπ => Tree.ret_inj ((Tree.smul_ret π x).symm.trans (h π hπ))

omit [Nominal 𝔸 X] in
theorem proof_spawnPost_mono {I : Set W} {Q Q' : Finset 𝔸 → Set (X × W)} (h : ∀ D, Q D ⊆ Q' D)
    (D : Finset 𝔸) : spawnPost M I Q D ⊆ spawnPost M I Q' D := by
  rintro p ⟨h₁, h₂, hj, hm, hs⟩
  exact ⟨h₁, h₂, hj, h D hm, hs⟩

end Machine

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S}

attribute [local instance] Machine.instNominalPUnit

namespace STm

theorem proof_den_smul (π : FinPerm 𝔸) : {Γ : Ctx S} → {l : S.LTy} → (s : STm I Γ l) →
    (γ : I.env Γ) → π • s.den γ = s.den (π • γ)
  | _, _, .lift r, γ => by
      simp only [den]
      rw [Machine.Sched.smul_lift]
      exact congrArg _ (RTm.den_smul π r γ)
  | _, _, .spawn e s, γ => by
      simp only [den]
      rw [Machine.Sched.smul_seqS, Machine.Sched.smul_spawnR, Machine.Sched.smul_close,
        proof_den_smul π e γ]
      congr 1
      funext _
      exact proof_den_smul π s γ
  | _, _, .seq s₁ s₂, γ => by
      simp only [den]
      rw [Machine.Sched.smul_seqS, proof_den_smul π s₁ γ]
      congr 1
      funext a
      have := proof_den_smul π s₂ (γ, π⁻¹ • a)
      rw [this]
      show s₂.den (π • γ, π • π⁻¹ • a) = _
      rw [smul_inv_smul]
  | _, _, .par s₁ s₂ s, γ => by
      simp only [den]
      rw [Machine.Sched.smul_seqS, Machine.Sched.smul_joinP, proof_den_smul π s₁ γ, proof_den_smul π s₂ γ]
      congr 1
      funext p
      have := proof_den_smul π s ((γ, (π⁻¹ • p).1), (π⁻¹ • p).2)
      rw [this]
      show s.den ((π • γ, π • (π⁻¹ • p).1), π • (π⁻¹ • p).2) = _
      have e : π • π⁻¹ • p = p := smul_inv_smul π p
      rw [show π • (π⁻¹ • p).1 = p.1 from congrArg Prod.fst e,
        show π • (π⁻¹ • p).2 = p.2 from congrArg Prod.snd e]
  | _, _, .case v s₁ s₂, γ => by
      simp only [den]
      rw [I.val_smul]
      cases h : I.val v γ with
      | inl a => exact proof_den_smul π s₁ (γ, a)
      | inr b => exact proof_den_smul π s₂ (γ, b)
  | _, _, .iter v s, γ => by
      simp only [den]
      rw [Machine.Sched.proof_smul_iterS I.sch π (c' := fun a => s.den (π • γ, a))
        (fun a => proof_den_smul π s (γ, a))]
      congr 1
      show (π • I.val v γ, π • Tree.fs 𝔸 (Tree.ret PUnit.unit)) = _
      rw [Tree.smul_fs, Tree.smul_ret, I.val_smul]

theorem proof_supports_den {l : S.LTy} (s : STm I Γ l) (γ : I.env Γ) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (s.den γ) := fun π hπ => by
  rw [proof_den_smul, smul_eq_of_fixes_supp hπ]

theorem proof_funSupports_den {l : S.LTy} {A : S.Ty} (s : STm I (A :: Γ) l) (γ : I.env Γ) :
    FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) fun a : I.ty A => s.den (γ, a) :=
  fun π hπ a => by
    show π • s.den (γ, a) = s.den (γ, π • a)
    rw [proof_den_smul]
    show s.den (π • γ, π • a) = _
    rw [smul_eq_of_fixes_supp hπ]

theorem proof_funSupports_den₂ {l : S.LTy} {A B : S.Ty} (s : STm I (B :: A :: Γ) l) (γ : I.env Γ) :
    FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) fun p : I.ty A × I.ty B =>
      s.den ((γ, p.1), p.2) :=
  fun π hπ p => by
    show π • s.den ((γ, p.1), p.2) = s.den ((γ, (π • p).1), (π • p).2)
    rw [proof_den_smul]
    show s.den ((π • γ, π • p.1), π • p.2) = _
    rw [smul_eq_of_fixes_supp hπ]
    rfl

end STm

section Rules

variable {l : S.LTy} {L : LTyR I Γ l}

theorem ValidS.proof_lift (hW1 : NomSepAlg.W1 𝔸 W) {m : Mode} {ε : Fx} {r : RTm I Γ l .reg}
    {P : Assn I Γ} (h : ValidReg m L r P ε) (hr : r.Thr) : ValidS L (.lift r) P :=
  fun γ _ hh _ hD =>
    Machine.Safe.lift ((h γ).triple.safe hW1 (I.tAct_persAct hW1) (hr γ) (L.supports_post γ)
      (supports_mono hD (r.supports_den γ)) hD hh)

theorem ValidS.proof_spawn {P F : Assn I Γ} {φ : Fx} {e : STm I Γ (.arr .unit)} {s : STm I Γ l}
    (he : ValidS (.arr .unit .emp φ) e P) (hs : ValidS L s F) :
    ValidS L (.spawn e s) (P.star F) := by
  rintro γ k ⟨h, f, hh, hf, hj⟩ D hD
  have ht : I.M.Safe {emp} D (Machine.Sched.close (e.den γ)) h (Machine.thPost 𝔸 W) :=
    ((he γ h hh D hD).close monotone_const).conseq fun _ _ hq => hq
  have hsp : I.M.Safe {emp} D (Machine.Sched.spawnR 𝔸 (Machine.Sched.close (e.den γ))) k
      (Machine.spawnPost I.M {emp} fun _ => {p : PUnit × W | p.2 = f}) := by
    refine ((Machine.Safe.spawn ht).frame hj).conseq fun D => ?_
    rintro ⟨⟨u, t⟩, k'⟩ ⟨h₀, hj₀, h₁, h₂, hj₁, he₁, hsafe⟩
    obtain rfl : h₁ = emp := he₁
    obtain rfl : h₂ = h₀ := join_func (join_comm (join_emp h₂)) hj₁
    exact ⟨f, h₂, join_comm hj₀, rfl, hsafe⟩
  have hk : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) fun _ : PUnit => s.den γ :=
    fun π hπ _ => s.proof_supports_den γ π hπ
  refine Machine.Safe.seqS I.sch monotone_const hk hD hsp ?_
  rintro D' x h' hDD - rfl
  exact hs γ h' hf D' (hD.trans hDD)

theorem ValidS.proof_seq {A : S.Ty} {Q : Assn I (A :: Γ)} {P : Assn I Γ} {φ : Fx}
    {s₁ : STm I Γ (.arr A)}
    {s₂ : STm I (A :: Γ) l} (h₁ : ValidS (.arr A Q φ) s₁ P) (h₂ : ValidS L.wk s₂ Q) :
    ValidS L (.seq s₁ s₂) P := fun γ h hh D hD => by
  refine Machine.Safe.seqS I.sch monotone_const (s₂.proof_funSupports_den γ) hD (h₁ γ h hh D hD) ?_
  intro D' x h' hDD hx hm
  have hsupp : supp (𝔸 := 𝔸) ((γ, x) : I.env (A :: Γ)) ⊆ D' := by
    rw [supp_cons]
    exact Finset.union_subset (hD.trans hDD) (Machine.proof_supp_subset_of_supports_ret hx)
  have := h₂ (γ, x) h' hm D' hsupp
  rw [LTyR.post_wk] at this
  exact this

theorem ValidS.proof_par {A B : S.Ty} {Q₁ : Assn I (A :: Γ)} {Q₂ : Assn I (B :: Γ)}
    {P₁ P₂ F : Assn I Γ} {s₁ : STm I Γ (.arr A)} {s₂ : STm I Γ (.arr B)}
    {s : STm I (B :: A :: Γ) l} {φ₁ φ₂ : Fx} (h₁ : ValidS (.arr A Q₁ φ₁) s₁ P₁)
    (h₂ : ValidS (.arr B Q₂ φ₂) s₂ P₂)
    (h : ValidS L.wk.wk s ((Q₁.wk.star (Q₂.ren Ren.wk.lift)).star F.wk.wk)) :
    ValidS L (.par s₁ s₂ s) ((P₁.star P₂).star F) := by
  rintro γ k ⟨k₁₂, f, ⟨k₁, k₂, hk₁, hk₂, hj⟩, hf, hjf⟩ D hD
  have hp := (Machine.Safe.joinP I.sch monotone_const monotone_const (h₁ γ k₁ hk₁ D hD)
    (h₂ γ k₂ hk₂ D hD) hj).frameS hf hjf
  refine Machine.Safe.seqS I.sch monotone_const (s.proof_funSupports_den₂ γ) hD hp ?_
  intro D' p h' hDD hp' hm
  have hsupp : supp (𝔸 := 𝔸) (((γ, p.1), p.2) : I.env (B :: A :: Γ)) ⊆ D' := by
    have e : supp (𝔸 := 𝔸) p = supp p.1 ∪ supp p.2 := supp_prod p.1 p.2
    have hp'' := Machine.proof_supp_subset_of_supports_ret hp'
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

theorem ValidS.proof_case {A B : S.Ty} {P : Assn I Γ} {v : Tm S .pure Γ (.sum A B)}
    {s₁ : STm I (A :: Γ) l} {s₂ : STm I (B :: Γ) l}
    (h₁ : ValidS L.wk s₁ (P.wk.and (Assn.inlTop v)))
    (h₂ : ValidS L.wk s₂ (P.wk.and (Assn.inrTop v))) : ValidS L (.case v s₁ s₂) P :=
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

theorem ValidS.proof_iter {A : S.Ty} {J : Assn I (A :: Γ)} {φ : Fx} {v : Tm S .pure Γ A}
    {s : STm I (A :: Γ) (.prod l (.arr A))}
    (h : ValidS (.prod L.wk (.arr A (J.ren Ren.wk.lift) φ)) s J) :
    ValidS L (.iter v s) (J.subst v) := fun γ k hk D hD => by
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
    (s.proof_funSupports_den γ) monotone_const monotone_const (fun D' x h' hD' hx hm => ?_) hD hv
    ⟨k, emp, join_emp k, hk, ?_⟩
  · have hsupp : supp (𝔸 := 𝔸) ((γ, x) : I.env (A :: Γ)) ⊆ D' := by
      rw [supp_cons]
      exact Finset.union_subset hD' (Machine.proof_supp_subset_of_supports_ret hx)
    have := h (γ, x) h' hm D' hsupp
    rw [hpost] at this
    exact this
  · show I.M.Safe {emp} D (Tree.fs 𝔸 (Tree.ret PUnit.unit)).1 emp (Machine.thPost 𝔸 W)
    rw [Machine.fs_ret_val]
    exact Machine.safe_ret_unit _ D

theorem ValidS.proof_conseq {P P' : Assn I Γ} {s : STm I Γ l} (h : ValidS L s P)
    (hP : P'.Entails P) : ValidS L s P' := fun γ k hk => h γ k (hP γ hk)

theorem ValidS.proof_narrow {L' : LTyR I Γ l} {P : Assn I Γ} {s : STm I Γ l} (h : ValidS L s P)
    (hL : L'.Sub L) : ValidS L' s P := fun γ k hk D hD =>
  (h γ k hk D hD).conseq (Machine.proof_spawnPost_mono fun _ q hq => hL.1 γ q.1 hq)

theorem ValidS.proof_frame {P : Assn I Γ} {s : STm I Γ l} (h : ValidS L s P) (F : Assn I Γ) :
    ValidS (L.star F) s (P.star F) := by
  rintro γ k ⟨k₁, f, hk₁, hf, hj⟩ D hD
  have := (h γ k₁ hk₁ D hD).frameS hf hj
  rw [LTyR.post_star]
  exact this

theorem ValidS.proof_or {P P' : Assn I Γ} {s : STm I Γ l} (h : ValidS L s P) (h' : ValidS L s P') :
    ValidS L s (P.or P') := fun γ k hk => hk.elim (h γ k) (h' γ k)

theorem ValidS.proof_bot {s : STm I Γ l} : ValidS L s .bot := fun _ _ hk => hk.elim

end Rules

theorem DerS.proof_sound {Sg : Specs I} {𝓔 : EffAlg I} (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hAx : ∀ {Γ : Ctx S} {l : S.LTy} (L : LTyR I Γ l) (r r' : RTm I Γ l .reg) (P : Assn I Γ),
      Sg.ax L r r' P → EqReg L r r' P)
    {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {s : STm I Γ l} {P : Assn I Γ}
    (h : DerS Sg 𝓔 L s P) : ValidS L s P := by
  induction h with
  | lift d hr => exact ValidS.proof_lift hW1 (Der.sound hE hI hW1 hW2 hSg hAx d) hr
  | spawn _ _ ih ih' => exact ValidS.proof_spawn ih ih'
  | seq _ _ ih ih' => exact ValidS.proof_seq ih ih'
  | par _ _ _ ih₁ ih₂ ih => exact ValidS.proof_par ih₁ ih₂ ih
  | case _ _ ih ih' => exact ValidS.proof_case ih ih'
  | iter _ ih => exact ValidS.proof_iter ih
  | conseq _ hP ih => exact ih.proof_conseq hP
  | narrow _ hL ih => exact ih.proof_narrow hL.sound
  | frame _ F ih => exact ih.proof_frame F
  | or _ _ ih ih' => exact ih.proof_or ih'
  | bot => exact ValidS.proof_bot

end Ref

end SSA
