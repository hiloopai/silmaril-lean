module

public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolUnif2.Thms
public import Silmaril.SSA.KrishnaswamiErasure.Thread.PoolLeRLoop.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolUnifR.lean
   Revision 9daa368d952fdf2143a269b7e345d5d424755cbb. See docs/ssa/ssa-v2/krishnaswami-pool-contexts.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

section CutBot

variable {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 Y] in
theorem proof_stuck_botCut {E : Env 𝔸 W Fml Y} (n : ℕ) {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸}
    {a : A} {p : Part 𝔸 W Fml} {o : Option Fml} {q q' : E.Q}
    (hs : StuckAt M sem E D (Cfg.one T t (Tree.cutOff c (fun _ => ⊥) n a) p o) q q') :
    StuckAt M sem E D (Cfg.one T t (Tree.dagger c a) p o) q q' := by
  obtain ⟨D', σ', hr, hne, hdead⟩ := hs
  obtain ⟨τ', hreach, h1⟩ := botCut_reach (c := c) hr (Cfg.one T t (Tree.dagger c a) p o)
    ⟨rfl, rfl, MRel.single t ⟨⟨Tree.ret (Sum.inr a), n,
      (Tree.ret_bind (Sum.inr a) (Sum.elim Tree.ret (Tree.cutOff c (fun _ => ⊥) n))).symm,
      (Tree.ret_bind (Sum.inr a) (Sum.elim Tree.ret (Tree.dagger c))).symm⟩, rfl⟩, MRel.empty, rfl⟩
  have h1' : PRel (BotCut c) Eq σ' τ' := h1
  have hflip : PRel (fun v u => BotCut c u v) Eq τ' σ' :=
    { tbl := h1'.tbl.symm
      rest := h1'.rest.symm
      pool := fun b => by
        rcases h1'.pool b with ⟨e, e'⟩ | ⟨x, y, ex, ey, hR, hp⟩
        · exact Or.inl ⟨e', e⟩
        · exact Or.inr ⟨y, x, ey, ex, hR, hp.symm⟩
      out := fun b => by
        rcases h1'.out b with ⟨e, e'⟩ | ⟨x, y, ex, ey, hx, hp⟩
        · exact Or.inl ⟨e', e⟩
        · exact Or.inr ⟨y, x, ey, ex, hx.symm, hp.symm⟩
      tok := h1'.tok.symm }
  refine ⟨D', τ', hreach, ?_, dead_rel hflip ?_ hdead⟩
  · rw [h1'.pool.dom_eq]
    exact hne
  · intro s v u p₁ hv hu
    obtain ⟨v', hv', hR⟩ := h1'.thr hu
    obtain rfl : v = v' := (Prod.mk.inj (Option.some.inj (hv.symm.trans hv'))).1
    have hub : u ≠ ⊥ := fun e => hdead.1 ⟨s, p₁, e ▸ hu⟩
    cases head_botCut hR hub with
    | ret h => exact .ret h.symm
    | node h => exact .node fun r => h r

end CutBot

variable {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

private theorem huniv {X : Type u} [Nominal 𝔸 X] {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {D : Finset 𝔸} {t : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : M.SafeDRev sem Q (fun _ => ∅) D t p) :
    M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D t p :=
  h.conseq (fun _ _ _ => trivial) (fun _ => subset_rfl)

private theorem hvalid {X : Type u} [Nominal 𝔸 X] {D : Finset 𝔸}
    {t : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D t p) :
    ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D t p :=
  h.validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)

theorem LeRet.proof_rounds_unif (H : UnifHypRev M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    LeRet M sem D (Tree.bind (Tree.rounds c n a) (Tree.rmap τ)) (Tree.rounds c' n (τ a)) p := by
  induction n generalizing D a p with
  | zero =>
    have e : Tree.bind (Tree.rounds c 0 a) (Tree.rmap τ) =
        (Tree.rounds c' 0 (τ a) : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) := Tree.ret_bind _ _
    rw [e]
    exact LeR.refl (hvalid (Machine.safeD_retRev
      (Machine.supports_ret_inr.2 (supports_ret_image H.hτs hsd ha)) trivial))
  | succ n ih =>
    have hd' := funSupports_round (funSupports_rounds H.hcs' n)
    have hk₁ : FunSupports (↑sd : Set 𝔸) (Sum.elim (fun y : Y => (Tree.ret (Sum.inl y) :
        Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))) fun a₁ => Tree.bind (Tree.rounds c n a₁)
          (Tree.rmap τ)) :=
      funSupports_round' (Y := Y) (k := fun a₁ : A => Tree.bind (Tree.rounds c n a₁) (Tree.rmap τ))
        (by simpa using (funSupports_rounds H.hcs n).bind (funSupports_rmap (Y := Y) H.hτs))
    have hk₂ : FunSupports (↑sd : Set 𝔸) (Sum.elim (fun y : Y => (Tree.ret (Sum.inl y) :
        Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))) fun a₁ => Tree.rounds c' n (τ a₁)) :=
      funSupports_round' (Y := Y) (k := fun a₁ : A => Tree.rounds c' n (τ a₁))
        fun π hπ a₁ => by rw [funSupports_rounds H.hcs' n π hπ, H.hτs π hπ]
    -- the other rounds
    have h1 : LeRet M sem D
        (Tree.bind (c a) (Sum.elim (fun y => Tree.ret (Sum.inl y)) fun a₁ =>
          Tree.bind (Tree.rounds c n a₁) (Tree.rmap τ)))
        (Tree.bind (c a) (Sum.elim (fun y => Tree.ret (Sum.inl y)) fun a₁ =>
          Tree.rounds c' n (τ a₁))) p := by
      refine LeR.bind_right H.hW H.hM H.hE H.hI H.hsem
        (Q := fun D => sumPost Set.univ (J D)) (fun D₁ D₂ h e he => ?_)
        (fun _ _ _ => subset_rfl) hk₁ hk₂ hsd (H.hc D a p hsd ha hm) fun D' z p' hD hz hzm => ?_
      · obtain ⟨x, p'⟩ := e
        cases x with
        | inl y => exact trivial
        | inr a' => exact H.hJ D₁ D₂ h he
      · cases z with
        | inl y =>
          exact LeR.refl (hvalid (Machine.safeD_retRev
            (Machine.supports_ret_inl.2 (Machine.supports_ret_inl.1 hz)) trivial))
        | inr a' => exact ih (hsd.trans hD) (Machine.supports_ret_inr.1 hz) hzm
    -- the first round
    have hk : ∀ D' (x : Y ⊕ A') p', D ⊆ D' →
        Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) →
        (x, p') ∈ sumPost Set.univ (J' D') →
        M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D'
          (Sum.elim (fun y => Tree.ret (Sum.inl y)) (Tree.rounds c' n) x) p' := by
      intro D' x p' hD hx hxm
      cases x with
      | inl y => exact Machine.safeD_retRev hx trivial
      | inr a' =>
        exact huniv (safeD_roundsRev H.hcs' H.hc' n (hsd.trans hD)
          (Machine.supports_ret_inr.1 hx) hxm)
    have h2 : LeRet M sem D
        (Tree.bind (Tree.bind (c a) (Tree.rmap τ))
          (Sum.elim (fun y => Tree.ret (Sum.inl y)) (Tree.rounds c' n)))
        (Tree.bind (c' (τ a)) (Sum.elim (fun y => Tree.ret (Sum.inl y)) (Tree.rounds c' n))) p :=
      LeRet.bind_left H.hW H.hM H.hE H.hI H.hsem hd' hsd (hle D a p hsd ha hm)
        (hvalid (Machine.SafeDRev.bind hd' hsd (H.safe_rmap hsd (H.hc D a p hsd ha hm)) hk))
        (hvalid (Machine.SafeDRev.bind hd' hsd
          (H.hc' D (τ a) p hsd (supports_ret_image H.hτs hsd ha) (H.hτJ D a p hm)) hk))
    rw [Tree.rounds_succ_rmap]
    rw [Tree.rmap_bind] at h2
    exact h1.trans h2

theorem LeRet.proof_rounds_unif' (H : UnifHypRev M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRet M sem D (c' (τ a)) (Tree.bind (c a) (Tree.rmap τ)) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    LeRet M sem D (Tree.rounds c' n (τ a)) (Tree.bind (Tree.rounds c n a) (Tree.rmap τ)) p := by
  induction n generalizing D a p with
  | zero =>
    have e : Tree.bind (Tree.rounds c 0 a) (Tree.rmap τ) =
        (Tree.rounds c' 0 (τ a) : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) := Tree.ret_bind _ _
    rw [e]
    exact LeR.refl (hvalid (Machine.safeD_retRev
      (Machine.supports_ret_inr.2 (supports_ret_image H.hτs hsd ha)) trivial))
  | succ n ih =>
    have hd' := funSupports_round (funSupports_rounds H.hcs' n)
    have hk₁ : FunSupports (↑sd : Set 𝔸) (Sum.elim (fun y : Y => (Tree.ret (Sum.inl y) :
        Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))) fun a₁ => Tree.bind (Tree.rounds c n a₁)
          (Tree.rmap τ)) :=
      funSupports_round' (Y := Y) (k := fun a₁ : A => Tree.bind (Tree.rounds c n a₁) (Tree.rmap τ))
        (by simpa using (funSupports_rounds H.hcs n).bind (funSupports_rmap (Y := Y) H.hτs))
    have hk₂ : FunSupports (↑sd : Set 𝔸) (Sum.elim (fun y : Y => (Tree.ret (Sum.inl y) :
        Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))) fun a₁ => Tree.rounds c' n (τ a₁)) :=
      funSupports_round' (Y := Y) (k := fun a₁ : A => Tree.rounds c' n (τ a₁))
        fun π hπ a₁ => by rw [funSupports_rounds H.hcs' n π hπ, H.hτs π hπ]
    -- the other rounds
    have h1 : LeRet M sem D
        (Tree.bind (c a) (Sum.elim (fun y => Tree.ret (Sum.inl y)) fun a₁ =>
          Tree.rounds c' n (τ a₁)))
        (Tree.bind (c a) (Sum.elim (fun y => Tree.ret (Sum.inl y)) fun a₁ =>
          Tree.bind (Tree.rounds c n a₁) (Tree.rmap τ))) p := by
      refine LeR.bind_right H.hW H.hM H.hE H.hI H.hsem
        (Q := fun D => sumPost Set.univ (J D)) (fun D₁ D₂ h e he => ?_)
        (fun _ _ _ => subset_rfl) hk₂ hk₁ hsd (H.hc D a p hsd ha hm) fun D' z p' hD hz hzm => ?_
      · obtain ⟨x, p'⟩ := e
        cases x with
        | inl y => exact trivial
        | inr a' => exact H.hJ D₁ D₂ h he
      · cases z with
        | inl y =>
          exact LeR.refl (hvalid (Machine.safeD_retRev
            (Machine.supports_ret_inl.2 (Machine.supports_ret_inl.1 hz)) trivial))
        | inr a' => exact ih (hsd.trans hD) (Machine.supports_ret_inr.1 hz) hzm
    -- the first round
    have hk : ∀ D' (x : Y ⊕ A') p', D ⊆ D' →
        Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) →
        (x, p') ∈ sumPost Set.univ (J' D') →
        M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D'
          (Sum.elim (fun y => Tree.ret (Sum.inl y)) (Tree.rounds c' n) x) p' := by
      intro D' x p' hD hx hxm
      cases x with
      | inl y => exact Machine.safeD_retRev hx trivial
      | inr a' =>
        exact huniv (safeD_roundsRev H.hcs' H.hc' n (hsd.trans hD)
          (Machine.supports_ret_inr.1 hx) hxm)
    have h2 : LeRet M sem D
        (Tree.bind (c' (τ a)) (Sum.elim (fun y => Tree.ret (Sum.inl y)) (Tree.rounds c' n)))
        (Tree.bind (Tree.bind (c a) (Tree.rmap τ))
          (Sum.elim (fun y => Tree.ret (Sum.inl y)) (Tree.rounds c' n))) p :=
      LeRet.bind_left H.hW H.hM H.hE H.hI H.hsem hd' hsd (hle D a p hsd ha hm)
        (hvalid (Machine.SafeDRev.bind hd' hsd
          (H.hc' D (τ a) p hsd (supports_ret_image H.hτs hsd ha) (H.hτJ D a p hm)) hk))
        (hvalid (Machine.SafeDRev.bind hd' hsd (H.safe_rmap hsd (H.hc D a p hsd ha hm)) hk))
    rw [Tree.rounds_succ_rmap]
    rw [Tree.rmap_bind] at h2
    exact h2.trans h1

theorem LeRet.proof_unif_cutOff (H : UnifHypRev M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    LeRet M sem D (Tree.cutOff c (fun x => Tree.dagger c' (τ x)) n a) (Tree.dagger c' (τ a)) p := by
  have hres : FunSupports (↑sd : Set 𝔸) (Sum.elim Tree.ret (Tree.dagger c')) := H.hcs'.resume
  have hloop : ∀ D' (x : Y ⊕ A') p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) →
      (x, p') ∈ sumPost Set.univ (J' D') →
      M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D' (Sum.elim Tree.ret (Tree.dagger c') x) p' := by
    intro D' x p' hD hx hxm
    cases x with
    | inl y => exact Machine.safeD_retRev (Machine.supports_ret_inl.1 hx) trivial
    | inr a' =>
      exact Machine.SafeDRev.dagger H.hcs' (Q := fun _ => Set.univ) H.hc' (hsd.trans hD)
        (Machine.supports_ret_inr.1 hx) hxm
  have e : Tree.cutOff c (fun x => Tree.dagger c' (τ x)) n a =
      Tree.bind (Tree.bind (Tree.rounds c n a) (Tree.rmap τ))
        (Sum.elim Tree.ret (Tree.dagger c')) :=
    (Tree.rmap_bind τ (Tree.rounds c n a) Tree.ret (Tree.dagger c')).symm
  rw [e, Tree.dagger_rounds c' n (τ a)]
  exact LeRet.bind_left H.hW H.hM H.hE H.hI H.hsem hres hsd (LeRet.proof_rounds_unif H hle n hsd ha hm)
    (hvalid (Machine.SafeDRev.bind hres hsd (H.safe_rounds_rmap n hsd ha hm) hloop))
    (hvalid (Machine.SafeDRev.bind hres hsd (H.safe_rounds' n hsd ha hm) hloop))

theorem LeRet.proof_unif_cutBot (H : UnifHypRev M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRet M sem D (c' (τ a)) (Tree.bind (c a) (Tree.rmap τ)) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    LeRet M sem D (Tree.cutOff c' (fun _ => ⊥) n (τ a)) (Tree.cutOff c (fun _ => ⊥) n a) p := by
  have hres : FunSupports (↑sd : Set 𝔸) (Sum.elim Tree.ret fun _ : A' =>
      (⊥ : Tree (thrSigF 𝔸 Fml S).R Y)) := by
    intro π hπ z
    cases z with
    | inl y => simp [Tree.smul_ret]
    | inr x => exact Tree.smul_bot π
  have hloop : ∀ D' (x : Y ⊕ A') p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) →
      (x, p') ∈ sumPost Set.univ (J' D') →
      M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D'
        (Sum.elim Tree.ret (fun _ : A' => (⊥ : Tree (thrSigF 𝔸 Fml S).R Y)) x) p' := by
    intro D' x p' hD hx hxm
    cases x with
    | inl y => exact Machine.safeD_retRev (Machine.supports_ret_inl.1 hx) trivial
    | inr a' => exact Machine.safeD_botRev _ _ _ _
  have e : Tree.cutOff c (fun _ => (⊥ : Tree (thrSigF 𝔸 Fml S).R Y)) n a =
      Tree.bind (Tree.bind (Tree.rounds c n a) (Tree.rmap τ))
        (Sum.elim Tree.ret fun _ : A' => (⊥ : Tree (thrSigF 𝔸 Fml S).R Y)) :=
    (Tree.rmap_bind τ (Tree.rounds c n a) Tree.ret fun _ : A' => ⊥).symm
  rw [e]
  exact LeRet.bind_left H.hW H.hM H.hE H.hI H.hsem hres hsd (LeRet.proof_rounds_unif' H hle n hsd ha hm)
    (hvalid (Machine.SafeDRev.bind hres hsd (H.safe_rounds' n hsd ha hm) hloop))
    (hvalid (Machine.SafeDRev.bind hres hsd (H.safe_rounds_rmap n hsd ha hm) hloop))

theorem LeRet.proof_unif' (H : UnifHypRev M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRet M sem D (c' (τ a)) (Tree.bind (c a) (Tree.rmap τ)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    LeRet M sem D (Tree.dagger c' (τ a)) (Tree.dagger c a) p := by
  have hL : LeRev M sem D (Tree.dagger c' (τ a)) (Tree.dagger c a) p :=
    LeRev.unif' H (fun D a p h1 h2 h3 => (hle D a p h1 h2 h3).leS
      (huniv (H.hc' D (τ a) p h1 (supports_ret_image H.hτs h1 h2) (H.hτJ D a p h3)))
      (huniv (H.safe_rmap h1 (H.hc D a p h1 h2 h3)))) hsd ha hm
  refine ⟨hvalid hL.safe, hvalid hL.safe', hL.shows, ?_⟩
  intro E _ D₁ q t T o hD hK hSp hF q' hs
  obtain ⟨n, hs'⟩ := stuck_cut (fun _ => ⊥) hs
  exact proof_stuck_botCut n ((LeRet.proof_unif_cutBot H hle n hsd ha hm).stuck
    E D₁ q t T o hD hK hSp (fits_one_iff.1 hF) q' hs')

section Names

variable {J₀ : Set (A × Part 𝔸 W Fml)}

theorem LeRet.proof_unif (H : UnifHypRev M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    (hN : KeepsNames sd J₀ τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
      (a, p) ∈ Machine.namesPost J₀ D →
      LeRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hm : (a, p) ∈ Machine.namesPost J₀ D) :
    LeRet M sem D (Tree.dagger c a) (Tree.dagger c' (τ a)) p := by
  have hL : LeRev M sem D (Tree.dagger c a) (Tree.dagger c' (τ a)) p :=
    LeRev.unif H hJ₀ hN (fun D a p h1 h2 h3 => (hle D a p h1 h2 h3).leS
      (huniv (H.safe_rmap h1 (H.hc D a p h1 h2 h3)))
      (huniv (H.hc' D (τ a) p h1 (supports_ret_image H.hτs h1 h2) (H.hτJ D a p h3)))) hsd ha hm
  refine ⟨hvalid hL.safe, hvalid hL.safe', hL.shows, ?_⟩
  intro E _ D₁ q t T o hD hK hSp hF q' hs
  obtain ⟨n, hs'⟩ := stuck_cut (fun x => Tree.dagger c' (τ x)) hs
  exact (LeRet.proof_unif_cutOff H hle n hsd ha hm).stuck
    E D₁ q t T o hD hK hSp (fits_one_iff.1 hF) q' hs'

end Names

end Pool

end SSA
