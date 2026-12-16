module

public import Silmaril.SSA.PoolTraces.Comparison.Finite.Defs

/-! Compare repeated rounds and lift finite observations through cutoffs.

Adapted from **Neel Krishnaswami**, *ssa-v2*,
`lean/SSA/Thread/PoolUnif.lean` at
`80af2fe13a635dcfe2aaed09ec869b06abf3b19f`. See `docs/ssa/guides/ssa-pool-comparison.md`. -/

@[expose] public section

universe u

namespace SSA

namespace Tree

variable {Act : Type u} {R : Act → Type u} {X Y Z V : Type u}

theorem proof_rmap_bind (τ : X → Z) (t : Tree R (Y ⊕ X)) (f : Y → Tree R V) (k : Z → Tree R V) :
    bind (bind t (rmap τ)) (Sum.elim f k) = bind t (Sum.elim f fun x => k (τ x)) := by
  rw [bind_assoc]
  congr 1
  funext z
  cases z with
  | inl y => exact ret_bind _ _
  | inr x => exact ret_bind _ _

theorem proof_bind_rmap_id (t : Tree R (Y ⊕ X)) : bind t (rmap id) = t := by
  have e : (rmap id : Y ⊕ X → Tree R (Y ⊕ X)) = ret := by
    funext z
    cases z <;> rfl
  rw [e, bind_ret]

theorem proof_rounds_succ_rmap (c : X → Tree R (Y ⊕ X)) (τ : X → Z) (n : ℕ) (x : X) :
    bind (rounds c (n + 1) x) (rmap τ) =
      bind (c x) (Sum.elim (fun y => ret (Sum.inl y)) fun x₁ => bind (rounds c n x₁) (rmap τ)) := by
  rw [rounds_succ, bind_assoc]
  congr 1
  funext z
  cases z with
  | inl y => exact ret_bind _ _
  | inr x' => rfl

end Tree

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

omit [Infinite 𝔸] in
theorem proof_supports_ret_image {sd D : Finset 𝔸} {τ : A → A'} (hτ : FunSupports (↑sd : Set 𝔸) τ)
    (hsd : sd ⊆ D) {a : A}
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) :
    Supports (↑D : Set 𝔸) (Tree.ret (τ a) : Tree (thrSigF 𝔸 Fml S).R A') := by
  intro π hπ
  have h := ha π hπ
  rw [Tree.smul_ret] at h
  rw [Tree.smul_ret, hτ π (fun x hx => hπ x (Finset.coe_subset.2 hsd hx)) a, Tree.ret_inj h]

omit [Infinite 𝔸] in
theorem proof_funSupports_rmap {s : Set 𝔸} {τ : A → A'} (hτ : FunSupports s τ) :
    FunSupports s (Tree.rmap τ : Y ⊕ A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) := by
  intro π hπ z
  cases z with
  | inl y =>
    show π • (Tree.ret (Sum.inl y) : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) = Tree.rmap τ (π • Sum.inl y)
    rw [Tree.smul_ret, Sum.smul_inl, Sum.smul_inl]
    rfl
  | inr a =>
    show π • (Tree.ret (Sum.inr (τ a)) : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) =
      Tree.rmap τ (π • Sum.inr a)
    rw [Tree.smul_ret, Sum.smul_inr, Sum.smul_inr, hτ π hπ a]
    rfl

omit [Infinite 𝔸] in
theorem proof_funSupports_round' {s : Set 𝔸} {k : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')}
    (hk : FunSupports s k) :
    FunSupports s (Sum.elim (fun y : Y => (Tree.ret (Sum.inl y) :
      Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))) k) := by
  have hinl : FunSupports (∅ : Set 𝔸) (fun y : Y => (Tree.ret (Sum.inl y) :
      Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))) :=
    fun π _ y => by rw [Tree.smul_ret, Sum.smul_inl]
  have := hinl.sumElim hk
  rwa [Set.empty_union] at this

section Rounds

variable {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem UnifHyp.proof_mono (H : UnifHyp M sem J J' sd c c' τ) {sd' : Finset 𝔸} (h : sd ⊆ sd') :
    UnifHyp M sem J J' sd' c c' τ :=
  { H with
    hcs := H.hcs.mono (Finset.coe_subset.2 h)
    hcs' := H.hcs'.mono (Finset.coe_subset.2 h)
    hτs := H.hτs.mono (Finset.coe_subset.2 h)
    hc := fun D a p hD => H.hc D a p (h.trans hD)
    hc' := fun D a p hD => H.hc' D a p (h.trans hD) }

theorem UnifHyp.proof_safe_rmap (H : UnifHyp M sem J J' sd c c' τ) {D : Finset 𝔸}
    {t : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ht : M.SafeD sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D t p) :
    M.SafeD sem (fun D => sumPost Set.univ (J' D)) (fun _ => ∅) D (Tree.bind t (Tree.rmap τ)) p := by
  refine Machine.SafeD.bind (proof_funSupports_rmap H.hτs) hsd ht fun D' x p' hD hx hxm => ?_
  cases x with
  | inl y =>
    exact Machine.safeD_ret (Machine.supports_ret_inl.2 (Machine.supports_ret_inl.1 hx)) trivial
  | inr a₁ =>
    exact Machine.safeD_ret (Machine.supports_ret_inr.2 (proof_supports_ret_image H.hτs (hsd.trans hD)
      (Machine.supports_ret_inr.1 hx))) (H.hτJ D' a₁ p' hxm)

theorem UnifHyp.proof_safe_rounds_rmap (H : UnifHyp M sem J J' sd c c' τ) (n : ℕ) {D : Finset 𝔸}
    {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    M.SafeD sem (fun D => sumPost Set.univ (J' D)) (fun _ => ∅) D
      (Tree.bind (Tree.rounds c n a) (Tree.rmap τ)) p :=
  H.proof_safe_rmap hsd (safeD_rounds H.hcs H.hc n hsd ha hm)

theorem UnifHyp.proof_safe_rounds' (H : UnifHyp M sem J J' sd c c' τ) (n : ℕ) {D : Finset 𝔸}
    {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    M.SafeD sem (fun D => sumPost Set.univ (J' D)) (fun _ => ∅) D (Tree.rounds c' n (τ a)) p :=
  safeD_rounds H.hcs' H.hc' n hsd (proof_supports_ret_image H.hτs hsd ha) (H.hτJ D a p hm)

private theorem huniv {X : Type u} [Nominal 𝔸 X] {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {D : Finset 𝔸}
    {t : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : M.SafeD sem Q (fun _ => ∅) D t p) :
    M.SafeD sem (fun _ => Set.univ) (fun _ => ∅) D t p :=
  h.conseq (fun _ _ _ => trivial) (fun _ => subset_rfl)

theorem Le.proof_rounds_unif (H : UnifHyp M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      Le M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    Le M sem D (Tree.bind (Tree.rounds c n a) (Tree.rmap τ)) (Tree.rounds c' n (τ a)) p := by
  induction n generalizing D a p with
  | zero =>
    have e : Tree.bind (Tree.rounds c 0 a) (Tree.rmap τ) =
        (Tree.rounds c' 0 (τ a) : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) := Tree.ret_bind _ _
    rw [e]
    exact LeS.refl (Machine.safeD_ret
      (Machine.supports_ret_inr.2 (proof_supports_ret_image H.hτs hsd ha)) trivial)
  | succ n ih =>
    have hd' := funSupports_round (funSupports_rounds H.hcs' n)
    have hk₁ : FunSupports (↑sd : Set 𝔸) (Sum.elim (fun y : Y => (Tree.ret (Sum.inl y) :
        Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))) fun a₁ => Tree.bind (Tree.rounds c n a₁)
          (Tree.rmap τ)) :=
      proof_funSupports_round' (Y := Y) (k := fun a₁ : A => Tree.bind (Tree.rounds c n a₁) (Tree.rmap τ))
        (by simpa using (funSupports_rounds H.hcs n).bind (proof_funSupports_rmap (Y := Y) H.hτs))
    have hk₂ : FunSupports (↑sd : Set 𝔸) (Sum.elim (fun y : Y => (Tree.ret (Sum.inl y) :
        Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))) fun a₁ => Tree.rounds c' n (τ a₁)) :=
      proof_funSupports_round' (Y := Y) (k := fun a₁ : A => Tree.rounds c' n (τ a₁))
        fun π hπ a₁ => by rw [funSupports_rounds H.hcs' n π hπ, H.hτs π hπ]
    -- the other rounds
    have h1 : Le M sem D
        (Tree.bind (c a) (Sum.elim (fun y => Tree.ret (Sum.inl y)) fun a₁ =>
          Tree.bind (Tree.rounds c n a₁) (Tree.rmap τ)))
        (Tree.bind (c a) (Sum.elim (fun y => Tree.ret (Sum.inl y)) fun a₁ =>
          Tree.rounds c' n (τ a₁))) p := by
      refine LeS.bind_right H.hW H.hM H.hE H.hI H.hsem
        (Q := fun D => sumPost Set.univ (J D)) (fun D₁ D₂ h e he => ?_)
        (fun _ _ _ => subset_rfl) hk₁ hk₂ hsd (H.hc D a p hsd ha hm) fun D' z p' hD hz hzm => ?_
      · obtain ⟨x, p'⟩ := e
        cases x with
        | inl y => exact trivial
        | inr a' => exact H.hJ D₁ D₂ h he
      · cases z with
        | inl y =>
          exact LeS.refl (Machine.safeD_ret
            (Machine.supports_ret_inl.2 (Machine.supports_ret_inl.1 hz)) trivial)
        | inr a' => exact ih (hsd.trans hD) (Machine.supports_ret_inr.1 hz) hzm
    -- the first round
    have hk : ∀ D' (x : Y ⊕ A') p', D ⊆ D' →
        Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) →
        (x, p') ∈ sumPost Set.univ (J' D') →
        M.SafeD sem (fun _ => Set.univ) (fun _ => ∅) D'
          (Sum.elim (fun y => Tree.ret (Sum.inl y)) (Tree.rounds c' n) x) p' := by
      intro D' x p' hD hx hxm
      cases x with
      | inl y => exact Machine.safeD_ret hx trivial
      | inr a' =>
        exact huniv (safeD_rounds H.hcs' H.hc' n (hsd.trans hD)
          (Machine.supports_ret_inr.1 hx) hxm)
    have h2 : Le M sem D
        (Tree.bind (Tree.bind (c a) (Tree.rmap τ))
          (Sum.elim (fun y => Tree.ret (Sum.inl y)) (Tree.rounds c' n)))
        (Tree.bind (c' (τ a)) (Sum.elim (fun y => Tree.ret (Sum.inl y)) (Tree.rounds c' n))) p :=
      Le.bind_left H.hW H.hM H.hE H.hI H.hsem hd' hsd (hle D a p hsd ha hm)
        (Machine.SafeD.bind hd' hsd (H.proof_safe_rmap hsd (H.hc D a p hsd ha hm)) hk)
        (Machine.SafeD.bind hd' hsd
          (H.hc' D (τ a) p hsd (proof_supports_ret_image H.hτs hsd ha) (H.hτJ D a p hm)) hk)
    rw [Tree.proof_rounds_succ_rmap]
    rw [Tree.proof_rmap_bind] at h2
    exact h1.trans h2

theorem Le.proof_rounds_unif' (H : UnifHyp M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      Le M sem D (c' (τ a)) (Tree.bind (c a) (Tree.rmap τ)) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    Le M sem D (Tree.rounds c' n (τ a)) (Tree.bind (Tree.rounds c n a) (Tree.rmap τ)) p := by
  induction n generalizing D a p with
  | zero =>
    have e : Tree.bind (Tree.rounds c 0 a) (Tree.rmap τ) =
        (Tree.rounds c' 0 (τ a) : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) := Tree.ret_bind _ _
    rw [e]
    exact LeS.refl (Machine.safeD_ret
      (Machine.supports_ret_inr.2 (proof_supports_ret_image H.hτs hsd ha)) trivial)
  | succ n ih =>
    have hd' := funSupports_round (funSupports_rounds H.hcs' n)
    have hk₁ : FunSupports (↑sd : Set 𝔸) (Sum.elim (fun y : Y => (Tree.ret (Sum.inl y) :
        Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))) fun a₁ => Tree.bind (Tree.rounds c n a₁)
          (Tree.rmap τ)) :=
      proof_funSupports_round' (Y := Y) (k := fun a₁ : A => Tree.bind (Tree.rounds c n a₁) (Tree.rmap τ))
        (by simpa using (funSupports_rounds H.hcs n).bind (proof_funSupports_rmap (Y := Y) H.hτs))
    have hk₂ : FunSupports (↑sd : Set 𝔸) (Sum.elim (fun y : Y => (Tree.ret (Sum.inl y) :
        Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))) fun a₁ => Tree.rounds c' n (τ a₁)) :=
      proof_funSupports_round' (Y := Y) (k := fun a₁ : A => Tree.rounds c' n (τ a₁))
        fun π hπ a₁ => by rw [funSupports_rounds H.hcs' n π hπ, H.hτs π hπ]
    -- the other rounds
    have h1 : Le M sem D
        (Tree.bind (c a) (Sum.elim (fun y => Tree.ret (Sum.inl y)) fun a₁ =>
          Tree.rounds c' n (τ a₁)))
        (Tree.bind (c a) (Sum.elim (fun y => Tree.ret (Sum.inl y)) fun a₁ =>
          Tree.bind (Tree.rounds c n a₁) (Tree.rmap τ))) p := by
      refine LeS.bind_right H.hW H.hM H.hE H.hI H.hsem
        (Q := fun D => sumPost Set.univ (J D)) (fun D₁ D₂ h e he => ?_)
        (fun _ _ _ => subset_rfl) hk₂ hk₁ hsd (H.hc D a p hsd ha hm) fun D' z p' hD hz hzm => ?_
      · obtain ⟨x, p'⟩ := e
        cases x with
        | inl y => exact trivial
        | inr a' => exact H.hJ D₁ D₂ h he
      · cases z with
        | inl y =>
          exact LeS.refl (Machine.safeD_ret
            (Machine.supports_ret_inl.2 (Machine.supports_ret_inl.1 hz)) trivial)
        | inr a' => exact ih (hsd.trans hD) (Machine.supports_ret_inr.1 hz) hzm
    -- the first round
    have hk : ∀ D' (x : Y ⊕ A') p', D ⊆ D' →
        Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) →
        (x, p') ∈ sumPost Set.univ (J' D') →
        M.SafeD sem (fun _ => Set.univ) (fun _ => ∅) D'
          (Sum.elim (fun y => Tree.ret (Sum.inl y)) (Tree.rounds c' n) x) p' := by
      intro D' x p' hD hx hxm
      cases x with
      | inl y => exact Machine.safeD_ret hx trivial
      | inr a' =>
        exact huniv (safeD_rounds H.hcs' H.hc' n (hsd.trans hD)
          (Machine.supports_ret_inr.1 hx) hxm)
    have h2 : Le M sem D
        (Tree.bind (c' (τ a)) (Sum.elim (fun y => Tree.ret (Sum.inl y)) (Tree.rounds c' n)))
        (Tree.bind (Tree.bind (c a) (Tree.rmap τ))
          (Sum.elim (fun y => Tree.ret (Sum.inl y)) (Tree.rounds c' n))) p :=
      Le.bind_left H.hW H.hM H.hE H.hI H.hsem hd' hsd (hle D a p hsd ha hm)
        (Machine.SafeD.bind hd' hsd
          (H.hc' D (τ a) p hsd (proof_supports_ret_image H.hτs hsd ha) (H.hτJ D a p hm)) hk)
        (Machine.SafeD.bind hd' hsd (H.proof_safe_rmap hsd (H.hc D a p hsd ha hm)) hk)
    rw [Tree.proof_rounds_succ_rmap]
    rw [Tree.proof_rmap_bind] at h2
    exact h2.trans h1

theorem Le.proof_unif_cutOff (H : UnifHyp M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      Le M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    Le M sem D (Tree.cutOff c (fun x => Tree.dagger c' (τ x)) n a) (Tree.dagger c' (τ a)) p := by
  have hres : FunSupports (↑sd : Set 𝔸) (Sum.elim Tree.ret (Tree.dagger c')) := H.hcs'.resume
  have hloop : ∀ D' (x : Y ⊕ A') p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) →
      (x, p') ∈ sumPost Set.univ (J' D') →
      M.SafeD sem (fun _ => Set.univ) (fun _ => ∅) D' (Sum.elim Tree.ret (Tree.dagger c') x) p' := by
    intro D' x p' hD hx hxm
    cases x with
    | inl y => exact Machine.safeD_ret (Machine.supports_ret_inl.1 hx) trivial
    | inr a' =>
      exact Machine.SafeD.dagger H.hcs' (Q := fun _ => Set.univ) H.hc' (hsd.trans hD)
        (Machine.supports_ret_inr.1 hx) hxm
  have e : Tree.cutOff c (fun x => Tree.dagger c' (τ x)) n a =
      Tree.bind (Tree.bind (Tree.rounds c n a) (Tree.rmap τ))
        (Sum.elim Tree.ret (Tree.dagger c')) :=
    (Tree.proof_rmap_bind τ (Tree.rounds c n a) Tree.ret (Tree.dagger c')).symm
  rw [e, Tree.dagger_rounds c' n (τ a)]
  exact Le.bind_left H.hW H.hM H.hE H.hI H.hsem hres hsd (Le.proof_rounds_unif H hle n hsd ha hm)
    (Machine.SafeD.bind hres hsd (H.proof_safe_rounds_rmap n hsd ha hm) hloop)
    (Machine.SafeD.bind hres hsd (H.proof_safe_rounds' n hsd ha hm) hloop)

theorem proof_showsFin_unif (H : UnifHyp M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      Le M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    ShowsFinS M sem (fun _ => ∅) D (Tree.dagger c a) (Tree.dagger c' (τ a)) p := by
  have hcut := fun n => Le.proof_unif_cutOff H hle n hsd ha hm
  refine ⟨?_, ?_⟩
  · rintro E _ D₁ q t T o hD hK hSp hF σ' q' ⟨he, D', hr⟩
    obtain ⟨n, τ', hr', heq⟩ := cut_reach_one (fun x => Tree.dagger c' (τ x)) hr
    obtain rfl := heq he
    exact (hcut n).shows.ends E D₁ q t T o hD hK hSp (fits_one_iff.1 hF) _ q' ⟨he, D', hr'⟩
  · rintro E _ D₁ q t T o hD hK hSp hF q' ⟨D', σ', hr⟩
    obtain ⟨n, τ', hr', -⟩ := cut_reach_one (fun x => Tree.dagger c' (τ x)) hr
    exact (hcut n).shows.covers E D₁ q t T o hD hK hSp (fits_one_iff.1 hF) q' ⟨D', τ', hr'⟩

end Rounds

section CutBot

variable {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 Y] in
theorem proof_head_botCut {u v : Tree (thrSigF 𝔸 Fml S).R Y} (h : BotCut c u v) (hu : u ≠ ⊥) :
    Head (BotCut c) Eq u v := by
  obtain ⟨a, m, rfl, rfl⟩ := h
  induction m generalizing a with
  | zero =>
    rcases Tree.cases a with rfl | ⟨x, rfl⟩ | ⟨α, κ, rfl⟩
    · exact (hu (Tree.bot_bind _)).elim
    · cases x with
      | inl y =>
        rw [Tree.ret_bind, Tree.ret_bind]
        exact .ret rfl
      | inr z =>
        refine (hu ?_).elim
        rw [Tree.ret_bind]
        show Tree.bind (Tree.ret (Sum.inr z)) _ = ⊥
        rw [Tree.ret_bind]
        rfl
    · rw [Tree.bind_node, Tree.bind_node]
      exact .node fun r => ⟨κ r, 0, rfl, rfl⟩
  | succ m ih =>
    rcases Tree.cases a with rfl | ⟨x, rfl⟩ | ⟨α, κ, rfl⟩
    · exact (hu (Tree.bot_bind _)).elim
    · cases x with
      | inl y =>
        rw [Tree.ret_bind, Tree.ret_bind]
        exact .ret rfl
      | inr z =>
        have e1 : Tree.bind (Tree.ret (Sum.inr z))
            (Sum.elim Tree.ret (Tree.cutOff c (fun _ => (⊥ : Tree (thrSigF 𝔸 Fml S).R Y)) (m + 1))) =
            Tree.bind (c z) (Sum.elim Tree.ret (Tree.cutOff c (fun _ => ⊥) m)) := by
          rw [Tree.ret_bind]
          exact Tree.cutOff_succ c _ m z
        have e2 : Tree.bind (Tree.ret (Sum.inr z)) (Sum.elim Tree.ret (Tree.dagger c)) =
            Tree.bind (c z) (Sum.elim Tree.ret (Tree.dagger c)) := by
          rw [Tree.ret_bind]
          exact Tree.dagger_fix c z
        rw [e1] at hu ⊢
        rw [e2]
        exact ih (c z) hu
    · rw [Tree.bind_node, Tree.bind_node]
      exact .node fun r => ⟨κ r, m + 1, rfl, rfl⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 Y] in
theorem proof_lrel_eq {l l' : MvLbl 𝔸 W Fml Y} (h : LRel Eq l l') : l' = l := by
  cases h with
  | quiet => rfl
  | node l₁ => rfl
  | cont t p o hx => rw [hx]

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
theorem PRel.proof_eq_of_empty_eq
    {Rt : Tree (thrSigF 𝔸 Fml S).R Y → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {σ τ : Cfg 𝔸 S W Fml Y} (h : PRel Rt Eq σ τ) (he : σ.pool.dom = ∅) : τ = σ := by
  have hp : τ.pool = σ.pool := FMap.ext_val (funext fun a => by
    have h0 : σ.pool.val a = none :=
      FMap.not_mem_dom_iff.1 (by rw [he]; exact Finset.notMem_empty a)
    rw [h0, h.pool.none_left h0])
  have ho : τ.out = σ.out := FMap.ext_val (funext fun a => by
    rcases h.out a with ⟨e, e'⟩ | ⟨x, y, ex, ey, hx, hp⟩
    · rw [e, e']
    · rw [ex, ey]
      exact congrArg some (Prod.ext hx.symm hp))
  obtain ⟨T, pool, tok, out, rest⟩ := σ
  obtain ⟨T', pool', tok', out', rest'⟩ := τ
  obtain rfl : T' = T := h.tbl
  obtain rfl : rest' = rest := h.rest
  obtain rfl : tok' = tok := h.tok
  obtain rfl : pool' = pool := hp
  obtain rfl : out' = out := ho
  rfl

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 Y] in
theorem proof_botCut_reach {E : Env 𝔸 W Fml Y} {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
    (hr : (sys M sem E).Reach u u') :
    ∀ σ : Cfg 𝔸 S W Fml Y, PRel (BotCut c) Eq u.2.1 σ →
      ∃ σ' : Cfg 𝔸 S W Fml Y, (sys M sem E).Reach (u.1, σ, u.2.2) (u'.1, σ', u'.2.2) ∧
        PRel (BotCut c) Eq u'.2.1 σ' := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun σ hP => ⟨σ, Sys.Reach.refl _, hP⟩
  | head htr _ ih =>
    intro σ hP
    rcases htr with hs | ⟨acc, hm⟩
    · have hs' : EStep M sem E.part _ _ := hs
      cases hs' with
      | @mk D σ₀ σ₁ q s B N z hF hst hd =>
        obtain ⟨τ₁, hstτ, hR₁⟩ := hst.rel hP (fun c₁ c₁' p₁ hc₁ hc₁' hne => by
          obtain ⟨c₂, hc₂, hR⟩ := hP.thr hc₁
          obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hc₂.symm.trans hc₁'))
          exact proof_head_botCut hR hne)
        obtain ⟨σ', hreach, h1⟩ := ih τ₁ hR₁
        exact ⟨σ', (Sys.Reach.step (EStep.mk (part := E.part) (hP.fitsAt hF) hstτ hd)).trans hreach,
          h1⟩
    · have hm' : EMove sem E.part (fun q B N l q' => E.move q B N l acc q') _ _ := hm
      cases hm' with
      | @mk D σ₀ σ₁ q q₁ B N l z hF hmE hmv hfit hd =>
        obtain ⟨l', τ₁, hmτ, hR₁, hl'⟩ := hmv.rel hP
        obtain rfl := proof_lrel_eq hl'
        obtain ⟨σ', hreach, h1⟩ := ih τ₁ hR₁
        exact ⟨σ', (Sys.Reach.move (EMove.mk (part := E.part) (hP.fitsAt hF) hmE hmτ
          (hR₁.fits_iff.2 hfit) hd)).trans hreach, h1⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 Y] in
theorem proof_botCut_reach_one {E : Env 𝔸 W Fml Y} (n : ℕ) {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸}
    {a : A} {p : Part 𝔸 W Fml} {o : Option Fml} {q q' : E.Q} {σ' : Cfg 𝔸 S W Fml Y}
    (hr : (sys M sem E).Reach (D, Cfg.one T t (Tree.cutOff c (fun _ => ⊥) n a) p o, q)
      (D', σ', q')) :
    ∃ τ' : Cfg 𝔸 S W Fml Y,
      (sys M sem E).Reach (D, Cfg.one T t (Tree.dagger c a) p o, q) (D', τ', q') ∧
        (σ'.pool.dom = ∅ → τ' = σ') := by
  obtain ⟨τ', hreach, h1⟩ := proof_botCut_reach (c := c) hr (Cfg.one T t (Tree.dagger c a) p o)
    ⟨rfl, rfl, MRel.single t ⟨⟨Tree.ret (Sum.inr a), n,
      (Tree.ret_bind (Sum.inr a) (Sum.elim Tree.ret (Tree.cutOff c (fun _ => ⊥) n))).symm,
      (Tree.ret_bind (Sum.inr a) (Sum.elim Tree.ret (Tree.dagger c))).symm⟩, rfl⟩, MRel.empty, rfl⟩
  exact ⟨τ', hreach, fun he => h1.proof_eq_of_empty_eq he⟩

end CutBot

section Rounds'

variable {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem Le.proof_unif_cutBot (H : UnifHyp M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      Le M sem D (c' (τ a)) (Tree.bind (c a) (Tree.rmap τ)) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    Le M sem D (Tree.cutOff c' (fun _ => ⊥) n (τ a)) (Tree.cutOff c (fun _ => ⊥) n a) p := by
  have hres : FunSupports (↑sd : Set 𝔸) (Sum.elim Tree.ret fun _ : A' =>
      (⊥ : Tree (thrSigF 𝔸 Fml S).R Y)) := by
    intro π hπ z
    cases z with
    | inl y => simp [Tree.smul_ret]
    | inr x => exact Tree.smul_bot π
  have hloop : ∀ D' (x : Y ⊕ A') p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) →
      (x, p') ∈ sumPost Set.univ (J' D') →
      M.SafeD sem (fun _ => Set.univ) (fun _ => ∅) D'
        (Sum.elim Tree.ret (fun _ : A' => (⊥ : Tree (thrSigF 𝔸 Fml S).R Y)) x) p' := by
    intro D' x p' hD hx hxm
    cases x with
    | inl y => exact Machine.safeD_ret (Machine.supports_ret_inl.1 hx) trivial
    | inr a' => exact Machine.safeD_bot _ _ _ _
  have e : Tree.cutOff c (fun _ => (⊥ : Tree (thrSigF 𝔸 Fml S).R Y)) n a =
      Tree.bind (Tree.bind (Tree.rounds c n a) (Tree.rmap τ))
        (Sum.elim Tree.ret fun _ : A' => (⊥ : Tree (thrSigF 𝔸 Fml S).R Y)) :=
    (Tree.proof_rmap_bind τ (Tree.rounds c n a) Tree.ret fun _ : A' => ⊥).symm
  rw [e]
  exact Le.bind_left H.hW H.hM H.hE H.hI H.hsem hres hsd (Le.proof_rounds_unif' H hle n hsd ha hm)
    (Machine.SafeD.bind hres hsd (H.proof_safe_rounds' n hsd ha hm) hloop)
    (Machine.SafeD.bind hres hsd (H.proof_safe_rounds_rmap n hsd ha hm) hloop)

theorem proof_showsFin_unif' (H : UnifHyp M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      Le M sem D (c' (τ a)) (Tree.bind (c a) (Tree.rmap τ)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    ShowsFinS M sem (fun _ => ∅) D (Tree.dagger c' (τ a)) (Tree.dagger c a) p := by
  have hcut := fun n => Le.proof_unif_cutBot H hle n hsd ha hm
  refine ⟨?_, ?_⟩
  · rintro E _ D₁ q t T o hD hK hSp hF σ' q' ⟨he, D', hr⟩
    obtain ⟨n, τ', hr', heq⟩ := cut_reach_one (fun _ => ⊥) hr
    obtain rfl := heq he
    obtain ⟨-, D'', hr''⟩ := (hcut n).shows.ends E D₁ q t T o hD hK hSp (fits_one_iff.1 hF) _ q'
      ⟨he, D', hr'⟩
    obtain ⟨σ'', hr₃, heq'⟩ := proof_botCut_reach_one n hr''
    obtain rfl := heq' he
    exact ⟨he, D'', hr₃⟩
  · rintro E _ D₁ q t T o hD hK hSp hF q' ⟨D', σ', hr⟩
    obtain ⟨n, τ', hr', -⟩ := cut_reach_one (fun _ => ⊥) hr
    obtain ⟨D'', σ'', hr''⟩ := (hcut n).shows.covers E D₁ q t T o hD hK hSp (fits_one_iff.1 hF) q'
      ⟨D', τ', hr'⟩
    obtain ⟨σ₃, hr₃, -⟩ := proof_botCut_reach_one n hr''
    exact ⟨D'', σ₃, hr₃⟩

theorem proof_showsFin_unif_equiv (H : UnifHyp M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      Equiv M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    ShowsFinS M sem (fun _ => ∅) D (Tree.dagger c a) (Tree.dagger c' (τ a)) p ∧
      ShowsFinS M sem (fun _ => ∅) D (Tree.dagger c' (τ a)) (Tree.dagger c a) p :=
  ⟨proof_showsFin_unif H (fun D a p h1 h2 h3 => (hle D a p h1 h2 h3).1) hsd ha hm,
    proof_showsFin_unif' H (fun D a p h1 h2 h3 => (hle D a p h1 h2 h3).2) hsd ha hm⟩

end Rounds'

end Pool

end SSA
