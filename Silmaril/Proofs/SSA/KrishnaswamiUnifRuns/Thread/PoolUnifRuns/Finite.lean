module

public import Silmaril.SSA.KrishnaswamiUnifRuns.Thread.PoolUnifRuns.Defs
public import Silmaril.SSA.RunCong.Interface.PoolLeRLoopRuns.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolUnifRuns.lean
   Revision e71045f52a7cb656dc32970dc2fde64ac5a110ec. See docs/ssa/ssa-v2/comparisons/krishnaswami-unif-runs.md. -/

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

variable {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem UnifHypRev.proof_runs (H : UnifHypRev M sem J J' sd c c' τ) : UnifHypR M sem J J' sd c c' τ where
  hW := H.hW
  hM := H.hM
  hE := H.hE
  hI := H.hI
  hsem := H.hsem
  hJ := H.hJ
  hJ' := H.hJ'
  hcs := H.hcs
  hcs' := H.hcs'
  hτs := H.hτs
  hc := fun D a p h1 h2 h3 =>
    (H.hc D a p h1 h2 h3).validRuns (sumPost_mono H.hJ) (fun _ _ _ => subset_rfl)
  hc' := fun D a p h1 h2 h3 =>
    (H.hc' D a p h1 h2 h3).validRuns (sumPost_mono H.hJ') (fun _ _ _ => subset_rfl)
  hτJ := H.hτJ

private theorem huniv {X : Type u} [Nominal 𝔸 X] {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {D : Finset 𝔸} {t : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : ValidRuns M sem Q (fun _ => ∅) D t p) :
    ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D t p :=
  h.conseq (fun _ _ _ => trivial) (fun _ => subset_rfl)

theorem UnifHypR.proof_valid_rmap (H : UnifHypR M sem J J' sd c c' τ) {D : Finset 𝔸}
    {t : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ht : ValidRuns M sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D t p) :
    ValidRuns M sem (fun D => sumPost Set.univ (J' D)) (fun _ => ∅) D
      (Tree.bind t (Tree.rmap τ)) p := by
  refine ValidRuns.bind H.hW H.hM H.hE H.hI H.hsem (funSupports_rmap H.hτs) hsd ht
    fun D' x p' hD hx hxm => ?_
  cases x with
  | inl y =>
    exact ValidRuns.ret (x := (Sum.inl y : Y ⊕ A'))
      (Machine.supports_ret_inl.2 (Machine.supports_ret_inl.1 hx)) fun _ _ => trivial
  | inr a₁ =>
    exact ValidRuns.ret (x := (Sum.inr (τ a₁) : Y ⊕ A'))
      (Machine.supports_ret_inr.2 (supports_ret_image H.hτs (hsd.trans hD)
        (Machine.supports_ret_inr.1 hx))) fun D₁ hD₁ => H.hJ' D' D₁ hD₁ (H.hτJ D' a₁ p' hxm)

theorem UnifHypR.proof_valid_rounds_rmap (H : UnifHypR M sem J J' sd c c' τ) (n : ℕ) {D : Finset 𝔸}
    {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    ValidRuns M sem (fun D => sumPost Set.univ (J' D)) (fun _ => ∅) D
      (Tree.bind (Tree.rounds c n a) (Tree.rmap τ)) p :=
  H.proof_valid_rmap hsd (ValidRuns.rounds H.hW H.hM H.hE H.hI H.hsem H.hJ H.hcs H.hc n hsd ha hm)

theorem UnifHypR.proof_valid_rounds' (H : UnifHypR M sem J J' sd c c' τ) (n : ℕ) {D : Finset 𝔸}
    {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    ValidRuns M sem (fun D => sumPost Set.univ (J' D)) (fun _ => ∅) D (Tree.rounds c' n (τ a)) p :=
  ValidRuns.rounds H.hW H.hM H.hE H.hI H.hsem H.hJ' H.hcs' H.hc' n hsd
    (supports_ret_image H.hτs hsd ha) (H.hτJ D a p hm)

theorem UnifHypR.proof_valid_dagger (H : UnifHypR M sem J J' sd c c' τ) {D : Finset 𝔸}
    {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger c a) p :=
  ValidRuns.dagger H.hW H.hM H.hE H.hI H.hsem (Post := fun _ => Set.univ)
    (fun _ _ _ => subset_rfl) H.hcs H.hc hsd ha hm

theorem UnifHypR.proof_valid_dagger' (H : UnifHypR M sem J J' sd c c' τ) {D : Finset 𝔸}
    {b : A'} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (hb : Supports (↑D : Set 𝔸) (Tree.ret b : Tree (thrSigF 𝔸 Fml S).R A')) (hm : (b, p) ∈ J' D) :
    ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger c' b) p :=
  ValidRuns.dagger H.hW H.hM H.hE H.hI H.hsem (Post := fun _ => Set.univ)
    (fun _ _ _ => subset_rfl) H.hcs' H.hc' hsd hb hm

/-! ## The rounds -/

private theorem UnifHypR.valid_rest (H : UnifHypR M sem J J' sd c c' τ) (n : ℕ) {D : Finset 𝔸}
    (hsd : sd ⊆ D) : ∀ D' (x : Y ⊕ A') p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) →
      (x, p') ∈ sumPost Set.univ (J' D') →
      ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D'
        (Sum.elim (fun y => Tree.ret (Sum.inl y)) (Tree.rounds c' n) x) p' := by
  intro D' x p' hD hx hxm
  cases x with
  | inl y => exact ValidRuns.ret (x := (Sum.inl y : Y ⊕ A')) hx fun _ _ => trivial
  | inr a' =>
    exact huniv (ValidRuns.rounds H.hW H.hM H.hE H.hI H.hsem H.hJ' H.hcs' H.hc' n (hsd.trans hD)
      (Machine.supports_ret_inr.1 hx) hxm)

theorem LeRet.proof_rounds_unif_runs (H : UnifHypR M sem J J' sd c c' τ)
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
    exact LeR.refl (ValidRuns.ret (x := (Sum.inr (τ a) : Y ⊕ A'))
      (Machine.supports_ret_inr.2 (supports_ret_image H.hτs hsd ha)) fun _ _ => trivial)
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
      refine LeR.bind_right_runs H.hW H.hM H.hE H.hI H.hsem hk₁ hk₂ hsd (H.hc D a p hsd ha hm)
        fun D' z p' hD hz hzm => ?_
      cases z with
      | inl y =>
        exact LeR.refl (ValidRuns.ret (x := (Sum.inl y : Y ⊕ A'))
          (Machine.supports_ret_inl.2 (Machine.supports_ret_inl.1 hz)) fun _ _ => trivial)
      | inr a' => exact ih (hsd.trans hD) (Machine.supports_ret_inr.1 hz) hzm
    -- the first round
    have h2 : LeRet M sem D
        (Tree.bind (Tree.bind (c a) (Tree.rmap τ))
          (Sum.elim (fun y => Tree.ret (Sum.inl y)) (Tree.rounds c' n)))
        (Tree.bind (c' (τ a)) (Sum.elim (fun y => Tree.ret (Sum.inl y)) (Tree.rounds c' n))) p :=
      LeRet.bind_left H.hW H.hM H.hE H.hI H.hsem hd' hsd (hle D a p hsd ha hm)
        (ValidRuns.bind H.hW H.hM H.hE H.hI H.hsem hd' hsd
          (H.proof_valid_rmap hsd (H.hc D a p hsd ha hm)) (H.valid_rest n hsd))
        (ValidRuns.bind H.hW H.hM H.hE H.hI H.hsem hd' hsd
          (H.hc' D (τ a) p hsd (supports_ret_image H.hτs hsd ha) (H.hτJ D a p hm))
          (H.valid_rest n hsd))
    rw [Tree.rounds_succ_rmap]
    rw [Tree.rmap_bind] at h2
    exact h1.trans h2

theorem LeRet.proof_rounds_unif'_runs (H : UnifHypR M sem J J' sd c c' τ)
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
    exact LeR.refl (ValidRuns.ret (x := (Sum.inr (τ a) : Y ⊕ A'))
      (Machine.supports_ret_inr.2 (supports_ret_image H.hτs hsd ha)) fun _ _ => trivial)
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
      refine LeR.bind_right_runs H.hW H.hM H.hE H.hI H.hsem hk₂ hk₁ hsd (H.hc D a p hsd ha hm)
        fun D' z p' hD hz hzm => ?_
      cases z with
      | inl y =>
        exact LeR.refl (ValidRuns.ret (x := (Sum.inl y : Y ⊕ A'))
          (Machine.supports_ret_inl.2 (Machine.supports_ret_inl.1 hz)) fun _ _ => trivial)
      | inr a' => exact ih (hsd.trans hD) (Machine.supports_ret_inr.1 hz) hzm
    -- the first round
    have h2 : LeRet M sem D
        (Tree.bind (c' (τ a)) (Sum.elim (fun y => Tree.ret (Sum.inl y)) (Tree.rounds c' n)))
        (Tree.bind (Tree.bind (c a) (Tree.rmap τ))
          (Sum.elim (fun y => Tree.ret (Sum.inl y)) (Tree.rounds c' n))) p :=
      LeRet.bind_left H.hW H.hM H.hE H.hI H.hsem hd' hsd (hle D a p hsd ha hm)
        (ValidRuns.bind H.hW H.hM H.hE H.hI H.hsem hd' hsd
          (H.hc' D (τ a) p hsd (supports_ret_image H.hτs hsd ha) (H.hτJ D a p hm))
          (H.valid_rest n hsd))
        (ValidRuns.bind H.hW H.hM H.hE H.hI H.hsem hd' hsd
          (H.proof_valid_rmap hsd (H.hc D a p hsd ha hm)) (H.valid_rest n hsd))
    rw [Tree.rounds_succ_rmap]
    rw [Tree.rmap_bind] at h2
    exact h2.trans h1

/-! ## The loops cut off -/

theorem LeRet.proof_unif_cutOff_runs (H : UnifHypR M sem J J' sd c c' τ)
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
      ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D'
        (Sum.elim Tree.ret (Tree.dagger c') x) p' := by
    intro D' x p' hD hx hxm
    cases x with
    | inl y => exact ValidRuns.ret (Machine.supports_ret_inl.1 hx) fun _ _ => trivial
    | inr a' =>
      exact H.proof_valid_dagger' (hsd.trans hD) (Machine.supports_ret_inr.1 hx) hxm
  have e : Tree.cutOff c (fun x => Tree.dagger c' (τ x)) n a =
      Tree.bind (Tree.bind (Tree.rounds c n a) (Tree.rmap τ))
        (Sum.elim Tree.ret (Tree.dagger c')) :=
    (Tree.rmap_bind τ (Tree.rounds c n a) Tree.ret (Tree.dagger c')).symm
  rw [e, Tree.dagger_rounds c' n (τ a)]
  exact LeRet.bind_left H.hW H.hM H.hE H.hI H.hsem hres hsd
    (LeRet.proof_rounds_unif_runs H hle n hsd ha hm)
    (ValidRuns.bind H.hW H.hM H.hE H.hI H.hsem hres hsd (H.proof_valid_rounds_rmap n hsd ha hm) hloop)
    (ValidRuns.bind H.hW H.hM H.hE H.hI H.hsem hres hsd (H.proof_valid_rounds' n hsd ha hm) hloop)

theorem LeRet.proof_unif_cutBot_runs (H : UnifHypR M sem J J' sd c c' τ)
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
      ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D'
        (Sum.elim Tree.ret (fun _ : A' => (⊥ : Tree (thrSigF 𝔸 Fml S).R Y)) x) p' := by
    intro D' x p' hD hx hxm
    cases x with
    | inl y => exact ValidRuns.ret (Machine.supports_ret_inl.1 hx) fun _ _ => trivial
    | inr a' =>
      exact (Machine.safeD_botRev (M := M) (sem := sem) _ _ _ _).validRuns
        (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
  have e : Tree.cutOff c (fun _ => (⊥ : Tree (thrSigF 𝔸 Fml S).R Y)) n a =
      Tree.bind (Tree.bind (Tree.rounds c n a) (Tree.rmap τ))
        (Sum.elim Tree.ret fun _ : A' => (⊥ : Tree (thrSigF 𝔸 Fml S).R Y)) :=
    (Tree.rmap_bind τ (Tree.rounds c n a) Tree.ret fun _ : A' => ⊥).symm
  rw [e]
  exact LeRet.bind_left H.hW H.hM H.hE H.hI H.hsem hres hsd
    (LeRet.proof_rounds_unif'_runs H hle n hsd ha hm)
    (ValidRuns.bind H.hW H.hM H.hE H.hI H.hsem hres hsd (H.proof_valid_rounds' n hsd ha hm) hloop)
    (ValidRuns.bind H.hW H.hM H.hE H.hI H.hsem hres hsd (H.proof_valid_rounds_rmap n hsd ha hm) hloop)

/-! ## The finite runs -/

theorem proof_showsFin_unif_runs (H : UnifHypR M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    ShowsFinS M sem (fun _ => ∅) D (Tree.dagger c a) (Tree.dagger c' (τ a)) p := by
  have hcut := fun n => LeRet.proof_unif_cutOff_runs H hle n hsd ha hm
  refine ⟨?_, ?_⟩
  · rintro E _ D₁ q t T o hD hK hSp hF σ' q' ⟨he, D', hr⟩
    obtain ⟨n, τ', hr', heq⟩ := cut_reach_one (fun x => Tree.dagger c' (τ x)) hr
    obtain rfl := heq he
    exact (hcut n).shows.ends E D₁ q t T o hD hK hSp (fits_one_iff.1 hF) _ q' ⟨he, D', hr'⟩
  · rintro E _ D₁ q t T o hD hK hSp hF q' ⟨D', σ', hr⟩
    obtain ⟨n, τ', hr', -⟩ := cut_reach_one (fun x => Tree.dagger c' (τ x)) hr
    exact (hcut n).shows.covers E D₁ q t T o hD hK hSp (fits_one_iff.1 hF) q' ⟨D', τ', hr'⟩

theorem proof_showsFin_unif'_runs (H : UnifHypR M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRet M sem D (c' (τ a)) (Tree.bind (c a) (Tree.rmap τ)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    ShowsFinS M sem (fun _ => ∅) D (Tree.dagger c' (τ a)) (Tree.dagger c a) p := by
  have hcut := fun n => LeRet.proof_unif_cutBot_runs H hle n hsd ha hm
  refine ⟨?_, ?_⟩
  · rintro E _ D₁ q t T o hD hK hSp hF σ' q' ⟨he, D', hr⟩
    obtain ⟨n, τ', hr', heq⟩ := cut_reach_one (fun _ => ⊥) hr
    obtain rfl := heq he
    obtain ⟨-, D'', hr''⟩ := (hcut n).shows.ends E D₁ q t T o hD hK hSp (fits_one_iff.1 hF) _ q'
      ⟨he, D', hr'⟩
    obtain ⟨σ'', hr₃, heq'⟩ := botCut_reach_one n hr''
    obtain rfl := heq' he
    exact ⟨he, D'', hr₃⟩
  · rintro E _ D₁ q t T o hD hK hSp hF q' ⟨D', σ', hr⟩
    obtain ⟨n, τ', hr', -⟩ := cut_reach_one (fun _ => ⊥) hr
    obtain ⟨D'', σ'', hr''⟩ := (hcut n).shows.covers E D₁ q t T o hD hK hSp (fits_one_iff.1 hF) q'
      ⟨D', τ', hr'⟩
    obtain ⟨σ₃, hr₃, -⟩ := botCut_reach_one n hr''
    exact ⟨D'', σ₃, hr₃⟩

end Pool

end SSA
