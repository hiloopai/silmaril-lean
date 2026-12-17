module

public import Silmaril.SSA.Refinement.RunUniformity.Map.Defs
public import Silmaril.SSA.Refinement.UniformSwap.Feedback.Thms

/-!
# Replacing a conversion equivalent on runs to a map of states

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6, refinement §4.14
and ghost code, “`fix-unif` and `fix-sim` on the order on runs”, revision
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.RunUniformity

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

variable {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

namespace Proofs

section

variable {h : A → Tree (thrSigF 𝔸 Fml S).R A'} (H : UnifHypRev M sem J J' sd c c' τ)
  (impl : Represents M sem J J' sd h τ)
  {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml}
  (hd : sd ⊆ D) (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
  (hx : (a, p) ∈ J D)

include H impl hd ha hx

omit H impl hd ha hx in
private theorem valid {X : Type u} [Nominal 𝔸 X] {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {v : Tree (thrSigF 𝔸 Fml S).R X} (s : M.SafeDRev sem Q (fun _ => ∅) D v p) :
    ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D v p :=
  (s.conseq (fun _ _ _ => Set.mem_univ _) (fun _ => subset_rfl)).validRuns
    (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)

private theorem continue_map {X : Type u} [Nominal 𝔸 X] {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {k : A' → Tree (thrSigF 𝔸 Fml S).R X} (hk : FunSupports (↑sd : Set 𝔸) k)
    (safe : ∀ U b q, sd ⊆ U → Supports (↑U : Set 𝔸) (Tree.ret b : Tree (thrSigF 𝔸 Fml S).R A') →
      (b, q) ∈ J' U → M.SafeDRev sem Q (fun _ => ∅) U (k b) q) :
    EquivRet M sem D (Tree.bind (h a) k) (k (τ a)) p := by
  have v := Machine.SafeDRev.bind hk hd (impl.safe D a p hd ha hx)
    (fun U b q sub => safe U b q (hd.trans sub))
  have v' := safe D (τ a) p hd (supports_ret_image H.hτs hd ha) (H.hτJ D a p hx)
  rw [← Tree.ret_bind (τ a) k] at v' ⊢
  exact EquivRet.bind_left H.hW H.hM H.hE H.hI H.hsem hk hd (impl.equiv D a p hd ha hx)
    (valid v) (valid v')

theorem initial_map :
    EquivRet M sem D (Tree.bind (h a) (Tree.dagger c')) (Tree.dagger c' (τ a)) p := by
  exact continue_map H impl hd ha hx H.hcs'.dagger
    (fun _ _ _ dh bh hJ => Machine.SafeDRev.dagger H.hcs' H.hc' dh bh hJ)

theorem round_map :
    EquivRet M sem D (Tree.bind (c a) (Machine.hat h)) (Tree.bind (h a) c') p ↔
      EquivRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p := by
  let inj : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A') := fun z => Tree.ret (Sum.inr z)
  have hi : FunSupports (↑sd : Set 𝔸) inj := by
    intro π _ z
    exact Tree.smul_ret _ _
  have hs : FunSupports (↑sd : Set 𝔸) (Machine.hat (Y := Y) h) := by
    intro π hp z
    cases z with
    | inl y => exact Tree.smul_ret _ _
    | inr x => exact (impl.support.bind hi) π (by simpa using hp) x
  have hc := H.hc D a p hd ha hx
  have step : ∀ U (z : Y ⊕ A) q, D ⊆ U →
      Supports (↑U : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) →
      (z, q) ∈ sumPost Set.univ (J U) → EquivRet M sem U (Machine.hat h z) (Tree.rmap τ z) q := by
    rintro U (y | x) q hu hz hm
    · exact EquivR.refl (valid (Q := fun _ => Set.univ)
        (Machine.safeD_retRev (Machine.supports_ret_inl.mpr (Machine.supports_ret_inl.mp hz)) trivial))
    · exact continue_map (Q := fun _ => Set.univ) H impl (hd.trans hu)
        (Machine.supports_ret_inr.mp hz) hm hi
        (fun _ _ _ _ hb _ => Machine.safeD_retRev (Machine.supports_ret_inr.mpr hb) trivial)
  have left : EquivRet M sem D (Tree.bind (c a) (Machine.hat h)) (Tree.bind (c a) (Tree.rmap τ)) p :=
    ⟨LeR.bind_right H.hW H.hM H.hE H.hI H.hsem (sumPost_mono H.hJ) (fun _ _ _ => subset_rfl)
        hs (funSupports_rmap H.hτs) hd hc (fun u v r d hz hj => (step u v r d hz hj).1),
     LeR.bind_right H.hW H.hM H.hE H.hI H.hsem (sumPost_mono H.hJ) (fun _ _ _ => subset_rfl)
        (funSupports_rmap H.hτs) hs hd hc (fun u v r d hz hj => (step u v r d hz hj).2)⟩
  have right := continue_map H impl hd ha hx H.hcs' H.hc'
  exact ⟨fun e => left.symm.trans (e.trans right), fun e => left.trans (e.trans right.symm)⟩

end

variable {J₀ : Set (A × Part 𝔸 W Fml)} {h : A → Tree (thrSigF 𝔸 Fml S).R A'}
  (H : UnifHypRev M sem (Machine.namesPost J₀) J' sd c c' τ)
  (stable : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
  (impl : Represents M sem (Machine.namesPost J₀) J' sd h τ)
  (square : ∀ D a p, sd ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
    (a, p) ∈ Machine.namesPost J₀ D → EquivRet M sem D (Tree.bind (c a) (Machine.hat h)) (Tree.bind (h a) c') p)

include H stable impl square

theorem sim_map_iff :
    (∀ x p, (x, p) ∈ J₀ → ∀ D : Finset 𝔸, sd ∪ supp x ∪ supp p ⊆ D →
      EquivRet M sem D (Tree.dagger c x) (Tree.bind (h x) (Tree.dagger c')) p) ↔
    UniformSwap.NoIsolation M sem J₀ sd c τ := by
  have e : ∀ D a p, sd ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
      (a, p) ∈ Machine.namesPost J₀ D → EquivRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p :=
    fun D a p hd ha hx => (round_map H impl hd ha hx).mp (square D a p hd ha hx)
  have S₀ : UniformSwap.Square M sem J₀ J' sd c c' τ := by
    refine ⟨H, stable, ?_⟩
    intro D a p hd ha hx
    exact (e D a p hd ha hx).1.leS
      ((H.safe_rmap hd (H.hc D a p hd ha hx)).conseq (fun _ _ _ => Set.mem_univ _) (fun _ => subset_rfl))
      ((H.hc' D (τ a) p hd (supports_ret_image H.hτs hd ha) (H.hτJ D a p hx)).conseq
        (fun _ _ _ => Set.mem_univ _) (fun _ => subset_rfl))
  constructor
  · intro full
    apply S₀.noIsolation
    apply S₀.swaps_of_equiv
    intro x p mem D names
    obtain ⟨h, hp⟩ := Finset.union_subset_iff.mp names
    obtain ⟨hd, ha⟩ := Finset.union_subset_iff.mp h
    have hx : (x, p) ∈ Machine.namesPost J₀ D := ⟨mem, hp⟩
    have ret : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R A) :=
      supports_ret_selfD16 (supports_iff_supp.mpr ha)
    have both := (full x p mem D names).trans (initial_map H impl hd ret hx)
    have u := Machine.SafeDRev.dagger H.hcs H.hc hd ret hx
    have v := Machine.SafeDRev.dagger H.hcs' H.hc' hd (supports_ret_image H.hτs hd ret) (H.hτJ D x p hx)
    exact ⟨both.1.leS u v, both.2.leS v u⟩
  · intro ok x p mem D names
    obtain ⟨hs, hp⟩ := Finset.union_subset_iff.mp names
    obtain ⟨hd, ha⟩ := Finset.union_subset_iff.mp hs
    have hx : (x, p) ∈ Machine.namesPost J₀ D := ⟨mem, hp⟩
    have ret : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R A) :=
      supports_ret_selfD16 (supports_iff_supp.mpr ha)
    have fw := (forward_iff H (fun a b c d f g => (e a b c d f g).1) hd ret hx).mpr (S₀.forward ok mem names)
    have rev := LeRet.unif' H (fun a b c d f g => (e a b c d f g).2) hd ret hx
    exact EquivR.trans ⟨fw, rev⟩ (initial_map H impl hd ret hx).symm

theorem sim_map (keep : KeepsNames sd J₀ τ) {x : A} {p : Part 𝔸 W Fml} (mem : (x, p) ∈ J₀)
    {D : Finset 𝔸} (names : sd ∪ supp x ∪ supp p ⊆ D) :
    EquivRet M sem D (Tree.dagger c x) (Tree.bind (h x) (Tree.dagger c')) p := by
  apply (sim_map_iff H stable impl square).mpr _ x p mem D names
  exact fun a p h k hk hn _ => hn (keep a p h hk)

end Proofs

end SSA.Pool.RunUniformity
