module

public import Silmaril.SSA.RunCong.Iter.Defs
import Silmaril.Proofs.SSA.RunCong.Iter.Cut

/-!
**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §4.15 row 2,
`212a869c4e9041f8e76f2ae708ad5dfabe25f039`. See `NOTICES/KrishnaswamiSSA`.
Silmaril, 2026-12-17. Adapt the finite argument of SC `PoolLoopCong`
and `PoolLeRLoop` to the postcondition on reachable results.
-/

public section

universe u

namespace SSA.Pool

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {A Y : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 Y]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c c' : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}

namespace Iter.Proofs

variable {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml}

/-- An invariant on the *actual* results of every finite iteration. -/
theorem valid_rounds (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂) (hcs : FunSupports (↑sd : Set 𝔸) c)
    (hc : BodyValid M sem J sd c) (n : ℕ) : BodyValid M sem J sd (Tree.rounds c n) := by
  induction n with
  | zero =>
    intro D a p _ ha hm
    exact ValidRuns.ret (Machine.supports_ret_inr.2 ha) (fun D' h => hJ D D' h hm)
  | succ n ih =>
    intro D a p hsd ha hm
    refine ValidRuns.bind hW hM hE hI hsem (funSupports_round (funSupports_rounds hcs n))
      hsd (hc D a p hsd ha hm) ?_
    intro D' z p' hD hz hmem
    cases z with
    | inl _ => exact ValidRuns.ret hz (fun _ _ => trivial)
    | inr a' => exact ih D' a' p' (hsd.trans hD) (Machine.supports_ret_inr.1 hz) hmem

variable (H : RoundsHyp M sem J sd c c')

include H in
theorem mono {sd' : Finset 𝔸} (h : sd ⊆ sd') : RoundsHyp M sem J sd' c c' :=
  { H with
    hcs := H.hcs.mono (Finset.coe_subset.mpr h)
    hcs' := H.hcs'.mono (Finset.coe_subset.mpr h)
    hc := fun D a p hs => H.hc D a p (h.trans hs)
    hc' := fun D a p hs => H.hc' D a p (h.trans hs)
    rounds := fun D a p hs => H.rounds D a p (h.trans hs) }

variable (hsd : sd ⊆ D) (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
  (hm : (a, p) ∈ J D)

include H hsd ha hm

theorem validL : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger c a) p :=
  ValidRuns.dagger H.hW H.hM H.hE H.hI H.hsem (fun _ _ _ => subset_rfl) H.hcs H.hc hsd ha hm

theorem validR : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger c' a) p :=
  ValidRuns.dagger H.hW H.hM H.hE H.hI H.hsem (fun _ _ _ => subset_rfl) H.hcs' H.hc' hsd ha hm

/-- Bind both finite prefixes to the right-hand loop. -/
theorem cutOff {n m : ℕ} (hle : LeRet M sem D (Tree.rounds c n a) (Tree.rounds c' m a) p) :
    LeRet M sem D (Tree.cutOff c (Tree.dagger c') n a) (Tree.dagger c' a) p := by
  have hk : ∀ D' (z : Y ⊕ A) r, D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) →
      (z, r) ∈ sumPost Set.univ (J D') →
      ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D' (Sum.elim Tree.ret (Tree.dagger c') z) r := by
    intro D' z r hD hz hmem
    cases z with
    | inl _ => exact ValidRuns.ret (Machine.supports_ret_inl.1 hz) (fun _ _ => trivial)
    | inr _ => exact validR H (hsd.trans hD) (Machine.supports_ret_inr.1 hz) hmem
  have hv := valid_rounds H.hW H.hM H.hE H.hI H.hsem H.hJ H.hcs H.hc n D a p hsd ha hm
  have hv' := validR H hsd ha hm
  rw [Tree.dagger_rounds c' m a] at hv' ⊢
  exact LeRet.bind_left H.hW H.hM H.hE H.hI H.hsem H.hcs'.resume hsd hle
    (ValidRuns.bind H.hW H.hM H.hE H.hI H.hsem H.hcs'.resume hsd hv hk) hv'

theorem finite : ShowsFinS M sem (fun _ => ∅) D (Tree.dagger c a) (Tree.dagger c' a) p := by
  constructor
  · rintro E _ D₁ q t T o hD hK hSp hF σ' q' ⟨he, D', hr⟩
    obtain ⟨ℓ, hℓ⟩ := reach_large (Tree.dagger c') hr
    obtain ⟨n, _, hn, _, hle⟩ := H.rounds D a p hsd ha hm ℓ
    obtain ⟨τ', hr', heq⟩ := hℓ n hn
    obtain rfl := heq he
    exact (cutOff H hsd ha hm hle).shows.ends E D₁ q t T o hD hK hSp
      (fits_one_iff.1 hF) _ q' ⟨he, D', hr'⟩
  · rintro E _ D₁ q t T o hD hK hSp hF q' ⟨D', σ', hr⟩
    obtain ⟨ℓ, hℓ⟩ := reach_large (Tree.dagger c') hr
    obtain ⟨n, _, hn, _, hle⟩ := H.rounds D a p hsd ha hm ℓ
    obtain ⟨τ', hr', _⟩ := hℓ n hn
    exact (cutOff H hsd ha hm hle).shows.covers E D₁ q t T o hD hK hSp
      (fits_one_iff.1 hF) q' ⟨D', τ', hr'⟩

theorem stuck : ShowsStuckS M sem (fun _ => ∅) D (Tree.dagger c a) (Tree.dagger c' a) p := by
  intro E _ D₁ q t T o hD hK hSp hF q' hs
  obtain ⟨ℓ, hℓ⟩ := stuck_large (Tree.dagger c') hs
  obtain ⟨n, _, hn, _, hle⟩ := H.rounds D a p hsd ha hm ℓ
  exact (cutOff H hsd ha hm hle).stuck E D₁ q t T o hD hK hSp (fits_one_iff.1 hF) q' (hℓ n hn)

end Iter.Proofs

end SSA.Pool
