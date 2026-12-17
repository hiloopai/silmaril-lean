module

public import Silmaril.SSA.RunCong.Iter.Defs
import Silmaril.Proofs.SSA.RunCong.Iter.Loop
import Silmaril.SSA.RunCong.Bind.Thms

/-!
**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §4.15 row 2,
`212a869c4e9041f8e76f2ae708ad5dfabe25f039`. See `NOTICES/KrishnaswamiSSA`.
Silmaril, 2026-12-17. Adapt SC `PoolLeRLoop` with Krishnaswami's
`LeR.bind_right_runs` from `952b94c28e596adacb74fd2256af33d816556940`.
For the stronger version, close the invariant upwards from supported entries.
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

/-- Enlarge the invariant only from entries where its body premises
can be used. Unconditionally closing under inclusion would introduce
entries whose value had no support at the smaller name set. -/
private def up (S : ActSig.{u}) [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (sd D : Finset 𝔸) : Set (A × Part 𝔸 W Fml) :=
  {e | ∃ K, sd ⊆ K ∧ K ⊆ D ∧ Supports (↑K : Set 𝔸) (Tree.ret e.1 : Tree (thrSigF 𝔸 Fml S).R A) ∧ e ∈ J K}

private theorem valid_up (hW : NomSepAlg.W1 𝔸 W) (hc : BodyValid M sem J sd c) :
    BodyValid M sem (up S J sd) sd c := by
  rintro D a p hsd _ ⟨K, hsK, hKD, ha, hm⟩
  have hv := (hc K a p hsK ha hm).mono hKD
  refine ⟨hv.sup, ?_⟩
  intro E _ D₁ q t T o hD hK hSp hF D' σ' q' hr
  have h := hv.runs E D₁ q t T o hD hK hSp hF D' σ' q' hr
  refine ⟨h.nofault, ?_, h.stop⟩
  intro s z r ho
  obtain ⟨ht, hz⟩ := h.out s z r ho
  refine ⟨ht, ?_⟩
  cases z with
  | inl _ => exact trivial
  | inr a' =>
    have hknown := Known.reach hW hr (hK.known (hv.sup.mono (Finset.coe_subset.2 hD)))
    have hsup := supports_iff_supp.2 (Cfg.supports_out hknown.pool ho).2.1
    exact ⟨D', (hsd.trans hD).trans (reach_names hr), Finset.Subset.refl D',
      supports_ret_selfD16 (fun π hπ => Sum.inr.inj (hsup π hπ)), hz⟩

variable (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
  (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
  (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂)
  (hcs : FunSupports (↑sd : Set 𝔸) c) (hcs' : FunSupports (↑sd : Set 𝔸) c')
  (hc : Iter.BodyValid M sem J sd c) (hc' : Iter.BodyValid M sem J sd c')

include hW hM hE hI hsem hcs hcs' hc hc'

theorem without_growth (hle : ∀ n, BodyLe M sem J sd (Tree.rounds c n) (Tree.rounds c' n))
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml}
    (hsd : sd ⊆ D) (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hm : (a, p) ∈ J D) : LeRet M sem D (Tree.dagger c a) (Tree.dagger c' a) p := by
  have hg : ∀ D₁ D₂, D₁ ⊆ D₂ → up S J sd D₁ ⊆ up S J sd D₂ := by
    rintro D₁ D₂ h _ ⟨K, hs, hk, hx, hm⟩
    exact ⟨K, hs, hk.trans h, hx, hm⟩
  have H : RoundsHyp M sem (up S J sd) sd c c' := by
    refine ⟨hW, hM, hE, hI, hsem, hg, hcs, hcs', valid_up hW hc, valid_up hW hc', ?_⟩
    rintro D₁ a₁ p₁ _ _ ⟨K, hs, hk, hx, hp⟩ n
    exact ⟨n, n, le_rfl, le_rfl, (hle n K a₁ p₁ hs hx hp).mono hk⟩
  exact of_rounds H hsd ha ⟨D, hsd, Finset.Subset.refl D, ha, hm⟩

/-- Change the first round, then the tail. The induction hypothesis
also supplies validity of both tails at every reachable result. -/
theorem rounds (hle : BodyLe M sem J sd c c') (n : ℕ) :
    BodyLe M sem J sd (Tree.rounds c n) (Tree.rounds c' n) := by
  induction n with
  | zero =>
    intro D a p _ ha _
    exact LeR.refl (ValidRuns.ret (Machine.supports_ret_inr.2 ha) (fun _ _ => trivial))
  | succ n ih =>
    intro D a p hsd ha hm
    let d := Sum.elim (fun y : Y => Tree.ret (Sum.inl y)) (Tree.rounds c n)
    let d' := Sum.elim (fun y : Y => Tree.ret (Sum.inl y)) (Tree.rounds c' n)
    have hd : FunSupports (↑sd : Set 𝔸) d := funSupports_round (funSupports_rounds hcs n)
    have hd' : FunSupports (↑sd : Set 𝔸) d' := funSupports_round (funSupports_rounds hcs' n)
    have hk : ∀ D' z r, D ⊆ D' →
        Supports (↑D' : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) →
        (z, r) ∈ sumPost Set.univ (J D') → LeRet M sem D' (d z) (d' z) r := by
      intro D' z r hD hz hmem
      cases z with
      | inl _ => exact LeR.refl (ValidRuns.ret hz (fun _ _ => trivial))
      | inr _ => exact ih D' _ r (hsd.trans hD) (Machine.supports_ret_inr.1 hz) hmem
    have htail := LeR.bind_right_runs hW hM hE hI hsem hd hd' hsd (hc' D a p hsd ha hm) hk
    have hv := ValidRuns.bind hW hM hE hI hsem hd hsd (hc D a p hsd ha hm)
      (fun D' z r hD hz hmem => (hk D' z r hD hz hmem).valid)
    exact (LeRet.bind_left hW hM hE hI hsem hd hsd (hle D a p hsd ha hm) hv htail.valid).trans htail

include hJ in
theorem from_bodies (hle : BodyLe M sem J sd c c') : RoundsHyp M sem J sd c c' :=
  ⟨hW, hM, hE, hI, hsem, hJ, hcs, hcs', hc, hc', fun D a p hs ha hp n =>
    ⟨n, n, le_rfl, le_rfl, rounds hW hM hE hI hsem hcs hcs' hc hc' hle n D a p hs ha hp⟩⟩

end Iter.Proofs

end SSA.Pool
