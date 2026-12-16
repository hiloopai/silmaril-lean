module

public import Silmaril.SSA.Refinement.Reorder.Thms
public import Silmaril.SSA.KrishnaswamiB387.Thread.PoolLawForkPast.Thms
import Silmaril.Proofs.SSA.Refinement.Reorder.Swap

/-! Adapted from Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Thread/PoolLawForkFirst.lean`.
See `NOTICES/KrishnaswamiSSA`. The run invariant uses local fault freedom. -/

public section

namespace SSA.Refinement.Reorder.Proofs

universe u

open Nom SepAlg Pool NoFault
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

variable {E : Pool.Env 𝔸 W Fml X}

section Body

variable {a t : 𝔸} {Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {Zd : Type u} {r : Zd → Tree (thrSigF 𝔸 Fml S).R X} {x : Tree (thrSigF 𝔸 Fml S).R Zd}
  {pp pp' pq ps : Part 𝔸 W Fml} {σ τ : Cfg 𝔸 S W Fml X} {g z' : Part 𝔸 W Fml}
  {ca : Tree (thrSigF 𝔸 Fml S).R X} {k k' : Zd → Tree (thrSigF 𝔸 Fml S).R X}

theorem not_join {ct : Tree (thrSigF 𝔸 Fml S).R X}
    (h : FJThr a t Q (x.bind k) ct ca pp pp' pq ps σ τ) (hF : FitsAt sem τ g z')
    {Qr : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D₀ : Finset 𝔸} (hsafe : M.SafeDFRev sem (fun _ _ _ _ _ => True) Qr Sp D₀ (x.bind k) ps) {b : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .join, b⟩ → Tree (thrSigF 𝔸 Fml S).R Zd}
    (hx : x = Tree.node ⟨.inr .join, b⟩ κ) : b ≠ a := by
  rintro rfl
  obtain ⟨Qf, p₀, hj, -⟩ := hsafe.join b _ (by rw [hx, Tree.bind_node])
  have h1 : ps.2.1.val b = some ⟨Qf⟩ := hdl_sub ⟨p₀, hj⟩
  rw [h.no_hdl_s hF] at h1
  cases h1

theorem not_detach {ct : Tree (thrSigF 𝔸 Fml S).R X}
    (h : FJThr a t Q (x.bind k) ct ca pp pp' pq ps σ τ) (hF : FitsAt sem τ g z')
    {Qr : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D₀ : Finset 𝔸} (hsafe : M.SafeDFRev sem (fun _ _ _ _ _ => True) Qr Sp D₀ (x.bind k) ps) {b : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .detach, b⟩ → Tree (thrSigF 𝔸 Fml S).R Zd}
    (hx : x = Tree.node ⟨.inr .detach, b⟩ κ) : b ≠ a := by
  rintro rfl
  obtain ⟨Qf, p₀, hj, -⟩ := hsafe.detach b _ (by rw [hx, Tree.bind_node])
  have h1 : ps.2.1.val b = some ⟨Qf⟩ := hdl_sub ⟨p₀, hj⟩
  rw [h.no_hdl_s hF] at h1
  cases h1

variable {B N : Finset 𝔸} {τ' : Cfg 𝔸 S W Fml X}

theorem step_down_body
    (h : FJThr a t Q (x.bind r) (x.bind fun v => joinN a (r v)) ca pp pp' pq ps σ τ)
    (hx : Tree.ChildStops x) {D' : Finset 𝔸}
    (hsafe : M.SafeDFRev sem (fun _ _ _ _ _ => True) (fun _ => Set.univ) (fun _ => ∅) D' (x.bind r) ps)
    (hF : FitsAt sem τ g z') {s : 𝔸} (hs : Step M sem τ g s B N τ') (hsa : s ≠ a) (haB : a ∉ B)
    (hd : Disjoint B D') (hret : ∀ v, x = Tree.ret v → s ≠ t) :
    ∃ (σ' : Cfg 𝔸 S W Fml X) (z : Part 𝔸 W Fml) (x' : Tree (thrSigF 𝔸 Fml S).R Zd)
      (pp₁ pp₁' ps₁ : Part 𝔸 W Fml), FitsAt sem σ g z ∧ z.1 = z'.1 ∧ Step M sem σ g s B N σ' ∧
        FJThr a t Q (x'.bind r) (x'.bind fun v => joinN a (r v)) ca pp₁ pp₁' pq ps₁ σ' τ' ∧
        Tree.ChildStops x' := by
  by_cases hst : s = t
  · rw [hst] at hs
    have step : ∀ (hnr : ∀ v, x ≠ Tree.ret v)
        (hns : ∀ κ, x ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ),
        ∃ (σ' : Cfg 𝔸 S W Fml X) (z : Part 𝔸 W Fml) (x' : Tree (thrSigF 𝔸 Fml S).R Zd)
          (pp₁ pp₁' ps₁ : Part 𝔸 W Fml), FitsAt sem σ g z ∧ z.1 = z'.1 ∧
            Step M sem σ g s B N σ' ∧
            FJThr a t Q (x'.bind r) (x'.bind fun v => joinN a (r v)) ca pp₁ pp₁' pq ps₁ σ' τ' ∧
            Tree.ChildStops x' := by
      intro hnr hns
      obtain ⟨σ', α, κ, b, pp₁, pp₁', ps₁, z, hxe, hFσ, ez, hstepσ, hM'⟩ :=
        step_par_down h hx hnr hns hF hs haB hsafe hd
      rw [hst]
      exact ⟨σ', z, κ b, pp₁, pp₁', ps₁, hFσ, ez, hstepσ, hM', (hxe ▸ hx).sub b⟩
    rcases Tree.cases x with rfl | ⟨v, rfl⟩ | ⟨α, κ, rfl⟩
    · exact step (fun v => Tree.bot_ne_ret v) (fun κ => Tree.bot_ne_node _ κ)
    · exact (hret v rfl hst).elim
    · have hnr : ∀ v, Tree.node α κ ≠ Tree.ret v := fun v e => Tree.ret_ne_node _ _ _ e.symm
      by_cases hns : ∀ κ', Tree.node α κ ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ'
      · exact step hnr hns
      · obtain ⟨κ', e⟩ := not_forall_not.1 hns
        have h1 := hsafe.stop _ (by rw [e, Tree.bind_node])
        exact absurd h1 (Set.notMem_empty _)
  · obtain ⟨σ', z, hFσ, ez, hstepσ, hM'⟩ := h.step_other_down hF hs hst hsa haB
    exact ⟨σ', z, x, pp, pp', ps, hFσ, ez, hstepσ, hM', hx⟩


end Body

end SSA.Refinement.Reorder.Proofs
