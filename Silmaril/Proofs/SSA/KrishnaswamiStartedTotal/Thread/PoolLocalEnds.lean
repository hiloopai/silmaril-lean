module

public import Silmaril.SSA.KrishnaswamiStartedTotal.Thread.PoolTotClDiv.Thms
public import Silmaril.SSA.KrishnaswamiLocalEnds.Thread.PoolLocalEnds.Thms

/-!
**Neel Krishnaswami**, SSA-v2, `lean/SSA/SC/Thread/PoolLocalEnds.lean` at `5f8fd950`.
See the [notice](../../../../../NOTICES/KrishnaswamiSSA/README.md) and
[version guide](../../../../../docs/ssa/ssa-v2/krishnaswami-started-total.md).
-/

public section

universe u

namespace SSA.V5f8fd950.SC.Pool

open _root_.SSA.Pool
open _root_.SSA.Vf103e7f4.SC.Pool (safeDTot_of_local_runs)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem TotCl.proof_safeDTot_of_local (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    {lvl lvl' : Fml → ℕ} (hlvl : ∀ (π : FinPerm 𝔸) (φ : Fml), lvl' (π • φ) = lvl' φ)
    {Q : PostT 𝔸 W Fml X} {m : WithTop ℕ} {O : Finset ℕ} (m' : WithTop ℕ) (O' : Finset ℕ)
    (hst : HasStart S X sem D p) (hloc : Machine.Acts (M.LocalNode Fml) c) (hp : supp p ⊆ D)
    (hs : TotCl M sem lvl Q (fun _ _ => ∅) D c p m O) :
    M.SafeDTotRev True sem lvl' (Machine.namesPostT fun _ => Set.univ)
      (Machine.namesStopT fun _ => Set.univ) D c p m' O' := by
  obtain ⟨D₁, g, t, T, o, hD, hK, hF⟩ := hst.quiet
  have hv := hs.validRuns
  have hSp : StopOk sem (fun D' => {r | ∃ O', r ∈ (fun _ _ => ∅ : PostP 𝔸 W Fml) O' D'}) o :=
    StopOk.anti (fun _ r hr => by obtain ⟨_, hr⟩ := hr; exact hr) (stopOk_empty o)
  have h1 : M.SafeDTotRev True sem lvl' (fun _ _ => Set.univ) (fun _ _ => Set.univ) D₁ c p m' O' :=
    safeDTot_of_local_runs hW hsem hnb (E := SSA.Pool.Env.quiet 𝔸 W Fml X) lvl' m' O' hloc
      (hK.known (hv.sup.mono (Finset.coe_subset.2 hD))) (hF c)
      (fun u' hr => (hv.runs (SSA.Pool.Env.quiet 𝔸 W Fml X) D₁ g t T o hD hK hSp (hF c) u'.1 u'.2.1
        u'.2.2 hr).nofault)
      (fun u' hr hd => hs.not_divAt hW hM hE hI hsem hD hK hSp (hF c) u'.2.2
        ⟨u'.1, u'.2.1, hr, hd⟩)
  have e : D ∪ D₁ = D₁ := Finset.union_eq_right.2 hD
  exact Machine.SafeDTotRev.forget_names hE hW hsem hlvl (s := D₁)
    (Q₀ := fun _ => Set.univ) (S₀ := fun _ => Set.univ)
    (fun _ π _ => Set.smul_set_univ) (fun _ π _ => Set.smul_set_univ) hv.sup hp (e.symm ▸ h1)

section NoStart

variable {lvl : Fml → ℕ} {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml} {m : WithTop ℕ}
  {O : Finset ℕ}

theorem TotCl.proof_bot_of_not_hasStart (h : ¬ HasStart S X sem D p) {x : X}
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X))
    (hQ : (x, p) ∈ Q O D) : TotCl M sem lvl Q Sp D ⊥ p m O :=
  TotCl.of_le (ValidRuns.of_not_hasStart h fun π _ => Tree.smul_bot π) subset_rfl
    (LeR.of_not_hasStart h (fun π _ => Tree.smul_bot π) hx)
    (TotCl.step (ValidRuns.of_not_hasStart h hx) (Machine.safeDTF_retRev hx hQ))

end NoStart

end SSA.V5f8fd950.SC.Pool
