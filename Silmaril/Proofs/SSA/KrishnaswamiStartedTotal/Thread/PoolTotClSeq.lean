module

public import Silmaril.SSA.KrishnaswamiStartedTotal.Thread.PoolTotBelow.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidSeq.Thms

/-!
**Neel Krishnaswami**, SSA-v2, `lean/SSA/SC/Thread/PoolTotClSeq.lean` at `5f8fd950`.
See the [notice](../../../../../NOTICES/KrishnaswamiSSA/README.md) and
[version guide](../../../../../docs/ssa/ssa-v2/krishnaswami-started-total.md).
-/

public section

universe u

namespace SSA.V5f8fd950.SC.Pool

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ}

theorem TotCl.proof_ret {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml} {D : Finset 𝔸} {x : X}
    {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hQ : ∀ O D₁ D₂, D₁ ⊆ D₂ → Q O D₁ ⊆ Q O D₂)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X))
    (hm : (x, p) ∈ Q O D) : TotCl M sem lvl Q Sp D (Tree.ret x) p m O :=
  TotCl.step (ValidRuns.ret hx fun D' hD => ⟨O, hQ O D D' hD hm⟩) (Machine.safeDTF_retRev hx hm)

theorem TotCl.proof_bind (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {d : X → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    {Q : PostT 𝔸 W Fml X} {Q' : PostT 𝔸 W Fml Y} {Sp : PostP 𝔸 W Fml}
    {sd : Finset 𝔸} (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D)
    (hc : TotCl M sem lvl Q Sp D c p m O)
    (hk : ∀ O' D' x p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) →
      (x, p') ∈ Q O' D' → TotCl M sem lvl Q' Sp D' (d x) p' m O') :
    TotCl M sem lvl Q' Sp D (Tree.bind c d) p m O := by
  have hvb : ∀ {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml} {D : Finset 𝔸}
      {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ}
      (Q' : PostT 𝔸 W Fml Y), sd ⊆ D →
      ValidRuns M sem (fun D' => {y | ∃ O', y ∈ Q O' D'}) (fun D' => {r | ∃ O', r ∈ Sp O' D'}) D
        c p →
      (∀ O' D' x p', D ⊆ D' →
        Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) →
        (x, p') ∈ Q O' D' → TotCl M sem lvl Q' Sp D' (d x) p' m O') →
      ValidRuns M sem (fun D' => {y | ∃ O', y ∈ Q' O' D'}) (fun D' => {r | ∃ O', r ∈ Sp O' D'}) D
        (Tree.bind c d) p :=
    fun Q' hsd hv hk => ValidRuns.bind hW hM hE hI hsem hd hsd hv
      fun D' z r hD hz hm => (hk hm.choose D' z r hD hz hm.choose_spec).validRuns
  refine TotCl.induction (P := fun Q Sp D c p m O => ∀ Q' : PostT 𝔸 W Fml Y, sd ⊆ D →
    (∀ O' D' x p', D ⊆ D' → Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) →
      (x, p') ∈ Q O' D' → TotCl M sem lvl Q' Sp D' (d x) p' m O') →
    TotCl M sem lvl Q' Sp D (Tree.bind c d) p m O) ?_ ?_ ?_ hc Q' hsd hk
  · intro Q Sp D c p m O hv hns Q' hsd hk
    exact TotCl.of_not_hasStart (hvb Q' hsd hv hk) fun h => hns h.cast
  · intro Q Sp D c p m O hv hF Q' hsd hk
    have hb := hvb Q' hsd hv hk
    rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
    · exact (hF.bot rfl trivial).elim
    · rw [Tree.ret_bind]
      exact hk O D x p subset_rfl hF.sup (hF.ret x rfl)
    · have hsup := Tree.supports_bind hF.sup hd
      rw [← Finset.coe_union, Tree.bind_node] at hsup
      rw [Tree.bind_node] at hb ⊢
      exact TotCl.step hb (hF.node_map
        (supports_mono (Finset.union_subset subset_rfl hsd) hsup) id
        (fun D' r p' O' hD h => h.2 Q' (hsd.trans hD) fun O'' D'' x p'' hD' =>
          hk O'' D'' x p'' (hD.trans hD'))
        (fun D' r p' Qf hD h => h.2 (fun _ _ => ∅) (hsd.trans hD)
          fun _ _ _ _ _ _ hm => False.elim hm))
  · intro Q Sp D c p m O hv hB Q' hsd hk
    have hb := hvb Q' hsd hv hk
    obtain ⟨Z, iZ, c₀, c₀', k, D₁, rfl, hD, hkS, hle, -, hP⟩ := hB
    rw [Tree.bind_assoc] at hb ⊢
    refine TotCl.below hb hD (fun π hπ z => ?_) hle ?_
    · rw [Tree.smul_bind, hkS π hπ z]
      congr 1
      funext x
      rw [hd π (fun a ha => hπ a (Finset.mem_coe.2 (hsd.trans hD (Finset.mem_coe.1 ha)))),
        smul_inv_smul]
    · rw [← Tree.bind_assoc]
      exact hP Q' (hsd.trans hD) fun O' D' x p' hD' => hk O' D' x p' (hD.trans hD')

theorem TotCl.proof_hasStart (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ}
    {O : Finset ℕ} {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml}
    (hQ : ∀ O D₁ D₂, D₁ ⊆ D₂ → Q O D₁ ⊆ Q O D₂) (h : TotCl M sem lvl Q Sp D c p m O) :
    TotCl M sem lvl (fun O D => {y | y ∈ Q O D ∧ HasStart S X sem ∅ y.2}) Sp D c p m O := by
  have hb := TotCl.proof_bind hW hM hE hI hsem (d := Tree.ret) (sd := ∅)
    (Q' := fun O D => {y | y ∈ Q O D ∧ HasStart S X sem ∅ y.2})
    (fun π _ x => Tree.smul_ret π x) (Finset.empty_subset _) h
    fun O' D' x p' _ hx hm => by
      by_cases hs : HasStart S X sem D' p'
      · exact TotCl.proof_ret (fun O D₁ D₂ h12 y hy => ⟨hQ O D₁ D₂ h12 hy.1, hy.2⟩) hx ⟨hm, hs.any⟩
      · exact TotCl.of_not_hasStart (ValidRuns.of_not_hasStart hs hx) hs
  rwa [Tree.bind_ret] at hb

theorem TotCl.proof_dagger (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {ι : Type*} {r : ι → ι → Prop} (hr : WellFounded r)
    {c : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)} {sc : Finset 𝔸}
    (hcs : FunSupports (↑sc : Set 𝔸) c) {Q : PostT 𝔸 W Fml Y} {J : ι → PostT 𝔸 W Fml X}
    {Sp : PostP 𝔸 W Fml} {m : WithTop ℕ}
    (hQ : ∀ O D₁ D₂, D₁ ⊆ D₂ → Q O D₁ ⊆ Q O D₂)
    (hc : ∀ n O D x p, sc ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) → (x, p) ∈ J n O D →
      TotCl M sem lvl (fun O D => sumPost (Q O D) {y | ∃ n', r n' n ∧ y ∈ J n' O D}) Sp D
        (c x) p m O)
    {n : ι} {D : Finset 𝔸} {x : X} {p : Part 𝔸 W Fml} {O : Finset ℕ} (hsc : sc ⊆ D)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X))
    (hm : (x, p) ∈ J n O D) :
    TotCl M sem lvl Q Sp D (Tree.dagger c x) p m O := by
  induction n using hr.induction generalizing D x p O with
  | _ n ih =>
    rw [Tree.dagger_fix]
    refine TotCl.proof_bind hW hM hE hI hsem hcs.resume hsc (hc n O D x p hsc hx hm)
      fun O' D' z p' hD hz hz' => ?_
    cases z with
    | inl y => exact TotCl.proof_ret hQ (Machine.supports_ret_inl.1 hz) hz'
    | inr x' =>
      obtain ⟨n', hn', hm'⟩ := hz'
      exact ih n' hn' (hsc.trans hD) (Machine.supports_ret_inr.1 hz) hm'

end SSA.V5f8fd950.SC.Pool
