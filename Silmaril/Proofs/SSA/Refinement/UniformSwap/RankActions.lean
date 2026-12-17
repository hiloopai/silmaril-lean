module

public import Silmaril.SSA.Refinement.UniformSwap.RankRuns.Thms
public import Silmaril.SSA.Refinement.UniformSwap.RankLaws.Thms
public import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankTests

/-!
# Marked observer tests for lock cancellation and swapping thread actions

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6
and refinement §4.14. Uses the run calculus of
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
Adapts his starts and reaches in `Thread/PoolLaw{Join,Detach,DetachFork,ForkFork,Newlock,Release}.lean`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap

open Sys.MarkRank Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml]
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}


namespace Proofs

open Sys.MarkRank.Proofs

variable {a b ℓ : 𝔸} {r : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
  {P Qf R : Fml}

theorem demands_join_join {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D (joinN a (joinN b r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D (joinN b (joinN a r)) p) :
    Demands M sem Sp D (joinN a (joinN b r)) (joinN b (joinN a r)) p := by
  obtain ⟨Qa, pa, hja, -⟩ := hs.unfold.join a _ rfl
  obtain ⟨Qb, pb, hjb, -⟩ := hs'.unfold.join b _ rfl
  intro D₁ sub test E _ T t o q hSt stop fit pass
  exact below_of_isim (jj_isim hSt.env.fresh ⟨Qb, pb, hjb⟩)
    (JJRel.start (sem := sem) (E := E) (t := t) (a := a) (b := b) (r := r) (p := p) (T := T)
      (tk := tokOne t o) (out := FMap.empty) (rest := emp) (q := q) (Finset.Subset.refl D₁)
      (hSt.part (mem_supp_of_hdl hja))) test pass

section Detach

variable {k : ThrKind.{u}} {v : (thrSigF 𝔸 Fml S).Arg (.inr k)}
  {κ : (thrSigF 𝔸 Fml S).R ⟨.inr k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X}

theorem demands_detach_past {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} (hk : k ≠ .fork)
    (hk' : k ≠ .stop)
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D (detachN a (Tree.node ⟨.inr k, v⟩ κ)) p)
    (_hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D
      (Tree.node ⟨.inr k, v⟩ fun x => detachN a (κ x)) p) :
    Demands M sem Sp D (detachN a (Tree.node ⟨.inr k, v⟩ κ))
      (Tree.node ⟨.inr k, v⟩ fun x => detachN a (κ x)) p := by
  obtain ⟨Q, p₀, hj, -, -⟩ := hs.unfold.detach a _ rfl
  intro D₁ sub test E _ T t o q hSt stop fit pass
  exact below_of_isim (da_isim hSt.env.fresh (da_mid hk hk'))
    (DARel.start (sem := sem) (E := E) (t := t) (a := a) (κ := κ)
      (κ' := fun x => detachN a (κ x)) (p := p) (T := T)
      (tk := tokOne t o) (out := FMap.empty) (rest := emp) (q := q) (Finset.Subset.refl D₁)
      (hSt.part (mem_supp_of_hdl hj))) test pass

theorem demands_past_detach {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} (hk : k ≠ .fork)
    (hk' : k ≠ .stop)
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D (detachN a (Tree.node ⟨.inr k, v⟩ κ)) p)
    (_hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D
      (Tree.node ⟨.inr k, v⟩ fun x => detachN a (κ x)) p) :
    Demands M sem Sp D (Tree.node ⟨.inr k, v⟩ fun x => detachN a (κ x))
      (detachN a (Tree.node ⟨.inr k, v⟩ κ)) p := by
  obtain ⟨Q, p₀, hj, hQ, hs₀⟩ := hs.unfold.detach a _ rfl
  intro D₁ sub test E _ T t o q hSt stop fit pass
  exact below_of_isim (db_isimRev hk hk' hj hQ hs₀)
    (DBRel.start (sem := sem) (E := E) (t := t) (a := a) (κ := κ) (p := p) (Q := Q) (T := T)
      (tk := tokOne t o) (out := FMap.empty) (rest := emp) (q := q) (Finset.Subset.refl D₁)) test pass

end Detach

variable {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X}

theorem demands_detach_fork {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D
      (detachN a (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)) p)
    (_hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D
      (Tree.node ⟨.inr .fork, (P, Qf)⟩ (detachK a κ)) p) :
    Demands M sem Sp D (detachN a (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ))
      (Tree.node ⟨.inr .fork, (P, Qf)⟩ (detachK a κ)) p := by
  obtain ⟨Q, p₀, hj, -, -⟩ := hs.unfold.detach a _ rfl
  intro D₁ sub test E _ T t o q hSt stop fit pass
  exact below_of_isim (da_isim hSt.env.fresh daf_mid)
    (DARel.start (sem := sem) (E := E) (t := t) (a := a) (κ := κ) (κ' := detachK a κ)
      (p := p) (T := T) (tk := tokOne t o) (out := FMap.empty) (rest := emp) (q := q)
      (Finset.Subset.refl D₁) (hSt.part (mem_supp_of_hdl hj))) test pass

theorem demands_fork_detach {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D
      (detachN a (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)) p)
    (_hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D
      (Tree.node ⟨.inr .fork, (P, Qf)⟩ (detachK a κ)) p) :
    Demands M sem Sp D (Tree.node ⟨.inr .fork, (P, Qf)⟩ (detachK a κ))
      (detachN a (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)) p := by
  obtain ⟨Q, p₀, hj, hQ, hs₀⟩ := hs.unfold.detach a _ rfl
  intro D₁ sub test E _ T t o q hSt stop fit pass
  exact below_of_isim (dfb_isimRev hj hQ hs₀)
    (DFRel.start (sem := sem) (E := E) (t := t) (a := a) (κ := κ) (p := p) (Q := Q) (T := T)
      (tk := tokOne t o) (out := FMap.empty) (rest := emp) (q := q) (Finset.Subset.refl D₁)
      (hSt.part (mem_supp_of_hdl hj))) test pass

theorem demands_acquire_release (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {R : Fml} {p₀ : Part 𝔸 W Fml}
    (hfull : Join p₀ (cell W ℓ (LCell.full false R)) p)
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D (acquireN ℓ (releaseN ℓ r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D r p) :
    MarkEq M sem (fun _ => Set.univ) Sp D (acquireN ℓ (releaseN ℓ r)) r p := by
  refine ⟨hs, hs', ?_, ?_⟩
  · intro U sub test E act T t o q st stop fit pass
    exact below_of_isim ar_isim
      (ARRel.start (sem := sem) (ℓ := ℓ) (E := E) (t := t) (r := r) (p := p) (T := T)
        (tk := tokOne t o) (out := FMap.empty) (rest := emp) (q := q) (Finset.Subset.refl U)) test pass
  · intro U sub test E act T t o q st stop fit pass
    obtain ⟨V, names, steps⟩ := ar_sreach (D := U) hfull (fits_one_iff.mp fit)
    exact pre test steps.reach (of_sim (more_sim hW hE hsem st.env V)
      (moreRel_one (st.known (hs'.supports.mono (Finset.coe_subset.mpr sub))) names) test pass)

theorem demands_newlock_destroy (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D (newlockN R fun ℓ => destroyN ℓ r) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D r p) :
    MarkEq M sem (fun _ => Set.univ) Sp D (newlockN R fun ℓ => destroyN ℓ r) r p := by
  refine ⟨hs, hs', ?_, ?_⟩
  · intro U sub test E act T t o q st stop fit pass
    exact below_of_isim nd_isim
      (NDRel.start (R := R) (E := E) (t := t) (r := r) (p := p) (T := T)
        (tk := tokOne t o) (out := FMap.empty) (rest := emp) (q := q) (Finset.Subset.refl U)) test pass
  · intro U sub test E act T t o q st stop fit pass
    obtain ⟨V, names, steps⟩ := nd_sreachRev (D := U) hs (fits_one_iff.mp fit)
    exact pre test steps.reach (of_sim (more_sim hW hE hsem st.env V)
      (moreRel_one (st.known (hs'.supports.mono (Finset.coe_subset.mpr sub))) names) test pass)

section ForkSwap

variable {P₁ Q₁ P₂ Q₂ : Fml} {k₁ k₂ : Tree (thrSigF 𝔸 Fml S).R X}
  {cont : 𝔸 → 𝔸 → Tree (thrSigF 𝔸 Fml S).R X}

theorem demands_fork_fork (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸}
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (forkN P₁ Q₁ k₁ fun a => forkN P₂ Q₂ k₂ fun b => cont a b) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (forkN P₂ Q₂ k₂ fun b => forkN P₁ Q₁ k₁ fun a => cont a b) p) :
    Demands M sem (fun _ => ∅) D (forkN P₁ Q₁ k₁ fun a => forkN P₂ Q₂ k₂ fun b => cont a b)
      (forkN P₂ Q₂ k₂ fun b => forkN P₁ Q₁ k₁ fun a => cont a b) p := by
  intro U sub test E act T t o q st stop fit pass
  have known := st.known (hs.supports.mono (Finset.coe_subset.mpr sub))
  exact below_of_isim (ff_isim hW hE hsem st.env)
    (FFRel.start (Finset.Subset.refl _) (Finset.Subset.refl _) known
      (hs'.weaken sub (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl))) test pass

end ForkSwap

end Proofs

end SSA.Pool.UniformSwap
