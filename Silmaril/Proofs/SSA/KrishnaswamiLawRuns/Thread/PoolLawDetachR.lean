module

public import Silmaril.SSA.KrishnaswamiStageOps.Thread.PoolLawDetachR.Thms
public import Silmaril.SSA.KrishnaswamiLawRuns.Thread.PoolLawDetach.Thms
public import Silmaril.SSA.KrishnaswamiLawRuns.Thread.PoolLawDetachFork.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawDetachR.lean
   Revision 85c8a51549491e30ec0193ed6b5333229ba071b8. See docs/ssa/ssa-v2/comparisons/krishnaswami-law-runs.md. -/

public section

universe u

namespace SSA

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

namespace LawRuns.SC.Pool.Proofs

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {t a : 𝔸}

section Node

variable {k : ThrKind.{u}} {v : (thrSigF 𝔸 Fml S).Arg (.inr k)}
  {κ κ' : (thrSigF 𝔸 Fml S).R ⟨.inr k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem EquivR.detach_past (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    {D : Finset 𝔸} (hk : k ≠ .fork) (hk' : k ≠ .stop)
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D (detachN a (Tree.node ⟨.inr k, v⟩ κ)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D
      (Tree.node ⟨.inr k, v⟩ fun x => detachN a (κ x)) p) :
    EquivR M sem Sp D (detachN a (Tree.node ⟨.inr k, v⟩ κ))
      (Tree.node ⟨.inr k, v⟩ fun x => detachN a (κ x)) p := by
  obtain ⟨Q, p₀, hj, hQ, hs₀⟩ := hs.unfold.detach a _ rfl
  refine ⟨LeR.of_leS_pools hW hSp (LeSRev.detach_past hk hk' hs hs')
      fun E _ D₁ q t T o hD hSt hF hK hK' hG hG' => ?_,
    LeR.of_leS_pools hW hSp (LeS.past_detach hk hk' hs hs')
      fun E _ D₁ q t T o hD hSt hF hK hK' hG hG' => ?_⟩
  · exact stuck_of_isim hW (da_isim hSt.env.fresh (da_mid hk hk')) (fun _ _ _ h => h.same.1)
      (fun _ _ _ h hGu _ _ hKv hne hd => h.dead hW hE hsem hGu hKv hne hd)
      (DARel.start (sem := sem) (E := E) (t := t) (a := a) (κ := κ)
        (κ' := fun x => detachN a (κ x)) (p := p) (T := T)
        (tk := tokOne t o) (out := FMap.empty) (rest := emp) (q := q) (Finset.Subset.refl D₁)
        (hSt.part (mem_supp_of_hdl hj))) hK hK' hG hG'
  · exact stuck_of_isim hW (db_isim hk hk' hj hQ hs₀.unfold) (fun _ _ _ h => h.same.1)
      (fun _ _ _ h hGu hGv hKu hKv hne hd => h.dead hW hE hsem hGu hGv hKu hKv hne hd)
      (DBRel.start (sem := sem) (E := E) (t := t) (a := a) (κ := κ) (p := p) (Q := Q) (T := T)
        (tk := tokOne t o) (out := FMap.empty) (rest := emp) (q := q) (Finset.Subset.refl D₁))
      hK hK' hG hG'

end Node

section Fork

variable {P Qf : Fml}
  {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

theorem EquivR.detach_fork (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    {D : Finset 𝔸}
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D
      (detachN a (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D
      (Tree.node ⟨.inr .fork, (P, Qf)⟩ (detachK a κ)) p) :
    EquivR M sem Sp D (detachN a (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ))
      (Tree.node ⟨.inr .fork, (P, Qf)⟩ (detachK a κ)) p := by
  obtain ⟨Q, p₀, hj, hQ, hs₀⟩ := hs.unfold.detach a _ rfl
  refine ⟨LeR.of_leS_pools hW hSp (LeSRev.detach_fork hs hs')
      fun E _ D₁ q t T o hD hSt hF hK hK' hG hG' => ?_,
    LeR.of_leS_pools hW hSp (LeS.fork_detach hs hs')
      fun E _ D₁ q t T o hD hSt hF hK hK' hG hG' => ?_⟩
  · exact stuck_of_isim hW (da_isim hSt.env.fresh daf_mid) (fun _ _ _ h => h.same.1)
      (fun _ _ _ h hGu _ _ hKv hne hd => h.dead hW hE hsem hGu hKv hne hd)
      (DARel.start (sem := sem) (E := E) (t := t) (a := a) (κ := κ) (κ' := detachK a κ)
        (p := p) (T := T) (tk := tokOne t o) (out := FMap.empty) (rest := emp) (q := q)
        (Finset.Subset.refl D₁) (hSt.part (mem_supp_of_hdl hj))) hK hK' hG hG'
  · exact stuck_of_isim hW (dfb_isim hj hQ hs₀.unfold) (fun _ _ _ h => h.same.1)
      (fun _ _ _ h hGu _ _ hKv hne hd => h.dead hW hE hsem hGu hKv hne hd)
      (DFRelD16.start (sem := sem) (E := E) (t := t) (a := a) (κ := κ) (p := p) (Q := Q) (T := T)
        (tk := tokOne t o) (out := FMap.empty) (rest := emp) (q := q) (Finset.Subset.refl D₁)
        (hSt.part (mem_supp_of_hdl hj))) hK hK' hG hG'

end Fork

end LawRuns.SC.Pool.Proofs

end SSA
