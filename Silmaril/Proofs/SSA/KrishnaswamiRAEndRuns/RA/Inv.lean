module

public import Silmaril.SSA.KrishnaswamiRAEndRuns.RA.Inv.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Inv.lean
   Revision ccc6d3b1faa9648dbc227b94780c371d2d76cc27. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace RAV

open _root_.SSA.Pool _root_.SSA.SC.Pool

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
  {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W}
variable {Fml : Type} [Nominal 𝔸 Fml] {X : Type} [Nominal 𝔸 X]
  {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml} {D : Finset 𝔸}
  {σs : St 𝔸 S X} {σ : Cfg 𝔸 S W Fml X}
variable {R : Over M Mem}

omit [Nominal 𝔸 X] in
theorem CurAll.proof_init {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml} {m : Mem}
    {V : RA.View 𝔸} (hc : R.CurAt V k.1 m) :
    CurAll R t₀ (Views.init V) (Cfg.closed t₀ c k : Cfg 𝔸 S W Fml X) m := by
  refine ⟨fun t c' p h => ?_, fun ℓ Rf r h => ?_, fun a Q p h => ?_⟩
  · by_cases ht : t = t₀
    · subst ht
      have h' : some (c, k) = some (c', p) := (FMap.val_single_self _ _).symm.trans h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h')
      rw [untid_self]
      exact hc
    · have h' : (FMap.single t₀ (c, k)).val t = some (c', p) := h
      rw [FMap.val_single_of_ne ht] at h'
      cases h'
  · cases h
  · cases h

theorem RInvRuns.proof_init {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}
    {m : Mem} {V : RA.View 𝔸}
    (hv : Valid M sem (Pool.Env.still X g) (fun _ => Set.univ) (fun _ => Set.univ) t₀
      (D, Cfg.closed t₀ c k, PUnit.unit))
    (hF : FitsAt sem (Cfg.closed t₀ c k) g (R.erase m, τ)) (hτ : τ.2.2.dom ⊆ D) (ht₀ : t₀ ∈ D)
    (hc : R.CurAt V k.1 m) :
    RInvRuns R sem t₀ g D (St.init (Tree.forget c), Views.init V) m (Cfg.closed t₀ c k) :=
  ⟨RelRuns.init hv hF hτ ht₀, CurAll.proof_init hc⟩

theorem RInvRuns.proof_not_fault {c : St 𝔸 S X × Views 𝔸} {m : Mem}
    (hI : RInvRuns R sem t₀ g D c m σ) : ¬ RPoolFault R.MR c m := by
  obtain ⟨σs, 𝒱⟩ := c
  intro hf
  rcases hf.cases R with h | ⟨i, k, v, κ, htr, hf, -⟩
  · exact hI.rel.not_poolFault h
  · obtain ⟨v₁, κ', p, hp, hv, -⟩ := hI.rel.corr.node htr (fun h => nomatch h)
    obtain rfl : v₁ = v := hv
    have hne := not_thrFault_step (hI.rel.nofault hp)
    have hcur := hI.cur.thr _ _ _ hp
    rw [untid_tid hI.rel.corr (St.mem_threads.2 ⟨_, htr⟩)] at hcur
    obtain ⟨pR, ⟨q, hq⟩, e, hc⟩ := hcur
    exact R.act_safe k v₁ hc (join_comm hq) (by rw [e]; exact hne) hf

end RAV

end SSA
