module

public import Silmaril.SSA.KrishnaswamiForwardThreads.Thread.PoolLazyFwdThrStopB.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThrStop.lean
   Revision 13afee2b9ea47c395b04dd782f6372515c7e0a50. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V13afee2b.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.Ve2a996fe.SC.Pool hiding FwdAt FwdMoveTo FwdMoveThrOk
open _root_.SSA.V96c4f21a.SC.Pool (FwdThrStopOk)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_fwdThrStopOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop)
    (hGap : FtsGapOk M sem E fz own G Rs F τz d Jr) :
    FwdThrStopOk M sem E fz own G Rs F τz d Jr := by
  intro H θ pre gh x D σr σr' q q' B N lb l₀ z l acc hP hat hfit hl hb hacc hMv hF hB htk hJ ho
    hkp ho'
  obtain ⟨a, p, rfl⟩ := hP
  cases hl
  obtain ⟨ρ, ga, o⟩ := q
  obtain ⟨ρ', ga', o'⟩ := q'
  obtain ⟨Dl, σl, ql⟩ := l
  have hql : ql = Sum.inl x := hat.st
  subst hql
  have hb0 := hb
  cases hb0 with
  | mk hbs hbj =>
  cases hbs with
  | node _ hn _ => cases hn
  | stop ht htok hpQ =>
    rename_i κ Q
    have hpool : ρ.pool ≠ FMap.empty := fun h => by
      have hm := FMap.mem_dom_of_eq_some ht
      rw [h] at hm
      simp [FMap.empty] at hm
    have hkp' := hkp hpool
    have ho'' := ho' hkp'
    by_cases hpriv : θ a ∈ x.priv
    · exact fts_priv H hat hfit hb hacc hMv hF ho hkp' ho'' ht htok hpQ hpriv
    by_cases hN : FtsCleanN x (θ a) (((bdPerm pre)⁻¹ * θ) • p)
    · by_cases hT : Disjoint (tkn (((bdPerm pre)⁻¹ * θ) • p)) x.priv
      · by_cases hσ : σl.th.val (θ a) = none
        · exact ftsOutGoneOk E fz own G Rs F τz d Jr H θ pre gh x D σr σr' ρ _ ga ga' o z acc Dl σl a _ p _ hat hfit hb hacc hMv hF
            ho hkp' ho'' ht htok hpQ hpriv ⟨hN, hT, hσ⟩
        · by_cases hC : FtsCleanC x (((bdPerm pre)⁻¹ * θ) • p)
          · exact ftsOutStopOk E fz own G Rs F τz d Jr H θ pre gh x D σr σr' ρ _ ga ga' o z acc Dl σl a _ p _ hat hfit hb hacc hMv
              hF ho hkp' ho'' ht htok hpQ hpriv ⟨hN, hT, hC, hσ⟩
          · exact hGap H θ pre gh x D σr σr' ρ _ ga ga' o z acc Dl σl a _ p _ hat hfit hb hacc hMv
              hF ho hkp' ho'' ht htok hpQ hpriv ⟨hN, fun h => h.2.elim hσ hC⟩
      · exact hGap H θ pre gh x D σr σr' ρ _ ga ga' o z acc Dl σl a _ p _ hat hfit hb hacc hMv hF
          ho hkp' ho'' ht htok hpQ hpriv ⟨hN, fun h => hT h.1⟩
    · exact ftsDeferOk E fz own G Rs F τz d Jr H θ pre gh x D σr σr' ρ _ ga ga' o z acc Dl σl a _ p _ hat hfit hb hacc hMv hF
        ho hkp' ho'' ht htok hpQ hpriv hN

  | stopRest ht htok hpQ _ =>
    rename_i κ _ Q
    have hpool : ρ.pool ≠ FMap.empty := fun h => by
      have hm := FMap.mem_dom_of_eq_some ht
      rw [h] at hm
      simp [FMap.empty] at hm
    have hkp' := hkp hpool
    have ho'' := ho' hkp'
    by_cases hpriv : θ a ∈ x.priv
    · exact fts_priv H hat hfit hb hacc hMv hF ho hkp' ho'' ht htok hpQ hpriv
    by_cases hN : FtsCleanN x (θ a) (((bdPerm pre)⁻¹ * θ) • p)
    · by_cases hT : Disjoint (tkn (((bdPerm pre)⁻¹ * θ) • p)) x.priv
      · by_cases hσ : σl.th.val (θ a) = none
        · exact ftsOutGoneOk E fz own G Rs F τz d Jr H θ pre gh x D σr σr' ρ _ ga ga' o z acc Dl σl a _ p _ hat hfit hb hacc hMv hF
            ho hkp' ho'' ht htok hpQ hpriv ⟨hN, hT, hσ⟩
        · by_cases hC : FtsCleanC x (((bdPerm pre)⁻¹ * θ) • p)
          · exact ftsOutStopOk E fz own G Rs F τz d Jr H θ pre gh x D σr σr' ρ _ ga ga' o z acc Dl σl a _ p _ hat hfit hb hacc hMv
              hF ho hkp' ho'' ht htok hpQ hpriv ⟨hN, hT, hC, hσ⟩
          · exact hGap H θ pre gh x D σr σr' ρ _ ga ga' o z acc Dl σl a _ p _ hat hfit hb hacc hMv
              hF ho hkp' ho'' ht htok hpQ hpriv ⟨hN, fun h => h.2.elim hσ hC⟩
      · exact hGap H θ pre gh x D σr σr' ρ _ ga ga' o z acc Dl σl a _ p _ hat hfit hb hacc hMv hF
          ho hkp' ho'' ht htok hpQ hpriv ⟨hN, fun h => hT h.1⟩
    · exact ftsDeferOk E fz own G Rs F τz d Jr H θ pre gh x D σr σr' ρ _ ga ga' o z acc Dl σl a _ p _ hat hfit hb hacc hMv hF
        ho hkp' ho'' ht htok hpQ hpriv hN

end

end SSA.V13afee2b.SC.Pool
