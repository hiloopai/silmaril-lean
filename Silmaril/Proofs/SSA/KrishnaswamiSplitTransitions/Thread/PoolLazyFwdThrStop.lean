module

public import Silmaril.SSA.KrishnaswamiForwardThreads.PrivateSlots.PoolLazyFwdThrStop.Thms
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdThrStopA.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThrStop.lean
   Revision f590ad4c25f3d06f230ba6003979ce238038d957. See NOTICES/KrishnaswamiSSA. -/

public section

universe u
namespace SSA.Vf590ad4c.SC.Pool
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_fwdThrStopOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FwdThrStopOk M sem E fz own G Rs F τz d Jr := by
  intro H θ pre gh x D σr σr' q q' B N lb l₀ z l acc hP hat hfit hl hb hacc hMv hF hB htk hstv hJ
    ho hkp ho'
  obtain ⟨a, p, rfl⟩ := hP
  have hpriv : θ a ∈ x.priv := hstv a p rfl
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
    have hpool : ρ.pool ≠ FMap.empty := fun h => by
      have hm := FMap.mem_dom_of_eq_some ht
      rw [h] at hm
      simp [FMap.empty] at hm
    have hkp' := hkp hpool
    exact fts_priv H hat hfit hb hacc hMv hF ho hkp' (ho' hkp') ht htok hpQ hpriv
  | stopRest ht htok hpQ _ =>
    have hpool : ρ.pool ≠ FMap.empty := fun h => by
      have hm := FMap.mem_dom_of_eq_some ht
      rw [h] at hm
      simp [FMap.empty] at hm
    have hkp' := hkp hpool
    exact fts_priv H hat hfit hb hacc hMv hF ho hkp' (ho' hkp') ht htok hpQ hpriv

end

end SSA.Vf590ad4c.SC.Pool
