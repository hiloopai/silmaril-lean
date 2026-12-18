module

public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdThrAcq.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThrAcq.lean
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

theorem proof_fta_priv_lk {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr : Cfg 𝔸 S W Fml Zr} {ρ : Cfg 𝔸 S W Fml Y} {ga : Part 𝔸 W Fml}
    {o : LibSt 𝔸 S W Fml Y E.Q} {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σr, (ρ, ga, o)) (Dl, σl, Sum.inl x))
    (hρ : ρ.pool ≠ FMap.empty) {ℓ : 𝔸} {e : Fml × LockE (Part 𝔸 W Fml)}
    (hl : σr.lk.val ℓ = some e) (hp : θ ℓ ∈ x.priv) : θ ℓ ∈ x.pool.lk.dom := by
  obtain ⟨-, hI⟩ := hat.ftb_inv hρ
  by_contra hn
  have hfix : bdPerm pre (θ ℓ) = θ ℓ :=
    hat.proph.fix (hI.seenPriv hp) (Finset.disjoint_left.1 hI.privWait hp)
  have h1 : (bdPerm pre • x.pool).lk.val (θ ℓ) = none := by
    show (bdPerm pre • x.pool.lk).val (θ ℓ) = none
    rw [FMap.smul_val_fixed hfix, FMap.val_eq_none hn]
    rfl
  have h := hat.tbl.lk (θ ℓ)
  rw [h1] at h
  have h2 : (θ • σr).lk.val (θ ℓ) = some (θ • e) := FMap.smul_val_of_some θ hl
  have h3 : (θ • σr).lk.val (θ ℓ) =
      if θ ℓ ∈ (∅ : Finset 𝔸) ∨ θ ℓ ∈ x.park.2.2.1.dom then none else σl.lk.val (θ ℓ) := h
  rw [h2] at h3
  split_ifs at h3 with hc
  exact Finset.disjoint_left.1 hI.privApart hp
    (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some h3.symm))

theorem proof_fwdThrAcquireOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y)
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop)
    (hcopy : FtaCopyOk M sem E fz own G Rs F τz d Jr)
    (hout : FtaOutOk M sem E fz own G Rs F τz d Jr)
    (hbind : FtaBindOk M sem E fz own G Rs F τz d Jr) :
    FwdThrAcquireOk M sem E fz own G Rs F τz d Jr := by
  intro H θ pre gh x D σr σr' q q' B N lb l₀ z l acc hP hat hfit hl hb hacc hMv hF hB htk hstv hJ
    ho hkp ho'
  obtain ⟨ℓ, r, rfl⟩ := hP
  by_cases hp : θ ℓ ∈ x.priv
  · refine fta_priv_ok E fz own G Rs F τz d Jr H θ pre gh x D σr σr' q q' B N ℓ r l₀ z l acc
      ⟨?_, hp⟩ hat hfit hl hb hacc hMv hF hB htk hstv hJ ho hkp ho'
    obtain ⟨ρ, ga, o⟩ := q
    obtain ⟨Dl, σl, ql⟩ := l
    have hql : ql = Sum.inl x := hat.st
    subst hql
    have hρ : ρ.pool ≠ FMap.empty := by
      cases hl
      cases hb with
      | mk hbs _ =>
      cases hbs with
      | node hs _ _ =>
        intro h
        have hm := FMap.mem_dom_of_eq_some hs
        rw [h] at hm
        simp [FMap.empty] at hm
    cases hMv with
    | node hE _ =>
    cases hE with
    | node _ hT' =>
    cases hT' with
    | acquire _ _ _ _ _ hlR _ _ => exact proof_fta_priv_lk hat.toFwdAtW hρ hlR hp
  by_cases hc : ∃ R r', x.pool.lk.val (θ ℓ) = some (R, .free r')
  · exact hcopy H θ pre gh x D σr σr' q q' B N ℓ r l₀ z l acc ⟨hp, hc⟩ hat hfit hl hb hacc hMv
      hF hB htk hstv hJ ho hkp ho'
  have hc' : ∀ R r', x.pool.lk.val (θ ℓ) ≠ some (R, .free r') := fun R r' h => hc ⟨R, r', h⟩
  by_cases hd : Disjoint (supp (𝔸 := 𝔸) (θ • r)) (pre.map Prod.snd).toFinset
  · exact hout H θ pre gh x D σr σr' q q' B N ℓ r l₀ z l acc ⟨hp, hc', hd⟩ hat hfit hl hb hacc
      hMv hF hB htk hstv hJ ho hkp ho'
  · exact hbind H θ pre gh x D σr σr' q q' B N ℓ r l₀ z l acc ⟨hp, hc', hd⟩ hat hfit hl hb hacc
      hMv hF hB htk hstv hJ ho hkp ho'

end

end SSA.Vf590ad4c.SC.Pool
