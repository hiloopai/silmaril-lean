module

public import Silmaril.SSA.KrishnaswamiForwardHeap.Thread.PoolLazyFwdHeapInv.Thms
public import Silmaril.SSA.KrishnaswamiForwardHeap.Product.PoolLazyFwdTok.Thms
import all Silmaril.Proofs.SSA.KrishnaswamiForwardHeap.Product.PoolLazyFwdTok

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdTok.lean
   Revision 30ccd958f37d44b101d9d423e986ba6e81917c83. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V30ccd958.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool hiding FwdAt
open _root_.SSA.V15c66f83.SC.Pool
open scoped Pointwise ProdAlg
open _root_.SSA.V0ec8184a.SC.Pool (FwdAt)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y} {own : W → Finset 𝔸}
  {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}

theorem FwdAt.proof_heapRel
    (H : FwdHyp M sem E fz own G Rs F τz d Jr) {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (h : FwdAt M sem E own G Rs F τz d θ pre gh x r l) :
    HeapRel (θ • r.2.1) (θ • r.2.2.2.1) l.2.1 (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) := by
  have hrt : (θ • r.2.2.1).toTbl = Tbl.nil := by
    rw [Cfg.smul_toTbl, h.restTbl, Tbl.smul_nil]
  rcases h.phase with ⟨-, g, sn, hx, hg, -⟩ | ⟨-, -, hI⟩
  · have hpre : pre = [] := by
      cases pre with
      | nil => rfl
      | cons b L =>
        exfalso
        have hw := h.proph.wait b List.mem_cons_self
        rw [hx] at hw
        simp [LzSt.start] at hw
    subst hpre
    have hga : θ • r.2.2.2.1 = (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) := by
      rw [SSA.V0ec8184a.SC.Pool.FwdAt.tk_prod0 h hx, ← hg]
      have e : (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) = (SSA.Ve2a996fe.SC.Pool.LzSt.shown (LzSt.start S Y g x.env sn : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))) := congrArg SSA.Ve2a996fe.SC.Pool.LzSt.shown hx
      rw [e, SSA.Ve2a996fe.SC.Pool.LzSt.shown_start]
    have htb := h.tbl
    rw [hx] at htb
    obtain ⟨hlk0, hth0⟩ := htb
    have hb : bdPerm ([] : List (𝔸 × 𝔸)) = 1 := rfl
    have he1 : ((emp : Part 𝔸 W Fml).2.2.1.dom) = ∅ := rfl
    have he2 : ((emp : Part 𝔸 W Fml).2.1.dom) = ∅ := rfl
    have hlk : (θ • r.2.1).lk = l.2.1.lk := by
      refine FMap.ext_val (funext fun ℓ => ?_)
      have := hlk0 ℓ
      simp only [hb, one_smul, Cfg.withTbl, LzSt.start, Tbl.nil, FMap.val_empty, he1,
        Finset.notMem_empty, or_false, ite_false] at this
      exact this
    have hth : (θ • r.2.1).th = l.2.1.th := by
      refine FMap.ext_val (funext fun a => ?_)
      have := hth0 a
      simp only [hb, one_smul, Cfg.withTbl, LzSt.start, Tbl.nil, FMap.dom_empty, he2,
        Finset.notMem_empty, or_false, ite_false] at this
      exact this
    have hR := h.round
    have hpd : (θ • r.2.1).pool.dom = l.2.1.pool.dom := by
      ext t; rw [FMap.mem_dom_iff, FMap.mem_dom_iff, hR.pool t]
      cases (θ • r.2.1).pool.val t <;> simp
    have hod : (θ • r.2.1).out.dom = l.2.1.out.dom := by
      ext t; rw [FMap.mem_dom_iff, FMap.mem_dom_iff, hR.out t]
      cases (θ • r.2.1).out.val t <;> simp
    have hsl : (θ • r.2.1).slots = l.2.1.slots := by
      unfold Cfg.slots; rw [hpd, hod, hlk, hth, hR.tok]
    intro A _ er el her hel hh z hj
    rw [hsl] at her
    have hee : er = el := BigJoin.func (her.congr fun i hi => by
      have hi' : slotTblEnv i = true := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hi).1).2
      cases i with
      | thr t => simp [slotTblEnv] at hi'
      | tok t => simp [slotTblEnv] at hi'
      | lock ℓ => simp only [Cfg.part, hlk]
      | ent a => simp only [Cfg.part, hth]
      | out t => simp [slotTblEnv] at hi'
      | rest => simp [slotTblEnv] at hi'
      | env => exact hga) hel
    exact ⟨z, hee ▸ hj⟩
  · have H' := H.back
    exact fwdHeapInv E own G F H'.valSwap H'.ownEq H'.ownSupp pre gh l.1 x
      (θ • r.2.1) l.2.1 (θ • r.2.2.1) (θ • r.2.2.2.1) h.proph h.rest h.tbl hrt hI h.tk_prodR

end

end SSA.V30ccd958.SC.Pool
