module

public import Silmaril.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEFit.Defs
public import Silmaril.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEInv.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEFit.Tables

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSidesPEFit.lean
   Revision 2d0080c609ab86c94ceec0991a2a93b69b488fdf. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V2d0080c6.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.Vc314fd3e.SC.Pool
open _root_.SSA.Veacde6ef.SC.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {own : W → Finset 𝔸}

namespace PEFit

theorem proof_w_join (hP : PEHyp M sem own) {u u' : 𝔸} {a b c : W} (hj : Join a b c)
    (ha : u' ∉ supp (𝔸 := 𝔸) a) (hb : u' ∉ supp (𝔸 := 𝔸) b) :
    ∃ w, Join a (FinPerm.swap u u' • b) w := by
  by_cases hu : u ∈ own b
  · have hua : u ∉ own a := fun h => Finset.disjoint_left.1 (hP.ownApart a b c hj) h hu
    obtain ⟨y, hy⟩ := hP.valSwap b a c (FinPerm.swap u u') (join_comm hj) fun x hx =>
      proof_swap_fix (fun e => hua (e ▸ hx)) (fun e => ha (e ▸ hP.ownSupp a hx))
    have := NomSepAlg.join_smul (FinPerm.swap u u')⁻¹ hy
    rw [inv_smul_smul, FinPerm.swap_inv] at this
    exact ⟨_, join_comm this⟩
  · exact hP.valSwap a b c (FinPerm.swap u u') hj fun x hx =>
      proof_swap_fix (fun e => hu (e ▸ hx)) (fun e => hb (e ▸ hP.ownSupp b hx))

theorem proof_none_of_not_supp {β : Type u} [Nominal 𝔸 β] {m : FMap 𝔸 β} {x : 𝔸}
    (h : x ∉ supp (𝔸 := 𝔸) m) : m.val x = none :=
  FMap.val_eq_none fun hx => h (FMap.dom_subset_supp m hx)

theorem proof_tok_join {u u' : 𝔸} {PL PT : Finset 𝔸} {zP zE z : Part 𝔸 W Fml}
    (uL : u ∉ PL) (uT : u ∉ PT) (u'L : u' ∉ PL) (u'T : u' ∉ PT) (hj : Join zP zE z)
    (hp : PTokOk (FinPerm.swap u u') u PL PT zP) (he : ETokOk (FinPerm.swap u u') PL PT zE)
    (hu' : u' ∉ supp (𝔸 := 𝔸) zP) :
    Join zP.2.1 (FinPerm.swap u u' • zE.2.1) (mixMap PT (FinPerm.swap u u') z.2.1) ∧
      Join zP.2.2.1 (FinPerm.swap u u' • zE.2.2.1) (mixMap PL (FinPerm.swap u u') z.2.2.1) ∧
      Join zP.2.2.2 (FinPerm.swap u u' • zE.2.2.2) (mixMap PT (FinPerm.swap u u') z.2.2.2) := by
  obtain ⟨-, j1, j2, j3⟩ := part_join_iff.1 hj
  obtain ⟨s1, s2, s3⟩ := supp_tok_sub zP
  refine ⟨proof_join_mix uT u'T j1 ?_ ?_ ?_ (proof_none_of_not_supp fun h => hu' (s1 h)),
    proof_join_mix uL u'L j2 ?_ ?_ ?_ (proof_none_of_not_supp fun h => hu' (s2 h)),
    proof_join_mix uT u'T j3 ?_ ?_ ?_ (proof_none_of_not_supp fun h => hu' (s3 h))⟩
  · intro a b e ha
    show Excl.mk (_ • b.val) = b
    exact congrArg Excl.mk (hp.hdl a b e ha).2
  · intro a b e ha
    show Excl.mk (_ • b.val) = b
    exact congrArg Excl.mk (he.hdl a b e ha)
  · cases e : zP.2.1.val u with
    | none => rfl
    | some b => exact absurd rfl (hp.hdl u b e uT).1
  · intro a b e ha
    exact LCell.ext rfl rfl (hp.cell a b e ha).2
  · intro a b e ha
    exact LCell.ext rfl rfl (he.cell a b e ha)
  · cases e : zP.2.2.1.val u with
    | none => rfl
    | some b => exact absurd rfl (hp.cell u b e uL).1
  · intro a b e ha
    show Excl.mk (_ • b.val) = b
    exact congrArg Excl.mk (hp.run a b e ha).2
  · intro a b e ha
    show Excl.mk (_ • b.val) = b
    exact congrArg Excl.mk (he.run a b e ha)
  · cases e : zP.2.2.2.val u with
    | none => rfl
    | some b => exact absurd rfl (hp.run u b e uT).1

theorem proof_not_poolSide_smul
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
    {u u' : 𝔸} {PL PT : Finset 𝔸} (uL : u ∉ PL) (uT : u ∉ PT)
    (u'L : u' ∉ PL) (u'T : u' ∉ PT) {s : Slot 𝔸} (hs : ¬ Slot.PoolSide PL PT s) :
    ¬ Slot.PoolSide PL PT (FinPerm.swap u u' • s) := by
  cases s with
  | lock ℓ => exact fun h => hs (proof_mem_of_apply_mem uL u'L h)
  | ent a => exact fun h => hs (proof_mem_of_apply_mem uT u'T h)
  | env => exact id
  | _ => exact absurd trivial hs

theorem proof_prod_mix {u u' : 𝔸} {PL PT : Finset 𝔸} (uL : u ∉ PL) (uT : u ∉ PT) (u'L : u' ∉ PL)
    (u'T : u' ∉ PT) {σ : Cfg 𝔸 S W Fml X} {g zP zE z' : Part 𝔸 W Fml}
    (hzP : BigJoin (σ.part g) (σ.slots.filter fun s => Slot.PoolSide PL PT s) zP)
    (hzE : BigJoin (σ.part g) (σ.slots.filter fun s => ¬ Slot.PoolSide PL PT s) zE)
    (hj : Join zP (FinPerm.swap u u' • zE) z') :
    BigJoin ((mixCfg (FinPerm.swap u u') PL PT σ).part (FinPerm.swap u u' • g))
      (mixCfg (FinPerm.swap u u') PL PT σ).slots z' := by
  set π := FinPerm.swap u u' with hπ
  set SP := σ.slots.filter fun s => Slot.PoolSide PL PT s
  set SE := σ.slots.filter fun s => ¬ Slot.PoolSide PL PT s
  set σ' := mixCfg π PL PT σ
  have h1 : BigJoin (σ'.part (π • g)) SP zP := hzP.congr fun s hs => by
    have hps := (Finset.mem_filter.1 hs).2
    cases s with
    | lock ℓ =>
      have hl : ℓ ∈ PL := hps
      show ((σ.lk.val ℓ).map _).getD emp = (((mixMap PL π σ.lk).val ℓ).map _).getD emp
      rw [mixMap_val, ite_eq_left hl]
    | ent a =>
      have ha : a ∈ PT := hps
      show ((σ.th.val a).map _).getD emp = (((mixMap PT π σ.th).val a).map _).getD emp
      rw [mixMap_val, ite_eq_left ha]
    | env => exact hps.elim
    | _ => rfl
  have h2 : BigJoin (σ'.part (π • g)) (SE.image (π • ·)) (π • zE) :=
    (Cfg.prod_smul π hzE).congr fun i hi => by
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hi
      have hns := (Finset.mem_filter.1 hs).2
      cases s with
      | lock ℓ =>
        have hl : π ℓ ∉ PL := fun h => hns (proof_mem_of_apply_mem uL u'L h)
        show (((π • σ.lk).val (π ℓ)).map _).getD emp
          = (((mixMap PL π σ.lk).val (π ℓ)).map _).getD emp
        rw [mixMap_val, ite_eq_right hl, ite_eq_right (by rw [FinPerm.inv_apply_self]; exact hns)]
      | ent a =>
        have ha : π a ∉ PT := fun h => hns (proof_mem_of_apply_mem uT u'T h)
        show (((π • σ.th).val (π a)).map _).getD emp
          = (((mixMap PT π σ.th).val (π a)).map _).getD emp
        rw [mixMap_val, ite_eq_right ha, ite_eq_right (by rw [FinPerm.inv_apply_self]; exact hns)]
      | env => rfl
      | _ => exact absurd trivial hns
  have hd : Disjoint SP (SE.image (π • ·)) := Finset.disjoint_left.2 fun s hs hs' => by
    obtain ⟨s₀, hs₀, rfl⟩ := Finset.mem_image.1 hs'
    exact proof_not_poolSide_smul uL uT u'L u'T (Finset.mem_filter.1 hs₀).2 (Finset.mem_filter.1 hs).2
  have himg : ∀ s, s ∈ SE.image (π • ·) ↔ π⁻¹ • s ∈ SE := fun s =>
    ⟨fun h => by obtain ⟨s₀, h₀, rfl⟩ := Finset.mem_image.1 h; rwa [inv_smul_smul],
      fun h => Finset.mem_image.2 ⟨_, h, smul_inv_smul π s⟩⟩
  have hsl : σ'.slots = SP ∪ SE.image (π • ·) := by
    ext s
    rw [Finset.mem_union, himg, Finset.mem_filter, Finset.mem_filter]
    cases s with
    | thr t => simp [σ', Slot.PoolSide]
    | tok t => simp [σ', Slot.PoolSide]
    | out t => simp [σ', Slot.PoolSide]
    | rest => simp [Slot.PoolSide]
    | env => simp [Slot.PoolSide]
    | lock m =>
      rw [Cfg.lock_mem_slots]
      show m ∈ (mixMap PL π σ.lk).dom ↔ _
      rw [hπ, proof_mem_mixMap_dom uL u'L, ← hπ]
      simp only [Cfg.lock_mem_slots, Slot.PoolSide, Slot.smul_lock]
      tauto
    | ent m =>
      rw [Cfg.ent_mem_slots]
      show m ∈ (mixMap PT π σ.th).dom ↔ _
      rw [hπ, proof_mem_mixMap_dom uT u'T, ← hπ]
      simp only [Cfg.ent_mem_slots, Slot.PoolSide, Slot.smul_ent]
      tauto
  rw [hsl]
  exact BigJoin.union hd h1 h2 hj

end PEFit

theorem PEInv.proof_fitsAt (hP : PEHyp M sem own) {π : FinPerm 𝔸} {u u' : 𝔸} {D PL PT : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml}
    (hN : PENames π u u' D σ g) (hI : PEInv π u u' PL PT σ g) (hf : FitsAt sem σ g z) :
    ∃ z', FitsAt sem (mixCfg π PL PT σ) (π • g) z' ∧ supp (𝔸 := 𝔸) z' ⊆ D ∪ {u'} := by
  obtain ⟨hπ, huD, hu'D, hsup, henv⟩ := hN
  subst hπ
  have hW1 := part_W1 (Fml := Fml) hP.w1
  have hzD : supp (𝔸 := 𝔸) z ⊆ D :=
    BigJoin.supp_subset hW1 hf.prod fun s _ => PEFit.proof_supp_part_sub hsup henv s
  have hU : σ.slots = σ.slots.filter (fun s => Slot.PoolSide PL PT s) ∪
      σ.slots.filter (fun s => ¬ Slot.PoolSide PL PT s) :=
    (Finset.filter_union_filter_not_eq _ _).symm
  have hD : Disjoint (σ.slots.filter fun s => Slot.PoolSide PL PT s)
      (σ.slots.filter fun s => ¬ Slot.PoolSide PL PT s) :=
    Finset.disjoint_filter_filter_not _ _ _
  have hprod := hf.prod
  rw [hU] at hprod
  obtain ⟨zP, zE, hzP, hzE, hj⟩ := BigJoin.split hD hprod
  have hPok : PTokOk (FinPerm.swap u u') u PL PT zP :=
    PEFit.proof_bigJoin_pred _ PTokOk.emp (fun _ _ _ ha hb hc => ha.join hb hc) hzP fun s hs =>
      hI.pool s (Finset.mem_filter.1 hs).1 (Finset.mem_filter.1 hs).2
  have hEok : ETokOk (FinPerm.swap u u') PL PT zE :=
    PEFit.proof_bigJoin_pred _ ETokOk.emp (fun _ _ _ ha hb hc => ha.join hb hc) hzE fun s hs =>
      hI.env s (Finset.mem_filter.1 hs).1 (Finset.mem_filter.1 hs).2
  have hsz := hW1 _ _ _ hj
  have hzPD : supp (𝔸 := 𝔸) zP ⊆ D :=
    fun x hx => hzD (by rw [hsz]; exact Finset.mem_union_left _ hx)
  have hzED : supp (𝔸 := 𝔸) zE ⊆ D :=
    fun x hx => hzD (by rw [hsz]; exact Finset.mem_union_right _ hx)
  have hfst : ∀ p : Part 𝔸 W Fml, supp (𝔸 := 𝔸) p.1 ⊆ supp p := fun p =>
    supp_subset fun ρ hρ => congrArg Prod.fst (supp_supports p ρ hρ)
  obtain ⟨w', hw'⟩ := PEFit.proof_w_join (u := u) hP (part_join_iff.1 hj).1
    (fun h => hu'D (hzPD (hfst zP h))) (fun h => hu'D (hzED (hfst zE h)))
  obtain ⟨t1, t2, t3⟩ := PEFit.proof_tok_join hI.uL hI.uT hI.u'L hI.u'T hj hPok hEok
    (fun h => hu'D (hzPD h))
  have hj' : Join zP (FinPerm.swap u u' • zE)
      ((w', mixMap PT (FinPerm.swap u u') z.2.1, mixMap PL (FinPerm.swap u u') z.2.2.1,
        mixMap PT (FinPerm.swap u u') z.2.2.2) : Part 𝔸 W Fml) :=
    part_join_iff.2 ⟨hw', t1, t2, t3⟩
  refine ⟨_, ⟨PEFit.proof_prod_mix hI.uL hI.uT hI.u'L hI.u'T hzP hzE hj',
    PEFit.proof_agree_mix w' hf.agree, PEFit.proof_good_mix hP.semEq hf.good, hf.out⟩, ?_⟩
  rw [hW1 _ _ _ hj']
  refine Finset.union_subset (hzPD.trans Finset.subset_union_left) fun x hx => ?_
  rw [mem_supp_smul, PEFit.proof_swap_inv_apply] at hx
  by_cases hxu' : x = u'
  · exact Finset.mem_union_right _ (Finset.mem_singleton.2 hxu')
  by_cases hxu : x = u
  · subst hxu
    rw [FinPerm.swap_apply_left] at hx
    exact absurd (hzED hx) hu'D
  · rw [PEFit.proof_swap_fix hxu hxu'] at hx
    exact Finset.mem_union_left _ (hzED hx)

end SSA.V2d0080c6.SC.Pool
