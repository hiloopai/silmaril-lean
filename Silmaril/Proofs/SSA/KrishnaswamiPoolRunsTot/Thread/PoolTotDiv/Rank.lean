module

public import Silmaril.SSA.KrishnaswamiPoolRunsTot.Thread.PoolTotDiv.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolTotDiv.lean
   Revision 3a3081d7765744e3923f6407a11dfff9a05bec73.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-pool-total.md. -/

public section

universe u

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ}

theorem Step.proof_td_safeDTF {tot : Prop} {R : SafeRelDT 𝔸 S W Fml X} {Q : PostT 𝔸 W Fml X}
    {Sp : PostP 𝔸 W Fml} {D₀ : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {t : 𝔸}
    {B N : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ}
    {O : Finset ℕ} (h : Step M sem σ g t B N σ') (hF : M.SafeDTFRev tot sem lvl R Q Sp D₀ c p m O)
    (ht : σ.pool.val t = some (c, p)) (hfit : FitsAt sem σ g z) (hd : Disjoint B D₀) :
    σ'.pool = σ.pool.erase t ∨
    (∃ c' p' D₁ m' O', D₁ ⊆ D₀ ∪ N ∧ σ'.pool = σ.pool.insert t (c', p') ∧
      R Q Sp D₁ c' p' m' O') ∨
    ∃ a cc pc c' p' Qc Sc mc, a ∉ σ.pool.dom ∧ insert a D₀ ⊆ D₀ ∪ N ∧
      σ'.pool = (σ.pool.insert a (cc, pc)).insert t (c', p') ∧
      R Qc Sc (insert a D₀) cc pc mc ∅ ∧ R Q Sp (insert a D₀) c' p' m O := by
  cases h with
  | @base k v κ p₁ e z₀ B b w' h' ht' he hpe hact hj' =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    obtain ⟨-, -, hst⟩ := hF.base k v κ rfl e.1 z₀.1 hpe.1
    obtain ⟨h'', hj'', hs⟩ := hst B b w' hact hd
    obtain rfl : h' = h'' := join_cancel hj' hj''
    exact Or.inr (Or.inl ⟨_, _, _, m, O, by rw [Finset.union_assoc], rfl, hs⟩)
  | @fork P Qf κ p₁ pc pp pp' z₀ a T' ht' hP hpc hsplit hap hao hact hz₀ haz =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    obtain ⟨-, hjh, rfl⟩ := hact.fork_inv
    obtain ⟨-, pc', pp₀, hpc', hsplit', -, hall⟩ := hF.fork P Qf κ rfl
    obtain rfl : pc = pc' :=
      hP _ _ _ hpc hpc' (Sub.of_join_left hsplit) (Sub.of_join_left hsplit')
    obtain rfl : pp = pp₀ := join_cancel (join_comm hsplit) (join_comm hsplit')
    have haD : a ∉ D₀ := Finset.disjoint_singleton_left.1 hd
    exact Or.inr (Or.inr ⟨a, _, pc, _, pp', _, _, _, hap,
      by rw [Finset.union_comm, ← Finset.insert_eq], rfl, (hall a haD).1,
      (hall a haD).2 pp' hjh⟩)
  | stop => exact Or.inl rfl
  | stopRest => exact Or.inl rfl
  | ret => exact Or.inl rfl
  | @join a κ p₁ pq p' T' ht' hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    obtain ⟨Q₁, p₀, hj, ha, hj', rfl⟩ := hact.join_inv
    obtain ⟨Qf, p₀', hj₀, -, hall⟩ := hF.join a κ rfl
    obtain rfl : Q₁ = Qf := Excl.mk.inj (Option.some.inj
      ((hdl_sub (Sub.of_join_right hj)).symm.trans (hdl_sub (Sub.of_join_right hj₀))))
    obtain rfl : p₀ = p₀' := join_cancel hj hj₀
    exact Or.inr (Or.inl ⟨_, _, _, m, O, Finset.Subset.refl _, rfl,
      hall pq (hfit.good.stopped a Q₁ pq ha) p' hj'⟩)
  | @detach a κ p₁ p' T' ht' hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    obtain ⟨Q₁, e, hj, -, -, -, rfl⟩ := hact.detach_inv
    obtain ⟨Qf, p₀', hj₀, -, hs⟩ := hF.detach a κ rfl
    obtain rfl : Q₁ = Qf := Excl.mk.inj (Option.some.inj
      ((hdl_sub (Sub.of_join_right hj)).symm.trans (hdl_sub (Sub.of_join_right hj₀))))
    obtain rfl : p' = p₀' := join_cancel hj hj₀
    exact Or.inr (Or.inl ⟨_, _, _, m, O, Finset.subset_union_left, rfl, hs⟩)
  | @newlock Rf κ p₁ r p' ℓ T' ht' hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    obtain ⟨p₀, hP, -, hr, hj, hj', rfl⟩ := hact.newlock_inv
    obtain ⟨-, pR', p₀', hr', hj₀, -, hall⟩ := hF.newlock Rf κ rfl
    obtain rfl : r = pR' := hP _ _ _ hr hr' (Sub.of_join_left hj) (Sub.of_join_left hj₀)
    obtain rfl : p₀ = p₀' := join_cancel (join_comm hj) (join_comm hj₀)
    have hlD : ℓ ∉ D₀ := Finset.disjoint_singleton_left.1 hd
    exact Or.inr (Or.inl ⟨_, _, _, m, O, by rw [Finset.union_comm, ← Finset.insert_eq], rfl,
      hall ℓ hlD p' hj'⟩)
  | @acquire ℓ κ p₁ r p' T' ht' hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    obtain ⟨cl, p₀, p₁, hh, hj, hl, hj₁, hj', rfl⟩ := hact.acquire_inv
    obtain ⟨cl', p₀', hh', hj₀, -, hall⟩ := hF.acquire ℓ κ rfl
    obtain ⟨c₀, hc, -⟩ := cell_sub (Sub.of_join_right hj)
    have hch : c₀.held = false := cell_plain_of_set hj hj₁ hc hh
    obtain rfl := join_func hj₁ (cell_flip_part hj hc (hh.trans hch.symm) true)
    have hfml : cl.fml = cl'.fml :=
      (cell_sub_fml (Sub.of_join_right hj) hc).1.symm.trans
        (cell_sub_fml (Sub.of_join_right hj₀) hc).1
    have hr : r ∈ sem cl'.fml := hfml ▸ hfit.good.free ℓ cl.fml r hl
    exact Or.inr (Or.inl ⟨_, _, _, m, _, Finset.Subset.refl _, rfl,
      hall r hr _ p' (cell_flip_part hj₀ hc (hh'.trans hch.symm) true) hj'⟩)
  | @release ℓ κ p₁ r p' T' ht' hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    obtain ⟨cl, p₀, p₁, hh, hj, hl, hr, hj₀, hj', rfl⟩ := hact.release_inv
    obtain ⟨cl', q₀, pR', q₁, hh', -, hjq, hr', hjq₀, -, hall⟩ := hF.release ℓ κ rfl
    obtain ⟨c₀, hc, -⟩ := cell_sub (Sub.of_join_right hj)
    have hfml : cl.fml = cl'.fml :=
      (cell_sub_fml (Sub.of_join_right hj) hc).1.symm.trans
        (cell_sub_fml (Sub.of_join_right hjq) hc).1
    have hP : Precise sem cl.fml := hfit.good.precise ℓ _ hl
    obtain rfl : r = pR' := hP _ _ _ hr (hfml ▸ hr')
      (Sub.trans (Sub.of_join_left hj₀) (Sub.of_join_left hj))
      (Sub.trans (Sub.of_join_left hjq₀) (Sub.of_join_left hjq))
    obtain ⟨x, hx, hrx⟩ := join_assoc hj₀ hj
    obtain ⟨y, hy, hry⟩ := join_assoc hjq₀ hjq
    obtain rfl : x = y := join_cancel (join_comm hrx) (join_comm hry)
    obtain ⟨cx, hcx, -⟩ := cell_sub (Sub.of_join_right hx)
    have hcxh : cx.held = true := (cell_sub_fml (Sub.of_join_right hx) hcx).2 hh
    obtain rfl := join_func hj' (cell_flip_part hx hcx (hh.trans hcxh.symm) false)
    exact Or.inr (Or.inl ⟨_, _, _, m, _, Finset.subset_union_left, rfl,
      hall _ (cell_flip_part hy hcx (hh'.trans hcxh.symm) false)⟩)
  | @destroy ℓ κ p₁ r p' T' ht' hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    obtain ⟨R₁, p₀, hj, hl, hj', rfl⟩ := hact.destroy_inv
    obtain ⟨Rf, p₀', hj₀, hall⟩ := hF.destroy ℓ κ rfl
    obtain rfl : R₁ = Rf := congrArg LCell.fml (Option.some.inj
      ((cell_full_sub (Sub.of_join_right hj)).symm.trans (cell_full_sub (Sub.of_join_right hj₀))))
    obtain rfl : p₀ = p₀' := join_cancel hj hj₀
    exact Or.inr (Or.inl ⟨_, _, _, m, O, Finset.Subset.refl _, rfl,
      hall r (hfit.good.free ℓ R₁ r hl) p' hj'⟩)

variable {D D' : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {Rk : 𝔸 → Ordinal.{u}}

theorem GoodTot.proof_td_step {g z : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    (hG : GoodTot M sem lvl D σ Rk) (hfit : FitsAt sem σ g z) (h : Step M sem σ g t B N σ')
    (hd : Disjoint B D) :
    ∃ Rk' : 𝔸 → Ordinal.{u}, GoodTot M sem lvl (D ∪ N) σ' Rk' ∧
      Relation.CutExpand (· < ·) (σ'.pool.dom.val.map Rk') (σ.pool.dom.val.map Rk) := by
  have htm : t ∈ σ.pool.dom := h.mem_pool
  obtain ⟨⟨c, p⟩, ht⟩ := FMap.mem_dom_iff.1 htm
  obtain ⟨Q, Sp, D₀, m, O, hD₀, hs⟩ := hG t c p ht
  obtain ⟨β, hβ, hF⟩ := Machine.safeDTO_iffRev.1 hs
  have hmono : ∀ s c₁ p₁, σ.pool.val s = some (c₁, p₁) → TotAt M sem lvl (D ∪ N) c₁ p₁ (Rk s) :=
    fun s c₁ p₁ hs₁ => (hG s c₁ p₁ hs₁).mono Finset.subset_union_left
  rcases h.proof_td_safeDTF hF ht hfit (hd.mono_right hD₀) with
    he | ⟨c', p', D₁, m', O', hD₁, he, hr⟩ | ⟨a, cc, pc, c', p', Qc, Sc, mc, ha, hDa, he, hrc, hrp⟩
  · refine ⟨Rk, fun s c₁ p₁ hs₁ => ?_, ?_⟩
    · rw [he] at hs₁
      by_cases hst : s = t
      · subst hst
        rw [FMap.val_erase_self] at hs₁
        cases hs₁
      · rw [FMap.val_erase_of_ne _ hst] at hs₁
        exact hmono s c₁ p₁ hs₁
    · rw [he, FMap.dom_erase]
      exact cutExpand_erase _ Rk _ htm
  · refine ⟨Function.update Rk t β, fun s c₁ p₁ hs₁ => ?_, ?_⟩
    · rw [he] at hs₁
      by_cases hst : s = t
      · subst hst
        rw [FMap.val_insert_self] at hs₁
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs₁)
        rw [Function.update_self]
        exact ⟨Q, Sp, D₁, m', O', hD₁.trans (Finset.union_subset_union_left hD₀), hr⟩
      · rw [FMap.val_insert_of_ne _ hst] at hs₁
        rw [Function.update_of_ne hst]
        exact hmono s c₁ p₁ hs₁
    · rw [he, FMap.dom_insert, Finset.insert_eq_of_mem htm]
      exact cutExpand_update _ Rk _ htm hβ
  · have hta : t ≠ a := fun e => ha (e ▸ htm)
    have hDa' : insert a D₀ ⊆ D ∪ N := hDa.trans (Finset.union_subset_union_left hD₀)
    refine ⟨Function.update (Function.update Rk a β) t β, fun s c₁ p₁ hs₁ => ?_, ?_⟩
    · rw [he] at hs₁
      by_cases hst : s = t
      · subst hst
        rw [FMap.val_insert_self] at hs₁
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs₁)
        rw [Function.update_self]
        exact ⟨Q, Sp, _, m, O, hDa', hrp⟩
      · rw [FMap.val_insert_of_ne _ hst] at hs₁
        rw [Function.update_of_ne hst]
        by_cases hsa : s = a
        · subst hsa
          rw [FMap.val_insert_self] at hs₁
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs₁)
          rw [Function.update_self]
          exact ⟨Qc, Sc, _, mc, ∅, hDa', hrc⟩
        · rw [FMap.val_insert_of_ne _ hsa] at hs₁
          rw [Function.update_of_ne hsa]
          exact hmono s c₁ p₁ hs₁
    · rw [he, FMap.dom_insert, FMap.dom_insert,
        Finset.insert_eq_of_mem (Finset.mem_insert_of_mem htm)]
      exact cutExpand_fork _ Rk _ htm ha hβ

theorem GoodTot.proof_td_not_div {E : Env 𝔸 W Fml X} {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hG : GoodTot M sem lvl u.1 u.2.1 Rk) : ¬ (sys M sem E).Div u := by
  have hwf : WellFounded (Relation.CutExpand (fun a b : Ordinal.{u} => a < b)) :=
    WellFounded.cutExpand (hr := wellFounded_lt)
  generalize hμ : u.2.1.pool.dom.val.map Rk = μ
  induction μ using hwf.induction generalizing u Rk with
  | _ μ ih =>
    intro hdiv
    obtain ⟨D, σ, q⟩ := u
    rcases hdiv.unfold with hb | ⟨u', hs, hd'⟩
    · obtain ⟨t, p, ht⟩ := hb
      obtain ⟨Q, Sp, D₀, m, O, -, hs⟩ := hG t _ p ht
      obtain ⟨β, -, hF⟩ := Machine.safeDTO_iffRev.1 hs
      exact hF.bot rfl trivial
    · cases hs with
      | mk hFz hst hdis =>
        obtain ⟨Rk', hG', hcut⟩ := hG.proof_td_step hFz hst (hdis.mono_right Finset.subset_union_left)
        subst hμ
        exact ih _ hcut (hG'.mono Finset.subset_union_left) rfl hd'

theorem GoodTot.proof_td_reach {E : Env 𝔸 W Fml X} {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hr : (sys M sem E).Reach u u') (hG : GoodTot M sem lvl u.1 u.2.1 Rk) :
    ∃ Rk' : 𝔸 → Ordinal.{u}, GoodTot M sem lvl u'.1 u'.2.1 Rk' := by
  induction hr with
  | refl => exact ⟨Rk, hG⟩
  | tail _ ht ih =>
    obtain ⟨Rk₁, hG₁⟩ := ih
    rcases ht with hs | ⟨acc, hm⟩
    · cases hs with
      | mk hFz hst hdis =>
        obtain ⟨Rk', hG', -⟩ := hG₁.proof_td_step hFz hst (hdis.mono_right Finset.subset_union_left)
        exact ⟨Rk', hG'.mono Finset.subset_union_left⟩
    · cases hm with
      | mk _ _ hmv _ _ =>
        exact ⟨Rk₁, (hG₁.move hmv).mono
          (Finset.subset_union_left.trans Finset.subset_union_left)⟩

theorem GoodTot.proof_td_one {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {α : Ordinal.{u}}
    (h : TotAt M sem lvl D c p α) (T : Tbl 𝔸 W Fml) (t : 𝔸) (o : Option Fml) :
    GoodTot M sem lvl D (Cfg.one T t c p o) fun _ => α := by
  intro s c₁ p₁ hs₁
  have hst : s = t := by
    by_contra hne
    rw [show (Cfg.one T t c p o : Cfg 𝔸 S W Fml X).pool.val s = none from
      FMap.val_single_of_ne hne _] at hs₁
    cases hs₁
  subst hst
  rw [show (Cfg.one T s c p o : Cfg 𝔸 S W Fml X).pool.val s = some (c, p) from
    FMap.val_single_self _ _] at hs₁
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs₁)
  exact h

theorem _root_.SSA.Machine.SafeDTotRev.proof_td_not_div {E : Env 𝔸 W Fml X} {Q : PostT 𝔸 W Fml X}
    {Sp : PostP 𝔸 W Fml} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ}
    {O : Finset ℕ} (hs : M.SafeDTotRev True sem lvl Q Sp D c p m O) {D₁ : Finset 𝔸} (hD : D ⊆ D₁)
    (T : Tbl 𝔸 W Fml) (t : 𝔸) (o : Option Fml) (q : E.Q) :
    ¬ (sys M sem E).Div (D₁, Cfg.one T t c p o, q) := by
  obtain ⟨α, hα⟩ := hs
  exact GoodTot.proof_td_not_div (lvl := lvl) (GoodTot.proof_td_one ⟨Q, Sp, D, m, O, hD, hα⟩ T t o)

theorem _root_.SSA.Machine.SafeDTotRev.proof_td_not_divAt {E : Env 𝔸 W Fml X} {Q : PostT 𝔸 W Fml X}
    {Sp : PostP 𝔸 W Fml} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ}
    {O : Finset ℕ} (hs : M.SafeDTotRev True sem lvl Q Sp D c p m O) {D₁ : Finset 𝔸} (hD : D ⊆ D₁)
    (T : Tbl 𝔸 W Fml) (t : 𝔸) (o : Option Fml) (q q' : E.Q) :
    ¬ DivAt M sem E D₁ (Cfg.one T t c p o) q q' := by
  obtain ⟨α, hα⟩ := hs
  rintro ⟨D', σ', hr, hd⟩
  obtain ⟨Rk', hG'⟩ := GoodTot.proof_td_reach (lvl := lvl) hr
    (GoodTot.proof_td_one ⟨Q, Sp, D, m, O, hD, hα⟩ T t o)
  exact hG'.proof_td_not_div hd

end Pool

end SSA
