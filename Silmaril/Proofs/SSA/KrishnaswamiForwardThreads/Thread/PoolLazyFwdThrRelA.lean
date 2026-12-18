module

public import Silmaril.SSA.KrishnaswamiForwardNames.StandIns.PoolLazyFwdThrForkA.Thms
public import Silmaril.SSA.KrishnaswamiForwardNames.StandIns.PoolLazyFwdThrBaseA.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThrRelA.lean
   Revision 13afee2b9ea47c395b04dd782f6372515c7e0a50. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V13afee2b.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.Ve2a996fe.SC.Pool hiding FwdAt FwdMoveTo FwdMoveThrOk
open _root_.SSA.SC.Pool (markHeld stripTok)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_ftr_cell_unheld {ℓ : 𝔸} {c cz : LCell Fml} {e z : Part 𝔸 W Fml}
    (hj : Join e (cell W ℓ c) z) (hc : c.held = true) (hz : z.2.2.1.val ℓ = some cz) :
    Join e (cell W ℓ (c.setHeld false))
      (z.1, z.2.1, z.2.2.1.insert ℓ (cz.setHeld false), z.2.2.2) := by
  obtain ⟨h1, h2, h3, h5⟩ := hj
  refine ⟨h1, h2, fun x => ?_, h5⟩
  by_cases hx : x = ℓ
  · subst hx
    have h4 := h3 x
    rw [show (cell W x c).2.2.1.val x = some c from FMap.val_single_self x _, hz] at h4
    rw [show (cell W x (c.setHeld false)).2.2.1.val x = some (c.setHeld false) from
      FMap.val_single_self x _, FMap.val_insert_self]
    cases hex : e.2.2.1.val x with
    | none =>
      rw [hex] at h4
      obtain rfl : cz = c := Option.some.inj h4
      exact rfl
    | some c₀ =>
      rw [hex] at h4
      obtain ⟨k1, k2, k3, k4, k5⟩ := OJoin.some_iff.1 h4
      have hc₀ : c₀.held = false := by
        cases h : c₀.held
        · rfl
        · exact (k4 ⟨h, hc⟩).elim
      refine OJoin.some_iff.2 ⟨k1, k2, k3, fun h => ?_, ?_⟩
      · rw [hc₀] at h
        exact Bool.false_ne_true h.1
      · rw [hc₀]
        rfl
  · have h4 := h3 x
    rw [show (cell W ℓ c).2.2.1.val x = none from FMap.val_single_of_ne hx _] at h4
    rw [show (cell W ℓ (c.setHeld false)).2.2.1.val x = none from FMap.val_single_of_ne hx _,
      FMap.val_insert_of_ne _ hx]
    exact h4

end

theorem proof_ftr_prod_rel {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)]
    {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g za : Part 𝔸 W Fml} {t n : 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p p₀ p₁ p' r : Part 𝔸 W Fml} {cl : LCell Fml} {R : Fml}
    (hz : BigJoin (σ.part g) σ.slots za) (ht : σ.pool.val t = some (c, p))
    (hlk : σ.lk.val n = some (R, .held))
    (hj : Join p₀ (cell W n cl) p) (hh : cl.held = true) (hj0 : Join r p₁ p₀)
    (hj1 : Join p₁ (cell W n (cl.setHeld false)) p') (R' : Fml) :
    ∃ cz, za.2.2.1.val n = some cz ∧ cz.held = true ∧
      BigJoin (((σ.withTbl (σ.toTbl.lkIns n (R', .free r))).setThr t c' p').part g)
        ((σ.withTbl (σ.toTbl.lkIns n (R', .free r))).setThr t c' p').slots
        (za.1, za.2.1, za.2.2.1.insert n (cz.setHeld false), za.2.2.2) := by
  have hti : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
  have hli : Slot.lock n ∈ σ.slots := Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hlk)
  have hne : Slot.thr t ≠ Slot.lock n := by intro h; cases h
  obtain ⟨e, E, he, hjE, -, hjz⟩ := hz.take2 hti hli hne
  rw [Cfg.part_lock_of hlk] at hjE
  obtain rfl : E = e := join_func hjE (join_comm (join_emp e))
  rw [Cfg.part_thr_of ht] at hjz
  obtain ⟨Y₁, hY, hcY⟩ := join_assoc (join_comm hj) hjz
  obtain ⟨cz, hcz, hczc⟩ := cell_sub (Sub.of_join_left hcY)
  have hczh : cz.held = true := by
    rcases hczc with rfl | ⟨c₀, hc₀⟩
    · exact hh
    · rw [(LCell.cjoin_iff.1 hc₀).2.2.2.2, hh, Bool.or_true]
  have hflip := proof_ftr_cell_unheld (join_comm hcY) hh hcz
  obtain ⟨W₁, hW1, hW2⟩ := join_assoc hj0 hY
  obtain ⟨V, hV1, hV2⟩ := join_assoc hW2 hflip
  obtain ⟨U, hU1, hU2⟩ := join_assoc (join_comm hW1) hV1
  obtain rfl : p' = U := join_func hj1 hU1
  obtain ⟨E', hE'1, hE'2⟩ := join_assoc' hV2 hU2
  refine ⟨cz, hcz, hczh, ?_⟩
  have hk := BigJoin.keep2 (f := σ.part g) (a := p') (b := r) hti hli hne he hE'1 (join_comm hE'2)
  rw [Cfg.slots_setThr, Cfg.slots_lkIns, Finset.insert_eq_of_mem hli, Finset.insert_eq_of_mem hti,
    Cfg.part_setThr, Cfg.part_lkIns]
  exact hk

theorem proof_ftr_shown_eq {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
    {Q₀ : Type u} {x x' : LzSt 𝔸 S W Fml Y Q₀} {n : 𝔸}
    {e' : Fml × LockE (Part 𝔸 W Fml)} {cz : LCell Fml}
    (hlk : x'.pool.lk = x.pool.lk.insert n e') (hfree : e'.2.isHeld = false)
    (hpriv : x'.priv = x.priv)
    (hz : x.prod.2.2.1.val n = some cz) (hczh : cz.held = true)
    (hprod : x'.prod = (x.prod.1, x.prod.2.1, x.prod.2.2.1.insert n (cz.setHeld false), x.prod.2.2.2))
    (hold : n ∈ x.priv ∨ ∀ e, x.pool.lk.val n = some e → e.2.isHeld = true) :
    (LzSt.shown x') = (LzSt.shown x) := by
  simp only [LzSt.shown, markHeld, stripTok]
  rw [hprod, hpriv, hlk]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
  refine FMap.ext_val (funext fun m => ?_)
  simp only [FMap.mapOn, FMap.without, Finset.mem_filter, Finset.mem_sdiff, FMap.dom_insert,
    Finset.mem_insert]
  by_cases hm : m = n
  · subst hm
    by_cases hp : m ∈ x.priv
    · simp [hp]
    · have hold' := hold.resolve_left hp
      have hnot : ¬ ((m ∈ x.pool.lk.dom ∧ m ∉ x.priv) ∧
          Option.map (fun e => e.2.isHeld) (x.pool.lk.val m) = some false) := by
        rintro ⟨-, h⟩
        obtain ⟨e, he, he'⟩ := Option.map_eq_some_iff.1 h
        rw [hold' e he] at he'
        cases he'
      rw [ite_eq_right_iff.2 (fun h => absurd h hnot)]
      simp only [hp, ite_false, FMap.val_insert_self, Option.map_some, hfree, true_or, not_false_eq_true,
        and_self, ite_true, hz]
      congr 1
      exact LCell.ext rfl hczh.symm rfl
  · simp only [FMap.val_insert_of_ne _ hm, hm, false_or]

end SSA.V13afee2b.SC.Pool
