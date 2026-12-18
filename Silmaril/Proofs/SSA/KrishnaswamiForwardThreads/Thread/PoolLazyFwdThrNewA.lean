module

public import Silmaril.SSA.KrishnaswamiForwardNames.StandIns.PoolLazyFwdThrForkA.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThrNewA.lean
   Revision 13afee2b9ea47c395b04dd782f6372515c7e0a50. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V13afee2b.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.Ve2a996fe.SC.Pool hiding FwdAt FwdMoveTo FwdMoveThrOk
open _root_.SSA.SC.Pool (stripTok)

theorem proof_ftn_newlock_prod {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)]
    {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {t ℓ : 𝔸}
    {e c : Tree (thrSigF 𝔸 Fml S).R X} {p p₀ p' r : Part 𝔸 W Fml} {R : Fml}
    (hz : BigJoin (σ.part g) σ.slots z) (ht : σ.pool.val t = some (e, p))
    (hlk : σ.lk.val ℓ = none) (hj1 : Join r p₀ p)
    (hj2 : Join p₀ (cell W ℓ (LCell.full false R)) p') (hzc : ℓ ∉ z.2.2.1.dom) :
    BigJoin (((σ.withTbl (σ.toTbl.lkIns ℓ (R, .free r))).setThr t c p').part g)
      ((σ.withTbl (σ.toTbl.lkIns ℓ (R, .free r))).setThr t c p').slots
      ((z.1, z.2.1, z.2.2.1.insert ℓ (LCell.full false R), z.2.2.2) : Part 𝔸 W Fml) := by
  have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some ht
  have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 htm
  have hls : Slot.lock ℓ ∉ σ.slots := fun h =>
    (FMap.not_mem_dom_iff.2 hlk) (Cfg.lock_mem_slots.1 h)
  obtain ⟨E, hE, hpE⟩ := hz.take hts
  rw [Cfg.part_thr_of ht] at hpE
  obtain ⟨E', hrE, hpE'⟩ := join_assoc (join_comm hj1) hpE
  have h1 := BigJoin.put (f := σ.part g) (i := Slot.lock ℓ) (y := r)
    (fun h => hls (Finset.mem_of_mem_erase h)) hE hrE
  obtain ⟨y, hy, hyE⟩ := join_xchg hpE' (join_cell_of_not_mem (LCell.full false R) hzc)
  obtain rfl := join_func hj2 hy
  have hts' : Slot.thr t ∉ insert (Slot.lock ℓ) (σ.slots.erase (Slot.thr t)) := by
    rw [Finset.mem_insert, not_or]
    exact ⟨(fun h => by cases h), Finset.notMem_erase _ _⟩
  have h2 := BigJoin.put (i := Slot.thr t) (y := p') hts' h1 hyE
  have es : insert (Slot.thr t) (insert (Slot.lock ℓ) (σ.slots.erase (Slot.thr t))) =
      insert (Slot.thr t) (insert (Slot.lock ℓ) σ.slots) := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (h | h | ⟨-, h⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · by_cases hi : i = Slot.thr t
        · exact Or.inl hi
        · exact Or.inr (Or.inr ⟨hi, h⟩)
  rw [es] at h2
  rw [Cfg.part_setThr, Cfg.slots_setThr, Cfg.part_lkIns, Cfg.slots_lkIns]
  exact h2

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_ftn_strip_newlock {z : Part 𝔸 W Fml} {P : Finset 𝔸} {ℓ : 𝔸} {c : LCell Fml}
    (hℓ : ℓ ∉ tkn z) :
    stripTok (P ∪ {ℓ}) ((z.1, z.2.1, z.2.2.1.insert ℓ c, z.2.2.2) : Part 𝔸 W Fml) =
      stripTok P z := by
  have hm : ℓ ∈ P ∪ {ℓ} := Finset.mem_union_right _ (Finset.mem_singleton_self ℓ)
  have e1 : stripTok (P ∪ {ℓ}) ((z.1, z.2.1, z.2.2.1.insert ℓ c, z.2.2.2) :
      Part 𝔸 W Fml) = stripTok (P ∪ {ℓ}) z := by
    simp only [stripTok]
    rw [FMap.without_insert _ hm]
  rw [e1]
  exact stripTok_union_fresh (Finset.disjoint_singleton_right.2 hℓ)

end

theorem proof_ftn_shown_eq {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
    {Q₀ : Type u} {x x' : LzSt 𝔸 S W Fml Y Q₀} {ℓ : 𝔸}
    {e : Fml × LockE (Part 𝔸 W Fml)}
    (hlk : x'.pool.lk = x.pool.lk.insert ℓ e) (hpriv : x'.priv = x.priv ∪ {ℓ})
    (hℓ : ℓ ∉ x.pool.lk.dom)
    (hst : stripTok x'.priv x'.prod = stripTok x.priv x.prod) : (LzSt.shown x') = (LzSt.shown x) := by
  simp only [LzSt.shown]
  rw [hst]
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton, hlk,
    hpriv, FMap.dom_insert, Finset.mem_insert]
  by_cases hm : m = ℓ
  · simp [hm, hℓ]
  · simp only [hm, false_or, or_false, FMap.val_insert_of_ne _ hm]

end SSA.V13afee2b.SC.Pool
