module

public import Silmaril.SSA.Refinement.NoFault.Posts.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolCarry.Thms
public import Mathlib.Order.Filter.Cofinite

/-! A fresh, joinable id for a principal thread in Neel Krishnaswami's pool model.
Independent proof for *ssa-v2*, invariant-safety §§1.1, 4, 5. -/

@[expose] public section

namespace SSA.Refinement.StopTransfer.Proofs

open Nom SepAlg Pool Filter
open scoped ProdAlg

universe u

variable {A W F X : Type u} [DecidableEq A] {S : ActSig.{u}}

/-- Change just the keys. No permutation acts on a tree or a resource. -/
def rekey {Y : Type u} (e : A ≃ A) (m : FMap A Y) : FMap A Y where
  dom := m.dom.map e.toEmbedding
  val i := m.val (e.symm i)
  hdom i := by simp [m.hdom]

omit [DecidableEq A] in
theorem rekey_val {Y : Type u} (e : A ≃ A) (m : FMap A Y) (i : A) :
    (rekey e m).val (e i) = m.val i := by simp [rekey]

theorem rekey_insert {Y : Type u} (e : A ≃ A) (m : FMap A Y) (i : A) (y : Y) :
    rekey e (m.insert i y) = (rekey e m).insert (e i) y :=
  FMap.ext_val (funext fun j => by simp [rekey, FMap.val_insert, e.symm_apply_eq])

theorem rekey_erase {Y : Type u} (e : A ≃ A) (m : FMap A Y) (i : A) :
    rekey e (m.erase i) = (rekey e m).erase (e i) :=
  FMap.ext_val (funext fun j => by simp [rekey, FMap.val_erase, e.symm_apply_eq])

private theorem rekey_swap {Y : Type u} {m : FMap A Y} {t a : A} {y : Y}
    (ht : m.val t = some y) (ha : a ∉ m.dom) :
    rekey (Equiv.swap t a) m = (m.erase t).insert a y := by
  have ne : t ≠ a := fun h => ha (h ▸ FMap.mem_dom_of_eq_some ht)
  apply FMap.ext_val
  funext i
  by_cases h : i = t
  · simp [rekey, h, ne, FMap.val_eq_none ha]
  by_cases k : i = a
  · simp [rekey, k, ht]
  simp [rekey, Equiv.swap_apply_of_ne_of_ne h k, h, k]

/-- Preserve all old table entries and add one running entry. -/
def relay (t a : A) (φ : F) (σ : Cfg A S W F X) : Cfg A S W F X :=
  { σ with toTbl := σ.toTbl.thIns a (φ, .running)
           pool := rekey (Equiv.swap t a) σ.pool
           tok := rekey (Equiv.swap t a) σ.tok }

/-- The old run token and the new handle go to the observer. -/
def pad (t a : A) (φ : F) (g : Part A W F) : Part A W F :=
  (g.1, g.2.1.insert a ⟨φ⟩, g.2.2.1, g.2.2.2.insert t ⟨φ⟩)

variable [Infinite A] [NomSepAlg A W] [Nominal A F]
  {sem : F → Set (Part A W F)}
  {σ τ : Cfg A S W F X} {t a i : A} {φ : F} {p r g z : Part A W F}
  {c : Tree (thrSigF A F S).R X}

private theorem absorb (h : FitsAt sem σ g z) (ht : σ.tok.val t = some φ) :
    ∃ g₁, Join g (runTok W t φ) g₁ ∧ FitsAt sem (σ.dropTok t) g₁ z := by
  have he := Cfg.env_mem_slots (σ := σ)
  have hi := Cfg.tok_mem_slots.mpr (FMap.mem_dom_of_eq_some ht)
  obtain ⟨b, _, hb, hj, _, hk⟩ := h.prod.take2 he hi (by simp)
  rw [Cfg.part_tok_of ht] at hj
  obtain ⟨g₁, hp, hq⟩ := join_assoc' hk hj
  refine ⟨g₁, hp, ?_, h.agree, h.good, h.out⟩
  rw [Cfg.slots_dropTok, Cfg.part_env _ g, Cfg.part_dropTok]
  exact BigJoin.del2 emp he (by simp) hb hq

private theorem shift (h : FitsAt sem σ g z) (ht : σ.pool.val t = some (c, p))
    (hp : a ∉ σ.pool.dom) (ho : a ∉ σ.out.dom) :
    FitsAt sem ((σ.dropThr t).setThr a c p) g z := by
  refine ⟨?_, h.agree, h.good, ?_⟩
  · rw [Cfg.slots_setThr, Cfg.slots_dropThr, Cfg.part_setThr, Cfg.part_dropThr]
    have hj := h.prod.move (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some ht))
      (k := Slot.thr a) (by simpa using hp)
    rwa [Cfg.part_thr_of ht] at hj
  · exact Finset.disjoint_insert_left.mpr ⟨ho, h.out.mono_left (Finset.erase_subset ..)⟩

private theorem attach (h : FitsAt sem σ g z)
    (he : a ∉ σ.th.dom) (ht : a ∉ σ.tok.dom) (hr : a ∉ z.2.2.2.dom) (hh : a ∉ z.2.1.dom)
    (hg : Join g (hdl W a φ) r) :
    FitsAt sem ((σ.withTbl (σ.toTbl.thIns a (φ, .running))).setTok a φ)
      r (pad a a φ z) := by
  refine ⟨?_, h.agree.thIns a φ, h.good.thIns a _ (by simp), h.out⟩
  obtain ⟨b, hb, hj⟩ := h.prod.take Cfg.env_mem_slots
  obtain ⟨_, hk, hl⟩ := join_assoc (join_comm hj) (join_hdl_of_not_mem φ hh)
  obtain rfl := join_func hk hg
  rw [Cfg.slots_setTok, Cfg.slots_thIns, Cfg.part_setTok, Cfg.part_thIns, Cfg.part_env _ g]
  have hm := BigJoin.replace Cfg.env_mem_slots hb (join_comm hl)
  have hn := BigJoin.put (i := Slot.ent a) (by simpa using he) hm (join_comm (join_emp _))
  exact BigJoin.put (by simp [ht]) hn (join_comm (join_runTok_of_not_mem φ hr))

/-- The machine state is identical; only the two token maps of the whole grow. -/
theorem relay_fit (h : FitsAt sem σ g z) (ht : t ∈ σ.pool.dom) (hq : σ.tok.val t = some φ) :
    ∀ᶠ a in cofinite, FitsAt sem (relay t a φ σ) (pad t a φ g) (pad a a φ z) ∧
      ∃ b, Join g (runTok W t φ) b ∧ Join b (hdl W a φ) (pad t a φ g) := by
  obtain ⟨⟨c, p⟩, hc⟩ := FMap.mem_dom_iff.mp ht
  obtain ⟨b, hb, hf⟩ := absorb h hq
  have no := FMap.not_mem_dom_iff.mpr (not_mem_of_join_runTok hb)
  obtain rfl := join_func hb (join_runTok_of_not_mem φ no)
  filter_upwards [σ.pool.dom.eventually_cofinite_notMem, σ.out.dom.eventually_cofinite_notMem,
    σ.tok.dom.eventually_cofinite_notMem, σ.th.dom.eventually_cofinite_notMem,
    z.2.1.dom.eventually_cofinite_notMem, z.2.2.2.dom.eventually_cofinite_notMem,
    g.2.1.dom.eventually_cofinite_notMem] with a hp ho hk he hh hr hg
  have hj : Join (g.1, g.2.1, g.2.2.1, g.2.2.2.insert t ⟨φ⟩) (hdl W a φ) (pad t a φ g) :=
    join_hdl_of_not_mem φ hg
  refine ⟨?_, _, hb, hj⟩
  unfold relay
  rw [rekey_swap hc hp, rekey_swap hq hk]
  exact attach (shift hf hc hp ho) he (fun hm => hk (Finset.mem_of_mem_erase hm)) hr hh hj

end SSA.Refinement.StopTransfer.Proofs
