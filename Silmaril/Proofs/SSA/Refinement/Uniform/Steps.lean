module

public import Silmaril.Proofs.SSA.Refinement.Uniform.Bodies
public import Silmaril.SSA.Krishnaswami.Thread.PoolBridge.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolFork.Thms

/-!
# The writer is the only thread that can step

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Refinement.Uniform

open Nom Pool SepAlg
open PoolTraces.Uniformity (Rank Ledger Credit permits extendsMap)
open scoped Pointwise ProdAlg PoolTraces.Uniformity

namespace Proofs

abbrev Config (X : Type) := Cfg ℤ sig World Formula X
abbrev States {X : Type} (E : Pool.Env ℤ World Formula X) := Finset ℤ × Config X × E.Q

variable {X : Type} {t b k : ℤ} {σ τ : Config X} {c : Code X} {p g z : Share}
  {D B N : Finset ℤ} {f : ℤ → Code X} {i : ℕ} {a : Unit ⊕ ℤ} {v : Credit}

/-- Only one thread can act. All others are at bottom. -/
structure Active (σ : Config X) (t : ℤ) (c : Code X) (p : Share) : Prop where
  here : σ.pool.val t = some (c, p)
  rest : ∀ b ≠ t, ∀ d r, σ.pool.val b = some (d, r) → d = ⊥

theorem Active.one {T : Tbl ℤ World Formula} {o} : Active (Cfg.one T t c p o) t c p :=
  ⟨FMap.val_single_self _ _, fun _ h _ _ he => by
    rw [show (Cfg.one T t c p o).pool.val _ = none from FMap.val_single_of_ne h _] at he
    cases he⟩

theorem Active.set (h : Active σ t c p) (d : Code X) (r : Share) :
    Active (σ.setThr t d r) t d r :=
  ⟨FMap.val_insert_self _ _ _, fun b hb u s he => h.rest b hb u s
    ((FMap.val_insert_of_ne _ hb _).symm.trans he)⟩

theorem noWait (hs : Step machine sem σ g b B N τ)
    (hb : σ.pool.val b = some (⊥, p)) : False := by
  exact hs.not_bot hb

theorem Active.only (h : Active σ t c p) (hs : Step machine sem σ g b B N τ) : b = t := by
  by_contra hn
  obtain ⟨⟨d, r⟩, hr⟩ := FMap.mem_dom_iff.1 hs.mem_pool
  rw [h.rest b hn d r hr] at hr
  exact noWait hs hr

theorem frameAt (hf : FitsAt sem σ g z) (ht : σ.pool.val t = some (c, p)) :
    ∃ e, BigJoin (σ.part g) (σ.slots.erase (.thr t)) e ∧ Join p e z := by
  obtain ⟨e, he, hj⟩ := hf.prod.take (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht))
  exact ⟨e, he, hf.thr_join ht he⟩

theorem issueInv (h : Active σ t (issue a f) p) (he : p.1 = writer i)
    (hf : FitsAt sem σ g z) (hs : Step machine sem σ g b B N τ) :
    ∃ k v w, B = {k} ∧ N = supp z.1 ∪ supp (k, w) ∧ allowed a v ∧
      Writes z.1 k i v w ∧
      τ = σ.setThr t (park k (f k)) (issued k (i, v), p.2) ∧ FitsAt sem τ g (w, z.2) := by
  obtain rfl : b = t := h.only hs
  obtain ⟨e, z', k, w, r, hf', hj, ha, hJ, rfl, rfl⟩ := hs.base_inv h.here
  obtain ⟨rfl, hfit⟩ := fitsAt_base hf h.here hf' hj hJ (park k (f k))
  obtain ⟨rfl, j, v, hv, hw⟩ := actInv ha
  have hi : z'.1.val.2.1.n = i + 1 := writer_of_join (he.symm ▸ rfl) hj.1
  obtain rfl := Nat.succ.inj (hw.1.symm.trans hi)
  have hq := join_cancel hJ (issuePart he hj.1 hw)
  subst r
  exact ⟨_, _, _, rfl, rfl, hv, hw, rfl, hfit⟩

theorem issueStep (h : Active σ t (issue a f) p) (he : p.1 = writer i)
    (hf : FitsAt sem σ g z) {v w} (hv : allowed a v) (hk : k ∉ supp (𝔸 := ℤ) a)
    (hu : k ∉ supp z.1) (hw : Writes z.1 k i v w) :
    Step machine sem σ g t {k} (supp z.1 ∪ supp (k, w))
      (σ.setThr t (park k (f k)) (issued k (i, v), p.2)) := by
  obtain ⟨e, he', hj⟩ := frameAt hf h.here
  exact Step.base h.here he' hj (act hw hv hk hu) (issuePart he hj.1 hw)

noncomputable def spawned (σ : Config X) (t b : ℤ) (child : Share) (c : Code X) (p : Share) :=
  ((((σ.setThr b ⊥ child).withTbl (σ.toTbl.thIns b (done, .running))).setThr t c p).setTok b done)

theorem Active.spawn (h : Active σ t (park k c) p) (pc pp : Share) :
    Active (spawned σ t b pc c pp) t c pp := by
  refine ⟨FMap.val_insert_self _ _ _, fun s ht u r he => ?_⟩
  change ((σ.pool.insert b (⊥, pc)).insert t (c, pp)).val s = _ at he
  rw [FMap.val_insert_of_ne _ ht] at he
  by_cases hb : s = b
  · subst s
    rw [FMap.val_insert_self] at he
    exact (Prod.mk.inj (Option.some.inj he.symm)).1
  · rw [FMap.val_insert_of_ne _ hb] at he
    exact h.rest s ht u r he

theorem parkInv {n : ℕ} (h : Active σ t (park k c) p) (hp : p.1 = bundle k v n)
    (hf : FitsAt sem σ g z) (hs : Step machine sem σ g b B N τ) :
    ∃ s pp z', B = {s} ∧ N = {s} ∧ s ∉ σ.pool.dom ∧ s ∉ σ.out.dom ∧ σ.th.val s = none ∧
      s ∉ z.2.2.2.dom ∧ Join (parentPart p) (hdl World s done) pp ∧
      τ = spawned σ t s (ticket k v, emp) c pp ∧ FitsAt sem τ g z' ∧ z'.1 = z.1 := by
  obtain rfl : b = t := h.only hs
  obtain ⟨z', hfit, he⟩ := hs.fitsAt_fst hf (fun k v κ p hh => by
    have e := Tree.node_kind_eq (Prod.mk.inj (Option.some.inj (h.here.symm.trans hh))).1
    cases e)
  obtain ⟨pc, pp, pp', u, s, T, rfl, rfl, _, hc, hj, hp₁, hp₂, ht, hu, hz, hτ⟩ := hs.fork_inv h.here
  obtain ⟨hth, hdl, rfl⟩ := ht.fork_inv
  have hh : Join (ticket k v, emp) (parentPart p) p := splitPart hp
  have eq := precise (.inr k) _ _ _ hc ⟨v, rfl⟩ ⟨_, join_comm hj⟩ ⟨_, join_comm hh⟩
  subst pc
  have eq := join_cancel (join_comm hj) (join_comm hh)
  subst pp
  obtain rfl := hu.func hf.prod
  exact ⟨_, _, _, rfl, rfl, hp₁, hp₂, hth, hz, hdl, hτ, hfit, he⟩

theorem parkStep {n : ℕ} (h : Active σ t (park k c) p) (hp : p.1 = bundle k v n)
    (hf : FitsAt sem σ g z) (hb : b ∉ σ.pool.dom) (ho : b ∉ σ.out.dom) (ht : σ.th.val b = none)
    (hz : b ∉ z.2.2.2.dom) {pp} (hj : Join (parentPart p) (hdl World b done) pp) :
    Step machine sem σ g t {b} {b} (spawned σ t b (ticket k v, emp) c pp) := by
  have hh : Join (ticket k v, emp) (parentPart p) p := splitPart hp
  exact Step.fork h.here (precise (.inr k)) ⟨v, rfl⟩ hh hb ho (.fork _ _ ht hj) hf.prod hz

end Proofs

end SSA.Refinement.Uniform
