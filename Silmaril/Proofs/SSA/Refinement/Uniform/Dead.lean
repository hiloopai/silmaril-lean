module

public import Silmaril.Proofs.SSA.Refinement.Uniform.Transfer
public import Silmaril.SSA.Refinement.Outer.Progress.Thms

/-!
# No joint deadlock in a projected round

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Refinement.Uniform

open Nom Pool SepAlg
open PoolTraces.Uniformity (Rank Ledger Credit permits extendsMap)
open scoped Pointwise ProdAlg PoolTraces.Uniformity

namespace Proofs

private inductive Stage : ConfigO → Prop
  | start {σ t a p i} : Active σ t (request a) p → p.1 = writer i → Stage σ
  | fork {σ t k v p} : Active σ t (park k finish) p → p.1 = issued k v → Stage σ
  | child {σ} : σ.AtBot → Stage σ

variable {E : Obs} [MulAction (FinPerm ℤ) E.Q] {u v : St E}

private theorem stage_reach (hk : Known E u.1 u.2.1 u.2.2) (st : Stage u.2.1)
    (run : (sys machine sem E).Reach u v) : Stage v.2.1 := by
  induction run with
  | refl => exact st
  | @tail v w run tr ih =>
    obtain ⟨D, σ, q⟩ := v
    rcases tr with step | ⟨acc, mv⟩
    · cases step with
      | @mk _ _ _ _ b B N z hf hs hd =>
        cases ih with
        | start h he =>
          obtain ⟨k, x, _, _, _, _, _, rfl, _⟩ := issueInv h he hf hs
          exact .fork (h.set _ _) rfl
        | @fork t k x p h he =>
          obtain ⟨a, _, _, _, _, ha, _, _, _, _, rfl, _⟩ := parkInv h he hf hs
          have ne : a ≠ t := fun eq => ha (eq.symm ▸ FMap.mem_dom_of_eq_some h.here)
          exact .child ⟨a, (ticket k x, emp), by
            simp [spawned, Cfg.setTok, Cfg.setThr, Cfg.withTbl, ne]⟩
        | child h =>
          obtain ⟨t, p, hit⟩ := h
          have k := Known.reach w1 run hk
          have ne : t ≠ b := fun e => hs.not_bot (e ▸ hit)
          have fresh : t ∉ B := Finset.disjoint_left.mp hd.symm
            (Finset.mem_union_left _ (Cfg.supports_thr k.pool hit).1)
          exact .child ⟨t, p, (hs.pool_val_other ne fresh).trans hit⟩
    · cases mv with
      | mk _ _ hm _ _ =>
        cases ih with
        | start h he => exact .start (h.ofPool hm.pool_eq) he
        | fork h he => exact .fork (h.ofPool hm.pool_eq) he
        | child h => obtain ⟨t, p, hit⟩ := h; exact .child ⟨t, p, hm.pool_eq.symm ▸ hit⟩

theorem requestStuck {a b : Unit ⊕ ℤ} {p : Share} {D : Finset ℤ} {i : ℕ}
    (hi : p.1 = writer i) (safe : SafeRetRev machine sem D (request a) p) :
    ShowsStuckS machine sem (fun _ => ∅) D (request a) (request b) p := by
  rintro E _ K q t T o sub st ok fit q' ⟨L, σ, run, live, dead⟩
  have good := good_one_of_safeDRev safe sub ok fit
  have k := st.known (safe.supports.mono (Finset.coe_subset.mpr sub))
  obtain ⟨z, hz⟩ := (GoodRev.reach run good).fits
  have waits := ((LocalOutcomes.disabled_iff hz
    (LocalOutcomes.reachRev_not_localFault good run) dead.1).mp dead.2).1
  cases stage_reach k (.start Active.one hi) run with
  | child h => exact (dead.1 h).elim
  | start h _ => exact (progress _ _ (LocalOutcomes.waits_node.mp (waits _ _ _ h.here))).elim
  | fork h _ => exact (LocalOutcomes.waits_node.mp (waits _ _ _ h.here)).elim

end Proofs

end SSA.Refinement.Uniform
