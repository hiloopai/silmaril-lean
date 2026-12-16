module

public import Silmaril.SSA.Refinement.IntermediateFault.Defs
import Silmaril.Proofs.SSA.Refinement.IntermediateFault.Setup
import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSloppyBeside.Thms

/-!
**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §4.11
at `1df3cb17934d33043540b19d20eeca6dc938c1b3`. See `NOTICES/KrishnaswamiSSA`.
Silmaril's concrete instance of the third-thread obstruction to deriving
soundness of the intermediate pool from the validity of two replacements.
-/

public section
noncomputable section

namespace SSA.Refinement.IntermediateFault

open Nom SepAlg Pool
open scoped ProdAlg Pointwise

attribute [local instance] tokens parts

variable {w w' : World} {D B : Finset ℕ} {p : Resource} {c : Program} {k : Op}
  {Post : Finset ℕ → Set (PUnit × Resource)} {Sp : Finset ℕ → Set Resource}

namespace Proofs

open Machine.DetCounter (supp_out supp_tok join_held)

variable {σ τ : Config} {t : ℕ} {g : Resource} {E : Pool.Env ℕ World PUnit PUnit} {q : E.Q}

theorem replace_fit (h : Fits sem σ g) (ht : σ.pool.val t = some (c, p)) (d : Program) :
    Fits sem (σ.setThr t d p) g := by
  obtain ⟨z, hz⟩ := h
  exact ⟨z, (fitsAt_setThr_tree ht).mpr hz⟩

theorem middle_fits : Fits sem middle emp := replace_fit fits entries.2.1 _

/-- Take an actual base step after splitting off the arbitrary pool frame. -/
theorem call_step (ht : σ.pool.val t = some (call k c, p)) (hf : Fits sem σ g)
    (h : k = .spend ∧ p.1 = .held ∨ k = .skip ∧ w' = p.1) :
    Pool.Step machine sem σ g t ∅ ∅ (σ.setThr t c (w', p.2)) := by
  obtain ⟨z, hz⟩ := hf
  obtain ⟨e, he, hj⟩ := hz.prod.take (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some ht))
  rw [Cfg.part_thr_of ht] at hj
  have step : ∃ u, machine.ActStep ⟨k, .unit⟩ z.1 ∅ .unit u ∧ Join w' e.1 u := by
    rcases h with ⟨rfl, hp⟩ | ⟨rfl, rfl⟩
    · have hbase : Join p.1 e.1 z.1 := hj.1
      obtain ⟨he', hz'⟩ := join_held (hp ▸ hbase)
      exact ⟨w', (act_iff _).mpr ⟨rfl, .inl ⟨rfl, hz'⟩⟩, he' ▸ join_emp _⟩
    · exact ⟨z.1, (act_iff _).mpr ⟨rfl, .inr ⟨rfl, rfl⟩⟩, hj.1⟩
  obtain ⟨u, ha, hj'⟩ := step
  simpa [supp_out, supp_tok] using Pool.Step.base (sem := sem) ht he hj ha hj'

theorem silent (hf : Fits sem σ (E.part q)) (hs : Pool.Step machine sem σ (E.part q) t ∅ ∅ τ) :
    (sys machine sem E).step (D, σ, q) (D, τ, q) := by
  obtain ⟨z, hz⟩ := hf
  simpa [sys, supp_tok] using EStep.mk (part := E.part) (q := q) (D := D) hz hs
    (Finset.disjoint_empty_left _)

private theorem restore (ht : σ.pool.val t = some (c, p)) (hf : Fits sem σ (E.part q))
    (hk : k = .spend ∧ p.1 = .held ∨ k = .skip) :
    (sys machine sem E).step (D, σ.setThr t (call k c) p, q) (D, σ, q) := by
  have hf' := replace_fit hf ht (call k c)
  have hs := call_step (t := t) (p := p) (c := c) (k := k) (w' := p.1)
    (by simp [Cfg.setThr]) hf' (hk.imp_right (fun h => ⟨h, rfl⟩))
  rw [Prod.mk.eta, Cfg.setThr_setThr, Cfg.setThr_self ht] at hs
  exact silent hf' hs

private theorem order_of_reach (hr : (sys machine sem E).Reach (D, τ, q) (D, σ, q)) :
    PoolLe machine sem E D σ τ q where
  ends _ _ h := let ⟨e, d, r⟩ := h; ⟨e, d, hr.trans r⟩
  covers _ h := let ⟨d, v, r⟩ := h; ⟨d, v, hr.trans r⟩
  divAt _ h := let ⟨d, v, r, b⟩ := h; ⟨d, v, hr.trans r, b⟩
  infs := Sys.Inf.of_reach hr

private theorem shows (hk : k = .spend ∧ p.1 = .held ∨ k = .skip) :
    ShowsLeS machine sem Sp D c (call k c) p := by
  have replay (E : Pool.Env ℕ World PUnit PUnit) (d : Finset ℕ) (q : E.Q) (t : ℕ)
      (T : Tbl ℕ World PUnit) (o : Option PUnit) (hf : Fits sem (Cfg.one T t c p o) (E.part q)) :
      PoolLe machine sem E d (Cfg.one T t c p o) (Cfg.one T t (call k c) p o) q := by
    have hs := restore (D := d) (c := c) (t := t) (by simp [Cfg.one]) hf hk
    simp only [Cfg.one, Cfg.setThr, fmap_single_insert] at hs
    exact order_of_reach (Sys.Reach.step hs)
  exact ⟨fun E _ d q t T o _ _ _ hf => (replay E d q t T o hf).ends,
    fun E _ d q t T o _ _ _ hf => (replay E d q t T o hf).covers,
    fun E _ d q t T o _ _ _ hf => (replay E d q t T o hf).divAt,
    fun E _ d q t T o _ _ _ hf => (replay E d q t T o hf).infs⟩

theorem child_le : LeSRev machine sem (fun _ => sem .unit) D child (call .spend child) owned :=
  ⟨child_safe (.inl rfl), replacement_safe, shows (.inl ⟨rfl, rfl⟩)⟩

theorem return_le : LeSRev machine sem (fun _ => ∅) D done (call .skip done) emp :=
  ⟨done_safe, skip_safe, shows (.inr rfl)⟩

theorem target_step : (sys machine sem idle).step (names, target, .unit) (names, middle, .unit) :=
  restore (by simpa [middle, Cfg.setThr] using entries.2.2) middle_fits (.inr rfl)

theorem middle_step : (sys machine sem idle).step (names, middle, .unit) (names, original, .unit) :=
  restore entries.2.1 fits (.inl ⟨rfl, rfl⟩)

theorem pool_le : PoolLe machine sem idle names original target .unit :=
  order_of_reach ((Sys.Reach.step target_step).trans (Sys.Reach.step middle_step))

end Proofs

end SSA.Refinement.IntermediateFault
