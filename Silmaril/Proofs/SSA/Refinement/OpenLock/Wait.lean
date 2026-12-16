module

public import Silmaril.SSA.Refinement.OpenLock.Defs

/-! A held lock rules out both types of acquisition in the open pool system. -/

public section

namespace SSA.Refinement.OpenLock.Proofs

universe u
open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} {K H D : Finset A} {R : F} {ℓ m t : A} {sem : F → Set (Part A W F)}

variable [∀ k, Nominal A (S.Ret k)] {M : Machine A S W} {E : Pool.Env A W F X}
  {T : Tbl A W F} {p g g' : Part A W F} {r : Tree (thrSigF A F S).R X}

private theorem no_acquire {T' : Tbl A W F} {v : Part A W F}
    (held : T.lk.val ℓ = some (R, .held)) : ¬ TAct sem T g (.acquire ℓ v) T' g' := by
  intro h
  cases h with
  | acquire _ _ _ _ _ eq _ _ => simp [held] at eq

theorem no_step (held : T.lk.val ℓ = some (R, .held)) (q : E.Q) (v) :
    ¬ (sys M sem E).step (D, Cfg.one T t (acquireN ℓ r) p none, q) v := by
  intro hs
  cases hs with
  | mk _ step _ =>
    have eq := Finset.mem_singleton.mp step.mem_pool
    rw [eq] at step
    obtain ⟨_, _, _, _, _, act, _⟩ := step.acquire_inv
      (show (Cfg.one T t (acquireN ℓ r) p none).pool.val t = some (acquireN ℓ r, p) by
        simp [Cfg.one])
    exact no_acquire held act

theorem refused {σ : Cfg A S W F X} {q : (contender X ℓ g g').Q}
    (held : σ.lk.val ℓ = some (R, .held)) (mark v) :
    ¬ (sys M sem (contender X ℓ g g')).move (D, σ, q) mark v := by
  intro h
  cases h with
  | mk _ offer mv _ _ =>
    obtain ⟨_, _, _, _, rfl, _⟩ := offer
    cases mv with
    | node act _ =>
      cases act with
      | node _ act => exact no_acquire held act

theorem stuck_here (held : T.lk.val ℓ = some (R, .held)) {q : E.Q}
    (noMove : ∀ mark v, ¬ (sys M sem E).move (D, Cfg.one T t (acquireN ℓ r) p none, q) mark v) :
    StuckAt M sem E D (Cfg.one T t (acquireN ℓ r) p none) q q := by
  refine ⟨D, _, .refl _, Finset.singleton_ne_empty _, ?_, ?_⟩
  · rintro ⟨s, v, h⟩
    by_cases eq : s = t <;> simp [Cfg.one, eq] at h
    exact Tree.bot_ne_node _ _ h.1.symm
  · rintro v (hs | ⟨mark, hm⟩)
    · exact no_step held q v hs
    · exact noMove mark v hm

theorem stuck_of_tr {σ σ' : Cfg A S W F X} {q q' q'' : E.Q} {D' : Finset A}
    (tr : (sys M sem E).tr (D, σ, q) (D', σ', q')) (h : StuckAt M sem E D' σ' q' q'') :
    StuckAt M sem E D σ q q'' := by
  obtain ⟨d, τ, hr, hτ⟩ := h
  exact ⟨d, τ, hr.head tr, hτ⟩

end SSA.Refinement.OpenLock.Proofs
