module

public import Silmaril.SSA.TraceComparison.Defs
import Silmaril.SSA.Krishnaswami.Thread.PoolBridge.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolCarry.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolHoles.Thms

/-! A loop of silent feedback returns has genuine divergence, but
never in a finite unrolling. This holds even beside a moving observer. -/

public section

universe u

namespace SSA.Pool.RoundPrefix

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {A Y : Type u}
  [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {E : Env 𝔸 W Fml Y}
  {σ : Cfg 𝔸 S W Fml (Y ⊕ A)} {ρ : Cfg 𝔸 S W Fml Y}
  {D : Finset 𝔸} {q q' : E.Q} {d : A → Tree (thrSigF 𝔸 Fml S).R Y}

namespace Proofs

private theorem no_step {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × E.Q}
    (h : ∀ t ∈ s.2.1.pool.dom, Awaiting s.2.1 t) : ¬ (before M sem E).step s s' := by
  rintro ⟨hn, _, hs, _⟩
  exact hn (h _ hs.mem_pool)

private theorem still_awaiting {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × E.Q}
    (hr : (before M sem E).Reach s s') (h : ∀ t ∈ s.2.1.pool.dom, Awaiting s.2.1 t) :
    ∀ t ∈ s'.2.1.pool.dom, Awaiting s'.2.1 t := by
  induction hr with
  | refl => exact h
  | tail _ ht ih =>
    rcases ht with hs | ⟨_, _, _, hm, _, _⟩
    · exact (no_step ih hs).elim
    · simpa only [Awaiting, hm.pool_eq] using ih

theorem not_divBefore (h : ∀ t ∈ σ.pool.dom, Awaiting σ t) : ¬ DivBefore M sem E D σ q q' := by
  rintro ⟨B, σ', hr, hd⟩
  have ha := still_awaiting hr h
  rcases hd.unfold with ⟨t, p, hb⟩ | ⟨_, hs, _⟩
  · obtain ⟨a, r, he⟩ := ha t (FMap.mem_dom_of_eq_some hb)
    exact Tree.bot_ne_ret (Sum.inr a) (Prod.mk.inj (Option.some.inj (hb.symm.trans he))).1
  · exact no_step ha hs

variable {T : Tbl 𝔸 W Fml} {t : 𝔸} {p : Part 𝔸 W Fml} {o : Option Fml}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {next : A → A}

theorem silent (h : ∀ a, c a = Tree.ret (Sum.inr (next a))) (a : A) :
    DivAt M sem E D (Cfg.one T t (Tree.dagger c a) p o) q q ∧
      ∀ n, ¬ DivBefore M sem E D (Cfg.one T t (Tree.rounds c n a) p o) q q := by
  constructor
  · rw [Tree.dagger_silent h]
    exact ⟨_, _, .refl _, .of_bot ⟨t, p, FMap.val_single_self _ _⟩⟩
  · have hr (n : ℕ) (z : A) : ∃ a', Tree.rounds c n z = Tree.ret (Sum.inr a') := by
      induction n generalizing z with
      | zero => exact ⟨z, rfl⟩
      | succ n ih =>
        rw [Tree.rounds_succ, h, Tree.ret_bind]
        exact ih (next z)
    intro n
    obtain ⟨a', ha⟩ := hr n a
    rw [ha]
    apply not_divBefore
    intro i hi
    obtain rfl := Finset.mem_singleton.mp hi
    exact ⟨a', p, FMap.val_single_self _ _⟩

end Proofs
end SSA.Pool.RoundPrefix
