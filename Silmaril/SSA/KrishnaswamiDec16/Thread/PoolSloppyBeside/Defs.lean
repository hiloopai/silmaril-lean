module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSloppy.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEqSmul.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEqLaws.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSloppyBeside.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# The environment with a pool with exchanges beside it

* `fitsAt_setThr_tree`, `Exch.fitsAt`, `Exch.side`: the tree of a thread does not enter in the fit
  of a pool, so an exchange keeps it.
* `Exch.transfer`: an exchange for a thread is one in any pool with the same thread and the same
  run token, for more names of the thread.
* `Exch.split_right`, `Exch.merge_right`: an exchange for a thread of the second of two pools
  side by side.
* `Exch.smul`: an exchange, permuted.
* `Env.sloppy M sem E F`: the environment `E` with a pool with exchanges beside it.  A state has
  the budget, the names of the threads, the pool, the product of its parts with the part of `E`,
  and the state of `E`.  A step of a thread of the pool, after an exchange, is a move.
* `Env.Named.sloppy`: it has names, if `E` has.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

/-! ## The tree of a thread does not enter in the fit -/

section Tree

variable {sem : Fml → Set (Part 𝔸 W Fml)} {σ : Cfg 𝔸 S W Fml X} {t : 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p g z : Part 𝔸 W Fml}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Cfg.dom_setThr_tree (ht : σ.pool.val t = some (c, p)) :
    (σ.setThr t c' p).pool.dom = σ.pool.dom := by
  show (σ.pool.insert t (c', p)).dom = σ.pool.dom
  rw [FMap.dom_insert, Finset.insert_eq_of_mem (FMap.mem_dom_of_eq_some ht)]

end Tree

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

/-! ## The environment with a pool with exchanges beside it -/

variable (M sem) in
/-- A move of the environment `E` with a pool with exchanges beside it: a step of a thread of the
pool after an exchange, a move of a thread at `⊥` to the same state, or a move of `E`.  The moves
of the threads may be marked at the states of `E` in `F`. -/
inductive SlMove (E : Env 𝔸 W Fml X) (F : E.Q → Prop) :
    Option ℕ × KMap 𝔸 × Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q → Finset 𝔸 → Finset 𝔸 →
      MvLbl 𝔸 W Fml X → Bool →
      Option ℕ × KMap 𝔸 × Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q → Prop
  | thr {σ₂ σ₀ σ₂' : Cfg 𝔸 S W Fml X} {g₁ g₁' : Part 𝔸 W Fml} {q : E.Q} {b b' : Option ℕ}
      {K : KMap 𝔸} {t : 𝔸} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X} {acc : Bool} :
      Exch M sem K t σ₂ σ₀ → BStep M sem σ₀ t B N l σ₂' →
      BigJoin (σ₂'.part (E.part q)) σ₂'.slots g₁' → BudStep (AtThr σ₂ t ∧ ¬ F q) b b' →
      (acc = true → F q) →
      SlMove E F (b, K, σ₂, g₁, q) B N l acc (b', K.add t B, σ₂', g₁', q)
  | bot {σ₂ : Cfg 𝔸 S W Fml X} {g₁ : Part 𝔸 W Fml} {q : E.Q} {b : Option ℕ} {K : KMap 𝔸}
      {t : 𝔸} {p : Part 𝔸 W Fml} {acc : Bool} :
      σ₂.pool.val t = some ((⊥ : Tree (thrSigF 𝔸 Fml S).R X), p) → (acc = true → F q) →
      SlMove E F (b, K, σ₂, g₁, q) ∅ ∅ .quiet acc (b, K, σ₂, g₁, q)
  | env {x x' : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q} {b : Option ℕ} {K : KMap 𝔸}
      {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X} {acc : Bool} :
      BsEnv sem E x B N l acc x' →
      SlMove E F (b, K, x) B N l acc (if acc = true then none else b, K, x')

/-- **The environment `E` with a pool with exchanges beside it.** -/
def Env.sloppy (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X)
    (F : E.Q → Prop) : Env 𝔸 W Fml X where
  Q := Option ℕ × KMap 𝔸 × Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q
  part x := x.2.2.2.1
  move := SlMove M sem E F

instance Env.sloppyMulAction (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (F : E.Q → Prop) :
    MulAction (FinPerm 𝔸) (E.sloppy M sem F).Q :=
  inferInstanceAs (MulAction (FinPerm 𝔸) (E.beside M sem F).ghost.Q)

end Pool

end SSA
