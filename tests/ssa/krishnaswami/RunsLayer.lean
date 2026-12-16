module

import Silmaril.SSA.KrishnaswamiRuns.RA.Thms

/-! Use Krishnaswami's SC trichotomy through the RA layer alone. -/

open SSA Nom Pool
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W Fml X : Type}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Pool.Env 𝔸 W Fml X} {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
  {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {t : 𝔸} {p z : Part 𝔸 W Fml}

-- At a reachable state, a live thread that is neither bottom nor waiting can step.
example (hs : SC.Pool.Sound M sem E u) (hr : (sys M sem E).Reach u (D, σ, q))
    (hf : FitsAt sem σ (E.part q) z) (ht : σ.pool.val t = some (c, p))
    (hb : c ≠ ⊥) (hw : ¬ SC.Pool.Waits M D σ z c) :
    ∃ B N σ', Step M sem σ (E.part q) t B N σ' ∧ Disjoint B (D ∪ supp z.1) := by
  have hn : ¬ SC.Pool.ThrFault M sem D c p (σ.tok.val t) := ((hs.reach hr).thread ht).1
  exact (((SC.Pool.trichotomy hf ht D).resolve_left hb).resolve_left hn).resolve_left hw
