module

public import Silmaril.SSA.PoolTraces.Comparison.Finite.Thms

/-! Divergence within finitely many feedback returns.

New results for **Neel Krishnaswami**'s *ssa-v2*, model §5.10 and (P4), (P8).
See NOTICES/KrishnaswamiSSA for the pinned source.
-/

@[expose] public section

universe u

namespace SSA.Pool.RoundPrefix

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {A Y : Type u}
  [∀ k, Nominal 𝔸 (S.Ret k)]

/-- A live thread has used up the rounds supplied to it. -/
def Awaiting (σ : Cfg 𝔸 S W Fml (Y ⊕ A)) (t : 𝔸) : Prop :=
  ∃ a p, σ.pool.val t = some (Tree.ret (Sum.inr a), p)

/-- The ordinary pool step with one guard on the scheduled id. Other
threads can continue while a thread is at the feedback boundary. -/
inductive BeforeStep (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Env 𝔸 W Fml Y) :
    Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × E.Q →
    Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × E.Q → Prop
  | mk {D : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml (Y ⊕ A)} {q : E.Q} {t : 𝔸}
      {B N : Finset 𝔸} {z : Part 𝔸 W Fml} :
      ¬ Awaiting σ t → FitsAt sem σ (E.part q) z →
      Step M sem σ (E.part q) t B N σ' → Disjoint B (D ∪ supp z.1) →
      BeforeStep M sem E (D, σ, q) (D ∪ N ∪ supp z.1, σ', q)

/-- Observe left results in the original environment. Exhaustion alone
does not contribute a step, an outbox entry or a bottom. -/
def before (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Env 𝔸 W Fml Y) : Sys (Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × E.Q) where
  step := BeforeStep M sem E
  move s b s' := EMove sem E.part
    (fun q B N l q' => ∃ l', LRel InlRel l l' ∧ E.move q B N l' b q') s s'
  bot s := s.2.1.AtBot

/-- All live threads continue on the right. Known names, environment
position, parts and left results stay the same. -/
def Continues {Q : Type u} (d : A → Tree (thrSigF 𝔸 Fml S).R Y)
    (s : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × Q)
    (v : Finset 𝔸 × Cfg 𝔸 S W Fml Y × Q) : Prop :=
  s.1 = v.1 ∧ s.2.2 = v.2.2 ∧ PRel (Bnd d) InlRel s.2.1 v.2.1

/-- A finite mixed prefix followed by genuine bottom or an infinite
pool-only tail, with no scheduled step past the feedback boundary. -/
def DivBefore (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Env 𝔸 W Fml Y) (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml (Y ⊕ A))
    (q q' : E.Q) : Prop :=
  ∃ D' σ', (before M sem E).Reach (D, σ, q) (D', σ', q') ∧
    (before M sem E).Div (D', σ', q')

/-- The unrolling can reach a live feedback request. The corresponding
continued pool is reachable and can still diverge at the specified position. -/
def LiveBoundary (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Env 𝔸 W Fml Y) (d : A → Tree (thrSigF 𝔸 Fml S).R Y)
    (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml (Y ⊕ A)) (ρ : Cfg 𝔸 S W Fml Y)
    (q q' : E.Q) : Prop :=
  ∃ B σ' ρ' r t, (before M sem E).Reach (D, σ, q) (B, σ', r) ∧
    (sys M sem E).Reach (D, ρ, q) (B, ρ', r) ∧ PRel (Bnd d) InlRel σ' ρ' ∧
    Awaiting σ' t ∧ DivAt M sem E B ρ' r q'

end SSA.Pool.RoundPrefix
