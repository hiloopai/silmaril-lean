module

public import Silmaril.SSA.StageReader.Defs
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBack.Thms
public import Silmaril.SSA.Krishnaswami.Tree.DaggerUnique.Thms
import Silmaril.Proofs.SSA.StageReader.Heads

/-! What a reachable empty outbox says about Neel Krishnaswami’s live threads.
See `docs/ssa/ssa-v2/comparisons/stage-reader.md`. -/

public section

universe u

namespace SSA.Pool.StageReader

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml X Z : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {A : Env 𝔸 W Fml X} {d : X → Tree (thrSigF 𝔸 Fml S).R Z}
  {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × A.Q} {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × A.Q}
  {t : 𝔸} {p : Part 𝔸 W Fml}

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Ret k)] in
/-- Binding all the live threads has a unique result exactly when the
current outbox is empty. This alone gives no behavioral equivalence. -/
theorem read_exists_iff (σ : Cfg 𝔸 S W Fml X) (d : X → Tree (thrSigF 𝔸 Fml S).R Z) :
    (∃! ρ, PRel (Cont d) NoRes σ ρ) ↔ σ.out = FMap.empty :=
  Proofs.read_exists_iff σ d

/-- A return in any live slot could step and fill the outbox. -/
theorem EmptySuffix.no_ret (h : EmptySuffix M sem A u) (fit : Fits sem u.2.1 (A.part u.2.2))
    (x : X) : u.2.1.pool.val t ≠ some (Tree.ret x, p) :=
  Proofs.EmptySuffix.no_ret h fit x

/-- Matched children are both at bottom or have corresponding heads and successors. -/
theorem Reading.head (h : Reading M sem A d u v)
    {c : Tree (thrSigF 𝔸 Fml S).R X} {b : Tree (thrSigF 𝔸 Fml S).R Z}
    (left : u.2.1.pool.val t = some (c, p)) (right : v.2.1.pool.val t = some (b, p)) :
    (c = ⊥ ∧ b = ⊥) ∨ Head (Cont d) NoRes c b :=
  Proofs.Reading.head h left right

/-- The reader preserves and reflects an exposed bottom. -/
theorem Reading.bot_iff (h : Reading M sem A d u v) : u.2.1.AtBot ↔ v.2.1.AtBot :=
  Proofs.Reading.bot_iff h

/-- The model actions at the heads of surviving threads are safe on exactly the same parts. -/
theorem Reading.safe_iff (h : Reading M sem A d u v) : SafeActs M u.2.1 ↔ SafeActs M v.2.1 :=
  Proofs.Reading.safe_iff h

end SSA.Pool.StageReader
