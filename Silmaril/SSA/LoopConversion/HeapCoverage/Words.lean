module

public import Silmaril.SSA.PoolTraces.History.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeR.Thms
public import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Part1.Thms
import Silmaril.Proofs.SSA.LoopConversion.HeapCoverage.Order

/-!
# Matching an infinite marked run by a base heap program

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/ghost.md`, case (c)
at `40205948d21147ae5b2b42aff969102051e0c930`. See `NOTICES/KrishnaswamiSSA`
and `docs/ssa/ssa-v2/comparisons/loop-heap-coverage.md`. These are independent proofs.
-/

public section
namespace SSA.LoopConversion.HeapCoverage

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {A F X : Type} [DecidableEq A] [Infinite A] {S : ActSig}
  [Nominal A F] [Nominal A X] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S (Heap A)} {sem : F → Set (Part A (Heap A) F)}
  {E : Pool.Env A (Heap A) F X} [MulAction (FinPerm A) E.Q]
  {T : Tbl A (Heap A) F} {t : A} {o : Option F} {k : Tok A F}
  {D U : Finset A} {q : E.Q}

open PoolTraces.History

/-- A local action can add heap addresses only among its freshly bound names. -/
theorem domain_step {a : S.Act} {h h' : Heap A} {B : Finset A} {b : S.Ret a.kind}
    (locality : M.LocalAct a) (step : M.ActStep a h B b h') (fresh : Disjoint B (supp a)) :
    h'.dom ⊆ h.dom ∪ B :=
  Proofs.domain_step locality step fresh

variable {p : Part A (Heap A) F} {c d : Tree (thrSigF A F S).R X}
  {b : Tree S.R X} {Sp : Finset A → Set (Part A (Heap A) F)}
  (hl : ∀ a, M.LocalAct a)
  (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A (Heap A) F), r ∈ sem φ → π • r ∈ sem (π • φ))

include hl hs

/-- For a single named observer, exact finite word coverage by a lifted base tree
implies inclusion of infinitely marked runs. The source can be any pool.
The receiving thread can allocate, free and choose without a branching bound. -/
theorem inf_of_words {a : Finset A × Cfg A S (Heap A) F X × E.Q}
    (kn : Known E D (Cfg.one T t b.thrF p o) q)
    (fit : Fits sem (Cfg.one T t b.thrF p o) (E.part q))
    (words : ∀ w u, Along M sem E w a u → ∃ K τ,
      Along M sem E w (D, Cfg.one T t b.thrF p o, q) (K, τ, u.2.2))
    (infinite : (sys M sem E).Inf a) : Infs M sem E D (Cfg.one T t b.thrF p o) q :=
  Proofs.inf_of_words hl hs kn fit words infinite

/-- If the receiver is equivalent on runs to a lifted base tree, four of the five
tests suffice. The validity of the receiver follows from its equivalence.
No restriction is imposed on the stop postcondition or the source tree. -/
theorem leR_iff (base : EquivR M sem Sp D d b.thrF p) :
    LeR M sem Sp D c d p ↔
      ValidRuns M sem (fun _ => Set.univ) Sp D c p ∧
      ShowsFinS M sem Sp D c d p ∧ ShowsStuckS M sem Sp D c d p ∧
      ∀ (E : Pool.Env A (Heap A) F X) [MulAction (FinPerm A) E.Q] (U : Finset A)
        (q : E.Q) (i : A) (T : Tbl A (Heap A) F) (o : Option F),
        D ⊆ U → Start E U T i p o q → StopOk sem Sp o → Fits sem (Cfg.one T i c p o) (E.part q) →
        ∀ r, DivAt M sem E U (Cfg.one T i c p o) q r → DivAt M sem E U (Cfg.one T i d p o) q r :=
  Proofs.leR_iff hl hs base

end SSA.LoopConversion.HeapCoverage
