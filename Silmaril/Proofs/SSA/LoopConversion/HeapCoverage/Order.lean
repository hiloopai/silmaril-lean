module

public import Silmaril.Proofs.SSA.LoopConversion.HeapCoverage.Infinite
public import Silmaril.SSA.Refinement.UniformReserve.Orbit.Thms

/-! Four tests determine refinement into a base program on a heap.
Independent proof for Neel Krishnaswami's SC pools. -/

public section
namespace SSA.LoopConversion.HeapCoverage.Proofs

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {A F X : Type} [DecidableEq A] [Infinite A] {S : ActSig}
  [Nominal A F] [Nominal A X] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S (Heap A)} {sem : F → Set (Part A (Heap A) F)}
  {E : Pool.Env A (Heap A) F X} [MulAction (FinPerm A) E.Q]
  {T : Tbl A (Heap A) F} {t : A} {o : Option F} {k : Tok A F}
  {D U : Finset A} {q : E.Q}

open PoolTraces.History

variable {p : Part A (Heap A) F} {c d : Tree (thrSigF A F S).R X}
  {b : Tree S.R X} {Sp : Finset A → Set (Part A (Heap A) F)}
  (hl : ∀ a, M.LocalAct a)
  (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A (Heap A) F), r ∈ sem φ → π • r ∈ sem (π • φ))

include hl hs in
theorem leR_iff (base : EquivR M sem Sp D d b.thrF p) :
    LeR M sem Sp D c d p ↔
      ValidRuns M sem (fun _ => Set.univ) Sp D c p ∧
      ShowsFinS M sem Sp D c d p ∧ ShowsStuckS M sem Sp D c d p ∧
      ∀ (E : Pool.Env A (Heap A) F X) [MulAction (FinPerm A) E.Q] (U : Finset A)
        (q : E.Q) (i : A) (T : Tbl A (Heap A) F) (o : Option F),
        D ⊆ U → Start E U T i p o q → StopOk sem Sp o → Fits sem (Cfg.one T i c p o) (E.part q) →
        ∀ r, DivAt M sem E U (Cfg.one T i c p o) q r → DivAt M sem E U (Cfg.one T i d p o) q r := by
  constructor
  · intro le
    exact ⟨le.valid, ⟨le.shows.ends, le.shows.covers⟩, le.stuck, le.shows.divAt⟩
  rintro ⟨valid, fin, stuck, div⟩
  refine ⟨valid, base.1.valid, ⟨fin.ends, fin.covers, div, ?_⟩, stuck⟩
  intro E _ U q i T o inc start ok fit inf
  have f := finite_inclusion fin (fun V _ r s st hf => div V U r i T o inc st ok hf s) inc start ok fit
  have g := (shows_iff.mp base.1.shows E U q i T o inc start ok (fits_one_iff.mp fit)).1
  have hf : Fits sem (Cfg.one T i b.thrF p o) (E.part q) := fits_one_iff.mp fit
  apply base.2.shows.infs E U q i T o inc start ok hf
  refine inf_of_words hl hs (start.known (base.2.valid.sup.mono inc)) hf ?_ inf
  rintro w ⟨K, σ, r⟩ path
  obtain ⟨_, _, next⟩ := f.covers w _ _ _ path
  exact g.covers w _ _ _ next

end SSA.LoopConversion.HeapCoverage.Proofs
