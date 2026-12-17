module

public import Silmaril.SSA.Refinement.UniformReserve.History.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeFin.Thms
import Silmaril.Proofs.SSA.Refinement.UniformReserve.Orbit

/-!
# Infinite paths matched on a cofinal sequence of whole prefixes

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Pool.PoolTraces.History

open Nom SepAlg
open scoped Pointwise ProdAlg

universe u

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [Nominal A X] [∀ k, Nominal A (S.Arg k)]
  [∀ k, Nominal A (S.Ret k)] {E : Env A W F X}

variable {M : Machine A S W} {sem : F → Set (Part A W F)}
  {s : Finset A × Cfg A S W F X × E.Q}

variable [MulAction (FinPerm A) E.Q] {D : Finset A}
variable {Sp : Finset A → Set (Part A W F)} {G : Finset A}
  {c d : Tree (thrSigF A F S).R X} {p : Part A W F}
  {q : E.Q} {a : A} {T : Tbl A W F} {o : Option F}

omit [∀ k, Nominal A (S.Arg k)] in
/-- Literal finite histories, including autonomous divergence after the
word, require no inclusion hypothesis about infinitely marked runs. -/
theorem finite_inclusion (h : ShowsFinS M sem Sp G c d p)
    (div : ∀ (E : Env A W F X) [MulAction (FinPerm A) E.Q] (q q' : E.Q),
      Start E D T a p o q → Fits sem (Cfg.one T a c p o) (E.part q) →
      DivAt M sem E D (Cfg.one T a c p o) q q' → DivAt M sem E D (Cfg.one T a d p o) q q')
    (hd : G ⊆ D) (start : Start E D T a p o q) (ok : StopOk sem Sp o)
    (fit : Fits sem (Cfg.one T a c p o) (E.part q)) :
    FiniteInclusion M sem E D (Cfg.one T a c p o) (Cfg.one T a d p o) q :=
  Proofs.finite_inclusion h div hd start ok fit

omit [∀ k, Nominal A (S.Arg k)] in
/-- Transfer every infinite marked path to one target path. Each target
checkpoint matches the entire past under one renaming. -/
theorem marked_inclusion (h : ShowsLeS M sem Sp G c d p)
    (hd : G ⊆ D) (start : Start E D T a p o q) (ok : StopOk sem Sp o)
    (fit : Fits sem (Cfg.one T a c p o) (E.part q)) :
    MarkedInclusion M sem E D (Cfg.one T a c p o) (Cfg.one T a d p o) q :=
  Proofs.marked_inclusion h hd start ok fit

omit [∀ k, Nominal A (S.Arg k)] in
/-- A path characterization of the four observation tests, quantified
over exactly the same observer starts. -/
theorem shows_iff_coherent : ShowsLeS M sem Sp G c d p ↔
    ∀ (E : Env A W F X) [MulAction (FinPerm A) E.Q] (D : Finset A) (q : E.Q)
      (a : A) (T : Tbl A W F) (o : Option F), G ⊆ D → Start E D T a p o q →
      StopOk sem Sp o → Fits sem (Cfg.one T a c p o) (E.part q) →
      Inclusion M sem E D (Cfg.one T a c p o) (Cfg.one T a d p o) q :=
  Proofs.shows_iff_coherent

end SSA.Pool.PoolTraces.History
