module

public import Silmaril.SSA.StandardClosedRuns.Framing.Defs
public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolAdequacyR.Thms
import Silmaril.Proofs.SSA.StandardClosedRuns.Framing

/-! Silmaril's decomposition of Neel Krishnaswami's extended outcomes. -/

public section

universe u

namespace SSA.StandardClosedRuns

open Nom

variable {A W X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A X]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]

variable {M : Machine A S W} {c d : Tree S.R X} {w : W}

/-- Equal extended observations alone allow two faults. Excluding one is sufficient. -/
theorem agreement_iff : Agreement M c d w ↔
    M.outPlus c w = M.outPlus d w ∧ ¬ M.Faults c w :=
  SSA.StandardClosedRuns.Proofs.agreement_iff

end SSA.StandardClosedRuns

namespace SSA.V4b3f8f5b.SC.Pool

open Nom SepAlg SSA.Pool
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F] [Nominal A X]
  {S H : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [∀ k, Nominal A (H.Arg k)] [∀ k, Nominal A (H.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {ty : HoleTy A W F H}
  {Φ : Fill A S F H → Tree (thrSigF A F S).R X} {D K s : Finset A} {p : Part A W F}
  {Q : Finset A → Set (X × Part A W F)} {Sp : Finset A → Set (Part A W F)}

/-- Enlarge the initial knowledge without changing either indexed post. -/
theorem HoledRuns.mono (test : HoledRuns M sem ty Φ Q Sp D p) (incl : D ⊆ K) :
    HoledRuns M sem ty Φ Q Sp K p :=
  SSA.StandardClosedRuns.Proofs.mono test incl

variable {r r' : Fill A S F H} {h f w : W}

/-- Even a test initially unaware of the frame and filling support gives the same outcomes. -/
theorem Fill.CtxEqRuns.outPlus (e : Fill.CtxEqRuns M sem ty s r r')
    (test : HoledRuns M sem ty Φ Q (fun _ => ∅) D (h, emp)) (frame : Join h f w) :
    M.withSched.outPlus (run (St.init (Φ r).forget)) w =
      M.withSched.outPlus (run (St.init (Φ r').forget)) w :=
  SSA.StandardClosedRuns.Proofs.outPlus e test frame

/-- A typing and the substitution laws already exclude faults. I0 is unnecessary. -/
theorem Fill.HasRuns.not_faults (hr : Fill.HasRuns M sem ty s r)
    (hw : NomSepAlg.W1 A W) (hp : ∀ a, M.PersAct a) (he : M.Equivariant) (hi : M.NoInvent)
    (hf : ∀ (π : FinPerm A) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (test : HoledRuns M sem ty Φ Q (fun _ => ∅) D (h, emp)) (frame : Join h f w) :
    ¬ M.withSched.Faults (run (St.init (Φ r).forget)) w :=
  SSA.StandardClosedRuns.Proofs.not_faults hr hw hp he hi hf test frame

/-- Read off all scheduler observations from a contextual equation in any compatible frame. -/
theorem Fill.CtxEqRuns.agreement (e : Fill.CtxEqRuns M sem ty s r r')
    (hw : NomSepAlg.W1 A W) (hp : ∀ a, M.PersAct a) (he : M.Equivariant) (hi : M.NoInvent)
    (hf : ∀ (π : FinPerm A) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (test : HoledRuns M sem ty Φ Q (fun _ => ∅) D (h, emp)) (frame : Join h f w) :
    StandardClosedRuns.Agreement M.withSched (run (St.init (Φ r).forget))
      (run (St.init (Φ r').forget)) w :=
  StandardClosedRuns.agreement_iff.mpr ⟨e.outPlus test frame, e.1.not_faults hw hp he hi hf test frame⟩

end SSA.V4b3f8f5b.SC.Pool
