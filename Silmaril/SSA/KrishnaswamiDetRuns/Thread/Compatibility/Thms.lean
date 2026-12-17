module

public import Silmaril.SSA.KrishnaswamiDetRuns.Thread.EffR.Thms
public import Silmaril.SSA.RunEffects.DetClosure.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDetRuns.Thread.Compatibility

/-!
# Comparing deterministic run predicates

Neel Krishnaswami, *ssa-v2*, invariant safety §7.13 (F) at
`4b3f8f5b7262073b5b7288ca9a6c4dc4423496b1`. Independent Silmaril
equivalence proofs, 17 December 2026. See `docs/ssa/ssa-v2/krishnaswami-det-runs-thread.md`.
-/

public section

namespace SSA.V4b3f8f5b.SC.Pool

open Nom SepAlg
open scoped ProdAlg

universe u

section Machine

variable {N W F : Type u} [DecidableEq N] [Infinite N] {S : ActSig.{u}}
  [NomSepAlg N W] [Nominal N F] [∀ k, Nominal N (S.Arg k)] [∀ k, Nominal N (S.Ret k)]
  {M : Machine N S W} {sem : F → Set (Part N W F)} {X : Type u} [Nominal N X]
  {D : Finset N} {c : Tree (thrSigF N F S).R X} {p : Part N W F}

/-- The author's inductive predicate satisfies the independent closure laws at every machine. -/
theorem DetR.closed : RunEffects.DetClosure.Closed M sem (DetR M sem) :=
  CompatibilityProofs.closed

/-- Include a historical single-witness bound, without any machine law. -/
theorem DetR.of_single (h : SSA.Pool.DetR M sem D c p) : DetR M sem D c p :=
  DetR.closed.single h

/-- The larger-reservation test for bind and the supported loop entry leave
the least predicate unchanged, even for nonmonotone intermediate posts. -/
theorem DetR.iff_closure : DetR M sem D c p ↔ RunEffects.DetClosure.DetR M sem D c p :=
  ⟨CompatibilityProofs.toClosure, RunEffects.DetClosure.least DetR.closed⟩

end Machine

section Model

open Designated Designated.Ref
open Designated.SC.Std (model)
open Designated.SC.Std renaming thr → stdThr

variable {N W : Type} [DecidableEq N] [Infinite N] {S : Sig} {B : S.BaseDes} {H : S.ThrDes}
  [NomSepAlg N W] {I : Model N B W} {T : ThrModel I.toInterpretation H}
  {X : Type} [Nominal N X] {D : Finset N}

/-- The two composition laws for historical determinacy imply collapse to one witness. -/
theorem DetR.iff_single (seq : SSA.SC.DetSeq T) (loop : SSA.SC.DetLoop T)
    {c : T.Tr X} {p : Part N W T.Fml} :
    DetR I.Mt T.sem D c p ↔ SSA.Pool.DetR I.Mt T.sem D c p :=
  DetR.iff_closure.trans (RunEffects.DetClosure.iff_single seq loop)

/-- At the standard SC heap the two generations agree on every tree and part. -/
theorem DetR.standard_iff {c : (stdThr N).Tr X} {p : Part N (Heap N) (stdThr N).Fml} :
    DetR (model N).Mt (stdThr N).sem D c p ↔ SSA.Pool.DetR (model N).Mt (stdThr N).sem D c p :=
  DetR.iff_closure.trans RunEffects.DetClosure.standard_iff

/-- On the standard heap, this identification extends to every effect tag. -/
theorem UnitR.standard_iff {π : Pred} {c : (stdThr N).Tr X} {p : Part N (Heap N) (stdThr N).Fml} :
    UnitR (model N).Mt (stdThr N).sem π D c p ↔ SSA.Pool.UnitR (model N).Mt (stdThr N).sem π D c p := by
  cases π <;> first | rfl | exact DetR.standard_iff

end Model

end SSA.V4b3f8f5b.SC.Pool
