module

public import Silmaril.SSA.RoundSidesCut.Defs
import Silmaril.Proofs.SSA.RoundSidesCut.Projection

/-! Independent results at a known cut of Neel Krishnaswami's SC pool.
See the [guide](../../../docs/ssa/ssa-v2/comparisons/round-sides.md#starting-at-a-reachable-cut)
and [authorship notice](../../../NOTICES/KrishnaswamiSSA/README.md). -/

public section

namespace SSA.Pool.RoundSides.Cut

open Nom
open scoped Pointwise ProdAlg

universe u

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Env A W F X} [MulAction (FinPerm A) E.Q]
  {D D₀ ids : Finset A} {m : Sides A} {s t : State S E} {es : List (Event A W F X × State S E)}

/-- Project the symmetric invariant into the author's (T0), preserving
the state, selection and both sets of allocated entries. -/
theorem to_sides (h : Invariant sem E D₀ true m s) :
    SC.Pool.Sides E D₀ m.ids m.inside m.outside s :=
  Proofs.to_sides h

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] [MulAction (FinPerm A) E.Q] in
/-- Every added id is fresh for the starting reservation. No return condition. -/
theorem track_fresh (path : Path M sem E s es t) :
    ∀ a ∈ (track m es).ids, a ∈ m.ids ∨ a ∉ s.1 :=
  Proofs.track_fresh path

/-- On this path no selected thread deposits a result. Other paths and
unscheduled return trees need no restriction. The sets in (T0) are exact. -/
theorem symmetric_cut (hW : NomSepAlg.W1 A W) (named : TokNamed sem)
    (known : Known E s.1 s.2.1 s.2.2) (sub : ids ⊆ s.1) (path : Path M sem E s es t)
    (guard : Admissible sem true (Sides.start ids) s es) :
    let n := track (Sides.start ids) es
    ids ⊆ n.ids ∧ (∀ a ∈ n.ids, a ∈ ids ∨ a ∉ s.1) ∧ Disjoint n.inside n.outside ∧
      SC.Pool.Sides E s.1 n.ids n.inside n.outside t := by
  obtain ⟨ext, inv⟩ := symmetric hW named (init known sub) path guard
  exact ⟨ext.ids, track_fresh path, inv.separated.disjoint.entries, to_sides inv⟩

end SSA.Pool.RoundSides.Cut

namespace SSA.SC.Pool.RoundSides.Cut
export _root_.SSA.Pool.RoundSides.Cut (keys_eq same_iff_fixed to_sides track_fresh symmetric_cut)
end SSA.SC.Pool.RoundSides.Cut
