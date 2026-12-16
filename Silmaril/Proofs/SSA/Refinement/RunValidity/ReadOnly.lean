module

public import Silmaril.SSA.Refinement.RunValidity.Runs
public import Silmaril.SSA.Krishnaswami9BA.Thread.UnitPred.Thms

/-! Silmaril proofs for Neel Krishnaswami's *ssa-v2*, decision 67.
See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Refinement.RunValidity

open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]

variable {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Pool.Env A W F X}
  {Sp : Finset A → Set (Part A W F)} {s D : Finset A} {q q' : E.Q} {t i : A}
  {T : Tbl A W F} {o a : Option F} {p r : Part A W F} {x : X}
  {c c' : Tree (thrSigF A F S).R X} {Post : Finset A → Set (X × Part A W F)}

theorem Proofs.read_only (h : RoU M sem Sp s c p) (hm : Monotone Sp) :
    ValidRuns M sem (fun _ => {y | y.2 = p}) Sp s c p := by
  rcases h with ⟨x, eq⟩ | eq
  · exact ValidRuns.down
      (of_safe hm monotone_const (Machine.safeD_retRev eq.2.safe.unfold.sup rfl)) eq.1 hm
  · exact ValidRuns.down
      (of_safe hm monotone_const (Machine.safeD_botRev _ _ _ _)) eq.1 hm

end SSA.Refinement.RunValidity
