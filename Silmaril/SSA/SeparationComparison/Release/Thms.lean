module

public import Silmaril.SSA.SeparationComparison.Standard.Thms
public import Silmaril.SSA.MergeRuns.Valley.Thms
import Silmaril.Proofs.SSA.SeparationComparison.Release

/-! The three failures in Neel Krishnaswami's *ssa-v2*, parallel §7.6.
New Silmaril proof by finite cover. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.SeparationComparison
open Nom SepAlg Machine MergeRuns

variable {A W X : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W]
  [Nominal A X] {M : Machine A S W} {n : Finset A} {c d : Tree S.R X} {h k : W}

/-- A step binding no name cannot create room if the thread refines return. -/
theorem ref_return_room {x : X} (ref : M.RefNom n c (Tree.ret x) h)
    (st : M.Step c h ∅ d k) : room k ⊆ room h :=
  Proofs.ref_return_room ref st

open SSA.Std

/-- A single cell separates three proposed equations for every initial name bound. -/
theorem release_failures (l : A) (v : Val A) (n : Finset A) :
    let M := (model A).Mt
    let h := Heap.single l v
    ¬ M.RefNom n (((model A).exhale .unit (ptF l v)).bind fun _ => inhalePtT l v)
        (Tree.ret PUnit.unit) h ∧
      ¬ M.RefNom n (refillCell l v) (writeT l v) h ∧
      ¬ M.RefNom n (((model A).havocT (ptAnyF l)).bind fun _ => writeT l v) (writeT l v) h :=
  Proofs.release_failures l v n

end SSA.SeparationComparison
