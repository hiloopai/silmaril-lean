module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Closed.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.MachBlock.Thms
public import Silmaril.SSA.RunCong.Closed.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PartsTot.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Total.Thms

import Silmaril.Proofs.SSA.TotalRuns.Closed

/-! Neel Krishnaswami, *ssa-v2*, `notes/concurrent/total-runs.md` §6
(`d074be4b2ee66ad5192b7889c8ffc0100a9e300d`). Independent Silmaril proofs.
See `docs/ssa/ssa-v2/comparisons/total-runs.md`. -/

public section
namespace SSA.TotalRuns

section Tree

open Nom SepAlg Pool
open scoped Pointwise ProdAlg
universe u

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)]
  [∀ k, Nominal A (S.Ret k)] {M : Machine A S W}

variable {sem : F → Set (Part A W F)} {Pre : Set W} {Post : Set (X × W)}
  {c : Tree (thrSigF A F S).R X}

/-- A closed tree inherits a total scheduler triple from upper trees on the
return order. Each owned world can use a different witness and reservation. -/
theorem closed_of_witnesses (hE : M.Equivariant) (hI : M.NoInvent)
    (h0 : ∀ a w, M.step a w ≠ some ∅)
    (witness : ∀ h ∈ Pre, ∃ D d, LeRet M sem D c d (h, emp) ∧
      M.withSched.TripleTotal (run (St.init d.forget)) {h} Post) :
    M.withSched.TripleTotal (run (St.init c.forget)) Pre Post :=
  Proofs.closed_of_witnesses hE hI h0 witness

/-- P1 for annotated trees. Each witness has a total thread proof at the
initial obligation, with a supported return post and no principal stop. -/
theorem closed [Nonempty F] (hE : M.Equivariant) (hI : M.NoInvent)
    (hW : NomSepAlg.W1 A W) (h0 : ∀ a w, M.step a w ≠ some ∅)
    {lvl : F → ℕ} {Q : Set (X × Part A W F)} {s : Finset A} (hQ : Supports (↑s : Set A) Q)
    (witness : ∀ h ∈ Pre, ∃ D d D', LeRet M sem D c d (h, emp) ∧ supp h ⊆ D' ∧
      M.SafeDTotRev True sem lvl (retPost True Q) (fun _ _ => ∅) D' d (h, emp) ⊤ ∅) :
    M.withSched.TripleTotal (run (St.init c.forget)) Pre (Machine.plus Q) :=
  Proofs.closed hE hI hW h0 hQ witness

end Tree

section Region
open Designated Designated.SC Designated.Ref Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W] {S : Sig}
  {B : S.BaseDes} {H : S.ThrDes} {I : Model A B W} {T : ThrModel I.toInterpretation H}
  {a : S.Ty} {Q : CAssn T [a]} {φ : Fx} {Pre : Set W} {c : T.Tr (I.ty a)}

/-- P1 with the calculus post and `SafeAtT` at the initial obligation.
Applies to a closed region denotation without a typing derivation for the lower tree. -/
theorem closed_at [Nonempty T.Fml] (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW : NomSepAlg.W1 A W) (h0 : ∀ k w, I.mach.step k w ≠ some ∅)
    (witness : ∀ h ∈ Pre, ∃ D d D', Pool.LeRet I.Mt T.sem D c d (h, emp) ∧ supp h ⊆ D' ∧
      SafeAtT (.arr a ((Designated.Ref.obsA T [a] ⊤ ∅).star Q) φ) (PUnit.unit : I.env []) D' d
        ((h, emp), .obs ⊤ ∅) ⊤ ∅) :
    I.Mt.withSched.TripleTotal (run (St.init c.forget)) Pre (Machine.plus (exitPostT Q)) :=
  Proofs.closed_at hE hI hW h0 witness

end Region
end SSA.TotalRuns
