module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolForkJoin.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolUnframe.Thms
import Silmaril.Proofs.SSA.KrishnaswamiForkRuns.Thread.PoolForkJoin

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolForkJoin.lean
   Revision e04d168ec2635047a28e811ac3a9ae083c458cab.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-fork-scheduling.md. -/

public section

universe u

namespace SSA

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

section Mid

variable {a t : 𝔸} {Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {r : Tree (thrSigF 𝔸 Fml S).R X} {pp pp' : Part 𝔸 W Fml} {Z : Type u}
  {x : Tree (thrSigF 𝔸 Fml S).R Z} {px ps : Part 𝔸 W Fml} {σ τ : Cfg 𝔸 S W Fml X}
  {cs ct ca : Tree (thrSigF 𝔸 Fml S).R X}

variable {g z' : Part 𝔸 W Fml} {B N : Finset 𝔸} {τ' σ' : Cfg 𝔸 S W Fml X}

namespace V4b3f8f5b.SC.Pool

/-- Match a body step by a child step. The child supplies one safety unfolding with an arbitrary
successor relation. -/
theorem FJThr.step_body_of {k k' : Z → Tree (thrSigF 𝔸 Fml S).R X}
    (h : FJThr a t Q (Tree.bind x k) ct (Tree.bind x k') pp pp' px ps σ τ)
    (hx : Tree.ChildStops x)
    (hnr : ∀ v, x ≠ Tree.ret v) (hns : ∀ κ, x ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ)
    (hF : FitsAt sem τ g z') (hs : Step M sem σ g t B N σ') (haB : a ∉ B)
    {Rel : SafeRelD 𝔸 S W Fml X}
    {Qa : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Spa : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {Da : Finset 𝔸} (hsa : M.SafeDFRev sem Rel Qa Spa Da (Tree.bind x k') px)
    (hd : Disjoint B Da) :
    ∃ (τ' : Cfg 𝔸 S W Fml X) (α : (thrSigF 𝔸 Fml S).Act)
      (κ : (thrSigF 𝔸 Fml S).R α → Tree (thrSigF 𝔸 Fml S).R Z) (b : (thrSigF 𝔸 Fml S).R α)
      (px' ps' : Part 𝔸 W Fml), x = Tree.node α κ ∧ Step M sem τ g a B N τ' ∧
        FJThr a t Q (Tree.bind (κ b) k) ct (Tree.bind (κ b) k') pp pp' px' ps' σ' τ' ∧
        Rel Qa Spa (Da ∪ N) (Tree.bind (κ b) k') px' :=
  Ve04d168e.SC.Pool.Proofs.FJThr.step_body_of h hx hnr hns hF hs haB hsa hd

end V4b3f8f5b.SC.Pool

namespace Ve04d168e.SC.Pool

/-- Specialize the body simulation to threadwise safety of the child. -/
theorem FJThr.step_body {k k' : Z → Tree (thrSigF 𝔸 Fml S).R X}
    (h : FJThr a t Q (Tree.bind x k) ct (Tree.bind x k') pp pp' px ps σ τ)
    (hx : Tree.ChildStops x)
    (hnr : ∀ v, x ≠ Tree.ret v) (hns : ∀ κ, x ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ)
    (hF : FitsAt sem τ g z') (hs : Step M sem σ g t B N σ') (haB : a ∉ B)
    {Qa : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Spa : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {Da : Finset 𝔸} (hsa : M.SafeDRev sem Qa Spa Da (Tree.bind x k') px)
    (hd : Disjoint B Da) :
    ∃ (τ' : Cfg 𝔸 S W Fml X) (α : (thrSigF 𝔸 Fml S).Act)
      (κ : (thrSigF 𝔸 Fml S).R α → Tree (thrSigF 𝔸 Fml S).R Z) (b : (thrSigF 𝔸 Fml S).R α)
      (px' ps' : Part 𝔸 W Fml), x = Tree.node α κ ∧ Step M sem τ g a B N τ' ∧
        FJThr a t Q (Tree.bind (κ b) k) ct (Tree.bind (κ b) k') pp pp' px' ps' σ' τ' ∧
        M.SafeDRev sem Qa Spa (Da ∪ N) (Tree.bind (κ b) k') px' :=
  V4b3f8f5b.SC.Pool.FJThr.step_body_of h hx hnr hns hF hs haB hsa.unfold hd

end Ve04d168e.SC.Pool

namespace V4b3f8f5b.SC.Pool

/-- Match a body step when the child continues to stop and the parent immediately joins. -/
theorem FJMid.step_body_of
    (h : FJMid a t Q κs r pp pp' x px ps σ τ) (hx : Tree.ChildStops x)
    (hnr : ∀ v, x ≠ Tree.ret v) (hns : ∀ κ, x ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ)
    (hF : FitsAt sem τ g z') (hs : Step M sem σ g t B N σ') (haB : a ∉ B)
    {Rel : SafeRelD 𝔸 S W Fml X}
    {Qa : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Spa : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {Da : Finset 𝔸} (hsa : M.SafeDFRev sem Rel Qa Spa Da (Tree.bind x fun _ => stopN κs) px)
    (hd : Disjoint B Da) :
    ∃ (τ' : Cfg 𝔸 S W Fml X) (α : (thrSigF 𝔸 Fml S).Act)
      (κ : (thrSigF 𝔸 Fml S).R α → Tree (thrSigF 𝔸 Fml S).R Z) (b : (thrSigF 𝔸 Fml S).R α)
      (px' ps' : Part 𝔸 W Fml), x = Tree.node α κ ∧ Step M sem τ g a B N τ' ∧
        FJMid a t Q κs r pp pp' (κ b) px' ps' σ' τ' ∧
        Rel Qa Spa (Da ∪ N) (Tree.bind (κ b) fun _ => stopN κs) px' :=
  FJThr.step_body_of h hx hnr hns hF hs haB hsa hd

end V4b3f8f5b.SC.Pool

end Mid

end SSA

namespace SSA.SC.Pool.FJThr
export _root_.SSA.V4b3f8f5b.SC.Pool.FJThr (step_body_of)
end SSA.SC.Pool.FJThr

namespace SSA.SC.Pool.FJMid
export _root_.SSA.V4b3f8f5b.SC.Pool.FJMid (step_body_of)
end SSA.SC.Pool.FJMid

namespace SSA.Pool.FJThr
export _root_.SSA.V4b3f8f5b.SC.Pool.FJThr (step_body_of)
end SSA.Pool.FJThr

namespace SSA.Pool.FJMid
export _root_.SSA.V4b3f8f5b.SC.Pool.FJMid (step_body_of)
end SSA.Pool.FJMid
