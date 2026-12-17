module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSwap.Thms
public import Silmaril.SSA.KrishnaswamiForkRuns.Thread.PoolForkJoin.Thms
import Silmaril.Proofs.SSA.KrishnaswamiForkRuns.Thread.PoolSwap

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSwap.lean
   Revision e04d168ec2635047a28e811ac3a9ae083c458cab.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-fork-scheduling.md. -/

public section

universe u

namespace SSA

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

section Par

variable {a t : 𝔸} {Q : Fml} {cs ct ca : Tree (thrSigF 𝔸 Fml S).R X}
  {pp pp' px ps : Part 𝔸 W Fml} {σ τ : Cfg 𝔸 S W Fml X}

variable {g z' : Part 𝔸 W Fml} {B N : Finset 𝔸} {τ' σ' : Cfg 𝔸 S W Fml X}

variable {c : Tree (thrSigF 𝔸 Fml S).R X} {psh : Part 𝔸 W Fml} {υ υ' : Cfg 𝔸 S W Fml X}

namespace V4b3f8f5b.SC.Pool

/-- Transfer a split-pool step using one unfolding of safety on the combined side. -/
theorem FJThr.step_down_all_of (h : FJThr a t Q c c ca ps psh emp ps σ υ)
    (hF : FitsAt sem υ g z') (hs : Step M sem υ g t B N υ') (haB : a ∉ B)
    {Rel : SafeRelD 𝔸 S W Fml X}
    {Qr : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D₀ : Finset 𝔸} (hsafe : M.SafeDFRev sem Rel Qr Sp D₀ c ps) (hd : Disjoint B D₀)
    (hnr : ∀ v, c ≠ Tree.ret v) (hns : ∀ κ, c ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ) :
    ∃ (σ' : Cfg 𝔸 S W Fml X) (c' : Tree (thrSigF 𝔸 Fml S).R X) (ps' psh' z : Part 𝔸 W Fml),
      FitsAt sem σ g z ∧ z.1 = z'.1 ∧ Step M sem σ g t B N σ' ∧
      FJThr a t Q c' c' ca ps' psh' emp ps' σ' υ' ∧ Rel Qr Sp (D₀ ∪ N) c' ps' :=
  Ve04d168e.SC.Pool.Proofs.FJThr.step_down_all_of h hF hs haB hsafe hd hnr hns

end V4b3f8f5b.SC.Pool

namespace Ve04d168e.SC.Pool

/-- Specialize step transfer to threadwise safety of the combined tree. -/
theorem FJThr.step_down_all (h : FJThr a t Q c c ca ps psh emp ps σ υ)
    (hF : FitsAt sem υ g z') (hs : Step M sem υ g t B N υ') (haB : a ∉ B)
    {Qr : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D₀ : Finset 𝔸} (hsafe : M.SafeDRev sem Qr Sp D₀ c ps) (hd : Disjoint B D₀)
    (hnr : ∀ v, c ≠ Tree.ret v) (hns : ∀ κ, c ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ) :
    ∃ (σ' : Cfg 𝔸 S W Fml X) (c' : Tree (thrSigF 𝔸 Fml S).R X) (ps' psh' z : Part 𝔸 W Fml),
      FitsAt sem σ g z ∧ z.1 = z'.1 ∧ Step M sem σ g t B N σ' ∧
      FJThr a t Q c' c' ca ps' psh' emp ps' σ' υ' ∧ M.SafeDRev sem Qr Sp (D₀ ∪ N) c' ps' :=
  V4b3f8f5b.SC.Pool.FJThr.step_down_all_of h hF hs haB hsafe.unfold hd hnr hns

end Ve04d168e.SC.Pool

variable {Z : Type u} {x : Tree (thrSigF 𝔸 Fml S).R Z} {k k' : Z → Tree (thrSigF 𝔸 Fml S).R X}

namespace V4b3f8f5b.SC.Pool

/-- Match a step in the parent prefix on the combined side. -/
theorem FJThr.step_par_down_of
    (h : FJThr a t Q (Tree.bind x k) (Tree.bind x k') ca pp pp' px ps σ τ)
    (hx : Tree.ChildStops x) (hnr : ∀ v, x ≠ Tree.ret v)
    (hns : ∀ κ, x ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ)
    (hF : FitsAt sem τ g z') (hs : Step M sem τ g t B N τ') (haB : a ∉ B)
    {Rel : SafeRelD 𝔸 S W Fml X}
    {Qr : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D₀ : Finset 𝔸} (hsafe : M.SafeDFRev sem Rel Qr Sp D₀ (Tree.bind x k) ps)
    (hd : Disjoint B D₀) :
    ∃ (σ' : Cfg 𝔸 S W Fml X) (α : (thrSigF 𝔸 Fml S).Act)
      (κ : (thrSigF 𝔸 Fml S).R α → Tree (thrSigF 𝔸 Fml S).R Z) (b : (thrSigF 𝔸 Fml S).R α)
      (pp₁ pp₁' ps₁ z : Part 𝔸 W Fml), x = Tree.node α κ ∧ FitsAt sem σ g z ∧ z.1 = z'.1 ∧
        Step M sem σ g t B N σ' ∧
        FJThr a t Q (Tree.bind (κ b) k) (Tree.bind (κ b) k') ca pp₁ pp₁' px ps₁ σ' τ' ∧
        Rel Qr Sp (D₀ ∪ N) (Tree.bind (κ b) k) ps₁ :=
  Ve04d168e.SC.Pool.Proofs.FJThr.step_par_down_of h hx hnr hns hF hs haB hsafe hd

end V4b3f8f5b.SC.Pool

namespace Ve04d168e.SC.Pool

/-- Use threadwise safety of the combined thread to match a parent step. -/
theorem FJThr.step_par_down
    (h : FJThr a t Q (Tree.bind x k) (Tree.bind x k') ca pp pp' px ps σ τ)
    (hx : Tree.ChildStops x) (hnr : ∀ v, x ≠ Tree.ret v)
    (hns : ∀ κ, x ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ)
    (hF : FitsAt sem τ g z') (hs : Step M sem τ g t B N τ') (haB : a ∉ B)
    {Qr : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D₀ : Finset 𝔸} (hsafe : M.SafeDRev sem Qr Sp D₀ (Tree.bind x k) ps) (hd : Disjoint B D₀) :
    ∃ (σ' : Cfg 𝔸 S W Fml X) (α : (thrSigF 𝔸 Fml S).Act)
      (κ : (thrSigF 𝔸 Fml S).R α → Tree (thrSigF 𝔸 Fml S).R Z) (b : (thrSigF 𝔸 Fml S).R α)
      (pp₁ pp₁' ps₁ z : Part 𝔸 W Fml), x = Tree.node α κ ∧ FitsAt sem σ g z ∧ z.1 = z'.1 ∧
        Step M sem σ g t B N σ' ∧
        FJThr a t Q (Tree.bind (κ b) k) (Tree.bind (κ b) k') ca pp₁ pp₁' px ps₁ σ' τ' ∧
        M.SafeDRev sem Qr Sp (D₀ ∪ N) (Tree.bind (κ b) k) ps₁ :=
  V4b3f8f5b.SC.Pool.FJThr.step_par_down_of h hx hnr hns hF hs haB hsafe.unfold hd

end Ve04d168e.SC.Pool

namespace V4b3f8f5b.SC.Pool

/-- Match a step of the combined thread in the parent prefix on the split side. -/
theorem FJThr.step_par_up_of
    (h : FJThr a t Q (Tree.bind x k) (Tree.bind x k') ca pp pp' px ps σ τ)
    (hx : Tree.ChildStops x) (hnr : ∀ v, x ≠ Tree.ret v)
    (hns : ∀ κ, x ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ)
    (hF : FitsAt sem τ g z') (hs : Step M sem σ g t B N σ') (haB : a ∉ B)
    {Rel : SafeRelD 𝔸 S W Fml X}
    {Qr : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D₀ : Finset 𝔸} (hsafe : M.SafeDFRev sem Rel Qr Sp D₀ (Tree.bind x k') pp')
    (hd : Disjoint B D₀) :
    ∃ (τ' : Cfg 𝔸 S W Fml X) (α : (thrSigF 𝔸 Fml S).Act)
      (κ : (thrSigF 𝔸 Fml S).R α → Tree (thrSigF 𝔸 Fml S).R Z) (b : (thrSigF 𝔸 Fml S).R α)
      (pp₁ pp₁' ps₁ : Part 𝔸 W Fml), x = Tree.node α κ ∧ Step M sem τ g t B N τ' ∧
        FJThr a t Q (Tree.bind (κ b) k) (Tree.bind (κ b) k') ca pp₁ pp₁' px ps₁ σ' τ' ∧
        Rel Qr Sp (D₀ ∪ N) (Tree.bind (κ b) k') pp₁' :=
  Ve04d168e.SC.Pool.Proofs.FJThr.step_par_up_of h hx hnr hns hF hs haB hsafe hd

end V4b3f8f5b.SC.Pool

namespace Ve04d168e.SC.Pool

/-- Use threadwise safety of the parent to match a combined step. -/
theorem FJThr.step_par_up
    (h : FJThr a t Q (Tree.bind x k) (Tree.bind x k') ca pp pp' px ps σ τ)
    (hx : Tree.ChildStops x) (hnr : ∀ v, x ≠ Tree.ret v)
    (hns : ∀ κ, x ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ)
    (hF : FitsAt sem τ g z') (hs : Step M sem σ g t B N σ') (haB : a ∉ B)
    {Qr : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D₀ : Finset 𝔸} (hsafe : M.SafeDRev sem Qr Sp D₀ (Tree.bind x k') pp') (hd : Disjoint B D₀) :
    ∃ (τ' : Cfg 𝔸 S W Fml X) (α : (thrSigF 𝔸 Fml S).Act)
      (κ : (thrSigF 𝔸 Fml S).R α → Tree (thrSigF 𝔸 Fml S).R Z) (b : (thrSigF 𝔸 Fml S).R α)
      (pp₁ pp₁' ps₁ : Part 𝔸 W Fml), x = Tree.node α κ ∧ Step M sem τ g t B N τ' ∧
        FJThr a t Q (Tree.bind (κ b) k) (Tree.bind (κ b) k') ca pp₁ pp₁' px ps₁ σ' τ' ∧
        M.SafeDRev sem Qr Sp (D₀ ∪ N) (Tree.bind (κ b) k') pp₁' :=
  V4b3f8f5b.SC.Pool.FJThr.step_par_up_of h hx hnr hns hF hs haB hsafe.unfold hd

end Ve04d168e.SC.Pool

end Par

end SSA

namespace SSA.SC.Pool.FJThr
export _root_.SSA.V4b3f8f5b.SC.Pool.FJThr (step_down_all_of step_par_down_of step_par_up_of)
end SSA.SC.Pool.FJThr

namespace SSA.Pool.FJThr
export _root_.SSA.V4b3f8f5b.SC.Pool.FJThr (step_down_all_of step_par_down_of step_par_up_of)
end SSA.Pool.FJThr
