module

public import Silmaril.SSA.KrishnaswamiDetThru.Thread.DetThruOrder.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.TEqChoice.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLeRCut.Thms
public import Silmaril.SSA.KrishnaswamiDetRuns.Thread.EffRSeg.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridge.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDetThru.Thread.DetThruFlip

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/DetThruFlip.lean
   Revision 54a6cc9d1e617a33fcd017ce324b6fc3eac4483d. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V54a6cc9d

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace SC.Pool

open _root_.SSA.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
variable (S X sem) in
/-- A heap with an empty token component admits a fitting named start. -/
theorem hasStart_emp (D : Finset 𝔸) (h : W) :
    HasStart S X sem D ((h, emp) : Part 𝔸 W Fml) :=
  Proofs.SC.Pool.hasStart_emp S X sem D h

end SC.Pool

namespace Machine.Sched

open _root_.SSA.Pool SSA.V54a6cc9d.SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} (𝒮 : M.Sched)

/-- Either of the scheduler’s two fixed results refines its choice action. -/
theorem leRet_ret_flip (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅) {b : S.R 𝒮.ch}
    (hb : b = 𝒮.l ∨ b = 𝒮.r) (D : Finset 𝔸) (p : Part 𝔸 W Fml) :
    LeRet M sem D (Tree.ret b) (Tree.thrF (Tree.op 𝒮.ch)) p :=
  Proofs.Machine.Sched.leRet_ret_flip 𝒮 hW hE hI hsem hnb hb D p

/-- At a realizable start, distinct fixed results of the choice action rule out replay. -/
theorem not_detThru (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅) {D : Finset 𝔸} {p : Part 𝔸 W Fml}
    (hs : HasStart S (S.R 𝒮.ch) sem D p) :
    ¬ DetThru M sem D (Tree.thrF (Tree.op 𝒮.ch)) p :=
  Proofs.Machine.Sched.not_detThru 𝒮 hW hE hI hsem hnb hs

end Machine.Sched

end SSA.V54a6cc9d
