module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLawDetachFork.Thms
import Silmaril.Proofs.SSA.KrishnaswamiLawRuns.Thread.PoolLawDetachFork

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawDetachFork.lean
   Revision 85c8a51549491e30ec0193ed6b5333229ba071b8. See docs/ssa/ssa-v2/comparisons/krishnaswami-law-runs.md. -/

public section

universe u

namespace SSA

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

namespace LawRuns.SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml X} {t a : 𝔸} {P Qf : Fml}
  {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

/-- Simulate fork followed by a parent detach by detaching first. Precision fixes the child’s part. -/
theorem dfb_isim {Qr : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D₀ : Finset 𝔸} {p₀ : Part 𝔸 W Fml} {Q : Fml} (hj : Join p₀ (hdl W a Q) p)
    (hQ : ∀ x ∈ sem Q, x = emp)
    {Rel : SafeRelD 𝔸 S W Fml X}
    (hs₀ : M.SafeDFRev sem Rel Qr Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) p₀) :
    (sys M sem E).ISim (sys M sem E) (DFRelD16 (S := S) sem E t a κ p Q) :=
  Proofs.dfb_isim hj hQ hs₀

/-- Move the parent’s detach before fork in the order for threadwise safe trees. -/
theorem LeS.fork_detach {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D
      (detachN a (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D
      (Tree.node ⟨.inr .fork, (P, Qf)⟩ (detachK a κ)) p) :
    LeSRev M sem Sp D (Tree.node ⟨.inr .fork, (P, Qf)⟩ (detachK a κ))
      (detachN a (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)) p :=
  Proofs.LeS.fork_detach hs hs'

end LawRuns.SC.Pool

end SSA
