module

public import Silmaril.SSA.Refinement.Reorder.Principal.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidFrame.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidForget.Thms
import Silmaril.Proofs.SSA.Refinement.Reorder.Names
import Silmaril.Proofs.SSA.Refinement.Reorder.FrameStart
import Silmaril.Proofs.SSA.Refinement.Reorder.Frame

/-!
# Framing resources and forgetting known names in the no-fault order

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §§4.2, 4.11–12,
revision `865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Refinement.Reorder

universe u

open Nom SepAlg Pool NoFault
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

variable {E : Pool.Env 𝔸 W Fml X}

variable {D s : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
  {p f pf : Part 𝔸 W Fml} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

variable (hw : NomSepAlg.W1 𝔸 W) (he : M.Equivariant)
  (hs : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))

include hw hs in
/-- Every admissible framed run is fault-free. The principal stop post is empty. -/
theorem domain_frame (dom : Domain M sem (fun _ => ∅) D c p) (join : Join p f pf) :
    Domain M sem (fun _ => ∅) D c pf :=
  Proofs.domain_frame hw hs dom join

include hw hs in
/-- Frame an arbitrary compatible part on both sides, preserving all five observations. -/
theorem frame (h : NoFault.LeS M sem (fun _ => ∅) D c c' p) (join : Join p f pf) :
    NoFault.LeS M sem (fun _ => ∅) D c c' pf :=
  Proofs.frame hw hs h join

include hw he hs in
/-- Forget any extra known names if the tree is supported by the remaining names. -/
theorem domain_forget (hc : Supports (↑D : Set 𝔸) c) (h : Domain M sem Sp (D ∪ s) c p) :
    Domain M sem Sp D c p :=
  Proofs.domain_forget hw he hs hc h

include hw he hs in
/-- Neither the stop post nor the forgotten names need to satisfy a freshness hypothesis. -/
theorem forget (hc : Supports (↑D : Set 𝔸) c) (hc' : Supports (↑D : Set 𝔸) c')
    (h : NoFault.LeS M sem Sp (D ∪ s) c c' p) : NoFault.LeS M sem Sp D c c' p :=
  Proofs.forget hw he hs hc hc' h

include hw he hs in
/-- The set of known names can be enlarged without changing the comparison
when both programs are already supported. -/
theorem forget_iff (hc : Supports (↑D : Set 𝔸) c) (hc' : Supports (↑D : Set 𝔸) c') :
    NoFault.LeS M sem Sp (D ∪ s) c c' p ↔ NoFault.LeS M sem Sp D c c' p :=
  ⟨forget hw he hs hc hc', fun h =>
    NoFault.Order.weaken h subset_rfl Finset.subset_union_left (fun _ => subset_rfl)⟩

end SSA.Refinement.Reorder
