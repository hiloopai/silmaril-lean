module

public import Silmaril.SSA.Krishnaswami.Thread.Bisim.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Thread.BisimLaws

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/BisimLaws.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The bisimulation of the first segment: sequencing, and the trees of the model ((G4))

* `Bisim.bind`: `~` is kept by `;`, at continuations with a finite support that are related at
  every result.
* `Bisim.thr`: two thread nodes with the same action and related continuations.
* `bisim_thrF_iff`: for two trees of the model, with no thread node, `~` is agreement along frames
  at every state (`AgreeNom`), knowing the names of the trees and of the state: the image of the
  trees of the model in `R` is their image under `≈_∥`.

No lemma here opens a run along frames.
-/

public section

universe u

namespace SSA

open Nom SepAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

namespace Machine

variable {M : Machine 𝔸 S W} {c c' : Tree (thrSigF 𝔸 Fml S).R X}

/-! ## Sequencing -/

/-- `~` is kept by `;`: the continuations have a finite support and are related at every
result. -/
theorem Bisim.bind (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {d d' : X → Tree (thrSigF 𝔸 Fml S).R Y} {sd : Finset 𝔸}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hd' : FunSupports (↑sd : Set 𝔸) d')
    (hc : M.Bisim c c') (hk : ∀ x, M.Bisim (d x) (d' x)) :
    M.Bisim (Tree.bind c d) (Tree.bind c' d') :=
  Bisim.proof_bind hE hI hW hd hd' hc hk

/-! ## A thread node -/

/-- Two thread nodes with the same action, with finite supports, are related if their
continuations are, at every result. -/
theorem Bisim.thr {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ κ' : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : ∃ s : Finset 𝔸,
      Supports (↑s : Set 𝔸) (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr k, v⟩ κ))
    (hs' : ∃ s : Finset 𝔸,
      Supports (↑s : Set 𝔸) (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr k, v⟩ κ'))
    (hκ : ∀ r, M.Bisim (κ r) (κ' r)) :
    M.Bisim (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ)
      (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') :=
  Bisim.proof_thr hs hs' hκ

/-- For two trees of the model, as thread trees, `~` is agreement along frames at every state,
knowing names that support the two trees and the state. -/
theorem bisim_thrF_iff (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {c c' : Tree S.R X} (hc : ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) c)
    (hc' : ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) c') :
    M.Bisim (Tree.thrF c : Tree (thrSigF 𝔸 Fml S).R X) (Tree.thrF c') ↔
      ∀ (D : Finset 𝔸) (h : W), Supports (↑D : Set 𝔸) c → Supports (↑D : Set 𝔸) c' →
        supp h ⊆ D → M.AgreeNom D c c' h :=
  proof_bisim_thrF_iff hE hI hW hc hc'

end Machine

end SSA
