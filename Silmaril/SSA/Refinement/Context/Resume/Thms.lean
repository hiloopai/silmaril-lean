module

public import Silmaril.SSA.Refinement.NoFault.Bridge.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolResume.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolSeq.Thms
import Silmaril.Proofs.SSA.Refinement.Context.Norm
import Silmaril.Proofs.SSA.Refinement.Context.Resume

/-!
# Sequencing on the left for the five-observation order

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §§4.2, 4.11–12,
revision `865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Refinement.Context

universe u

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {Y : Type u} [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
  {E : Pool.Env 𝔸 W Fml Y}

section Simulation

variable {U V : Type*} {L : Sys U} {R : Sys V} {H : U → V → Prop} {μ : U → ℕ}
  {y : V}

/-- A weak simulation into a dead state can stutter only finitely many times.
The source reaches a dead state by steps alone and remains related. -/
theorem normalize_dead {x : U} (sim : L.WSim R H μ) (rel : H x y) (dead : R.Dead y) :
    ∃ x', L.SReach x x' ∧ H x' y ∧ L.Dead x' :=
  Proofs.normalize_dead sim rel dead

end Simulation

section Pending

variable {Z : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
  {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
  {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}

/-- No unconsumed prefix result can remain at a joint deadlock of the split system. -/
theorem empty_pending (rel : BRel sem E d v u) (fit : Fits sem v.2.1 v.2.2.2.1)
    (hd : (W3r M sem E d).joined.Dead v) : v.2.1.out.dom = ∅ :=
  Proofs.empty_pending rel fit hd

end Pending

variable {Z : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R Z}
  {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}

/-- Replace the prefix of a bind. Both composites need only support and
freedom from reachable local faults. The prefix comparison uses the same
stop post. An empty-post comparison also suffices by `NoFault.Order.weaken`. -/
theorem bind_left (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {sd : Finset 𝔸}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D) (h : NoFault.LeS M sem Sp D c c' p)
    (hs : NoFault.Domain M sem Sp D (Tree.bind c d) p)
    (hs' : NoFault.Domain M sem Sp D (Tree.bind c' d) p) :
    NoFault.LeS M sem Sp D (Tree.bind c d) (Tree.bind c' d) p :=
  Proofs.bind_left hW hM hE hI hsem hd hsd h hs hs'

end SSA.Refinement.Context
