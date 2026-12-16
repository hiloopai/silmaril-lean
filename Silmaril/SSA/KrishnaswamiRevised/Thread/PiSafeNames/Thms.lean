module

public import Silmaril.SSA.Krishnaswami.Thread.PiSafeNames.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PiSafeLaws.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDNames.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.PiSafeNames

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PiSafeNames.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W}

variable {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [Nominal 𝔸 X]

/-- One unfolding of safety with the split determined: if the names of the part are known, they are
known at each subtree. -/
theorem SafeDFRev.names_step (hW1 : NomSepAlg.W1 𝔸 W) {R : SafeRelD 𝔸 S W Fml X}
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (hp : supp p ⊆ D)
    (hF : M.SafeDFRev sem R Q Sp D c p) :
    M.SafeDFRev sem (fun Q Sp D c p => R Q Sp D c p ∧ supp p ⊆ D) Q Sp D c p :=
  SafeDFRev.proof_names_step hW1 hp hF

/-- Safety follows a run of the first segment to its end: an exit is in the postcondition, and a
thread node is safe with the part there. -/
theorem SafeDRev.segEnd {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D D' : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {h h' : W} {τ : Tok 𝔸 Fml} {e : Tree.End 𝔸 Fml S X}
    (hs : M.SafeDRev sem Q Sp D c (h, τ)) (hx : M.SegEnd D (Tree.cut c) h D' e h') :
    (∀ x, e = Sum.inl x → (x, ((h', τ) : Part 𝔸 W Fml)) ∈ Q D') ∧
      ∀ t : FsTree 𝔸 (thrSigF 𝔸 Fml S) X, e = Sum.inr t → M.SafeDRev sem Q Sp D' t.1 (h', τ) :=
  SafeDRev.proof_segEnd hs hx

/-- For a tree of the model: an end is in the postcondition of its safety. -/
theorem SafeDRev.segEnd_thrF {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D D' : Finset 𝔸} {c : Tree S.R X}
    {h h' : W} {τ : Tok 𝔸 Fml} {x : X}
    (hs : M.SafeDRev sem Q Sp D (Tree.thrF c) (h, τ)) (hx : M.SegEnd D c h D' x h') :
    (x, ((h', τ) : Part 𝔸 W Fml)) ∈ Q D' := by
  refine (hs.segEnd (e := Sum.inl x) ?_).1 x rfl
  rw [Tree.cut_thrF]
  exact hx.bind (SegEnd.ret _ _ _)

variable {Ψ : SegPred M} {gen : (thrSigF 𝔸 Fml S).Act → Part 𝔸 W Fml → Prop}

/-- `π`-safety, with the names of the part known at `ret` and at `stop`, for a thread that knows
the names of its part. -/
theorem PiSafeRev.names (hW1 : NomSepAlg.W1 𝔸 W) {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (hp : supp p ⊆ D) (hs : M.PiSafeRev sem Ψ gen Q Sp D c p) :
    M.PiSafeRev sem Ψ gen (fun D => {y | y ∈ Q D ∧ supp y.2 ⊆ D})
      (fun D => {y | y ∈ Sp D ∧ supp y ⊆ D}) D c p :=
  PiSafeRev.proof_names hW1 hp hs

end Machine

end SSA
