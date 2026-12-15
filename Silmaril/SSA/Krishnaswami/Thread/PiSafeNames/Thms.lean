module

public import Silmaril.SSA.Krishnaswami.Thread.PiSafeLaws.Thms
public import Silmaril.SSA.Krishnaswami.Thread.SafeDNames.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PiSafeNames

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PiSafeNames.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# `π`-safety and names (notes/concurrent/model.md 5.12)

A thread that knows the names of its part knows them at each end.

* `SegEnd.supp_sub`: at an end of a segment the names of the part are known, if they are at the
  start.
* `SafeDF.names_step`: one unfolding of safety with the split determined, with the names of the
  part known at each subtree.
* `SafeD.segEnd`, `SafeD.segEnd_thrF`: safety follows a run of the first segment to its end.
* `PiSafe.names`: `π`-safety, with the names of the part known at `ret` and at `stop`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W}

section Seg

variable {Z : Type u} [Nominal 𝔸 Z]

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Z] in
/-- At an end of a segment the names of the part are known, if they are at the start. -/
theorem SegEnd.supp_sub (hW1 : NomSepAlg.W1 𝔸 W) {D D' : Finset 𝔸} {c : Tree S.R Z} {z : Z}
    {h h' : W} (hx : M.SegEnd D c h D' z h') (hh : supp h ⊆ D) : supp h' ⊆ D' :=
  SegEnd.proof_supp_sub hW1 hx hh

end Seg

variable {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [Nominal 𝔸 X]

/-- One unfolding of safety with the split determined: if the names of the part are known, they are
known at each subtree. -/
theorem SafeDF.names_step (hW1 : NomSepAlg.W1 𝔸 W) {R : SafeRelD 𝔸 S W Fml X}
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (hp : supp p ⊆ D)
    (hF : M.SafeDF sem R Q Sp D c p) :
    M.SafeDF sem (fun Q Sp D c p => R Q Sp D c p ∧ supp p ⊆ D) Q Sp D c p :=
  SafeDF.proof_names_step hW1 hp hF

/-- Safety follows a run of the first segment to its end: an exit is in the postcondition, and a
thread node is safe with the part there. -/
theorem SafeD.segEnd {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D D' : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {h h' : W} {τ : Tok 𝔸 Fml} {e : Tree.End 𝔸 Fml S X}
    (hs : M.SafeD sem Q Sp D c (h, τ)) (hx : M.SegEnd D (Tree.cut c) h D' e h') :
    (∀ x, e = Sum.inl x → (x, ((h', τ) : Part 𝔸 W Fml)) ∈ Q D') ∧
      ∀ t : FsTree 𝔸 (thrSigF 𝔸 Fml S) X, e = Sum.inr t → M.SafeD sem Q Sp D' t.1 (h', τ) :=
  SafeD.proof_segEnd hs hx

/-- For a tree of the model: an end is in the postcondition of its safety. -/
theorem SafeD.segEnd_thrF {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D D' : Finset 𝔸} {c : Tree S.R X}
    {h h' : W} {τ : Tok 𝔸 Fml} {x : X}
    (hs : M.SafeD sem Q Sp D (Tree.thrF c) (h, τ)) (hx : M.SegEnd D c h D' x h') :
    (x, ((h', τ) : Part 𝔸 W Fml)) ∈ Q D' := by
  refine (hs.segEnd (e := Sum.inl x) ?_).1 x rfl
  rw [Tree.cut_thrF]
  exact hx.bind (SegEnd.ret _ _ _)

variable {Ψ : SegPred M} {gen : (thrSigF 𝔸 Fml S).Act → Part 𝔸 W Fml → Prop}

/-- `π`-safety, with the names of the part known at `ret` and at `stop`, for a thread that knows
the names of its part. -/
theorem PiSafe.names (hW1 : NomSepAlg.W1 𝔸 W) {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (hp : supp p ⊆ D) (hs : M.PiSafe sem Ψ gen Q Sp D c p) :
    M.PiSafe sem Ψ gen (fun D => {y | y ∈ Q D ∧ supp y.2 ⊆ D})
      (fun D => {y | y ∈ Sp D ∧ supp y ⊆ D}) D c p :=
  PiSafe.proof_names hW1 hp hs

end Machine

end SSA
