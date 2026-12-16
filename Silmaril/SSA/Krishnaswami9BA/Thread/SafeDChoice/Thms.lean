module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDLaws.Thms
public import Silmaril.SSA.Krishnaswami.Par.Safe.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Par.Flip.Thms
public import Silmaril.SSA.Krishnaswami.Par.AlongNom.Thms
import Silmaril.Proofs.SSA.Krishnaswami9BA.Thread.SafeDChoice

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/SafeDChoice.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

/-!
# The choice of two thread trees is safe if and only if they are
(notes/concurrent/equations.md 4.11, "Refinement")

The choice of two thread trees `c` and `c'` is `flip` and then one of them:
`Tree.bind (Tree.thrF (Tree.op 𝒮.ch)) (𝒮.pick c c')`, for `𝒮` the designated action `flip` of the
machine (`Machine.Sched`).

* `Machine.Sched.thrF_op_bind`: it is the node of `flip` with the two trees.
* `Machine.Sched.safeD_choice`, `safeD_of_choice`, `safeD_choice_iff`: **the choice is safe if
  and only if its branches are**, for postconditions that grow with the names known, with a part
  whose names are known.  `flip` does not fault, makes no name and keeps the state.
* `Machine.Sched.safeD_flip`: `flip` alone is safe with any part, and exits with the part.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [Nominal 𝔸 X]

namespace Sched

variable (𝒮 : M.Sched)

omit [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
/-- `flip` before a continuation, as a thread tree: the node of `flip` with the continuation. -/
theorem thrF_op_bind (k : S.R 𝒮.ch → Tree (thrSigF 𝔸 Fml S).R X) :
    Tree.bind (Tree.thrF (Tree.op 𝒮.ch)) k =
      Tree.node (⟨.inl 𝒮.ch.kind, 𝒮.ch.arg⟩ : (thrSigF 𝔸 Fml S).Act) k :=
  proof_thrF_op_bind 𝒮 k

/-- `flip` before a continuation is supported by what supports the continuation. -/
theorem supports_thrF_bind {s : Set 𝔸} {k : S.R 𝒮.ch → Tree (thrSigF 𝔸 Fml S).R X}
    (hk : FunSupports s k) : Supports s (Tree.bind (Tree.thrF (Tree.op 𝒮.ch)) k) :=
  proof_supports_thrF_bind 𝒮 hk

variable {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- **The choice of two safe trees is safe**, for postconditions that grow with the names
known. -/
theorem safeD_choice (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂)
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂) (h : M.SafeDRev sem Q Sp D c p)
    (h' : M.SafeDRev sem Q Sp D c' p) :
    M.SafeDRev sem Q Sp D (Tree.bind (Tree.thrF (Tree.op 𝒮.ch)) (𝒮.pick c c')) p :=
  proof_safeD_choice 𝒮 hQ hSp h h'

/-- **The branches of a safe choice are safe**, with a part whose names are known. -/
theorem safeD_of_choice (hp : supp p.1 ⊆ D)
    (h : M.SafeDRev sem Q Sp D (Tree.bind (Tree.thrF (Tree.op 𝒮.ch)) (𝒮.pick c c')) p) :
    M.SafeDRev sem Q Sp D c p ∧ M.SafeDRev sem Q Sp D c' p :=
  proof_safeD_of_choice 𝒮 hp h

/-- **The choice is safe if and only if its branches are.** -/
theorem safeD_choice_iff (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂)
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂) (hp : supp p.1 ⊆ D) :
    M.SafeDRev sem Q Sp D (Tree.bind (Tree.thrF (Tree.op 𝒮.ch)) (𝒮.pick c c')) p ↔
      M.SafeDRev sem Q Sp D c p ∧ M.SafeDRev sem Q Sp D c' p :=
  ⟨𝒮.safeD_of_choice hp, fun h => 𝒮.safeD_choice hQ hSp h.1 h.2⟩

/-- **`flip` alone is safe** with any part, and exits with the part. -/
theorem safeD_flip (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D : Finset 𝔸) (p : Part 𝔸 W Fml) :
    M.SafeDRev sem (fun _ => {y : S.R 𝒮.ch × Part 𝔸 W Fml | y.2 = p}) Sp D
      (Tree.thrF (Tree.op 𝒮.ch)) p :=
  proof_safeD_flip 𝒮 Sp D p

end Sched

end Machine

end SSA
