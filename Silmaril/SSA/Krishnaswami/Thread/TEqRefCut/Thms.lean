module

public import Silmaril.SSA.Krishnaswami.Thread.PiSafeTEq.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Gen.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Thread.TEqRefCut

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqRefCut.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# From equality at a type to refinement of first segments
(notes/concurrent/theorems.md (L3) (d); notes/concurrent/equations.md 4.10, 4.11)

What takes the refinement `r ≲ r'` of the calculus, the equation of the ghost choice of `r` and
`r'` with `r'`, to refinement of first segments along frames (`RefNom`), for trees.

* `RefNom.of_step`: a step that keeps the state and makes no name, in every frame of the part,
  is not seen along frames: the tree before the step shows what the tree after it shows.  The
  step is taken at the first state of the environment, which the part fits, and the run of the
  tree after it follows with the same part.
* `PiSafe.det_ends`: an end of the first segment of a tree that is `π`-safe for `det` is an exit
  or `stop`: no other thread generator has `det` (`thrGen`, decision 31).
* `TEq.refNom_cut`: if `a ≈_T c'`, and each end of the first segment of `c'` is an exit or
  `stop`, the first segment of `a` refines that of `c'` along frames, with the same ends.
  `≈_T` relates the ends (`EndRel`): two exits are equal, and two thread nodes are of one kind,
  with one argument.  `stop` has no result, so two `stop` nodes are one tree.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Machine

variable {M : Machine 𝔸 S W}

section Step

variable {X : Type u} [Nominal 𝔸 X]

/-- **A step that keeps the state and makes no name is not seen along frames.**  If `c` steps to
`c₁` in every frame of `h`, with the state kept and no name made, then `c₁` refines `c` along
frames at `h`. -/
theorem RefNom.of_step {s : Finset 𝔸} {c c₁ : Tree S.R X} {h : W}
    (hs : ∀ g w, Join h g w → M.Step c w ∅ c₁ w) : M.RefNom s c₁ c h :=
  RefNom.proof_of_step hs

end Step

variable {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]
  {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {a c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- **An end of the first segment of a tree with `det` is an exit or `stop`.** -/
theorem PiSafe.det_ends {Ψ : M.SegPred} (hs : M.PiSafe sem Ψ (thrGen .det) Q Sp D c' p)
    (D' : Finset 𝔸) (t : FsTree 𝔸 (thrSigF 𝔸 Fml S) X) (h' : W)
    (hx : M.SegEnd D (Tree.cut c') p.1 D' (Sum.inr t) h') :
    ∃ (v : ThrKind.ArgF 𝔸 Fml .stop) (κ : ThrKind.Ret 𝔸 .stop → Tree (thrSigF 𝔸 Fml S).R X),
      t.1 = Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr .stop, v⟩ κ := by
  obtain ⟨k, v, κ, e⟩ := SegEnd.thr_of_cut hs.unfold.sup hx
  have hg := (hs.unfold.node D' t h' hx).1 (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ e
  cases k <;> first | exact ⟨v, κ, e⟩ | exact absurd hg (by simp [thrGen])

/-- **From `≈_T` to refinement of first segments.**  If `a ≈_T c'` at `p`, and each end of the
first segment of `c'` from the part is an exit or `stop`, then the first segment of `a` refines
that of `c'` along frames, with the same ends.  The actions of the machine keep the frame. -/
theorem TEq.refNom_cut (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a) (hteq : M.TEq sem Q Sp D a c' p)
    (hends : ∀ (D' : Finset 𝔸) (t : FsTree 𝔸 (thrSigF 𝔸 Fml S) X) (h' : W),
      M.SegEnd D (Tree.cut c') p.1 D' (Sum.inr t) h' →
        ∃ (v : ThrKind.ArgF 𝔸 Fml .stop)
          (κ : ThrKind.Ret 𝔸 .stop → Tree (thrSigF 𝔸 Fml S).R X),
          t.1 = Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr .stop, v⟩ κ) :
    M.RefNom D (Tree.cut a) (Tree.cut c') p.1 :=
  TEq.proof_refNom_cut hE hI hW hP hteq hends

end Machine

end SSA
