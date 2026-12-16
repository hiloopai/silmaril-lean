module

public import Silmaril.SSA.Krishnaswami.Thread.TEqRefCut.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PiSafeTEq.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Run.Holds.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.Parts.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.TEqRefCut

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqRefCut.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Machine

variable {M : Machine 𝔸 S W}

variable {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]
  {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {a c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- **An end of the first segment of a tree with `det` is an exit or `stop`.** -/
theorem PiSafeRev.det_ends {Ψ : M.SegPred} (hs : M.PiSafeRev sem Ψ (thrGen .det) Q Sp D c' p)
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
theorem TEqRev.refNom_cut (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a) (hteq : M.TEqRev sem Q Sp D a c' p)
    (hends : ∀ (D' : Finset 𝔸) (t : FsTree 𝔸 (thrSigF 𝔸 Fml S) X) (h' : W),
      M.SegEnd D (Tree.cut c') p.1 D' (Sum.inr t) h' →
        ∃ (v : ThrKind.ArgF 𝔸 Fml .stop)
          (κ : ThrKind.Ret 𝔸 .stop → Tree (thrSigF 𝔸 Fml S).R X),
          t.1 = Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr .stop, v⟩ κ) :
    M.RefNom D (Tree.cut a) (Tree.cut c') p.1 :=
  TEqRev.proof_refNom_cut hE hI hW hP hteq hends

end Machine

end SSA
