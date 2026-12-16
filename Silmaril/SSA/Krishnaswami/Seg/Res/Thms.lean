module

public import Silmaril.SSA.Krishnaswami.Seg.Res.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Seg.Res

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/Res.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u w

namespace SSA

open Nom SepAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Machine

variable (M : Machine 𝔸 S W) (Fml : Type u) [Nominal 𝔸 Fml] (hE : M.Equivariant)
  (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)

variable {M Fml hE hI hW} {X : Type u} [Nominal 𝔸 X]

section ThrF

variable (Fml)

omit [Infinite 𝔸] in
theorem thrFs_adm {Y : Type u} [Nominal 𝔸 Y] {f : X → FsTree 𝔸 S Y} (hf : FsTree.Adm f) :
    FsTree.Adm fun x => thrFs Fml (f x) :=
  proof_thrFs_adm Fml hf

variable (𝔸 S) in
/-- The trees of the model are thread trees: a morphism of complete Elgot monads. -/
noncomputable def thrFHom : ElgotMonad.Hom (fsTree 𝔸 S) (fsTree 𝔸 (thrSigF 𝔸 Fml S)) where
  app := fun {X} _ c => thrFs Fml c
  adm := fun hf => thrFs_adm Fml hf
  app_ret := fun x => Subtype.ext (Tree.thrF_ret x)
  app_bind := fun {X Y} _ _ m {f} hf => Subtype.ext (by
    show Tree.thrF (FsTree.bind m f).1 = (FsTree.bind (thrFs Fml m) fun x => thrFs Fml (f x)).1
    rw [FsTree.bind_val m hf, FsTree.bind_val _ (thrFs_adm Fml hf), Tree.thrF_bind]
    rfl)
  app_dagger := fun {X Y} _ _ {f} x hf => Subtype.ext (by
    show Tree.thrF (FsTree.dagger f x).1 = (FsTree.dagger (fun x => thrFs Fml (f x)) x).1
    rw [FsTree.dagger_val hf, FsTree.dagger_val (thrFs_adm Fml hf), Tree.thrF_dagger]
    rfl)

end ThrF

/-- For two trees of the model, as thread trees, `~` is equality of the segments, beside every
environment with names, at every state whose frame fits the part. -/
theorem bisim_thrF_iff_segFam (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (c c' : FsTree 𝔸 S X) :
    M.Bisim (Tree.thrF c.1 : Tree (thrSigF 𝔸 Fml S).R X) (Tree.thrF c'.1) ↔
      ∀ (h : W) (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸), E.Named G →
        ∀ q : E.FsQ, E.Fits h q.1 → M.segFam E G c (h, q) = M.segFam E G c' (h, q) :=
  proof_bisim_thrF_iff_segFam hE hI hW c c'

/-- The image of the trees of the model in `R` is their image in `Seg`: two trees of the model
have the same class in `R` if and only if they have the same segment beside every environment
with names, at every state whose frame fits the part. -/
theorem toRes_thrF_eq_iff (c c' : FsTree 𝔸 S X) :
    (M.toRes Fml hE hI hW).app ((thrFHom 𝔸 S Fml).app c) =
        (M.toRes Fml hE hI hW).app ((thrFHom 𝔸 S Fml).app c') ↔
      ∀ (h : W) (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸), E.Named G →
        ∀ q : E.FsQ, E.Fits h q.1 → M.segFam E G c (h, q) = M.segFam E G c' (h, q) :=
  toRes_eq_iff.trans (bisim_thrF_iff_segFam hE hI hW c c')

/-- `c ~ c'` if and only if the first segments of `c` and `c'`, with their ends up to `~`, are
the same segment beside every environment with names, at every state whose frame fits the
part. -/
theorem bisim_iff_segFam_cutCls (c c' : FsTree 𝔸 (thrSigF 𝔸 Fml S) X) :
    M.Bisim c.1 c'.1 ↔
      ∀ (h : W) (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸), E.Named G →
        ∀ q : E.FsQ, E.Fits h q.1 →
          M.segFam E G (M.cutCls Fml hE hI hW c) (h, q) =
            M.segFam E G (M.cutCls Fml hE hI hW c') (h, q) :=
  proof_bisim_iff_segFam_cutCls c c'

end Machine

end SSA
