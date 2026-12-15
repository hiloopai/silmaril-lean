module

public import Silmaril.SSA.Krishnaswami.Thread.BisimIter.Thms
public import Silmaril.SSA.Krishnaswami.Seg.Quot.Thms
public import Silmaril.SSA.Krishnaswami.Seg.Trees.Thms
public import Silmaril.SSA.Krishnaswami.Seg.SegAgree.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Seg.Res.Uniform

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/Res.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# `R`: the thread trees up to the bisimulation of the first segment ((G4), model 5.9)

`R X` is the thread trees with a finite support up to `~` (`Thread/Bisim.lean`).  It is a complete
Elgot monad, the quotient of the monad of trees by a uniform congruence (`Seg/Quot.lean`).

* `Machine.resCongr`: `~` is a uniform congruence of the monad of thread trees with a finite
  support: an equivalence, kept by `;` and by loops, closed under the rule of uniformity.
* `Machine.res`: the monad `R`.  `Machine.toRes`: the morphism from the trees.
  `toRes_eq_iff`: two trees have the same class if and only if `~`.
* `Machine.resLift`: a morphism out of the trees that identifies the trees related by `~` is a
  morphism out of `R` (`resLift_toRes`).
* `Machine.thrFHom`: the trees of the model, as thread trees: a morphism.
  `toRes_thrF_eq_iff`: two trees of the model have the same class in `R` if and only if they have
  the same segment beside every environment, at every state: the image of the trees of the model
  in `R` is their image in `Seg`.
* `Machine.EndCls`: the ends of first segments up to `~` of the continuations of a thread node.
  `Machine.cutCls c`: the first segment of `c`, with its ends up to `~`.
  `bisim_iff_segFam_cutCls`: `c ~ c'` if and only if the first segments of `c` and `c'`, with
  their ends up to `~`, are the same segment beside every environment, at every state: the map
  `R X → Seg (X + N (R X))` is defined and injective.

No lemma here opens a run along frames.
-/

@[expose] public section

universe u w

namespace SSA

open Nom SepAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Machine

variable (M : Machine 𝔸 S W) (Fml : Type u) [Nominal 𝔸 Fml] (hE : M.Equivariant)
  (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)

/-! ## The congruence and the monad -/

/-- `~` is a uniform congruence of the monad of thread trees with a finite support. -/
def resCongr : (fsTree 𝔸 (thrSigF 𝔸 Fml S)).Congr where
  r := fun {X} _ m m' => M.Bisim (X := X) (Subtype.val m) (Subtype.val m')
  equiv := fun {X} _ => ⟨fun m => Bisim.refl (Subtype.property m), fun h => h.symm,
    fun h h' => h.trans hE hI hW h'⟩
  bind := by exact proof_res_bind M Fml hE hI hW
  dagger := by exact proof_res_dagger M Fml hE hI hW
  unif := by exact proof_res_unif M Fml hE hI hW

/-- `R`: the thread trees with a finite support up to the bisimulation of the first segment, a
complete Elgot monad. -/
noncomputable def res : ElgotMonad.{u, u, u} 𝔸 :=
  (fsTree 𝔸 (thrSigF 𝔸 Fml S)).quot (M.resCongr Fml hE hI hW)

/-- The morphism from the thread trees with a finite support to `R`. -/
noncomputable def toRes : ElgotMonad.Hom (fsTree 𝔸 (thrSigF 𝔸 Fml S)) (M.res Fml hE hI hW) :=
  ElgotMonad.Hom.mk' _ (M.resCongr Fml hE hI hW)

variable {M Fml hE hI hW} {X : Type u} [Nominal 𝔸 X]

/-- Two trees have the same class in `R` if and only if they are related by `~`. -/
theorem toRes_eq_iff {m m' : FsTree 𝔸 (thrSigF 𝔸 Fml S) X} :
    (M.toRes Fml hE hI hW).app m = (M.toRes Fml hE hI hW).app m' ↔ M.Bisim m.1 m'.1 :=
  ElgotMonad.qmk_eq (C := M.resCongr Fml hE hI hW)

/-- Every element of `R X` is the class of a tree. -/
theorem toRes_surjective (q : (M.res Fml hE hI hW).T X) :
    ∃ m : FsTree 𝔸 (thrSigF 𝔸 Fml S) X, (M.toRes Fml hE hI hW).app m = q :=
  Quotient.exists_rep q

/-- A morphism out of the thread trees that identifies the trees related by `~` is a morphism out
of `R`. -/
noncomputable def resLift {N : ElgotMonad.{u, u, w} 𝔸}
    (F : ElgotMonad.Hom (fsTree 𝔸 (thrSigF 𝔸 Fml S)) N)
    (hF : ∀ {X : Type u} [Nominal 𝔸 X] (m m' : FsTree 𝔸 (thrSigF 𝔸 Fml S) X),
      M.Bisim m.1 m'.1 → F.app m = F.app m') : ElgotMonad.Hom (M.res Fml hE hI hW) N :=
  ElgotMonad.Hom.lift (C := M.resCongr Fml hE hI hW) F hF

theorem resLift_toRes {N : ElgotMonad.{u, u, w} 𝔸}
    (F : ElgotMonad.Hom (fsTree 𝔸 (thrSigF 𝔸 Fml S)) N)
    (hF : ∀ {X : Type u} [Nominal 𝔸 X] (m m' : FsTree 𝔸 (thrSigF 𝔸 Fml S) X),
      M.Bisim m.1 m'.1 → F.app m = F.app m') (m : FsTree 𝔸 (thrSigF 𝔸 Fml S) X) :
    (resLift (hE := hE) (hI := hI) (hW := hW) F hF).app ((M.toRes Fml hE hI hW).app m) =
      F.app m :=
  rfl

/-! ## The trees of the model -/

section ThrF

variable (Fml)

/-- A tree of the model with a finite support, as a thread tree. -/
noncomputable def thrFs (c : FsTree 𝔸 S X) : FsTree 𝔸 (thrSigF 𝔸 Fml S) X :=
  ⟨Tree.thrF c.1, by
    obtain ⟨s, hs⟩ := c.2
    exact ⟨s, Tree.thrF_supports hs⟩⟩

end ThrF

/-! ## The first segment, with its ends up to `~` -/

section Cls

variable (M Fml hE hI hW)

/-- Two ends are the same up to `~`: they are the same, or they are thread nodes with the same
action whose continuations are related by `~` at every result. -/
def endSetoid (X : Type u) [Nominal 𝔸 X] : Setoid (Tree.End 𝔸 Fml S X) where
  r e e' := e = e' ∨ EndBisim M.Bisim e e'
  iseqv := by exact proof_end_equivalence M Fml hE hI hW X

/-- The ends of first segments up to `~`: an exit, or a thread node with its continuations up to
`~`. -/
def EndCls (X : Type u) [Nominal 𝔸 X] : Type u := Quotient (M.endSetoid Fml hE hI hW X)

instance : Nominal 𝔸 (M.EndCls Fml hE hI hW X) where
  smul π := Quotient.map (fun e => π • e) fun e e' h => h.elim (fun h => Or.inl (congrArg _ h))
    fun h => Or.inr (h.smul π fun _ _ hr => hr.smul hE π)
  one_smul q := by
    obtain ⟨e, rfl⟩ := Quotient.exists_rep q
    exact congrArg (Quotient.mk (M.endSetoid Fml hE hI hW X)) (one_smul _ e)
  mul_smul π σ q := by
    obtain ⟨e, rfl⟩ := Quotient.exists_rep q
    exact congrArg (Quotient.mk (M.endSetoid Fml hE hI hW X)) (mul_smul π σ e)
  exists_supports q := by
    obtain ⟨e, rfl⟩ := Quotient.exists_rep q
    exact ⟨supp e, fun π hπ =>
      congrArg (Quotient.mk (M.endSetoid Fml hE hI hW X)) (supp_supports e π hπ)⟩

/-- The class of an end. -/
def endCls (e : Tree.End 𝔸 Fml S X) : M.EndCls Fml hE hI hW X :=
  Quotient.mk (M.endSetoid Fml hE hI hW X) e

theorem funSupports_endCls (s : Set 𝔸) :
    FunSupports s fun e : Tree.End 𝔸 Fml S X =>
      (Tree.ret (M.endCls Fml hE hI hW e) : Tree S.R (M.EndCls Fml hE hI hW X)) :=
  fun π _ _ => Tree.smul_ret π _

theorem supports_cutCls {s : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑s : Set 𝔸) c) :
    Supports (↑s : Set 𝔸) (Tree.bind (Tree.cut c) fun e =>
      (Tree.ret (M.endCls Fml hE hI hW e) : Tree S.R (M.EndCls Fml hE hI hW X))) := by
  have := Tree.supports_bind (Tree.supports_cut hs) (M.funSupports_endCls Fml hE hI hW (↑s))
  rwa [Set.union_self] at this

/-- The first segment of a thread tree, with its ends up to `~`. -/
noncomputable def cutCls (c : FsTree 𝔸 (thrSigF 𝔸 Fml S) X) :
    FsTree 𝔸 S (M.EndCls Fml hE hI hW X) :=
  ⟨Tree.bind (Tree.cut c.1) fun e => Tree.ret (M.endCls Fml hE hI hW e), by
    obtain ⟨s, hs⟩ := c.2
    exact ⟨s, M.supports_cutCls Fml hE hI hW hs⟩⟩

end Cls

end Machine

end SSA
