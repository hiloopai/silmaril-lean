module

public import Silmaril.SSA.Refinement.UniformSwap.Contact.Labels.Thms
public import Silmaril.SSA.Refinement.UniformSwap.Choices.Thms
import Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.Feedback

/-!
# Uniformity beyond name preservation on the standard heap

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.15,
and his loop rule at `952a19cc2f180390b1094bccffd6788e76e9a6da`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.Ref.UniformSwap

open _root_.SSA.Designated.Ref.UniformDer

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
  {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m}
  {M' : LTyR T.parts Γ m'} {s : CTm T Γ ξ l (.lab k)}
  {h : CTm T Γ ξ m' (.lab m)} {t : CTm T Γ ξ (.prod k m) (.lab m)}
  {t' : CTm T Γ ξ (.prod k m') (.lab m')}

include he hi hw hl in
/-- All five observations, with an arbitrary common run-valid exit.
Threadwise validity and finite branching supply autonomous divergence.
The square itself uses only the equality on runs. -/
theorem feedback_of_no_contact (hp : h.Pure) (hs : (scRuns T).ValidLab L s K)
    (ht : CValidLab (.prod K M) t M) (ht' : CValidLab (.prod K M') t' M') (hh : CValidLab M' h M)
    (sq : PoolRelRuns.Lab (.prod K M') (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup))))
      (h.ssubst t') M)
    (hf : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab k ⊕ I.lab m'))
    (no : ∀ (γ : I.env Γ) (o : Obs) (τ : I.lab m → I.lab m'), (∀ a, h.den γ a = Tree.ret (τ a)) →
      ¬ Pool.UniformSwap.Contact.Recurs I.Mt T.sem (postD M γ o) (supp γ) (t.den γ) τ) :
    PoolRelRuns.Lab L (.fix s t) (h.ssubst (.fix s t')) M :=
  Proofs.feedback_of_no_contact he hi hw hl hp hs ht ht' hh sq hf no

end SSA.Designated.Ref.UniformSwap

namespace SSA.Designated.SC.Std

open _root_.SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)
open _root_.SSA.Designated.Ref
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
variable {Γ : Ctx sigD16} {ξ : Comp Γ}
  {l k m m' : sigD16.LTy} {L : LTyR (thr A).parts Γ l} {K : LTyR (thr A).parts Γ k}
  {M : LTyR (thr A).parts Γ m} {M' : LTyR (thr A).parts Γ m'} {s : CTm (thr A) Γ ξ l (.lab k)}
  {h : CTm (thr A) Γ ξ m' (.lab m)} {t : CTm (thr A) Γ ξ (.prod k m) (.lab m)}
  {t' : CTm (thr A) Γ ξ (.prod k m') (.lab m')}

/-- A semantic square on Krishnaswami’s standard SC heap. Binary
choice is allowed. The guard tests the source body and map alone. -/
theorem fixUnif_of_no_contact (hp : h.Pure) (hs : (scRuns (thr A)).ValidLab L s K)
    (ht : CValidLab (.prod K M) t M) (ht' : CValidLab (.prod K M') t' M') (hh : CValidLab M' h M)
    (sq : PoolRelRuns.Lab (.prod K M') (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup))))
      (h.ssubst t') M)
    (no : ∀ (γ : (model A).env Γ) (o : Obs) (τ : (model A).lab m → (model A).lab m'),
      (∀ a, h.den γ a = Tree.ret (τ a)) →
      ¬ Pool.UniformSwap.Contact.Recurs (model A).Mt (thr A).sem (postD M γ o) (supp γ) (t.den γ) τ) :
    PoolRelRuns.Lab L (.fix s t) (h.ssubst (.fix s t')) M :=
  Ref.UniformSwap.feedback_of_no_contact equivariantD16 noInventD16 Heap.w1 localActD16
    hp hs ht ht' hh sq (finiteBranching _) no

end SSA.Designated.SC.Std
