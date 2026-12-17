module

public import Silmaril.SSA.Refinement.UniformSwap.Contact.Order.Thms
public import Silmaril.SSA.KrishnaswamiFixUnifRuns.Thms
import Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.Labels

/-!
# Changing feedback under a semantic equation on valid runs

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

open Pool.UniformSwap.Contact

variable {γ : I.env Γ}

include he hi hw hl in
/-- Forward inclusion of infinitely marked runs at the two feedback
loops. Only partial validity on runs is used. The contact test is
local to these parameters and this observation. -/
theorem infs_of_no_contact (hp : h.Pure) (ht : (scRuns T).ValidLab (.prod K M) t M)
    (ht' : (scRuns T).ValidLab (.prod K M') t' M') (hh : (scRuns T).ValidLab M' h M)
    (sq : PoolRelRuns.Lab (.prod K M') (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup))))
      (h.ssubst t') M)
    {x : I.lab m} {q : LPart A W T.Fml} (entry : q ∈ M.at γ x)
    (no : ∀ τ : I.lab m → I.lab m', (∀ a, h.den γ a = Tree.ret (τ a)) →
      ¬ Recurs I.Mt T.sem (postD M γ q.2) (supp γ) (t.den γ) τ)
    {D : Finset A} (bound : supp γ ∪ supp x ⊆ D) {E : Pool.Env A W T.Fml (I.lab k)}
    [MulAction (FinPerm A) E.Q] {z : E.Q} {i : A} {U : Tbl A W T.Fml} {opt : Option T.Fml}
    (st : Start E D U i q.1 opt z)
    (fit : Fits T.sem (Cfg.one U i ((CTm.fix .stoup t).den γ x) q.1 opt) (E.part z))
    (yes : Infs I.Mt T.sem E D (Cfg.one U i ((CTm.fix .stoup t).den γ x) q.1 opt) z) :
    Infs I.Mt T.sem E D (Cfg.one U i ((h.ssubst (.fix .stoup t')).den γ x) q.1 opt) z :=
  Proofs.infs_of_no_contact he hi hw hl hp ht ht' hh sq entry no bound st fit yes

end SSA.Designated.Ref.UniformSwap
