module

public import Silmaril.SSA.LocalDivergence.Runs.Uniformity.Thms
import Silmaril.Proofs.SSA.LocalDivergence.Runs.Label

/-!
# The feedback equation for labels valid on runs

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.15,
row 5 and the plan at `153324c3c2e422a8ec4db99276edf78bd1c7926d`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.Ref.RunLimit

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 B W} {T : ThrModel I.toInterpretation N}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 𝔸 W) (hl : ∀ a, I.mach.LocalAct a)
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}
  {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m} {M' : LTyR T.parts Γ m'}
  {s : CTm T Γ ξ l (.lab k)} {h : CTm T Γ ξ m' (.lab m)}
  {t : CTm T Γ ξ (.prod k m) (.lab m)} {t' : CTm T Γ ξ (.prod k m') (.lab m')}
  {γ : I.env Γ} {o : Obs} {τ : I.lab m → I.lab m'}

/-- As in Krishnaswami's rule on runs, recover the invariant only
at fitting starts. Retain the return post of the common exit. -/
theorem typed_square (ht : (scRuns T).ValidLab (.prod K M) t M)
    (ht' : (scRuns T).ValidLab (.prod K M') t' M') (hh : (scRuns T).ValidLab M' h M)
    (sq : PoolRelRuns.Lab (.prod K M') (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup))))
      (h.ssubst t') M)
    (map : ∀ x, h.den γ x = Tree.ret (τ x)) (sup : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) τ) :
    Square (EqSemRuns.pool T he hi hw hl) (postD K γ o) (postD M γ o) (postD M' γ o)
      (supp γ) (t.den γ) (t'.den γ) τ :=
  Proofs.typed_square he hi hw hl ht ht' hh sq map sup

include he hi hw hl in
/-- Failure of the equation with a common exit implies both
obstructions for a single parameter, obligation and pure value map. -/
theorem label_failure (hf : Pool.RunLimit.FiniteOutcomes I.Mt) (hp : h.Pure)
    (hs : (scRuns T).ValidLab L s K) (ht : (scRuns T).ValidLab (.prod K M) t M)
    (ht' : (scRuns T).ValidLab (.prod K M') t' M') (hh : (scRuns T).ValidLab M' h M)
    (sq : PoolRelRuns.Lab (.prod K M') (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup))))
      (h.ssubst t') M) (fail : ¬ PoolRelRuns.Lab L (.fix s t) (h.ssubst (.fix s t')) M) :
    ∃ (γ : I.env Γ) (o : Obs) (τ : I.lab m → I.lab m'),
      (∀ x, h.den γ x = Tree.ret (τ x)) ∧
      SourceTest T (postD M γ o) (supp γ) (t.den γ) τ ∧
      Pool.UniformSwap.Contact.Recurs I.Mt T.sem (postD M γ o) (supp γ) (t.den γ) τ :=
  Proofs.label_failure he hi hw hl hf hp hs ht ht' hh sq fail

end SSA.Designated.Ref.RunLimit
