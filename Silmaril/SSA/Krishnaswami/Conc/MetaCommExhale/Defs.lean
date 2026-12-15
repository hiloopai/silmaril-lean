module

public import Silmaril.SSA.Krishnaswami.Conc.MetaComm.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaLawWeaken.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaCommExhale.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# (S7) `exhale-exhale` and `new-commute` over `exhale`, from left to right
(notes/concurrent/theorems.md 6.1)

For a derivation without `ro-inv` and `eq-effect`, with a set of rules that has those of the block
of (S6), where the order of effects depends on the assertion through its environments only
(`CEffAlg.LeEnv`, a hypothesis).  The rule `exhale` has a term for the value and an assertion for
the frame; the precondition of the conclusion fixes both, as the family is determinate:

* `Assn.exhaled Q P`: the frames of `P` beside a part of `Q` at the newest variable.
* `CDerOn.exhale_inv'`: **(S6), `exhale`, outright**: `exhale x. Q; r` typed at `P ! ε` gives `r`
  typed at `exhaled Q P ! ε`, and `P` has a part of `Q` at some value (`Assn.Exhalable`).
* `CDerOn.exhale_sem`: **the rule `exhale` with no term for the value**: the converse, for a
  determinate `Q`.  The variable is the value: the rule is used in the context with one more
  variable, and the rule `∃` takes it away.
* `CDerOn.exhale_exhale`: `exhale x. P; exhale y. Q; r` typed at `R ! ε` gives
  `exhale y. Q; exhale x. P; r` typed at `R ! exhale · exhale · ε`.
* `CDerOn.new_comm_exhale`: `new n. exhale x. Q; r` typed at `P ! ε` gives `exhale x. Q; new n. r`
  typed at `P ! exhale · new · ε`.
* `CDerOn.exhaleExhale_left`, `CDerOn.newCommExhale_left`: the laws with the typing of the left
  side only.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S}

/-- The frames of `P` beside a part of `Q` at the newest variable: the states `f` with `q · f` in
`P` for a `q` of `Q`. -/
def Assn.exhaled {B : S.Ty} (Q : Assn I (B :: Γ)) (P : CAssn T Γ) : CAssn T (B :: Γ) :=
  ⟨fun δ => {f | ∃ q w : LPart 𝔸 W T.Fml, q ∈ (liftA T Q).sat δ ∧ w ∈ P.sat δ.1 ∧ Join q f w},
    fun π δ _ ⟨q, w, hq, hw, hj⟩ => ⟨π • q, π • w, (liftA T Q).smul_mem π δ q hq,
      P.smul_mem π δ.1 w hw, NomSepAlg.join_smul π hj⟩⟩

/-- A state of `P` has a part of `Q` at some value. -/
def Assn.Exhalable {B : S.Ty} (Q : Assn I (B :: Γ)) (P : CAssn T Γ) : Prop :=
  ∀ γ w, w ∈ P.sat γ → ∃ (b : I.ty B) (q f : LPart 𝔸 W T.Fml),
    q ∈ (liftA T Q).sat (γ, b) ∧ Join q f w

end Ref

end SSA
