module

public import Silmaril.SSA.Krishnaswami.Conc.MetaBetaLab.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Conc.MetaLawLeft.Availability

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaLawLeft.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# (S7) The ghost laws, from left to right (notes/concurrent/theorems.md 6.1)

The typing of the right side of a law of ghost code from that of the left side, for the laws whose
right side is a part of the left side: a derivation without `ro-inv` and `eq-effect`, with a set of
rules that has those of the block of (S6).  The effect is that of the left side: the effect of the
part is below it, since `1` is below every effect.

* `CDerOn.observe_beta`: **`observe`**: `Γ | k : L ⊢ observe x. P; r : R ! ε` and `R ⊢ P[e/x] ∗ ⊤` give
  `Γ | k : L ⊢ r[e/x] : R ! ε`.  At a leaf of the block the rule has its own `e₀`, and `P` is
  functional, so `e = e₀` there.
* `CDerOn.new_discard`: **`new-discard`**: `Γ | k : L ⊢ new a. r : P ! ε`, for `r` without `a`, gives
  `Γ | k : L ⊢ r : P ! ε`: the rule `∃`, at a name that the environment does not have.
* `CEffAlg.LeEnv`: the order of effects depends on the assertion only through the environments at
  which it holds of some state.
* `CDerOn.inhale_exhale`: **`inhale-exhale`**, for an effect algebra with `LeEnv`:
  `Γ | k : L ⊢ inhale x. Q; exhale Q; r : P ! ε`, for `Q` available, gives `Γ | k : L ⊢ r : P ! ε`.
  `GenReg.exhale_frame_aux`: under `exhale`, `r` is typed at the frames of the precondition beside a
  part of `Q`, which is one frame, `Q` being determinate.  `CDerOn.inhale_exhale_avail`: without the
  availability of `Q`, `r` is typed at the states of `P` beside which a part of `Q` is available.
* `CDerOn.new_inhale_exhale`: **`new-inhale-exhale`**, the same under `new`.
* `CDerOn.observeLaw_left`, `CDerOn.newDiscard_left`, `CDerOn.inhaleExhale_left`,
  `CDerOn.newInhaleExhale_left`: the rule `law` at these laws, with the typing of the left side only.

**Why `LeEnv`.**  Under `exhale` the region `r` is typed at a frame `F₁` of the precondition
`Q[e] ∗ F₁`, and the rule `sub-effect` above it is at the precondition.  For `r` alone the order is
asked at the frames, which do not entail the precondition.  The frames hold at no more environments
than the precondition does, and (F6) says this of `∗` and of a stronger assertion only.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S}

/-- The effect of the rest of a region is below the effect of the region. -/
theorem CEffAlg.le_seq_right (P : CAssn T Γ) (g ε : 𝓔.E Γ) : 𝓔.le P ε (𝓔.seq g ε) :=
  𝓔.le_trans (𝓔.one_seq' P ε) (𝓔.seq_mono (𝓔.one_le P g) (𝓔.le_refl P ε))

/-! ### `inhale-exhale` -/

/-- **The order of effects depends on the assertion only through the environments at which it
holds of some state.**  The laws of frame and of a stronger assertion, (F6), are instances.  It
holds where the order does not depend on the assertion, as at the standard model. -/
def CEffAlg.LeEnv (𝓔 : CEffAlg T) : Prop :=
  ∀ {Γ : Ctx S} {P P' : CAssn T Γ} {ε ε' : 𝓔.E Γ}, 𝓔.le P ε ε' →
    (∀ γ, (P'.sat γ).Nonempty → (P.sat γ).Nonempty) → 𝓔.le P' ε ε'

/-- The frames of `P` beside a part of the family `Q`: the states `f` with `q · f` in `P` for a
`q` of some `Q(b)`. -/
def Assn.framesOf {B : S.Ty} (Q : Assn I (B :: Γ)) (P : CAssn T Γ) : CAssn T Γ :=
  ⟨fun γ => {f | ∃ (b : T.parts.ty B) (q w : LPart 𝔸 W T.Fml),
      q ∈ (liftA T Q).sat (γ, b) ∧ w ∈ P.sat γ ∧ Join q f w},
    fun π γ _ ⟨b, q, w, hq, hw, hj⟩ => ⟨π • b, π • q, π • w,
      (liftA T Q).smul_mem π (γ, b) q hq, P.smul_mem π γ w hw, NomSepAlg.join_smul π hj⟩⟩

/-- The states beside which a part of the family `Q` is available. -/
def Assn.availAt {A : S.Ty} (Q : Assn I (A :: Γ)) : CAssn T Γ :=
  ⟨fun γ => {f | ∃ (a : I.ty A) (p : W), p ∈ Q.sat (γ, a) ∧ ∃ wp, Join f.1.1 p wp},
    fun π γ _ ⟨a, p, hp, wp, hj⟩ => ⟨π • a, π • p, Q.smul_mem π (γ, a) p hp, π • wp,
      NomSepAlg.join_smul π hj⟩⟩

/-! ### `new-inhale-exhale` -/

/-- The states beside which a part of the family `Q` is available at every name that the
environment and the state do not have. -/
def Assn.availNuAt {A : S.Ty} (Q : Assn I (A :: .base I.loc :: Γ)) : CAssn T Γ :=
  ⟨fun γ => {f | ∀ l : 𝔸, l ∉ supp (𝔸 := 𝔸) γ → l ∉ supp (𝔸 := 𝔸) f.1.1 →
      ∃ (a : I.ty A) (p : W),
        p ∈ Q.sat (((γ, I.ofName l), a) : I.env (A :: .base I.loc :: Γ)) ∧ ∃ wp, Join f.1.1 p wp},
    by exact proof_availNuAt_smul (T := T) Q⟩

end Ref

end SSA
