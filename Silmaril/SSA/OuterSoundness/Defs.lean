module

public import Silmaril.SSA.Krishnaswami.Conc.MetaRules.Thms
public import Silmaril.SSA.DeterministicRule.Defs
public import Silmaril.SSA.Krishnaswami.Std.Fml.Thms

/-!
# Outer equations of Neel Krishnaswami's concurrent λ_lab

The terms and judgments are from *ssa-v2* at
`80df7eaef18731316a51ccf036a32b6eb662b033`. See `NOTICES/KrishnaswamiSSA`.
The additional conditions below apply to transfer from semantic pool equality.
-/

@[expose] public section

namespace SSA.OuterSoundness

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

/-- Each admissible heap can also be tested with no lock or thread tokens.
The obligation token may change for this test. -/
def AdmitsEmptyTokens (T : ThrModel I) (U : Set (LPart 𝔸 W T.Fml)) : Prop :=
  ∀ q ∈ U, ∃ o, ((q.1.1, emp), o) ∈ U

/-- Label counterpart of `DeterministicRule.Sequential`. The underlying
base trees can use ghosts, choices and loops. -/
def SequentialLabel {Γ : Ctx S} {l k : S.LTy} (t : CTm T Γ l (.lab k)) : Prop :=
  ∀ γ e, ∃ a : I.T (I.lab l), t.den γ e = Tree.thrF a

open SSA.Std

variable {Γ : Ctx sig} (v : Tm sig .pure Γ (.base .lck)) (R : FmlIn (thr 𝔸) Γ)

/-- Own a whole lock, with no other lock obligations. -/
noncomputable def whole : CAssn (thr 𝔸) Γ :=
  ((Ref.obsA (thr 𝔸) Γ ⊤ ∅).star (lockA 1 one_pos (le_refl 1) v R)).star .emp

/-- Take and immediately release the lock before jumping to the unit exit. -/
noncomputable def roundTrip : CTm (thr 𝔸) Γ (.arr .unit) .reg :=
  .acquire v (.release v (CTm.retUnit (thr 𝔸) Γ))

end SSA.OuterSoundness
