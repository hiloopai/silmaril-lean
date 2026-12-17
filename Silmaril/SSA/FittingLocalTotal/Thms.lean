module

public import Silmaril.SSA.FittingLocalTotal.Defs
public import Silmaril.SSA.KrishnaswamiLocalEnds.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.DetConv.Thms
import Silmaril.Proofs.SSA.FittingLocalTotal.Counter
import Silmaril.Proofs.SSA.FittingLocalTotal.Boundary

/-!
# Where unrestricted local totality fails

[**Neel Krishnaswami**](../../../NOTICES/KrishnaswamiSSA/README.md) isolated
`TotClLocalEnds` in *ssa-v2* at `aa55df56b101537cecd84b3411535fad12ca07fb`.
At `f103e7f4d8610c940e6caaf04c34d377ca9d05e1` he gave a tree obstruction,
an informal argument for regions and the fitting-start repair.
These independent results concern actual programs and the scope of that premise.
See the [guide](../../../docs/ssa/ssa-v2/comparisons/fitting-local-total.md).
-/

public section

namespace SSA.FittingEnds

open Designated Designated.Ref Designated.SC Nom SepAlg
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W}

/-- A silent, syntactically local recursive call denotes bottom in any context. -/
theorem spin_den (T : ThrModel I.toInterpretation N) {Γ : Ctx S} (ξ : Comp Γ) (γ : I.env Γ) :
    (spin T Γ ξ).den γ = ⊥ :=
  Proofs.spin_den T ξ γ

variable {T : ThrModel I.toInterpretation N}

/-- Unrestricted ends for local regions force every resource part to fit some pool.
The proof uses a closed unit loop and an equivariant semantic assertion. -/
theorem all_start_of_ends (he : I.mach.Equivariant) (hw : NomSepAlg.W1 A W)
    (ends : Vaa55df56.Ref.TotClLocalEnds T) (p : Part A W T.Fml) :
    Pool.HasStart I.sig Unit T.sem ∅ p :=
  Proofs.all_start_of_ends he hw ends p

/-- If every part has a fitting start, Krishnaswami's restricted test
covers all assertion members. Changing the return type and enlarging
the reservation do not affect existence of a start. -/
theorem ends_of_all_start (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 A W)
    (hl : ∀ a, I.mach.LocalAct a) (h0 : ∀ a w, I.mach.step a w ≠ some ∅)
    (starts : ∀ p, Pool.HasStart I.sig Unit T.sem ∅ p) : Vaa55df56.Ref.TotClLocalEnds T :=
  fun hc hv γ q mem D hg hp =>
    Vf103e7f4.Ref.scTotCl_local_endsS he hi hw hl h0 hc hv γ q mem D hg hp
      (((starts q.1).more D).mono Finset.subset_union_right).cast

/-- Under P6's machine conditions, unrestricted local ends hold precisely
when every part has some fitting start. -/
theorem totClLocalEnds_iff (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 A W)
    (hl : ∀ a, I.mach.LocalAct a) (h0 : ∀ a w, I.mach.step a w ≠ some ∅) :
    Vaa55df56.Ref.TotClLocalEnds T ↔ ∀ p, Pool.HasStart I.sig Unit T.sem ∅ p :=
  ⟨all_start_of_ends he hw, ends_of_all_start he hi hw hl h0⟩

end SSA.FittingEnds

namespace SSA.FittingEnds.Counter

open Nom SepAlg Designated Designated.Ref Designated.SC.Std RunEffects.Starts
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

theorem isLocal : (term (A := A)).Local := ⟨⟨trivial, trivial⟩, trivial⟩

theorem pure_guard : (guard (A := A)).IsPure := fun _ _ _ h => h

theorem den_left (γ : (model A).env context) :
    (term (A := A)).den (γ, .inl ()) = ⊥ :=
  Proofs.Counter.den_left γ

theorem den_right (γ : (model A).env context) :
    (term (A := A)).den (γ, .inr ()) = Tree.ret () :=
  Proofs.Counter.den_right γ

theorem guard_iff (ℓ a b : A) (i : Unit ⊕ Unit) (q : LPart A (Heap A) (thr A).Fml) :
    q ∈ (guard (A := A)).sat (((((), b), a), ℓ), i) ↔ a = b ∨ i = .inr () :=
  Proofs.Counter.guard_iff ℓ a b i q

/-- Every admitted left input aliases the protected and owned addresses. -/
theorem left_no_start (D : Finset A) {γ : (model A).env context}
    {q : LPart A (Heap A) (thr A).Fml} (hq : q ∈ (pre (A := A)).sat (γ, .inl ())) :
    ¬ Pool.HasStart (model A).sig Unit (thr A).sem D q.1 :=
  Proofs.Counter.left_no_start D hq

/-- The same contract also admits real starting pools. -/
theorem fitting_input (ℓ a b : A) (hd : a ≠ b) :
    ∃ q ∈ (pre (A := A)).sat (((((), b), a), ℓ), .inr ()),
      ∀ D : Finset A, Pool.HasStart (model A).sig Unit (thr A).sem D q.1 :=
  Proofs.Counter.fitting_input ℓ a b hd

/-- The full hereditary return contract holds for every environment and input part. -/
theorem valid : (SSA.Ref.scTotCl (thr A)).ValidReg exitTy term pre :=
  Proofs.Counter.valid

/-- The unit effect holds on the order on runs. -/
theorem effect : V4b3f8f5b.SC.CEffRegR (exitTy (A := A)) term pre .one :=
  Proofs.Counter.effect

/-- An explicit supported entry excludes every possible original total triple. -/
theorem failure (ℓ a : A) :
    ∃ (γ : (model A).env Γ) (q : LPart A (Heap A) (thr A).Fml) (D : Finset A),
      q ∈ (pre (A := A)).sat γ ∧ supp γ ⊆ D ∧ supp q.1 ⊆ D ∧
      ¬ Pool.HasStart (model A).sig Unit (thr A).sem D q.1 ∧
      ∀ lvl Q Sp m O, ¬ (model A).Mt.SafeDTotRev True (thr A).sem lvl Q Sp D
        ((term (A := A)).den γ) q.1 m O :=
  Proofs.Counter.failure ℓ a

/-- The same region meets Krishnaswami's fitting-start test. -/
theorem endsS : Vf103e7f4.Ref.CTotEndsS (term (A := A)) pre :=
  Vf103e7f4.Ref.scTotCl_local_endsS SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1
    SSA.Std.localActD16 not_blocked isLocal valid

/-- The unrestricted endpoint premise fails for this child. -/
theorem not_totEnds : ¬ Vaa55df56.Ref.CTotEnds (term (A := A)) pre :=
  Proofs.Counter.not_totEnds

/-- On the standard heap, the universal P6 premise is false for every name type. -/
theorem not_totClLocalEnds : ¬ Vaa55df56.Ref.TotClLocalEnds (thr A) :=
  fun h => not_totEnds (h isLocal valid)

end SSA.FittingEnds.Counter

namespace SSA.FittingEnds

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg
open SSA.Ref (scTotCl CRuleD16)
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

/-- The counterexample even satisfies the full semantic total premise for
fork-first. -/
theorem Counter.typed :
    V8360033b.Ref.CJudg.ValidT (scTotCl (thr A))
      (.reg .tot (Counter.exitTy (A := A)) Counter.term Counter.pre Fx.one :
        Vff77e904.Ref.CJudg (thr A) (Vff77e904.SC.Std.eff A)) :=
  ⟨Counter.valid, Counter.effect⟩

/-- The earlier standard soundness still supplies unrestricted ends for *derivable*
total typings, even without locality. The semantic law theorem quantifies more widely. -/
theorem Standard.ends_of_derivation {R : Bool → CRuleD16 → Prop}
    (hU : ∀ b, R b .fixUnif → (poolEqRuns A).Unif)
    {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l : SSA.Std.sigD16.LTy}
    {L : LTyR (thr A).parts Γ l} {r : CTm (thr A) Γ ξ l .reg} {P : CAssn (thr A) Γ}
    {ε : (Vff77e904.SC.Std.eff A).E Γ}
    (h : Va743ddf4.Ref.CDerOn (specs A).lift (Vff77e904.SC.Std.eff A) (ax A) R
      (.reg .tot L r P ε)) : Vaa55df56.Ref.CTotEnds r P :=
  Vaa55df56.SC.CValidRegT.totEnds (Va743ddf4.SC.Std.CDerOn.sound_std hU h).1

/-- No result contract or effect makes this a derivable total typing under the same uniformity premise. -/
theorem Counter.not_derived {R : Bool → CRuleD16 → Prop}
    (hU : ∀ b, R b .fixUnif → (poolEqRuns A).Unif)
    (L : LTyR (thr A).parts Counter.Γ (.arr .unit)) (ε : (Vff77e904.SC.Std.eff A).E Counter.Γ) :
    ¬ Va743ddf4.Ref.CDerOn (specs A).lift (Vff77e904.SC.Std.eff A) (ax A) R
        (.reg .tot L Counter.term Counter.pre ε) :=
  fun h => Counter.not_totEnds (Standard.ends_of_derivation hU h)

end SSA.FittingEnds
