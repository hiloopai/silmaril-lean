module

public import Silmaril.SSA.RAInductiveOrder.Defs
public import Silmaril.SSA.KrishnaswamiDetRuns.Compatibility.Thms
import Silmaril.Proofs.SSA.RAInductiveOrder.Invariant

/-!
# Release–acquire typing with inductive SC run effects

Independent results for Neel Krishnaswami's *ssa-v2* at
`4b3f8f5b7262073b5b7288ca9a6c4dc4423496b1`.
See `docs/ssa/ssa-v2/comparisons/ra-inductive-order.md`.
-/

public section

namespace SSA.RAInductiveOrder

open Designated Designated.Ref Designated.SC Designated.SC.Std
open Nom SepAlg RunEffects.Judgment
open scoped ProdAlg

variable {A Mem : Type} [DecidableEq A] [Infinite A] [NomSepAlg A Mem]
  (R : RAV.Over (model A).Mt Mem) {K : Bool → SSA.Ref.CRuleD16 → Prop}
  {j : CJudg (thr A) (eff A)}

/-- On the standard heap, both run-effect interpretations give the same
native judgment, including at arbitrary semantic premises. -/
theorem native_iff_single : Native R j ↔
    j.SemInOrder (Specified.Ref.raSafety R specs_valid) (fun _ => poolEqRuns A) :=
  V4b3f8f5b.Ref.CJudg.SemInOrder.iff_single RunEffects.DetSeq.standard RunEffects.DetLoop.standard

/-- All rules may be enabled. Safety of both endpoints is additional to the
conclusion of the native soundness theorem for equations. -/
theorem standard (d : RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) K j) :
    Native R j ∧ j.RSafe R :=
  ⟨V4b3f8f5b.Ref.CJudg.SemInOrder.of_single (RAStandardOrder.standard R d), RAStandardOrder.rsafe R d⟩

/-- Semantic premises suffice for all standard typing steps. At an invariant
step check first-segment restoration on the combined input in either mode. -/
theorem typing_step {c : SSA.Ref.CRuleD16} {Ax : CAx (thr A)}
    (st : RunOrder.Ref.CStep (specs A).lift (eff A) Ax (Native R) c j)
    (ty : j.IsTy) (test : c = .roInv → RestoresInput j) : Native R j :=
  (native_iff_single R).2 (Proofs.step_single R (st.mono (fun _ h => (native_iff_single R).1 h)) ty test)

open RunEffects.TotalInvariant

variable {U : Type} [NomSepAlg ℕ U] (O : RAV.Over (model ℕ).Mt U)

/-- The native invariant premise of the inductive soundness theorem fails
separately at each mode. -/
theorem not_roInvAtR (μ : Mode) :
    ¬ V4b3f8f5b.Ref.SafeRel.RoInvAtR ((Specified.Ref.raSafety (T := T) O specs_valid).rel μ).toSafeRel μ :=
  fun law => RAStandardOrder.not_roInvAtR O μ
    (fun v e ro lf φ => law v (V4b3f8f5b.SC.CEffRegR.of_single e) ro lf φ)

/-- At either mode the unguarded rule has a true native premise and a
false conclusion, witnessed by Krishnaswami's fork/join (G1). -/
theorem bad_step (μ : Mode) :
    let a := CJudg.reg (𝓔 := eff ℕ) μ target parallel start (Fx.one.both Fx.one)
    RunOrder.Ref.CStep (specs ℕ).lift (eff ℕ) (ax ℕ) (Native O) .roInv a ∧ ¬ Native O a :=
  let bad := Proofs.bad_single O μ
  ⟨bad.1.mono (fun _ h => (native_iff_single O).2 h), fun h => bad.2 ((native_iff_single O).1 h)⟩

/-- If permissions depend only on the flag and rule, this is the exact
test for soundness of all enabled typing steps on arbitrary native premises.
Typings carry flag false. -/
theorem typing_steps_iff (allowed : Bool → SSA.Ref.CRuleD16 → Prop) :
    (∀ c (a : CJudg T (eff ℕ)), allowed false c → a.IsTy →
      RunOrder.Ref.CStep (specs ℕ).lift (eff ℕ) (ax ℕ) (Native O) c a → Native O a) ↔
      ¬ allowed false .roInv :=
  ⟨fun h ok => (bad_step O .part).2 (h .roInv _ ok trivial (bad_step O .part).1),
    fun no _ _ ok ty st => typing_step O st ty (fun e => (no (e ▸ ok)).elim)⟩

end SSA.RAInductiveOrder
