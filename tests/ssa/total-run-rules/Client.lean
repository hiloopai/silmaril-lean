module

import Silmaril.SSA.TotalRunRules.Thms
import Silmaril.SSA.RunEffectOrder.Thms
import Silmaril.SSA.KrishnaswamiDetRuns.Compatibility.Thms

/-! Exercise (P3) and (P4) on Neel Krishnaswami's fork/join example (G1). -/

namespace SSA.TotalRunRules.Example

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg
open RunEffects.TotalInvariant
open scoped ProdAlg

local instance : SepAlg (LPart ℕ (Heap ℕ) T.Fml) := NomSepAlg.toSepAlg ℕ

-- Full uniformity in a *derivation* can use the earlier proof by erasure.
-- This does not give the full model law on arbitrary semantic premises.
example {R : Bool → SSA.Ref.CRuleD16 → Prop} {j : CJudg T (eff ℕ)}
    (d : DerOn (specs ℕ).lift (eff ℕ) (ax ℕ) R j) :
    V4b3f8f5b.Ref.CJudg.SemOrder (fun _ => poolEqRuns ℕ) j :=
  V4b3f8f5b.Ref.CJudg.SemOrder.of_single (RunEffects.Judgment.standard_semOrder d.erase)

-- Construct a restricted derivation using total typing, forgetting and
-- partial read-only strengthening. No model law for full uniformity is needed.
private abbrev Rules (_ : Bool) (c : SSA.Ref.CRuleD16) := c ≠ .fixUnif

private theorem strengthened (Q : CAssn T (.unit :: Γ)) :
    let L : LTyR T.parts Γ K := .arr .unit Q Fx.one
    let i := CJudg.reg (𝓔 := eff ℕ) .part (((L.and inv).star .emp).seq Fx.one)
      done (((Q.subst .unit).and inv).star .emp) (Fx.one.both Fx.one)
    DerOn (specs ℕ).lift (eff ℕ) (ax ℕ) Rules i ∧
      V4b3f8f5b.Ref.CJudg.SemOrder (fun _ => poolEqRuns ℕ) i := by
  intro L i
  have tot : DerOn (specs ℕ).lift (eff ℕ) (ax ℕ) Rules (.reg .tot L done (Q.subst .unit) Fx.one) :=
    DerOn.step (c := .app) (by simp [Rules]) (by simp [PartialInv])
      (.app .tot (DerOn.step (c := .stoup) (by simp [Rules]) (by simp [PartialInv]) (.stoup .tot))
        .unit (Fx.le_refl _))
  have part := DerOn.step (c := .forgetReg) (by simp [Rules]) (by simp [PartialInv]) (.forgetReg tot)
  have d := DerOn.roInv (by simp [Rules]) part trivial inv .emp independent Fx.one
  exact ⟨d, d.standard (fun _ no => (no rfl).elim)⟩

-- For the parallel program, apply the rule directly to true premises.
-- The initial assertion is inhabited and the stronger *total* post fails.
private theorem framed :
    V4b3f8f5b.Ref.CJudg.SemOrder (fun _ => poolEqRuns ℕ)
      (CJudg.reg (𝓔 := eff ℕ) .part target parallel start (Fx.one.both Fx.one)) := by
  have p : V4b3f8f5b.Ref.CJudg.SemOrder (fun _ => poolEqRuns ℕ)
      (CJudg.reg (𝓔 := eff ℕ) .part post parallel pre Fx.one) :=
    ⟨(RunEffects.Reserved.Reg.toPart receiver).1, V4b3f8f5b.SC.CEffRegR.of_single counterexample.2.1⟩
  exact standardStep (c := .roInv) (fun _ => rfl) (by simp)
    (.roInv .part p trivial inv .emp (fun _ => independent) Fx.one)

example (l : ℕ) : (RunEffects.TotalInvariant.cell l 0, Obs.obs ⊤ ∅) ∈ start.sat (.unit, l) := admits l

example : ¬ CValidRegT target parallel start := not_total

private theorem progress : RunEffects.Judgment.NoAutonomousDivergence parallel start := by
  intro γ q hq
  obtain ⟨q₀, f, hp, rfl, hj⟩ := hq
  rw [join_func hj (join_emp q₀)]
  exact of_total receiver.1 γ q₀ hp.1

-- Use (P3) at precisely that stronger post. There is no total typing
-- of the upper branch at this post, and no separate premise on the lower branch.
example {u : CTm T Γ (Comp.all Γ) K .reg}
    (eq : PoolRelRuns.Reg target (CTm.choice u parallel) parallel start) :
    PoolRelRuns.Reg target u parallel start :=
  detReg SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16
    not_blocked framed.2 ⟨trivial, trivial⟩ (regQuiet progress) eq

-- When the endpoints are valid, the same nonlocal prefix may be discarded.
example {l : SSA.Std.sigD16.LTy} {L : LTyR T.parts Γ l} {u : CTm T Γ (Comp.all Γ) l .reg}
    (v : (scRuns T).ValidReg L (.slet (.lam u.wk) parallel) start)
    (v' : (scRuns T).ValidReg L u start) :
    PoolRelRuns.Reg L (.slet (.lam u.wk) parallel) u start :=
  discardReg SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16
    framed.2 ⟨trivial, trivial⟩ (regQuiet progress) v v'

end SSA.TotalRunRules.Example
