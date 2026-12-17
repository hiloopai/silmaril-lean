module

public import Silmaril.SSA.KrishnaswamiClosedRuns.Conc.EqPoolHolesRuns.Thms
public import Silmaril.SSA.KrishnaswamiDetRuns.Compatibility.Thms
public import Silmaril.SSA.RunEffectOrder.Thms
public import Silmaril.SSA.StandardClosedRuns.Framing.Thms

/-!
# Closed SC observations for every derived standard equation

Silmaril corollaries of Neel Krishnaswami's *ssa-v2*, refinement §4.15
and (T3) at `990f4482dfe327f5a27021e26ae4f34469b577f9`.
Use the published derivation rules at either flag. No enabled-rule
conditions or threadwise typings of the closing program are required.
-/

public section

namespace SSA.StandardClosedRuns

open Nom SepAlg Designated Designated.Ref Designated.SC Designated.SC.Std
open RunEffects.Judgment
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

section Labels

variable {W : Type} [NomSepAlg A W] {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyR T.parts Γ l}
  {t u : CTm T Γ ξ l (.lab k)} {K : LTyR T.parts Γ k}

/-- Each call supplies its own input value. Both projections of the pool equation
use the same environment, value, knowledge and part. -/
theorem labelEquiv (e : PoolRelRuns.Lab L t u K) :
    Pool.Fill.EquivR I.Mt T.sem (Label.ty L K) ∅ (Label.fill t) (Label.fill u) :=
  fun i a D p s g h m => ⟨(Label.le_iff.mpr e.le) i a D p s g h m,
    (Label.le_iff.mpr e.symm.le) i a D p s g h m⟩

/-- Label counterpart of Krishnaswami's contextual adequacy for region equations. -/
theorem labelEq (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 A W)
    (h0 : ∀ a w, I.mach.step a w ≠ some ∅) (hl : ∀ a, I.mach.LocalAct a)
    (e : CEqLabRuns (EqSemRuns.pool T he hi hw hl) L t u K) :
    V4b3f8f5b.SC.Pool.Fill.CtxEqRuns I.Mt T.sem (Label.ty L K) ∅ (Label.fill t) (Label.fill u) :=
  V4b3f8f5b.SC.Pool.Fill.ctxEqR_runs hw (Model.mt_persAct hl hw) (Model.mt_equivariant he)
    (Model.mt_noInvent hi hw) (Model.mt_not_blocked h0) T.sem_smul
    (Label.valid_iff.mpr e.left) (Label.valid_iff.mpr e.right) (labelEquiv e)

end Labels

variable {R : Bool → SSA.Ref.CRuleD16 → Prop} {b : Bool}

/-- Standard derivations have the revised meaning with inductive determinacy.
Only the forward inclusion of the historical meaning is needed. -/
theorem semOrder {j : CJudg (thr A) (eff A)}
    (d : RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) R j) :
    V4b3f8f5b.Ref.CJudg.SemOrder (fun _ => poolEqRuns A) j :=
  V4b3f8f5b.Ref.CJudg.SemOrder.of_single (RunEffects.Judgment.standard_semOrder d)

/-- The stronger total invariance premise still fails at natural-number names. -/
theorem not_total_roInv : ¬ V4b3f8f5b.Ref.SafeRel.RoInvAtR (scTot (thr ℕ)) .tot :=
  fun h => RunEffects.TotalInvariant.not_roInvAtR
    (fun v e ro free φ => h v (V4b3f8f5b.SC.CEffRegR.of_single e) ro free φ)

variable {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l k : SSA.Std.sigD16.LTy}
  {L : LTyR (thr A).parts Γ l}

/-- (T3) for any derivation of a standard region equation, including the outer flag. -/
theorem region {r u : CTm (thr A) Γ ξ l .reg} {P : CAssn (thr A) Γ}
    (d : RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) R (.eqReg b L r u P)) :
    V4b3f8f5b.SC.Pool.Fill.CtxEqRuns (model A).Mt (thr A).sem (regTy L P) ∅ (regFill r) (regFill u) :=
  V4b3f8f5b.SC.CEqRegRuns.ctxEqRuns SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1
    not_blocked SSA.Std.localActD16 (semOrder d)

/-- (T3) at a standard label hole. The input stoup may differ from the output stoup. -/
theorem label {t u : CTm (thr A) Γ ξ l (.lab k)} {K : LTyR (thr A).parts Γ k}
    (d : RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) R (.eqLab b L t u K)) :
    V4b3f8f5b.SC.Pool.Fill.CtxEqRuns (model A).Mt (thr A).sem (Label.ty L K) ∅
      (Label.fill t) (Label.fill u) :=
  labelEq SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 not_blocked SSA.Std.localActD16 (semOrder d)

/-- Allocate seven, read it, free the cell and exit. No invariant premise is needed. -/
theorem prog3_context :
    V4b3f8f5b.SC.Pool.Fill.CtxEqRuns (model A).Mt (thr A).sem
      (regTy lty7 (Designated.Ref.obsA (thr A) [] ⊤ ∅)) ∅ (regFill prog3) (regFill exit7) :=
  region (RunOrder.SC.Std.prog3_eq false)

/-- Apply a contextual equation at the standard heap. The name set can omit
the frame, the owned heap and the support of the fillings. -/
theorem observe {H : ActSig} [∀ k, Nominal A (H.Arg k)] [∀ k, Nominal A (H.Ret k)]
    {ty : Pool.HoleTy A (Heap A) (thr A).Fml H} {s : Finset A}
    {r u : Pool.Fill A (model A).sig (thr A).Fml H}
    (e : V4b3f8f5b.SC.Pool.Fill.CtxEqRuns (model A).Mt (thr A).sem ty s r u)
    {X : Type} [Nominal A X] {Φ : Pool.Fill A (model A).sig (thr A).Fml H → (thr A).Tr X}
    {Q : Finset A → Set (X × Part A (Heap A) (thr A).Fml)} {D : Finset A} {h f w : Heap A}
    (test : V4b3f8f5b.SC.Pool.HoledRuns (model A).Mt (thr A).sem ty Φ Q (fun _ => ∅) D (h, emp))
    (frame : Join h f w) :
    Agreement (model A).Mt.withSched (run (St.init (Φ r).forget)) (run (St.init (Φ u).forget)) w :=
  e.agreement Heap.w1 (Model.mt_persAct SSA.Std.localActD16 Heap.w1) mt_equivariant mt_noInvent
    (thr A).sem_smul test frame

end SSA.StandardClosedRuns
