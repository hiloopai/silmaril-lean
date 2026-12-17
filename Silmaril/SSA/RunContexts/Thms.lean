module

public import Silmaril.SSA.RunContexts.Defs
public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValidSafe.Thms
public import Silmaril.SSA.RunCong.EqSemRunsRules.Thms
import Silmaril.Proofs.SSA.RunContexts.Retype

/-! Contextual consequences of Neel Krishnaswami's SC run order. -/

public section
namespace SSA.RunContexts

open Nom SepAlg Pool
open scoped ProdAlg

universe u

variable {A W F : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S H : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [∀ k, Nominal A (H.Arg k)] [∀ k, Nominal A (H.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {ty : HoleTy A W F H}
  {s : Finset A} {r r' r'' : Fill A S F H}
  {X : Type u} [Nominal A X] {Φ : Fill A S F H → Tree (thrSigF A F S).R X}
  {Q Q' : Finset A → Set (X × Part A W F)} {Sp Sp' : Finset A → Set (Part A W F)}
  {D : Finset A} {p : Part A W F} {h f w : W}

/-- Threadwise filling typings suffice when the declared hole posts grow. -/
theorem hasRuns (a : Fill.HasRev M sem ty s r) (grow : ∀ k γ, Monotone (ty.post k γ)) :
    Fill.HasRuns M sem ty s r :=
  ⟨a.1, fun k γ D p hd hg hp m =>
    (a.2 k γ D p hd hg hp m).validRuns (fun _ _ h => grow k γ h) (fun _ _ _ => subset_rfl)⟩

/-- Retype each old program at any growing upper bounds for its posts.
The holes and the program are unchanged. Intermediate consequences may have
nongrowing posts. -/
theorem retype (ctx : HoledRev M sem ty Φ Q Sp D p)
    (hQ : Q ≤ Q') (hS : Sp ≤ Sp') (mQ : Monotone Q') (mS : Monotone Sp') :
    HoledRuns M sem ty Φ Q' Sp' D p :=
  Proofs.retype ctx hQ hS mQ mS

/-- Every old closing test occurs in the run grammar, even when its last
return post does not grow with the known names. -/
theorem closing (ctx : HoledRev M sem ty Φ Q (fun _ => ∅) D p) :
    HoledRuns M sem ty Φ (fun _ => Set.univ) (fun _ => ∅) D p :=
  retype ctx (fun _ => Set.subset_univ _) le_rfl monotone_const monotone_const

theorem CtxLe.trans (a : CtxLe M sem ty s r r') (b : CtxLe M sem ty s r' r'') :
    CtxLe M sem ty s r r'' :=
  Proofs.trans a b

/-- A single test, including every compatible frame, of the mutual refinement. -/
theorem CtxEq.outPlus (e : CtxEq M sem ty s r r')
    (ctx : HoledRuns M sem ty Φ Q (fun _ => ∅) D (h, emp)) (hd : s ⊆ D) (j : Join h f w) :
    M.withSched.outPlus (run (St.init (Φ r).forget)) w =
      M.withSched.outPlus (run (St.init (Φ r').forget)) w :=
  (e.1.test ctx hd j).antisymm (e.2.test ctx hd j)

/-- The historical relation additionally requires the two threadwise typings. -/
theorem CtxLe.threadwise (e : CtxLe M sem ty s r r')
    (a : Fill.HasRev M sem ty s r) (b : Fill.HasRev M sem ty s r') : Fill.CtxLeR M sem ty s r r' :=
  ⟨a, b, fun _ _ _ _ _ _ _ _ ctx hd _ _ j => e.test (closing ctx) hd j⟩

theorem CtxEq.threadwise (e : CtxEq M sem ty s r r')
    (a : Fill.HasRev M sem ty s r) (b : Fill.HasRev M sem ty s r') : Fill.CtxEqR M sem ty s r r' :=
  ⟨a, b, fun _ _ _ _ _ _ _ _ ctx hd _ _ j => e.outPlus (closing ctx) hd j⟩

section Substitution

variable (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (he : M.Equivariant) (hi : M.NoInvent)
  (hf : ∀ (π : FinPerm A) (R : F) (p : Part A W F), p ∈ sem R → π • p ∈ sem (π • R))

include hw hm he hi hf

/-- Ordinary outcomes transfer, even if a base action can block. -/
theorem out (a : Fill.HasRuns M sem ty s r) (b : Fill.HasRuns M sem ty s r')
    (le : Fill.LeR M sem ty s r r')
    (ctx : HoledRuns M sem ty Φ Q (fun _ => ∅) D (h, emp)) (hd : s ⊆ D) (j : Join h f w) :
    OutLe (M.withSched.out (run (St.init (Φ r).forget)) w)
      (M.withSched.out (run (St.init (Φ r').forget)) w) :=
  LeRet.out_closed_runs he hi (ctx.leR_runs hw hm he hi hf a b le hd) j

/-- Without I0 the only remaining test for contextual inclusion is transfer
of possible scheduler blocking in each closing program. -/
theorem ctxLe_iff (a : Fill.HasRuns M sem ty s r) (b : Fill.HasRuns M sem ty s r')
    (le : Fill.LeR M sem ty s r r') :
    CtxLe M sem ty s r r' ↔
      ∀ {Y : Type u} [Nominal A Y] {Ψ : Fill A S F H → Tree (thrSigF A F S).R Y}
        {R : Finset A → Set (Y × Part A W F)} {K : Finset A} {x y z : W},
        HoledRuns M sem ty Ψ R (fun _ => ∅) K (x, emp) → s ⊆ K → Join x y z →
        M.withSched.Blocked (run (St.init (Ψ r).forget)) z →
        M.withSched.Blocked (run (St.init (Ψ r').forget)) z :=
  ⟨fun e => fun c k j => (out hw hm he hi hf a b le c k j).outPlus_iff.mp (e.test c k j),
    fun g => ⟨a, b, fun c k j => (out hw hm he hi hf a b le c k j).outPlus_iff.mpr (g c k j)⟩⟩

/-- Reflexivity on typed fillings needs no exclusion of blocked base actions. -/
theorem CtxLe.refl (a : Fill.HasRuns M sem ty s r) : CtxLe M sem ty s r r :=
  (ctxLe_iff hw hm he hi hf a a (fun k γ D p hd hg hp m =>
    LeR.refl ((a.2 k γ D p hd hg hp m).conseq (fun _ => Set.subset_univ _) (fun _ => subset_rfl)))).2
      (fun _ _ _ h => h)

/-- P4 followed by P6, for pointwise refinement at the declared types. -/
theorem ctxLe (h0 : ∀ a w, M.step a w ≠ some ∅)
    (a : Fill.HasRuns M sem ty s r) (b : Fill.HasRuns M sem ty s r')
    (le : Fill.LeR M sem ty s r r') : CtxLe M sem ty s r r' :=
  ⟨a, b, fun ctx hd j => LeRet.outPlus_closed_runs he hi h0 (ctx.leR_runs hw hm he hi hf a b le hd) j⟩

theorem ctxEq (h0 : ∀ a w, M.step a w ≠ some ∅)
    (a : Fill.HasRuns M sem ty s r) (b : Fill.HasRuns M sem ty s r')
    (e : Fill.EquivR M sem ty s r r') : CtxEq M sem ty s r r' :=
  ⟨ctxLe hw hm he hi hf h0 a b (fun k γ D p hd hg hp m => (e k γ D p hd hg hp m).1),
    ctxLe hw hm he hi hf h0 b a (fun k γ D p hd hg hp m => (e k γ D p hd hg hp m).2)⟩

end Substitution
end SSA.RunContexts

namespace SSA.RunContexts

open SSA.Designated SSA.Designated.SC SSA.Designated.Ref Nom SepAlg
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
  {P : CAssn T Γ}
  (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 A W)
  (hl : ∀ a, I.mach.LocalAct a) (h0 : ∀ a w, I.mach.step a w ≠ some ∅)

include he hi hw hl h0

/-- At a region hole, the refinement transports the upper typing to the lower region. -/
theorem regionLe (le : RunEffects.RegLe r r' P) (v : (scRuns T).ValidReg L r' P) :
    CtxLe I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  ctxLe hw (Model.mt_persAct hl hw) (Model.mt_equivariant he) (Model.mt_noInvent hi hw)
    T.sem_smul (Model.mt_not_blocked h0) (SafeRel.ValidReg.sub_le (scRuns_sub_leRet hw) le v).has_runs
    v.has_runs le.leR_runs

/-- Krishnaswami's semantic equation on runs yields contextual equality. -/
theorem regionEq (e : CEqRegRuns (EqSemRuns.pool T he hi hw hl) L r r' P) :
    CtxEq I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  let eq : PoolRelRuns.Reg L r r' P := e
  ⟨regionLe he hi hw hl h0 eq.le eq.symm.valid, regionLe he hi hw hl h0 eq.symm.le eq.valid⟩

end SSA.RunContexts
