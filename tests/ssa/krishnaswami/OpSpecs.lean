module

import Silmaril.SSA.KrishnaswamiOpSpecs.Thms

/-!
Public clients of Neel Krishnaswami's operation specifications and run
refinement in *ssa-v2*. See `docs/ssa/ssa-v2/krishnaswami-op-specs.md`.
-/

namespace SSA.Specified.Ref

open Nom SepAlg Designated.Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig}
  {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type} [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {G : Specs I}

example (A : Designated.Ref.Safety.Moded T G) (m : Mode) :
    ((Safety.Moded.liftEquiv T G A).rel m).toSafeRel = (A.rel m).toSafeRel := rfl

example (A : Safety.Moded T G.lift) :
    Safety.Moded.liftEquiv T G ((Safety.Moded.liftEquiv T G).symm A) = A :=
  (Safety.Moded.liftEquiv T G).apply_symm_apply A

example (h : (G.lift (T := T)).FlipEmp) : G.FlipEmp T :=
  (OpSpecs.flipEmp_lift_iff G T).1 h

-- A nontrivial exchange at a lift can weaken the frame to a result-dependent rest.
example {Γ : Ctx S} {f : S.EOp} (s : Spec I f)
    (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ s.G)
    (F : CAssn T Γ) (F' : CAssn T (S.etrg f :: Γ)) (h : F.wk.Entails F') :
    OpSpec.Exch (s.liftAnn (T := T)) v e F F' :=
  (s.lift_exch_iff _ v e F F').2 h

-- Both versions of the operation rule remain visible.
#check Designated.Ref.CDerOn.op
#check CDerOn.op
#check CDerOn.opL
#check CDerOn.opFreshL
#check CDerOn.congOpL
#check CDerOn.congOpFreshL
#check CDerOn.soundRuns
#check SSA.Specified.RAV.run_tripleTotal_er_stage

end SSA.Specified.Ref

namespace SSA.Designated.SC.Std

open SSA.Designated.Ref
open SSA.Std (sigD16)
open scoped Pointwise ProdAlg

variable {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
  {L : LTyR (thr ℕ).parts Γ k} {r s t : CTm (thr ℕ) Γ ξ k .reg}
  {P : CAssn (thr ℕ) Γ}

-- Compose semantic choice refinements via the run order.
example (h : CEqReg (poolEqR ℕ) L (CTm.choice r s) s P)
    (h' : CEqReg (poolEqR ℕ) L (CTm.choice s t) t P) :
    CEqReg (poolEqR ℕ) L (CTm.choice r t) t P := by
  obtain ⟨hr, _, hrs⟩ := ceqReg_poolEqR_le_iff.mp h
  obtain ⟨_, ht, hst⟩ := ceqReg_poolEqR_le_iff.mp h'
  exact ceqReg_poolEqR_le_iff.mpr ⟨hr, ht, hrs.trans hst⟩

-- Individual actions cannot block, yet a typed program can deadlock.
example (a : (model ℕ).sig.Act) (w : Heap ℕ) :
    (model ℕ).Mt.step a w ≠ some ∅ := mt_not_blocked a w

example : ¬ CUnitReg .nb (dlProg (𝔸 := ℕ)) (Designated.Ref.obsA (thr ℕ) [] ⊤ ∅) :=
  (SSA.Specified.SC.Std.n3 (𝔸 := ℕ)).2.1

#check SSA.Pool.EquivR.acquire_release
#check SSA.Pool.EquivR.newlock_destroy
#check SSA.Specified.SC.Std.prog2_der
#check SSA.Specified.SC.Std.n3

end SSA.Designated.SC.Std
