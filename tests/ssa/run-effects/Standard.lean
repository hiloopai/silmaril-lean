module

import Silmaril.SSA.RunEffectSound.Thms
import Silmaril.SSA.RunEffects.Return.Defs
import Silmaril.SSA.KrishnaswamiDesignations.Std.Example.Thms

/-! Immediate join and semantic effect transfer for derivations of Neel Krishnaswami's
concurrent judgment syntax and the standard SC interpretation. -/

namespace SSA.RunEffects.Judgment.StandardClient

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg
open scoped ProdAlg

noncomputable section

private abbrev T := thr ℕ
private abbrev k : SSA.Std.sigD16.LTy := .arr .unit
private abbrev Der := RunOrder.Ref.CDer (specs ℕ).lift (eff ℕ) (ax ℕ)

variable {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ}

private abbrev ret : CTm T Γ ξ k .reg := .app .stoup .unit
private abbrev viaPair : CTm T Γ ξ k .reg := .app (.fst (.pair .stoup .stoup)) .unit

/-- Restore a lost effect by a flag-false
label equation, congruence of application and the actual transfer rule. -/
private theorem restored (P : CAssn T (.unit :: Γ)) :
    Der (.reg .part (.arr .unit P Fx.one) (viaPair (ξ := ξ)) (P.subst .unit) Fx.one) := by
  let L := LTyR.arr .unit P Fx.one
  have h : Der (.lab .part L (CTm.stoup (ξ := ξ)) L) := .stoup .part
  have p : Der (.lab .part L (CTm.fst (CTm.pair .stoup .stoup) (ξ := ξ)) L) :=
    .fst .part (.pair .part h h)
  have weak : Der (.reg .part L (viaPair (ξ := ξ)) (P.subst .unit) Fx.none) :=
    .app .part p .unit (Fx.le_none _)
  have eq : Der (.eqReg false L (viaPair (ξ := ξ)) ret (P.subst .unit)) :=
    .congApp (.andBeta1 p h) .unit
  exact .eqEffectReg .part weak eq
    (.app .part h .unit (Fx.le_refl _))

private def U : FmlIn T [] := (BodyIn.emp).fml 0
private def pre : CAssn T [] := U.assn.star .emp
private def out : LTyR T.parts [] k := .arr .unit .top Fx.one

private theorem child : Der (.reg .part (.arr .unit ((obsAny T [.unit]).star U.wk.assn) Fx.one)
    (ret (ξ := .nil)) (((Designated.Ref.obsA T [] U.lv ∅).star U.assn).and pre.ceil) Fx.one) := by
  refine .conseq .part
    (.app .part (.stoup .part) .unit (Fx.le_refl _)) ?_
  rintro γ q ⟨⟨u,f,hu,hf,hj⟩,_⟩
  exact ⟨u,f,⟨hu.1,by rw [hu.2]; intro bad; cases bad⟩,hf,hj⟩

local instance : SepAlg (Part ℕ (Heap ℕ) T.Fml) := NomSepAlg.toSepAlg ℕ
local instance : SepAlg (LPart ℕ (Heap ℕ) T.Fml) := NomSepAlg.toSepAlg ℕ

-- The empty owned state satisfies the input and has a fitting start.
private theorem initial : (emp : LPart ℕ (Heap ℕ) T.Fml) ∈ pre.sat .unit :=
  ⟨emp,emp,⟨SSA.Std.Body.mem_sem_emp.mpr rfl,rfl⟩,rfl,join_emp _⟩

example (c : T.Tr ((model ℕ).lab k)) : Reserved.Admits T.sem c emp := by
  refine ⟨{0}, emp, 0, ⟨FMap.empty,FMap.empty⟩, none,
    Pool.start_still (by simp [supp_emp]) (by simp) (by simp [supp_emp]), ?_⟩
  exact ⟨_, Pool.fitsAt_closed (w := emp) (join_emp emp)⟩

private theorem pureRet (P : CAssn T Γ) :
    Der (.reg .part (.arr .unit .top Fx.one) (ret (ξ := ξ)) P Fx.one) :=
  .conseq .part
    (.app .part (.stoup .part) .unit (Fx.le_refl _))
    (fun _ _ _ => trivial)

private def par : CTm T [] .nil k .reg := .fork U U ret (.join (.var .z) ret.wk)
private def serial : CTm T [] .nil k .reg := .slet (.lam ret.wk) ret
private def parFx := Fx.nbOnly.both (Fx.one.both (Fx.none.both Fx.one))

private theorem parallel : Der (.reg .part out par pre parFx) := by
  refine .fork (ε := Fx.none.both Fx.one) (Assn.isPure_ceil pre)
    (Assn.entails_ceil pre) (fun _ _ => thr_precise _) child ?_
  exact .join (𝓔 := eff ℕ) (ε := Fx.one) (pureRet _)

private theorem sequential : Der (.reg .part out serial pre Fx.one) :=
  .sletReg (M := out) .part (.lam (𝓔 := eff ℕ) (ε := Fx.one) .part (pureRet .top)) (pureRet pre)

private theorem equation : Der (.eqReg true out par serial pre) :=
  .law (.forkJoin U U ret ret) (fun _ d => d) parallel sequential

-- There is a fitting input, but the tag supplied by the primitive join rule
-- omits even nonblocking. Use the stronger tag from the serial derivation.
example : (emp : LPart ℕ (Heap ℕ) T.Fml) ∈ pre.sat .unit ∧
    ¬ parFx.nb ∧ Reserved.Reg .part out par pre Fx.one :=
  ⟨initial, fun bad => bad.2.2.1, (standard_reg_iff equation.toOn out Fx.one).mpr (standard_all sequential)⟩

example : Reserved.Reg .part out (viaPair (ξ := .nil)) (Assn.top.subst .unit) Fx.one :=
  standard_all (restored .top)

-- Apply the derived thread equation inside any run-typed context,
-- including loops and forks. No separate safety premise on either fill.
example {Φ : Pool.Fill ℕ (model ℕ).sig T.Fml (regHoles (model ℕ) [] k) → T.Tr ((model ℕ).lab k)}
    {D : Finset ℕ} {q : LPart ℕ (Heap ℕ) T.Fml}
    (h : Pool.HoledRuns (model ℕ).Mt T.sem (regTy out pre) Φ (fun _ => Set.univ) (fun _ => ∅) D q.1)
    (π : Pred) :
    Reserved.EffAtR π out D (Φ (regFill par)) q ↔ Reserved.EffAtR π out D (Φ (regFill serial)) q :=
  context_iff SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16
    (standard_all equation) h out π

end
end SSA.RunEffects.Judgment.StandardClient
