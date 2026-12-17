module

import Silmaril.SSA.RunEffectRules.Thms
import Silmaril.SSA.KrishnaswamiDesignations.Std.Example.Thms

/-! Fork, detach, immediate join and invariant clients of Neel Krishnaswami's
concurrent judgment syntax and the standard SC interpretation. -/

namespace SSA.RunEffects.Judgment.Client

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg
open scoped ProdAlg

noncomputable section

private abbrev T := thr ℕ
private abbrev k : SSA.Std.sigD16.LTy := .arr .unit
private abbrev Ax : CAx T := fun _ _ _ _ => False

private abbrev R (_ : Bool) (c : SSA.Ref.CRuleD16) : Prop :=
  ∀ a : CJudg T (eff ℕ), Guard c a
private abbrev Der := CDerOn (specs ℕ) (eff ℕ) Ax R

private theorem valid {a : CJudg T (eff ℕ)} (d : Der a) : Meaning a :=
  sound SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 not_blocked
    specs_valid (eff_actValid ℕ) (fun _ a ok _ => ok a) d

variable {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ}

private abbrev ret : CTm T Γ ξ k .reg := .app .stoup .unit
private abbrev viaPair : CTm T Γ ξ k .reg := .app (.fst (.pair .stoup .stoup)) .unit

/-- Restore a lost effect below a thread constructor by a flag-false
label equation, congruence of application and the actual transfer rule. -/
private theorem restored (P : CAssn T (.unit :: Γ)) :
    Der (.reg .part (.arr .unit P Fx.one) (viaPair (ξ := ξ)) (P.subst .unit) Fx.one) := by
  let L := LTyR.arr .unit P Fx.one
  have h : Der (.lab .part L (CTm.stoup (ξ := ξ)) L) := .stoup (fun _ => trivial) .part
  have p : Der (.lab .part L (CTm.fst (CTm.pair .stoup .stoup) (ξ := ξ)) L) :=
    .fst (fun _ => trivial) .part (.pair (fun _ => trivial) .part h h)
  have weak : Der (.reg .part L (viaPair (ξ := ξ)) (P.subst .unit) Fx.none) :=
    .app (fun _ => trivial) .part p .unit (Fx.le_none _)
  have eq : Der (.eqReg false L (viaPair (ξ := ξ)) ret (P.subst .unit)) :=
    .congApp (fun _ => trivial) (.andBeta1 (fun _ => trivial) p h) .unit
  exact .eqEffectReg (fun _ => trivial) .part weak eq
    (.app (fun _ => trivial) .part h .unit (Fx.le_refl _))

private def U : FmlIn T [] := (BodyIn.emp).fml 0
private def pre : CAssn T [] := U.assn.star .emp
private def out : LTyR T.parts [] k := .arr .unit .top Fx.one
private def spawn : CTm T [] .nil k .reg :=
  .fork U U ret (.detach (.var .z) viaPair)

private theorem child : Der (.reg .part (.arr .unit ((obsAny T [.unit]).star U.wk.assn) Fx.one)
    (ret (ξ := .nil)) (((Designated.Ref.obsA T [] U.lv ∅).star U.assn).and pre.ceil) Fx.one) := by
  refine .conseq (fun _ => trivial) .part
    (.app (fun _ => trivial) .part (.stoup (fun _ => trivial) .part) .unit (Fx.le_refl _)) ?_
  rintro γ q ⟨⟨u,f,hu,hf,hj⟩,_⟩
  exact ⟨u,f,⟨hu.1,by rw [hu.2]; intro bad; cases bad⟩,hf,hj⟩

private def detachedFx := Fx.nbOnly.both (Fx.one.both (Fx.nbOnly.both Fx.one))

private theorem spawned : Der (.reg .part out spawn pre detachedFx) := by
  refine .fork (fun _ => trivial) (ε := Fx.nbOnly.both Fx.one) (Assn.isPure_ceil pre)
    (Assn.entails_ceil pre) (fun _ _ => thr_precise _) child ?_
  refine .detach (𝓔 := eff ℕ) (fun _ => trivial) .part (Q := U.wk) (ε := Fx.one)
    (fun _ _ h => SSA.Std.Body.mem_sem_emp.mp h) ?_
  exact .conseq (fun _ => trivial) .part (restored .top) (fun _ _ _ => trivial)

example : Reserved.Reg .part out spawn pre detachedFx := valid spawned

local instance : SepAlg (Part ℕ (Heap ℕ) T.Fml) := NomSepAlg.toSepAlg ℕ
local instance : SepAlg (LPart ℕ (Heap ℕ) T.Fml) := NomSepAlg.toSepAlg ℕ

-- The empty owned state satisfies the input and has a fitting start.
private theorem initial : (emp : LPart ℕ (Heap ℕ) T.Fml) ∈ pre.sat .unit :=
  ⟨emp,emp,⟨SSA.Std.Body.mem_sem_emp.mpr rfl,rfl⟩,rfl,join_emp _⟩

example : Pool.HasStart (model ℕ).sig ((model ℕ).lab k) T.sem ∅ emp := by
  apply Reserved.Admits.hasStart (c := spawn.den .unit)
  refine ⟨{0}, emp, 0, ⟨FMap.empty,FMap.empty⟩, none,
    Pool.start_still (by simp [supp_emp]) (by simp) (by simp [supp_emp]), ?_⟩
  exact ⟨_, Pool.fitsAt_closed (w := emp) (join_emp emp)⟩

example : Pool.NbR (model ℕ).Mt T.sem (fun _ => ∅) ∅ (spawn.den .unit) emp := by
  have h : Reserved.Reg .part out spawn pre detachedFx := valid spawned
  exact (h.2 .nb ⟨trivial,trivial,trivial,trivial⟩ .unit emp initial ∅
    (by exact supp_subset (fun _ _ => rfl)) (by change supp (emp : Part ℕ (Heap ℕ) T.Fml) ⊆ ∅; rw [supp_emp])).2

private abbrev LocalDer := CheckedOn (specs ℕ) (eff ℕ) Ax (fun _ _ => True)

private theorem fromDer {a : CJudg T (eff ℕ)} (h : Der a) : LocalDer a :=
  mono (fun _ _ _ => trivial) (checked (fun _ j ok _ => ok j) h)

private theorem localValid {a : CJudg T (eff ℕ)} (h : LocalDer a) : Meaning a :=
  sound_checked SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 not_blocked
    specs_valid (eff_actValid ℕ) h

private theorem pureRet (P : CAssn T Γ) :
    Der (.reg .part (.arr .unit .top Fx.one) (ret (ξ := ξ)) P Fx.one) :=
  .conseq (fun _ => trivial) .part
    (.app (fun _ => trivial) .part (.stoup (fun _ => trivial) .part) .unit (Fx.le_refl _))
    (fun _ _ _ => trivial)

private def par : CTm T [] .nil k .reg := .fork U U ret (.join (.var .z) ret.wk)
private def serial : CTm T [] .nil k .reg := .slet (.lam ret.wk) ret
private def parFx := Fx.nbOnly.both (Fx.one.both (Fx.none.both Fx.one))

private theorem parallel : Der (.reg .part out par pre parFx) := by
  refine .fork (fun _ => trivial) (ε := Fx.none.both Fx.one) (Assn.isPure_ceil pre)
    (Assn.entails_ceil pre) (fun _ _ => thr_precise _) child ?_
  exact .join (𝓔 := eff ℕ) (fun _ => trivial) (ε := Fx.one) (pureRet _)

private theorem sequential : LocalDer (.reg .part out serial pre Fx.one) := by
  have k' : Der (.lab .part out (.lam (ret (ξ := .nil)).wk) out) :=
    .lam (𝓔 := eff ℕ) (ε := Fx.one) (fun _ => trivial) .part (pureRet .top)
  refine .node (c := .sletReg) (X := Der) trivial ?_ (.sletReg .part k' (pureRet pre)) (fun _ => fromDer)
  exact Or.inl trivial

/-- The printed thread law has flag true. Its typed endpoints are
checked separately. The extra check is a tree law with trivial return post. -/
private theorem equation : LocalDer (.eqReg true out par serial pre) := by
  refine .node (c := .law) (X := LocalDer) trivial ?_
    (.law (.forkJoin U U ret ret) (fun _ d => d) (fromDer parallel) sequential) (fun _ d => d)
  right
  intro γ
  unfold par serial
  rw [den_forkJoin, den_seq_wk]
  exact poolLaw_forkJoin_runs SSA.Std.equivariantD16 Heap.w1 _ _ _ _ (CTm.den_childStops ret γ)

example : CDerOn (specs ℕ) (eff ℕ) Ax (fun _ _ => True) (.eqReg true out par serial pre) :=
  erase equation

-- The flag-true equation transfers the stronger type semantically.
example : ¬ parFx.nb ∧ Reserved.Reg .part out par pre Fx.one :=
  ⟨fun bad => bad.2.2.1, (reg_iff Heap.w1 (localValid equation)).mpr (localValid sequential)⟩

-- Apply the derived thread equation inside any run-typed context,
-- including loops and forks. No separate safety premise on either fill.
example {Φ : Pool.Fill ℕ (model ℕ).sig T.Fml (regHoles (model ℕ) [] k) → T.Tr ((model ℕ).lab k)}
    {D : Finset ℕ} {q : LPart ℕ (Heap ℕ) T.Fml}
    (h : Pool.HoledRuns (model ℕ).Mt T.sem (regTy out pre) Φ (fun _ => Set.univ) (fun _ => ∅) D q.1)
    (π : Pred) :
    EffAtR π out D (Φ (regFill par)) q ↔ EffAtR π out D (Φ (regFill serial)) q :=
  context_iff SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16
    (localValid equation) h out π

private def idlePre : CAssn T [] := (Assn.emp.and .emp).star .emp

private theorem inv : LocalDer (.reg .part (((out.and .emp).star .emp).seq Fx.one)
    (ret (ξ := .nil)) idlePre (Fx.one.both Fx.one)) := by
  refine .node (c := .roInv) (X := Der) trivial ?_
    (.roInv .part (pureRet .emp) trivial .emp .emp Fx.one) (fun _ => fromDer)
  refine ⟨rfl, ?_⟩
  rintro γ q ⟨p,f,⟨rfl,_⟩,rfl,j⟩
  rw [join_func j (join_emp _)]
  rfl

example : (emp : LPart ℕ (Heap ℕ) T.Fml) ∈ idlePre.sat .unit ∧
    Reserved.Reg .part (((out.and .emp).star .emp).seq Fx.one)
      (ret (ξ := .nil)) idlePre (Fx.one.both Fx.one) :=
  ⟨⟨emp,emp,⟨rfl,rfl⟩,rfl,join_emp _⟩,localValid inv⟩

end
end SSA.RunEffects.Judgment.Client
