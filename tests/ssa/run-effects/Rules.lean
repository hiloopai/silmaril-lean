module

import Silmaril.SSA.RunEffectRules.Thms
import Silmaril.SSA.KrishnaswamiDesignations.Std.Example.Thms
import Silmaril.SSA.RunEffects.ReservedLock.Thms
import Silmaril.SSA.RunEffects.DetSeq.Thms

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
private abbrev Der := RunOrder.Ref.CDerOn (specs ℕ).lift (eff ℕ) Ax R

private theorem valid {a : CJudg T (eff ℕ)} (d : Der a) : Meaning a :=
  sound SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 not_blocked
    specs_valid (eff_actValid ℕ) (fun _ a ok _ => ok a) d

variable {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ}

-- Deterministic writes may be sequenced on the standard heap.
example {l : SSA.Std.sigD16.LTy} (r : CTm T Γ ξ l .reg) (δ : Fx) : RegionSeq r δ :=
  regionSeq_of_bind (DetSeq.standard_bindLaw .det)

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
  rintro γ q ⟨⟨u, f, hu, hf, hj⟩, _⟩
  exact ⟨u, f, ⟨hu.1, by rw [hu.2]; intro bad; cases bad⟩, hf, hj⟩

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
  ⟨emp, emp, ⟨SSA.Std.Body.mem_sem_emp.mpr rfl, rfl⟩, rfl, join_emp _⟩

example : Pool.HasStart (model ℕ).sig ((model ℕ).lab k) T.sem ∅ emp := by
  apply Reserved.Admits.hasStart (c := spawn.den .unit)
  refine ⟨{0}, emp, 0, ⟨FMap.empty, FMap.empty⟩, none,
    Pool.start_still (by simp [supp_emp]) (by simp) (by simp [supp_emp]), ?_⟩
  exact ⟨_, Pool.fitsAt_closed (w := emp) (join_emp emp)⟩

example : Pool.NbR (model ℕ).Mt T.sem (fun _ => ∅) ∅ (spawn.den .unit) emp := by
  have h : Reserved.Reg .part out spawn pre detachedFx := valid spawned
  exact (h.2 .nb ⟨trivial, trivial, trivial, trivial⟩ .unit emp initial ∅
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

example : RunOrder.Ref.CDerOn (specs ℕ).lift (eff ℕ) Ax (fun _ _ => True) (.eqReg true out par serial pre) :=
  erase equation

-- The flag-true equation transfers the stronger type semantically.
example : ¬ parFx.nb ∧ Reserved.Reg .part out par pre Fx.one :=
  ⟨fun bad => bad.2.2.1, (reg_iff Heap.w1 (localValid equation)).mpr (localValid sequential)⟩

private def idlePre : CAssn T [] := (Assn.emp.and .emp).star .emp

private theorem inv : LocalDer (.reg .part (((out.and .emp).star .emp).seq Fx.one)
    (ret (ξ := .nil)) idlePre (Fx.one.both Fx.one)) := by
  refine .node (c := .roInv) (X := Der) trivial (fun impossible => by cases impossible)
    (.roInv .part (pureRet .emp) trivial .emp .emp ?_ Fx.one) (fun _ => fromDer)
  rintro _ γ p O rfl
  rfl

example : (emp : LPart ℕ (Heap ℕ) T.Fml) ∈ idlePre.sat .unit ∧
    Reserved.Reg .part (((out.and .emp).star .emp).seq Fx.one)
      (ret (ξ := .nil)) idlePre (Fx.one.both Fx.one) :=
  ⟨⟨emp, emp, ⟨rfl, rfl⟩, rfl, join_emp _⟩, localValid inv⟩

private abbrev Extra := ExtendedOn (specs ℕ) (eff ℕ) Ax (fun _ _ => True)

private theorem extraValid {a : CJudg T (eff ℕ)} (h : Extra a) : Meaning a :=
  sound_extended SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 not_blocked
    specs_valid (eff_actValid ℕ) h

-- Use the outer equation as a premise of an additional typing rule,
-- then use the recovered effect under an ordinary sequencing rule.
private theorem followed : Extra (.reg .part out (.slet (.lam ret.wk) par) pre Fx.one) := by
  have got := ExtendedOn.subReg trivial (extend equation) (extend sequential)
  have next : Der (.lab .part out (.lam (ret (ξ := .nil)).wk) out) :=
    .lam (𝓔 := eff ℕ) (ε := Fx.one) (fun _ => trivial) .part (pureRet .top)
  exact .node (c := .sletReg) (X := Extra) trivial (Or.inl trivial)
    (.sletReg .part (extend (fromDer next)) got) (fun _ x => x)

example : Reserved.Reg .part out (.slet (.lam ret.wk) par) pre Fx.one := extraValid followed

-- Partial subsumption takes the donor's output assertion. The equation
-- used top at exit. Here the serial term preserves the input itself.
private def same : LTyR T.parts [] k := .arr .unit pre.wk Fx.one

private theorem preserves : LocalDer (.reg .part same serial pre Fx.one) := by
  have exit : Der (.lab .part same (.lam (ret (ξ := .nil)).wk) same) :=
    .lam (𝓔 := eff ℕ) (ε := Fx.one) (fun _ => trivial) .part
      (.app (fun _ => trivial) .part (.stoup (fun _ => trivial) .part) .unit (Fx.le_refl _))
  have entry : Der (.reg .part same (ret (ξ := .nil)) pre Fx.one) :=
    .app (fun _ => trivial) .part (.stoup (fun _ => trivial) .part) .unit (Fx.le_refl _)
  exact .node (c := .sletReg) (X := Der) trivial (Or.inl trivial)
    (.sletReg .part exit entry) (fun _ => fromDer)

example : Reserved.Reg .part same par pre Fx.one :=
  extraValid (.subReg trivial (extend equation) (extend preserves))

-- Use the total invariant rule on a first segment ending at the initial world.
private theorem totalInv : LocalDer (.reg .tot (((out.and .emp).star .emp).seq Fx.one)
    (ret (ξ := .nil)) idlePre (Fx.one.both Fx.one)) := by
  have base : Der (.reg .tot out (ret (ξ := .nil)) .emp Fx.one) :=
    .conseq (fun _ => trivial) .tot
      (.app (fun _ => trivial) .tot (.stoup (fun _ => trivial) .tot) .unit (Fx.le_refl _))
      (fun _ _ _ => trivial)
  refine .node (c := .roInv) (X := Der) trivial ?_
    (.roInv .tot base trivial .emp .emp (fun bad => by cases bad) Fx.one) (fun _ => fromDer)
  intro _ γ q _ a f _ D _ _ D' e w h
  change (model ℕ).Mt.SegEnd D (Tree.cut (Tree.ret _)) a.1.1 D' e w at h
  rw [Tree.cut_ret] at h
  exact ⟨_, h.of_ret.1, h.of_ret.2.1⟩

example : Reserved.Reg .tot (((out.and .emp).star .emp).seq Fx.one)
    (ret (ξ := .nil)) idlePre (Fx.one.both Fx.one) := localValid totalInv

open SSA.RunEffects.Example

-- The two proposed standard acquisition grades respect (F7).
example : Fx.nbOnly.le Fx.none := Fx.le_none _
example : ¬ Fx.nbOnly.det := id

private theorem lock : Extra (.reg .part (after 1 one_pos (le_refl 1)) takeLock
    (before 1 one_pos (le_refl 1)) Fx.nbOnly) := by
  have cont : Der (.reg .part (after 1 one_pos (le_refl 1)) (ret (ξ := Comp.all context))
      (held 1 one_pos (le_refl 1)) Fx.one) :=
    .app (fun _ => trivial) .part (.stoup (fun _ => trivial) .part) .unit (Fx.le_refl _)
  exact .acquire1 trivial (fun bad => by cases bad) (extend (fromDer cont))
    ⟨False.elim, False.elim, fun _ => ⟨trivial, trivial⟩⟩

example (γ : (model ℕ).env context) : ((before 1 one_pos (le_refl 1)).sat γ).Nonempty ∧
    Reserved.Reg .part (after (A := ℕ) 1 one_pos (le_refl 1)) takeLock (before 1 one_pos (le_refl 1)) Fx.nbOnly :=
  ⟨⟨_, before_mem _ _ _ γ⟩, extraValid lock⟩

-- The right projection feeds every input back. Nonblocking alone
-- does not promise that the loop returns.
private def again : LTyR T.parts [] k := .arr .unit .top Fx.nbOnly
private def spin : CTm T [] .nil k (.lab k) := .fix .stoup (.snd .stoup)

private theorem feedback : LocalDer (.lab .part again spin again) := by
  have exit : Der (.lab .part again (CTm.stoup (ξ := .nil)) again) :=
    .stoup (fun _ => trivial) .part
  have body : Der (.lab .part (.prod again again) (CTm.snd .stoup (ξ := .nil)) again) :=
    .snd (fun _ => trivial) .part (.stoup (fun _ => trivial) .part)
  refine .node (c := .fix) (X := Der) trivial ?_ (.fix exit body) (fun _ => fromDer)
  exact labelSeq_of_tags (t := spin) (N := again) (fun _ _ _ bad => False.elim bad)

example : Reserved.Lab .part again spin again ∧ spin.den .unit () = ⊥ := by
  refine ⟨localValid feedback, ?_⟩
  unfold spin
  change Tree.bind (Tree.dagger (fun x => Tree.ret (Sum.inr x)) ()) Tree.ret = ⊥
  rw [Tree.bind_ret]
  exact Tree.dagger_silent (fun _ => rfl) ()

-- A standard read promises all three predicates. Its composite needs
-- no determinacy hypothesis. The exchange may weaken the rest to top.
open SSA.Std (SBase SEOpD16 numTD16)

private abbrev cellCtx : Ctx SSA.Std.sigD16 := [.base SBase.loc]
private abbrev loc : Tm SSA.Std.sigD16 .pure (Comp.all cellCtx).ctx (.base SBase.loc) := .var .z

private def get : CTm T cellCtx (Comp.all _) k .reg := .op SEOpD16.read loc ret
private def readPre : CAssn T cellCtx :=
  (liftA T (((specs ℕ).sp SEOpD16.read).preAt loc.lg (numTD16 1))).star .emp

private theorem readCell : LocalDer (.reg .part (.arr .unit .top Fx.one) get readPre (Fx.one.both Fx.one)) := by
  let sp := (specs ℕ).sp SEOpD16.read
  refine .node (c := .op) (X := Der) trivial (Or.inl ⟨trivial, trivial⟩)
    (.op (𝓔 := eff ℕ) (Sg := (specs ℕ).lift) (F := .emp) (F' := .top) (ε := Fx.one)
      .part sp.liftAnn loc (numTD16 1) (fun _ => trivial) ?_ (pureRet _)) (fun _ => fromDer)
  exact (sp.lift_exch_iff _ _ _ _ _).mpr fun _ _ _ => trivial

example : Reserved.Reg .part (.arr .unit .top Fx.one) get readPre (Fx.one.both Fx.one) :=
  localValid readCell

-- At a label the receiving mode can be total while the donor
-- promises only partial correctness. Retag the same input assertion.
private def lamPair : CTm T [] .nil k (.lab k) := .lam viaPair
private def lamId : CTm T [] .nil k (.lab k) := .lam ret

private theorem strongerLab : Extra (.lab .tot out lamPair out) := by
  let L := out.wk (A := .unit)
  have st (μ : Mode) : Der (.lab μ L (CTm.stoup (ξ := Comp.c .nil)) L) :=
    .stoup (fun _ => trivial) μ
  have fst (μ : Mode) : Der (.lab μ L (CTm.fst (.pair .stoup .stoup) (ξ := Comp.c .nil)) L) :=
    .fst (fun _ => trivial) μ (.pair (fun _ => trivial) μ (st μ) (st μ))
  have weak : Der (.lab .tot out lamPair (.arr .unit .top Fx.none)) :=
    .lam (𝓔 := eff ℕ) (ε := Fx.none) (fun _ => trivial) .tot
      (.app (fun _ => trivial) .tot (fst .tot) .unit (Fx.le_none _))
  have eq : Der (.eqLab true out lamPair lamId out) :=
    .congLam (fun _ => trivial) Fx.one (.congApp (fun _ => trivial)
      (.andBeta1 (fun _ => trivial) (fst .part) (st .part)) .unit)
  have donor : Der (.lab .part out lamId out) :=
    .lam (𝓔 := eff ℕ) (ε := Fx.one) (fun _ => trivial) .part (pureRet .top)
  exact .eqEffectLab trivial (extend (fromDer weak)) rfl (extend (fromDer eq)) (extend (fromDer donor))

example : Reserved.Lab .tot out lamPair out := extraValid strongerLab

-- The incoming value of the label may itself contain names. The
-- program may call the hole repeatedly, at different inputs.
private abbrev left {l : SSA.Std.sigD16.LTy} : CTm T Γ ξ l (.lab l) :=
  .fst (.pair .stoup .stoup)

private theorem project {l : SSA.Std.sigD16.LTy} (L : LTyR T.parts Γ l) :
    Der (.eqLab false L (left (ξ := ξ)) .stoup L) := by
  have identity : Der (.lab .part L (CTm.stoup (ξ := ξ)) L) := .stoup (fun _ => trivial) .part
  exact .andBeta1 (fun _ => trivial)
    (.fst (fun _ => trivial) .part (.pair (fun _ => trivial) .part identity identity)) identity

example {l : SSA.Std.sigD16.LTy} (L : LTyR T.parts Γ l) : Extra (.lab .part L (left (ξ := ξ)) L) :=
  .subLab trivial (extend (fromDer (project L))) (extend (fromDer (.stoup (fun _ => trivial) .part)))

example {l : SSA.Std.sigD16.LTy} (L : LTyR T.parts Γ l)
    {Φ : Pool.Fill ℕ (model ℕ).sig T.Fml (Label.holes (model ℕ) Γ l l) → T.Tr ((model ℕ).lab k)}
    {Q : Finset ℕ → Set ((model ℕ).lab k × Part ℕ (Heap ℕ) T.Fml)}
    {D : Finset ℕ} {q : LPart ℕ (Heap ℕ) T.Fml}
    (h : Pool.HoledRuns (model ℕ).Mt T.sem (Label.ty L L) Φ Q (fun _ => ∅) D q.1) (π : Pred) :
    Reserved.EffAtR π out D (Φ (Label.fill (left (ξ := ξ)))) q ↔
      Reserved.EffAtR π out D (Φ (Label.fill (CTm.stoup (ξ := ξ)))) q :=
  Label.context_iff SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16
    (valid (project L)) h out π

-- The frozen calculus supplies the segment proof for inner derivations
-- even when no test for a particular composition has been provided.
example {ok : Bool → SSA.Ref.CRuleD16 → Prop} {j : CJudg T (eff ℕ)}
    (d : RunOrder.Ref.CDerOn (specs ℕ).lift (eff ℕ) Ax ok j) (flag : j.flag = false) : Meaning j :=
  sound_inner SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 not_blocked
    specs_valid (eff_actValid ℕ) (fun h => h.elim) d flag

-- These are exactly the two comparisons required by Krishnaswami's
-- earlier effect induction when the original transfer rules are enabled.
example {ok : Bool → SSA.Ref.CRuleD16 → Prop} {j : CJudg T (eff ℕ)}
    (seq : SSA.SC.DetSeq T) (loop : SSA.SC.DetLoop T) (ro : ∀ b, ¬ ok b .roInv)
    (d : RunOrder.Ref.CDerOn (specs ℕ).lift (eff ℕ) Ax ok j) : j.EffR :=
  (RunOrder.Ref.CDerOn.effR SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16
    specs_valid (eff_actValid ℕ) not_blocked seq loop ro
    (fun _ _ _ _ _ _ _ _ h => RunOrder.Ref.CDerOn.leRet_eqReg_inner
      SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 not_blocked SSA.Std.localActD16
      specs_valid (eff_actValid ℕ) (fun impossible => impossible.elim) h)
    (fun _ _ _ _ _ _ _ _ _ h => RunOrder.Ref.CDerOn.leRet_eqLab_inner
      SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 not_blocked SSA.Std.localActD16
      specs_valid (eff_actValid ℕ) (fun impossible => impossible.elim) h) d).2

end
end SSA.RunEffects.Judgment.Client
