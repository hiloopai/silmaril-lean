module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MixedPrefix.Example.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MixedPrefix

/-! # Proofs for a nested shape request after a pin and a request -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MixedPrefixExample.ExampleProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open ClosureProofs (PCtx upd upd_self upd_ne)
open MixedPrefixProofs (toPCtx fill_toPCtx ok_toPCtx path_toPCtx distinct_of_fresh)

theorem look_pure : IsPure (false : Bool) PxOp.look := rfl
theorem ping_eff : ¬ IsPure (false : Bool) PxOp.ping := fun h => by cases h
theorem fetch_eff : ¬ IsPure (false : Bool) PxOp.fetch := fun h => by cases h
theorem keep_eff : ¬ IsPure (false : Bool) PxOp.keep := fun h => by cases h

theorem pureSum : PureSum (α := Unit) (Φ := PxOp) false := by
  intro f hf
  cases f with
  | look => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | ping => cases hf
  | fetch => cases hf
  | keep => cases hf

theorem pre_ok : pre.OK (false : Bool) := ⟨ping_eff, look_pure, trivial⟩
theorem pre_fresh : pre.Fresh := ⟨List.not_mem_nil, trivial⟩

/-- Every reply shape is `inl (a, b)` or `inr c`. -/
theorem shape_cases {M : Shape replyTy → Prop} (hAB : M shAB) (hC : M shC) : ∀ s, M s := by
  intro s
  cases s with
  | inl s =>
    cases s with
    | pair s₁ s₂ =>
      cases s₁
      cases s₂
      exact hAB
  | inr s =>
    cases s
    exact hC

theorem shC_ne : shAB ≠ shC := fun h => by cases h

theorem retest_ops : ∀ s, (retest s).OpsOK (false : Bool) :=
  shape_cases (M := fun s => (retest s).OpsOK false) ⟨look_pure, ⟨keep_eff, trivial⟩, trivial⟩
    ⟨keep_eff, trivial⟩
theorem pruned_ops : ∀ s, (pruned s).OpsOK (false : Bool) :=
  shape_cases (M := fun s => (pruned s).OpsOK false) ⟨keep_eff, trivial⟩ ⟨keep_eff, trivial⟩
theorem changed_ops : ∀ s, (changed s).OpsOK (false : Bool) :=
  shape_cases (M := fun s => (changed s).OpsOK false) ⟨keep_eff, trivial⟩ ⟨keep_eff, trivial⟩

theorem retest_ret : ∀ s, (retest s).RetOK (false : Bool) (retestF s) :=
  shape_cases (M := fun s => (retest s).RetOK false (retestF s))
    ⟨⟨.unit, trivial⟩, ⟨.unit, trivial⟩⟩ ⟨.unit, trivial⟩
theorem pruned_ret : ∀ s, (pruned s).RetOK (false : Bool) (prunedF s) :=
  shape_cases (M := fun s => (pruned s).RetOK false (prunedF s)) ⟨.unit, trivial⟩ ⟨.unit, trivial⟩
theorem changed_ret : ∀ s, (changed s).RetOK (false : Bool) (changedF s) :=
  shape_cases (M := fun s => (changed s).RetOK false (changedF s)) ⟨.unit, trivial⟩ ⟨.unit, trivial⟩

/-- The branches of `pruned`, kept unchanged by the closure step. -/
abbrev kP : (s : Shape replyTy) → Tm Empty PxOp (s.extend ctx3).1 := fun s => (pruned s).term (prunedF s)

theorem kP_typed : ∀ s, HasType PxOp Γ₀ (s.extend ctx3).2 (kP s) .unit :=
  fun s => ((pruned s).derivation (prunedF s)).toHasType

/-- The closure step at the shape `inl (a, b)`, below the prefix. -/
noncomputable abbrev cAB : PCtx PxOp oneAtom .unit ctxAB :=
  (toPCtx pre).shapeS PxOp.fetch (.var 0 () rfl) shAB kP kP_typed

theorem cAB_ok : cAB.OK (false : Bool) := ⟨fetch_eff, ok_toPCtx pre pre_ok⟩

theorem cAB_distinct : SumTreeProofs.Distinct cAB.path :=
  ClosureProofs.shPath_distinct shAB _ (by rw [path_toPCtx]; exact distinct_of_fresh pre pre_fresh)

/-- The programs are the closure step filled at `inl (a, b)`. -/
theorem prog_eq (T : (s : Shape replyTy) → ControlTree PxOp (s.extend ctx3).2) (F : ∀ s, (T s).Fill .unit)
    (hC : (T shC).term (F shC) = kP shC) :
    prog T F = cAB.fill ((T shAB).term (F shAB)) := by
  change pre.fill (Tm.let₁ (.op PxOp.fetch (.bv 0)) (Shape.disp replyTy ctx3 (fun s => (T s).term (F s)))) =
    (toPCtx pre).fill (Tm.let₁ (.op PxOp.fetch (.bv 0))
      (Shape.disp replyTy ctx3 (upd kP shAB ((T shAB).term (F shAB)))))
  rw [fill_toPCtx]
  congr 2
  refine congrArg (Shape.disp replyTy ctx3) (funext fun s => ?_)
  refine shape_cases (M := fun s => (T s).term (F s) = upd kP shAB ((T shAB).term (F shAB)) s) ?_ ?_ s
  · rw [upd_self]
  · rw [upd_ne kP _ shC_ne, hC]

/-- The prefix's pin `look(x) = inl y` is known at the shape `inl (a, b)`,
with `y` the fourth slot of `x, y, z, b, a`. -/
theorem known_look : TreeRepeatProofs.lookupK cAB.kn ⟨PxOp.look, .var 4 () rfl⟩ =
    (some (.inl (.bv 3)) : Option (Tm Empty PxOp 5)) := by
  have hk : ((branchKey PxOp.look (.var 0 () rfl : Symbol oneAtom (.base ())) (.base ())).rename
      (BoundCtx.Renaming.succ (oneAtom.snoc (.base ())) (.base ()))).rename (shAB.weaken ctx3) =
        (⟨PxOp.look, (.var (4 : Fin 5) () rfl : Symbol ctxAB (.base ()))⟩ : Query PxOp ctxAB) := rfl
  change TreeRepeatProofs.lookupK [(_, _)] _ = _
  simp only [TreeRepeatProofs.lookupK]
  split
  · rfl
  · next h => exact absurd hk h

/-- Under the prefix, the re-test at `inl (a, b)` reads the known `inl y`. -/
theorem read_retest : ControlNormalProofs.termP (retest shAB) (retestF shAB) cAB.kn =
    (.case (.inl (.bv 3)) (.let₁ (.op PxOp.keep (.bv 2)) .unit) .unit : Tm Empty PxOp 5) := by
  have hs : TreePruneProofs.scrut cAB.kn ⟨PxOp.look, .var 4 () rfl⟩ = (.inl (.bv 3) : Tm Empty PxOp 5) := by
    change (TreeRepeatProofs.lookupK cAB.kn _).getD _ = _
    rw [known_look]
    rfl
  change Tm.case (TreePruneProofs.scrut cAB.kn ⟨PxOp.look, .var 4 () rfl⟩) _ _ = _
  rw [hs]
  rfl

/-- The known injection reduces: `caseBetaL` and `letBeta`. -/
theorem retest_red : Equiv false Γ₀ ctxAB (.case (.inl (.bv 3)) (.let₁ (.op PxOp.keep (.bv 2)) .unit) .unit)
    ((pruned shAB).term (prunedF shAB)) .unit := by
  change Equiv false Γ₀ ctxAB _ (.let₁ (.op PxOp.keep (.bv 1)) .unit) .unit
  refine (Equiv.caseBetaL (A := .base ()) (B := .unit) (by repeat' constructor) (by repeat' constructor)
    (by repeat' constructor)).trans ?_
  exact Equiv.letBeta .bv (by repeat' constructor) (by repeat' constructor)

/-- **The pinned re-test is pruned through the shape step.** Under the
prefix's pin `look(x) = inl y`, after the intervening request and the shape
request, re-testing `look(x)` in the branch at `inl (a, b)` is natively
redundant. The pin reaches the branch through `PCtx.read` at the closure
step `PCtx.shapeS`, which substitutes through the request and the dispatch
(`disp_bsubst`). -/
theorem pruned_equal : Equiv false Γ₀ oneAtom (prog retest retestF) (prog pruned prunedF) .unit := by
  rw [prog_eq retest retestF rfl, prog_eq pruned prunedF rfl]
  have R := PCtx.read cAB cAB_ok cAB_distinct (retest shAB) (retestF shAB)
  exact R.trans ((congrArg (fun x => Equiv false Γ₀ oneAtom (cAB.fill x)
    (cAB.fill ((pruned shAB).term (prunedF shAB))) .unit) read_retest).mpr
      (PCtx.fill_equiv cAB retest_red))

section Runs

abbrev cx : CVal Unit PxOp (.base ()) := (Code.input 0 : Code PxOp)
abbrev cy : CVal Unit PxOp (.base ()) := (Code.input 1 : Code PxOp)
abbrev cz : CVal Unit PxOp (.base ()) := (Code.input 2 : Code PxOp)
abbrev cb : CVal Unit PxOp (.base ()) := (Code.input 3 : Code PxOp)
abbrev ca : CVal Unit PxOp (.base ()) := (Code.input 4 : Code PxOp)

/-- `x, y, z, b, a` read as five distinct inputs. -/
noncomputable def envAB : BoundEnv (CVal Unit PxOp) ctxAB :=
  ((((BoundEnv.snoc (fun i => i.elim0) cx : BoundEnv (CVal Unit PxOp) oneAtom).snoc cy).snoc cz).snoc cb).snoc ca

theorem envAB_separated : Separated envAB := by
  intro i j a b hi hj h
  have hh : HEq (envAB i) (envAB j) := (cast_heq _ _).symm.trans ((heq_of_eq h).trans (cast_heq _ _))
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso; exact absurd (Code.input.inj (eq_of_heq hh)) (by decide))

private theorem pending_arg_inj {X : Type} {f : PxOp}
    {x y : CVal Unit PxOp (instrSrc (τ := Ty Unit) f)}
    {k l : CVal Unit PxOp (instrTrg (τ := Ty Unit) f) → CObs Unit PxOp X}
    (h : (pending f x >>= k) = (pending f y >>= l)) : x = y := by
  have mine := (MixedProofs.request_log_one (k := k) (r := .error ⟨f, x⟩)).mpr rfl
  rw [h, MixedProofs.request_log_one] at mine
  exact eq_of_heq (CCall.mk.inj (Except.error.inj mine)).2

/-- `look(input 0) = inr ()`: the choice against the pin. -/
noncomputable def chR : Choice Unit PxOp :=
  SumPayloadProofs.pinChoice SumPayloadProofs.leftChoice PxOp.look (Code.input 0) (Sum.inr ())

theorem chR_total : ChoiceTotal false chR :=
  AdaptiveSumProofs.pin_total (fun g hg _ => SumPayloadProofs.leftChoice_total pureSum g hg) _ _ _

/-- **Pinned, not native, in the open branch.** Without the prefix, the
re-test and the pruned branch at `inl (a, b)` differ: where `look(x) = inr`,
the re-test returns and the pruned branch sends `keep(b)`. So the pruning is
an equality of the whole programs under the pin, not of the open branches. -/
theorem retest_open_differs :
    ¬ ValidAt false ((retest shAB).derivation (retestF shAB)) ((pruned shAB).derivation (prunedF shAB)) := by
  intro h
  have run := SumPayloadProofs.mrun_of_validAt (M := choiceModel false chR)
    (SumPayloadProofs.choice_pure chR_total) h envAB
  have look_x : (choiceModel false chR).eval PxOp.look
      ((Free.ofSymbol (Φ := PxOp) (pe := false) (.var 4 () rfl : Symbol ctxAB (.base ()))).eval envAB) =
        pure (cast (congrArg (CVal Unit PxOp) look_trg.symm) (Sum.inr ())) :=
    SumPayloadProofs.eval_choice_sum rfl id _ (SumPayloadProofs.pinChoice_self _ _ _ _)
  have r₁ := SumPayloadProofs.mrun_query_inr look_trg (.var 4 () rfl : Symbol ctxAB (.base ()))
    ((keepT (.var 2 () rfl : Symbol (ctxAB.snoc (.base ())) (.base ()))).derivation uLeaf)
    (uLeaf (Γ := ctxAB.snoc .unit)).deriv envAB look_x
  have r₂ := ReplyQueryProofs.mrun_request (ch := chR) keep_eff (.var 1 () rfl : Symbol ctxAB (.base ()))
    (uLeaf (Γ := ctxAB.snoc .unit)).deriv envAB
  exact SpineAlignProofs.pure_ne_pending (r₁.symm.trans (run.trans r₂))

/-- The prefix's closure step at `inl (a, b)` carries closed-program runs of
the whole programs to its branch. -/
theorem prog_runs {T U : (s : Shape replyTy) → ControlTree PxOp (s.extend ctx3).2}
    {F : ∀ s, (T s).Fill .unit} {G : ∀ s, (U s).Fill .unit}
    (hT : (T shC).term (F shC) = kP shC) (hU : (U shC).term (G shC) = kP shC)
    (d₁ : Derivation PxOp Γ₀ ctx3 (hole T F) .unit) (d₂ : Derivation PxOp Γ₀ ctx3 (hole U G) .unit)
    (h : ValidAt false (pre.fillD d₁) (pre.fillD d₂)) (ch : Choice Unit PxOp) (htot : ChoiceTotal false ch)
    (ρ : BoundEnv (CVal Unit PxOp) oneAtom) (sep : Separated ρ) :
    mrun (choiceModel false ch) (cAB.fillD ((T shAB).derivation (F shAB))) ρ =
      mrun (choiceModel false ch) (cAB.fillD ((U shAB).derivation (G shAB))) ρ := by
  have eT : cAB.fill ((T shAB).term (F shAB)) = pre.fill (hole T F) := (prog_eq T F hT).symm
  have eU : cAB.fill ((U shAB).term (G shAB)) = pre.fill (hole U G) := (prog_eq U G hU).symm
  exact (ReplyQueryProofs.choiceRuns_of_abortEquiv _ (pre.fillD d₁)
      (by rw [eT]; exact Refinement.refl (pre.fillD d₁).toHasType) ch htot ρ sep).trans
    ((SumPayloadProofs.mrun_of_validAt (SumPayloadProofs.choice_pure htot) h ρ).trans
      (ReplyQueryProofs.choiceRuns_of_abortEquiv (pre.fillD d₂) _
        (by rw [eU]; exact Refinement.refl (pre.fillD d₂).toHasType) ch htot ρ sep))

/-- **A changed nested component separates.** Keeping `a` instead of `b` at
`inl (a, b)` differs: the closed runs descend through the pin, the
intervening request and the shape request to the branch (`PCtx.desc` at
`PCtx.shapeS`, which cancels `fetch` at the reply `inl (a, b)` and reifies
the dispatch there), where the two `keep` requests carry different atoms. -/
theorem changed_separates (d₂ : Derivation PxOp Γ₀ ctx3 (hole pruned prunedF) .unit)
    (d₃ : Derivation PxOp Γ₀ ctx3 (hole changed changedF) .unit) :
    ¬ ValidAt false (pre.fillD d₂) (pre.fillD d₃) := by
  intro h
  have H := PCtx.desc cAB cAB_ok ((pruned shAB).derivation (prunedF shAB))
    ((changed shAB).derivation (changedF shAB)) (prog_runs rfl rfl d₂ d₃ h)
  obtain ⟨ch, htot, hcp, -⟩ := SumTreeProofs.build cAB.path cAB_distinct _
    (ClosureProofs.left_total pureSum) envAB envAB_separated
  have run := H ch htot envAB envAB_separated hcp
  have r₂ := ReplyQueryProofs.mrun_request (ch := ch) keep_eff (.var 1 () rfl : Symbol ctxAB (.base ()))
    (uLeaf (Γ := ctxAB.snoc .unit)).deriv envAB
  have r₃ := ReplyQueryProofs.mrun_request (ch := ch) keep_eff (.var 0 () rfl : Symbol ctxAB (.base ()))
    (uLeaf (Γ := ctxAB.snoc .unit)).deriv envAB
  have values : cb = ca := pending_arg_inj (r₂.symm.trans (run.trans r₃))
  exact absurd (Code.input.inj values) (by decide)

end Runs

/-- A typing of a hole program. -/
noncomputable def holeD (T : (s : Shape replyTy) → ControlTree PxOp (s.extend ctx3).2)
    (F : ∀ s, (T s).Fill .unit) : Derivation PxOp Γ₀ ctx3 (hole T F) .unit :=
  .let₁ (.op (f := PxOp.fetch) (Symbol.var 0 () rfl : Symbol ctx3 (.base ())).derivation)
    (Classical.choice (Derivation.ofHasType
      (ShapeDispProofs.disp_typed replyTy (fun s => ((T s).derivation (F s)).toHasType))))

theorem changed_separates_native : ¬ AbortEquiv false Γ₀ oneAtom (prog retest retestF) (prog changed changedF) .unit :=
  fun hab => changed_separates (holeD pruned prunedF) (holeD changed changedF)
    (validAt_of_abortEquiv _ _ ((AbortEquiv.symm (.equiv pruned_equal)).trans hab))

/-- **Completeness after the pin and the intervening request.** -/
theorem complete (g' : PxOp) (a' : Symbol ctx3 (instrSrc (τ := Ty Unit) g'))
    (hg' : ¬ IsPure (false : Bool) g')
    (U : (s : Shape (instrTrg (τ := Ty Unit) g')) → ControlTree PxOp (s.extend ctx3).2)
    (G : ∀ s, (U s).Fill .unit) (oU : ∀ s, (U s).OpsOK (false : Bool)) (rU : ∀ s, (U s).RetOK false (G s))
    (d₁ : Derivation PxOp Γ₀ ctx3 (hole retest retestF) .unit)
    (d₂ : Derivation PxOp Γ₀ ctx3 (.let₁ (.op g' a'.term) (Shape.disp _ ctx3 (fun s => (U s).term (G s)))) .unit) :
    AbortEquiv false Γ₀ oneAtom (prog retest retestF)
        (pre.fill (.let₁ (.op g' a'.term) (Shape.disp _ ctx3 (fun s => (U s).term (G s))))) .unit ↔
      ValidAt false (pre.fillD d₁) (pre.fillD d₂) :=
  MixedPrefixProofs.prefix_shape_iff pureSum pre pre_ok pre_fresh PxOp.fetch g'
    (.var 0 () rfl : Symbol ctx3 (.base ())) a' fetch_eff hg' retest U retestF G retest_ops oU retest_ret rU d₁ d₂

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MixedPrefixExample.ExampleProofs
