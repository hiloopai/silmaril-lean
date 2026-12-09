module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Pin.Example.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Pin.Leaf

/-! # Proofs for a compound pure payload pinned by its shape -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PinExample.ExampleProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open ShapeTreeProofs (SCtx)
open ClosureProofs (upd upd_self)
open MixedProofs (cpullEnv)

theorem pick_pure : IsPure (false : Bool) RbOp.pick := rfl
theorem get_eff : ¬ IsPure (false : Bool) RbOp.get := fun h => by cases h
theorem keep_eff : ¬ IsPure (false : Bool) RbOp.keep := fun h => by cases h

theorem pureSum : PureSum (α := Unit) (Φ := RbOp) false := by
  intro f hf
  cases f with
  | pick => exact (⟨⟨True.intro, True.intro⟩, True.intro⟩ : SumTy replyTy)
  | get => cases hf
  | keep => cases hf

abbrev shP : Shape prodTy := .pair (.atom ()) (.atom ())
abbrev shA : Shape (Ty.base () : Ty Unit) := .atom ()
/-- `x, b, a`. -/
abbrev c3 : BoundCtx (Ty Unit) 3 := (shP.extend oneAtom).2
/-- `x, b, a, r`. -/
abbrev c4 : BoundCtx (Ty Unit) 4 := c3.snoc (.base ())

/-- The pin `pick(x) = inl (a, b)`, every other branch kept. -/
noncomputable abbrev c₁ : SCtx RbOp false oneAtom .unit c3 :=
  SCtx.root.pinL RbOp.pick (Free.var 0 () rfl : Free RbOp false oneAtom (.base ())) pick_trg shP
    (fun _ => .unit) (fun _ => .unit) .unit .unit

/-- Then the request `r ← get(x)`. -/
noncomputable abbrev c₂ : SCtx RbOp false oneAtom .unit c4 :=
  c₁.req RbOp.get (.bv 2) (.bv : HasType RbOp Γ₀ c3 (.bv 2) (c3.get 2)) shA (fun _ => .unit) (fun _ => .unit)

theorem c₂_ok : c₂.OK (false : Bool) := ⟨get_eff, ⟨pick_pure, trivial⟩, .bv, trivial⟩

theorem fill_eq (X : Tm Empty RbOp 4) : c₂.fill X = progOf X := by
  have h1 : Shape.disp (instrTrg (τ := Ty Unit) RbOp.get) c3
      (upd (F := fun s => Tm Empty RbOp (s.extend c3).1) (fun _ => Tm.unit) shA X) = X := by
    change upd (F := fun s => Tm Empty RbOp (s.extend c3).1) (fun _ => Tm.unit) shA X shA = X
    exact upd_self _ _ _
  have h2 : ∀ Y : Tm Empty RbOp 3,
      upd (F := fun s => Tm Empty RbOp (s.extend oneAtom).1) (fun _ => Tm.unit) shP Y = famP Y :=
    fun Y => funext fun s => by
      cases s with
      | pair s₁ s₂ =>
        cases s₁
        cases s₂
        exact upd_self _ _ _
  simp only [SCtx.fill]
  rw [h1, h2]
  rfl

section Typing

variable {n : Nat} {Γ : BoundCtx (Ty Unit) n}

theorem keepTyped (i : Fin n) (h : Γ.get i = .base ()) : HasType RbOp Γ₀ Γ (keepT i) .unit :=
  .let₁ (ControlLeavesProofs.reqTyped RbOp.keep (.var i () h)) .unit

theorem test_typed (t : Fin 4) (ht : c4.get t = .base ()) : HasType RbOp Γ₀ c4 (testOn t) .unit :=
  .case (opDerivation pick_trg (Symbol.var t () ht).derivation).toHasType
    (.let₂ .bv (keepTyped (Γ := ((c4.snoc prodTy).snoc (.base ())).snoc (.base ())) 0 rfl)) .unit

end Typing

/-- The re-test with its call as a hole. -/
abbrev Z : Tm Empty RbOp 5 := .case (.bv 0) (.let₂ (.bv 0) (keepT 0)) .unit

theorem Z_typed : HasType RbOp Γ₀ (c4.snoc (instrTrg (τ := Ty Unit) RbOp.pick)) Z .unit :=
  .case .bv (.let₂ .bv (keepTyped (Γ := ((c4.snoc replyTy).snoc prodTy).snoc (.base ()) |>.snoc (.base ())) 0 rfl))
    .unit

/-- The known pin, carried past the request: `pick(x)` is `inl (a, b)`. -/
theorem known : ((⟨RbOp.pick, ((Free.var 0 () rfl : Free RbOp false oneAtom (.base ())).rename (shP.weaken oneAtom)).rename
      (shA.weaken c3)⟩ : FreeReqProofs.FQuery RbOp false c4),
    ((Tm.inl (shP.symbol oneAtom).term : Tm Empty RbOp 3).rename (shA.weaken c3).toFun)) ∈ c₂.kn :=
  List.mem_map.mpr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩

/-- The constructed value selects `d = b`. -/
theorem red : Equiv false Γ₀ c4 (.case (.inl (.pair (.bv 1) (.bv 2))) (.let₂ (.bv 0) (keepT 0)) .unit) keepB .unit := by
  have hp : HasType RbOp Γ₀ c4 (.pair (.bv 1) (.bv 2)) prodTy := .pair .bv .bv
  have hl : HasType RbOp Γ₀ (c4.snoc prodTy) (.let₂ (.bv 0) (keepT 0)) .unit :=
    .let₂ .bv (keepTyped (Γ := ((c4.snoc prodTy).snoc (.base ())).snoc (.base ())) 0 rfl)
  have b1 : HasType RbOp Γ₀ c4 (.bv 1) (.base ()) := .bv
  have b2 : HasType RbOp Γ₀ c4 (.bv 2) (.base ()) := .bv
  refine (Equiv.caseBetaL hp hl (.unit : HasType RbOp Γ₀ (c4.snoc .unit) .unit .unit)).trans ?_
  refine (Equiv.letBeta (.pair .bv .bv) hp hl).trans ?_
  refine (Equiv.pairBeta b1 b2 (keepTyped (Γ := (c4.snoc (.base ())).snoc (.base ())) 0 rfl)).trans ?_
  refine (Equiv.letBeta .bv b1 (.let₁ (.bv : HasType RbOp Γ₀ (c4.snoc (.base ())) (.bv 3) (.base ()))
    (keepTyped (Γ := (c4.snoc (.base ())).snoc (.base ())) 0 rfl))).trans ?_
  exact Equiv.letBeta .bv b2 (keepTyped (Γ := c4.snoc (.base ())) 0 rfl)

/-- **A pinned compound payload is read after a request.** Under the pin
`pick(x) = inl (a, b)`, after `r ← get(x)`, calling `pick(x)` again is
natively the constructed `inl (a, b)`: the re-test selects its `inl` branch
and its own destructuring reads `b`. -/
theorem retest_pruned : AbortEquiv false Γ₀ oneAtom (progOf retest) (progOf keepB) .unit := by
  rw [← fill_eq, ← fill_eq]
  have E : AbortEquiv false Γ₀ oneAtom (c₂.fill retest)
      (c₂.fill (.case (.inl (.pair (.bv 1) (.bv 2))) (.let₂ (.bv 0) (keepT 0)) .unit)) .unit :=
    ShapeTreeProofs.known_subst c₂ c₂_ok known Z_typed
  exact E.trans (SCtx.fill_abort c₂ (.equiv red))

section Runs

abbrev ci (k : Nat) : CVal Unit RbOp (.base ()) := (Code.input k : Code RbOp)

/-- `x, b, a, r` read as `input 0, 1, 2, 3`. -/
@[expose] noncomputable def env4 : BoundEnv (CVal Unit RbOp) c4 :=
  (((BoundEnv.snoc (fun i => i.elim0) (ci 0) : BoundEnv (CVal Unit RbOp) oneAtom).snoc (ci 1) :
    BoundEnv (CVal Unit RbOp) (oneAtom.snoc (.base ()))).snoc (ci 2) : BoundEnv (CVal Unit RbOp) c3).snoc (ci 3)

theorem env4_separated : Separated env4 := by
  intro i j a b hi hj h
  have hh : HEq (env4 i) (env4 j) := (cast_heq _ _).symm.trans ((heq_of_eq h).trans (cast_heq _ _))
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso; exact absurd (Code.input.inj (eq_of_heq hh)) (by decide))

/-- The pin's argument code and pinned value at `env4`. -/
noncomputable abbrev cx : Code RbOp :=
  encode ((Free.ofSymbol (Φ := RbOp) (pe := false) (Symbol.var 0 () rfl : Symbol oneAtom (.base ()))).eval
    (cpullEnv (shP.weaken oneAtom) (cpullEnv (shA.weaken c3) env4)))
noncomputable abbrev vx : CVal Unit RbOp (instrTrg (τ := Ty Unit) RbOp.pick) :=
  cast (congrArg (CVal Unit RbOp) pick_trg.symm)
    (Sum.inl ((Free.ofSymbol (Φ := RbOp) (pe := false) (shP.symbol oneAtom)).eval (cpullEnv (shA.weaken c3) env4)))

/-- `pick(input 0) = inl (input 2, input 1)` (the pin) and `pick(input 3) = inr ()`. -/
@[expose] noncomputable def ch : Choice Unit RbOp :=
  SumPayloadProofs.pinChoice (SumPayloadProofs.pinChoice SumPayloadProofs.leftChoice RbOp.pick (Code.input 3)
    (Sum.inr () : CVal Unit RbOp replyTy)) RbOp.pick cx vx

theorem ch_total : ChoiceTotal false ch :=
  AdaptiveSumProofs.pin_total (AdaptiveSumProofs.pin_total
    (fun g hg _ => SumPayloadProofs.leftChoice_total pureSum g hg) _ _ _) _ _ _

theorem compat_env4 : SCtx.compat false ch c₂ env4 := ⟨trivial, SumPayloadProofs.pinChoice_self _ _ _ _⟩

private theorem cx_eq : cx = Code.input 0 := rfl

/-- **A re-test on the reply is a different key.** The reply `r` of `get(x)`
may alias `x` in some run, but `pick(r)` is not the pinned call: at
`r = input 3`, where `pick(input 3) = inr ()`, it returns while `keep(b)`
sends a request. -/
theorem onReply_differs (d₁ : Derivation RbOp Γ₀ oneAtom (progOf onReply) .unit)
    (d₂ : Derivation RbOp Γ₀ oneAtom (progOf keepB) .unit) : ¬ ValidAt false d₁ d₂ := by
  intro h
  let dL : Derivation RbOp Γ₀ (c4.snoc prodTy) (.let₂ (.bv 0) (keepT 0)) .unit :=
    Classical.choice (Derivation.ofHasType
      (.let₂ .bv (keepTyped (Γ := ((c4.snoc prodTy).snoc (.base ())).snoc (.base ())) 0 rfl)))
  let dU : Derivation RbOp Γ₀ (c4.snoc .unit) .unit .unit := .unit
  let e₁ : Derivation RbOp Γ₀ c4 onReply .unit :=
    .case (opDerivation pick_trg (Symbol.var 0 () rfl : Symbol c4 (.base ())).derivation) dL dU
  let e₂ : Derivation RbOp Γ₀ c4 keepB .unit :=
    .let₁ (.op (f := RbOp.keep) (Symbol.var 2 () rfl : Symbol c4 (.base ())).derivation)
      (Derivation.unit (Φ := RbOp) (Γ := Γ₀) (β := c4.snoc .unit))
  let D₁ : Derivation RbOp Γ₀ oneAtom (c₂.fill onReply) .unit :=
    Classical.choice (Derivation.ofHasType (SCtx.fill_typed c₂ e₁.toHasType))
  let D₂ : Derivation RbOp Γ₀ oneAtom (c₂.fill keepB) .unit :=
    Classical.choice (Derivation.ofHasType (SCtx.fill_typed c₂ e₂.toHasType))
  have H : ∀ ch' : Choice Unit RbOp, ChoiceTotal false ch' → ∀ ρ : BoundEnv (CVal Unit RbOp) oneAtom, Separated ρ →
      mrun (choiceModel false ch') D₁ ρ = mrun (choiceModel false ch') D₂ ρ := fun ch' htot ρ sep =>
    (ReplyQueryProofs.choiceRuns_of_abortEquiv D₁ d₁
        (by rw [fill_eq]; exact Refinement.refl d₁.toHasType) ch' htot ρ sep).trans
      ((SumPayloadProofs.mrun_of_validAt (SumPayloadProofs.choice_pure htot) h ρ).trans
        (ReplyQueryProofs.choiceRuns_of_abortEquiv d₂ D₂
          (by rw [fill_eq]; exact Refinement.refl d₂.toHasType) ch' htot ρ sep))
  have run := SCtx.desc c₂ c₂_ok e₁ e₂ D₁ D₂ H ch ch_total env4 env4_separated compat_env4
  have hch : ch RbOp.pick (Code.input 3) = some (Sum.inr () : CVal Unit RbOp replyTy) := by
    unfold ch
    rw [SumPayloadProofs.pinChoice_other _ _ _ _ (fun h' => by rw [cx_eq] at h'; exact absurd h'.2 (by decide))]
    exact SumPayloadProofs.pinChoice_self _ _ _ _
  have hv : (choiceModel false ch).eval RbOp.pick
      ((Free.ofSymbol (Φ := RbOp) (pe := false) (Symbol.var 0 () rfl : Symbol c4 (.base ()))).eval env4) =
        pure (cast (congrArg (CVal Unit RbOp) pick_trg.symm) (Sum.inr ())) :=
    SumPayloadProofs.eval_choice_sum pick_pure id _ hch
  have r₁ := SumPayloadProofs.mrun_query_inr pick_trg (Symbol.var 0 () rfl : Symbol c4 (.base ())) dL dU env4 hv
  have r₂ := ReplyQueryProofs.mrun_request (ch := ch) keep_eff (Symbol.var 2 () rfl : Symbol c4 (.base ()))
    (Derivation.unit (Φ := RbOp) (Γ := Γ₀) (β := c4.snoc .unit)) env4
  exact SpineAlignProofs.pure_ne_pending (r₁.symm.trans (run.trans r₂))

/-- Native form: the reply re-test is not equivalent to `keep(b)`. -/
theorem onReply_native : ¬ AbortEquiv false Γ₀ oneAtom (progOf onReply) (progOf keepB) .unit := by
  intro hab
  obtain ⟨d₁⟩ := Derivation.ofHasType (fill_eq onReply ▸ SCtx.fill_typed c₂ (test_typed 0 rfl))
  obtain ⟨d₂⟩ := Derivation.ofHasType (fill_eq keepB ▸ SCtx.fill_typed c₂ (keepTyped (Γ := c4) 2 rfl))
  exact onReply_differs d₁ d₂ (validAt_of_abortEquiv _ _ hab)

/-- Re-testing the pinned call and re-testing the reply are not equivalent:
reading `pick(r)` as the pin `pick(x)` would be unsound. -/
theorem retest_ne_onReply : ¬ AbortEquiv false Γ₀ oneAtom (progOf retest) (progOf onReply) .unit :=
  fun h => onReply_native ((AbortEquiv.symm h).trans retest_pruned)

end Runs

section Collide

/-- **A repeated key is read, not pinned again.** Testing the pinned
`pick(x)` again takes its `inl` branch: the `inr` side is dead. -/
theorem again_unit (Y : Tm Empty RbOp 5) (hY : HasType RbOp Γ₀ (c4.snoc .unit) Y .unit) :
    AbortEquiv false Γ₀ oneAtom (progOf (againOn Y)) (progOf .unit) .unit := by
  rw [← fill_eq, ← fill_eq]
  let Zy : Tm Empty RbOp 5 := .case (.bv 0) (Tm.underBinder .unit) (Tm.underBinder Y)
  have hZy : HasType RbOp Γ₀ (c4.snoc (instrTrg (τ := Ty Unit) RbOp.pick)) Zy .unit :=
    .case .bv (HasType.unit : HasType RbOp Γ₀ (c4.snoc prodTy) .unit .unit).underBinder hY.underBinder
  have hi : ∀ e : Tm Empty RbOp 4, Zy.instantiate e = .case e .unit Y := by
    intro e
    unfold Tm.instantiate
    change Tm.case e (Tm.bsubst _ (Tm.underBinder _)) (Tm.bsubst _ (Tm.underBinder Y)) = _
    rw [ShapeTreeProofs.underBinder_inst, ShapeTreeProofs.underBinder_inst]
  have E₀ := ShapeTreeProofs.known_subst c₂ c₂_ok known hZy
  have E : AbortEquiv false Γ₀ oneAtom (c₂.fill (againOn Y))
      (c₂.fill (.case (.inl (.pair (.bv 1) (.bv 2))) .unit Y)) .unit := by
    convert E₀ using 1
    · exact congrArg _ (hi _).symm
    · exact congrArg _ (hi _).symm
  have hp : HasType RbOp Γ₀ c4 (.pair (.bv 1) (.bv 2)) prodTy := .pair .bv .bv
  have red' : Equiv false Γ₀ c4 (.case (.inl (.pair (.bv 1) (.bv 2))) .unit Y) .unit .unit :=
    (Equiv.caseBetaL hp .unit hY).trans (Equiv.letBeta (.pair .bv .bv) hp .unit)
  exact E.trans (SCtx.fill_abort c₂ (.equiv red'))

/-- The pinned key, pinned again to `inr`: a collision. -/
noncomputable abbrev cc : SCtx RbOp false oneAtom .unit (Shape.unit.extend c4).2 :=
  c₂.pinR RbOp.pick (((Free.var 0 () rfl : Free RbOp false oneAtom (.base ())).rename (shP.weaken oneAtom)).rename
    (shA.weaken c3)) pick_trg .unit .unit Shape.unit (fun _ => .unit) (fun _ => .unit)

theorem cc_not_fresh : ¬ cc.Fresh := fun h => h.1 (List.mem_map_of_mem (f := Prod.fst) known)

/-- **Colliding typed keys are not realizable.** No choice is compatible
with both pins of `pick(x)`, at any environment. -/
theorem cc_unrealizable (ch : Choice Unit RbOp) (ρ : BoundEnv (CVal Unit RbOp) (Shape.unit.extend c4).2) :
    ¬ SCtx.compat false ch cc ρ := by
  rintro ⟨⟨-, hL⟩, hR⟩
  have e₁ := FreeReqProofs.free_eval_rename (pe := false) (Φ := RbOp) (shA.weaken c3)
    ((Free.var 0 () rfl : Free RbOp false oneAtom (.base ())).rename (shP.weaken oneAtom)) (cpullEnv (Shape.unit.weaken c4) ρ)
  have e₂ := FreeReqProofs.free_eval_rename (pe := false) (Φ := RbOp) (shP.weaken oneAtom)
    (Free.var 0 () rfl : Free RbOp false oneAtom (.base ())) (cpullEnv (shA.weaken c3) (cpullEnv (Shape.unit.weaken c4) ρ))
  have h₀ := hR.symm.trans ((congrArg (fun z => ch RbOp.pick (encode z)) (e₁.trans e₂)).trans hL)
  have h₁ := eq_of_heq ((cast_heq _ _).symm.trans ((heq_of_eq (Option.some.inj h₀)).trans (cast_heq _ _)))
  cases h₁

/-- The same test on the reply, pinned to `inr`: a different typed key. -/
noncomputable abbrev ca : SCtx RbOp false oneAtom .unit (Shape.unit.extend c4).2 :=
  c₂.pinR RbOp.pick (Free.var 0 () rfl : Free RbOp false c4 (.base ())) pick_trg .unit .unit Shape.unit
    (fun _ => .unit) (fun _ => .unit)

theorem ca_fresh : ca.Fresh := by
  refine ⟨?_, ?_, trivial⟩
  · intro h
    simp only [SCtx.kn, FreeReqProofs.liftF, List.map_nil, List.nil_append] at h
    obtain ⟨p, hp, hq⟩ := List.mem_map.mp h
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    cases List.mem_singleton.mp hp'
    have h₂ := congrArg (fun q : FreeReqProofs.FQuery RbOp false c4 => encode (q.arg.eval env4)) hq
    change (Code.input 0 : Code RbOp) = Code.input 3 at h₂
    exact absurd (Code.input.inj h₂) (by decide)
  · simp [SCtx.kn]

/-- **A reply that may alias the input is realizable.** Pinning `pick(x)` to
`inl (a, b)` and `pick(r)` to `inr ()` is compatible at every separated input
environment, where `r` and `x` are different inputs. -/
theorem ca_realizable (ρ : BoundEnv (CVal Unit RbOp) (Shape.unit.extend c4).2) (sep : Separated ρ)
    (inp : FreeReqProofs.Inputs ρ) :
    ∃ ch : Choice Unit RbOp, ChoiceTotal false ch ∧ SCtx.compat false ch ca ρ :=
  SCtx.realize (ShapeTreeProofs.pureInhabited_of_pureSum pureSum) ca ca_fresh ρ sep inp

end Collide

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PinExample.ExampleProofs
