module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.FreeArg.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.Src

/-! # Proofs for pure atom and product outputs as request arguments -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.FreeArgExample.ExampleProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)

theorem send_eff : ¬ IsPure (false : Bool) FOp.send := fun h => by cases h

theorem pureSum : PureSum (α := Unit) (Φ := FOp) false := by
  intro f hf
  cases f with
  | hash => exact trivial
  | pairOf => exact ⟨trivial, trivial⟩
  | send => exact absurd hf send_eff

theorem hash_prod : ProdTy (instrTrg (τ := Ty Unit) FOp.hash) := True.intro
theorem pairOf_prod : ProdTy (instrTrg (τ := Ty Unit) FOp.pairOf) := And.intro True.intro True.intro

/-- The input `x`. -/
abbrev xF : Free FOp (false : Bool) oneAtom (.base ()) := .var 0 () rfl

/-- `hash(v)`, an application node. -/
abbrev hashF {n : Nat} {Δ : BoundCtx (Ty Unit) n} (v : Free FOp (false : Bool) Δ (.base ())) :
    Free FOp (false : Bool) Δ (.base ()) :=
  .app FOp.hash rfl hash_prod () (.here ()) v

/-- `let (a, b) = pairOf(v) in a`, the first atom of a product call. -/
abbrev fstF {n : Nat} {Δ : BoundCtx (Ty Unit) n} (v : Free FOp (false : Bool) Δ (.base ())) :
    Free FOp (false : Bool) Δ (.base ()) :=
  .app FOp.pairOf rfl pairOf_prod () (.fst (.here ())) v

theorem sendF_src {n : Nat} {Δ : BoundCtx (Ty Unit) n} (v : Free FOp (false : Bool) Δ (.base ())) :
    DispSrc (false : Bool) Δ .unit (sendT v.term) :=
  .req FOp.send v send_eff .unit (fun sh => match sh with
    | .unit => .ret .unit .unit trivial)

theorem direct_src : DispSrc (false : Bool) oneAtom .unit direct := sendF_src (hashF xF)
theorem nested_src : DispSrc (false : Bool) oneAtom .unit nested := sendF_src (hashF (hashF xF))
theorem fstArg_src : DispSrc (false : Bool) oneAtom .unit fstArg := sendF_src (fstF xF)
theorem original_src : DispSrc (false : Bool) oneAtom .unit original := sendF_src xF

/-- The pure bind is a `beta` step to `send(hash(x))`. -/
theorem viaBind_src : DispSrc (false : Bool) oneAtom .unit viaBind :=
  .beta (.op rfl .bv) (.op .bv) (.let₁ (.op .bv) .unit) (sendF_src (hashF xF))

/-- **Binding a pure atom output is natively passing the call.** -/
theorem viaBind_direct : Equiv (false : Bool) Γ₀ oneAtom viaBind direct .unit :=
  Equiv.letBeta (.op rfl .bv) (.op .bv) (.let₁ (.op .bv) .unit)

/-- **Completeness** for two independently given programs with pure
arguments: a bound atom output and a nested call. -/
theorem complete (d₁ : Derivation FOp Γ₀ oneAtom viaBind .unit) (d₂ : Derivation FOp Γ₀ oneAtom nested .unit) :
    AbortEquiv (false : Bool) Γ₀ oneAtom viaBind nested .unit ↔ ValidAt false d₁ d₂ :=
  DispSrcProofs.dispSrc_iff pureSum d₁ d₂ viaBind_src nested_src

section Sep

abbrev ci (k : Nat) : CVal Unit FOp (.base ()) := (Code.input k : Code FOp)

/-- `x` read as `input 0`. -/
@[expose] noncomputable def env1 : BoundEnv (CVal Unit FOp) oneAtom := BoundEnv.snoc (fun i => i.elim0) (ci 0)

theorem env1_separated : Separated env1 := fun i j _ _ _ _ _ => Subsingleton.elim i j

/-- Sending `v` runs as the pending request on its value. -/
theorem run_send {n : Nat} {Δ : BoundCtx (Ty Unit) n} (ch : Choice Unit FOp) (v : Free FOp (false : Bool) Δ (.base ()))
    (ρ : BoundEnv (CVal Unit FOp) Δ) :
    mrun (choiceModel false ch) (.let₁ (.op (f := FOp.send) v.derivation)
      (Derivation.unit (Φ := FOp) (Γ := Γ₀) (β := Δ.snoc .unit))) ρ =
      (pending FOp.send (v.eval ρ) >>= fun y => mrun (choiceModel false ch)
        (Derivation.unit (Φ := FOp) (Γ := Γ₀) (β := Δ.snoc .unit)) (ρ.snoc y)) :=
  FreeReqProofs.mrun_req send_eff v.derivation _ ρ (FreeReqProofs.mrun_free ch v ρ)

/-- **A pure output is not the original input.** -/
theorem hash_separates (d₁ : Derivation FOp Γ₀ oneAtom direct .unit)
    (d₂ : Derivation FOp Γ₀ oneAtom original .unit) : ¬ ValidAt false d₁ d₂ := by
  intro h
  have htot : ChoiceTotal false (SumPayloadProofs.leftChoice (α := Unit) (Φ := FOp)) :=
    fun g hg _ => SumPayloadProofs.leftChoice_total pureSum g hg
  have run := SumPayloadProofs.mrun_of_validAt (SumPayloadProofs.choice_pure htot) h env1
  let u : Derivation FOp Γ₀ (oneAtom.snoc .unit) .unit .unit := .unit
  let D₁ : Derivation FOp Γ₀ oneAtom direct .unit := .let₁ (.op (f := FOp.send) (hashF xF).derivation) u
  let D₂ : Derivation FOp Γ₀ oneAtom original .unit := .let₁ (.op (f := FOp.send) xF.derivation) u
  have r := (ShapeTreeProofs.runs_eq D₁ d₁ _ htot env1 env1_separated).trans
    (run.trans (ShapeTreeProofs.runs_eq d₂ D₂ _ htot env1 env1_separated))
  have r₁ := run_send SumPayloadProofs.leftChoice (hashF xF) env1
  have r₂ := run_send SumPayloadProofs.leftChoice xF env1
  obtain ⟨-, hv⟩ := ClosureProofs.heads (r₁.symm.trans (r.trans r₂))
  have e := eq_of_heq hv
  change Code.app _ _ = (Code.input 0 : Code FOp) at e
  cases e

theorem hash_separates_native : ¬ AbortEquiv (false : Bool) Γ₀ oneAtom direct original .unit := by
  intro hab
  obtain ⟨d₁⟩ := Derivation.ofHasType
    (.let₁ (.op (.op .bv)) .unit : HasType FOp Γ₀ oneAtom direct .unit)
  obtain ⟨d₂⟩ := Derivation.ofHasType
    (.let₁ (.op .bv) .unit : HasType FOp Γ₀ oneAtom original .unit)
  exact hash_separates d₁ d₂ (validAt_of_abortEquiv _ _ hab)

end Sep

section Collide

/-- The slots hold distinct codes. -/
theorem collide_separated : Separated collideEnv := by
  intro i j a b hi hj h
  have hh : HEq (collideEnv i) (collideEnv j) :=
    (cast_heq _ _).symm.trans ((heq_of_eq h).trans (cast_heq _ _))
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso; cases eq_of_heq hh)

/-- **Separation of slots does not make symbolic values injective.** At the
separated environment `collideEnv`, the slot `y` and the call `hash(x)`
evaluate to the same code. Input environments (`FreeReqProofs.Inputs`)
exclude this. -/
theorem collide_not_injective :
    ¬ Function.Injective (Free.eval (pe := (false : Bool)) collideEnv :
      Free FOp (false : Bool) twoAtom (.base ()) → CVal Unit FOp (.base ())) := by
  intro hinj
  have e := @hinj (.var 0 () rfl) (hashF (.var 1 () rfl)) rfl
  cases e

end Collide

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.FreeArgExample.ExampleProofs
