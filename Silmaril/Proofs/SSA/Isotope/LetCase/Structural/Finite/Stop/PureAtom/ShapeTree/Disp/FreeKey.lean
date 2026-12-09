module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.FreeKey.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.Src

/-! # Proofs for dispatch keys on pure outputs -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.FreeKeyExample.ExampleProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open ShapeTreeProofs (SCtx)
open ClosureProofs (upd upd_self)
open MixedProofs (cpullEnv)

theorem hash_pure : IsPure (false : Bool) KOp.hash := rfl
theorem test_pure : IsPure (false : Bool) KOp.test := rfl
theorem ping_eff : ¬ IsPure (false : Bool) KOp.ping := fun h => by cases h
theorem keep_eff : ¬ IsPure (false : Bool) KOp.keep := fun h => by cases h
theorem hash_prod : ProdTy (instrTrg (τ := Ty Unit) KOp.hash) := True.intro

theorem pureSum : PureSum (α := Unit) (Φ := KOp) false := by
  intro f hf
  cases f with
  | hash => exact trivial
  | test => exact ⟨trivial, trivial⟩
  | ping => exact absurd hf ping_eff
  | keep => exact absurd hf keep_eff

/-- `hash(v)`. -/
abbrev hashF {n : Nat} {Δ : BoundCtx (Ty Unit) n} (v : Free KOp (false : Bool) Δ (.base ())) :
    Free KOp (false : Bool) Δ (.base ()) :=
  .app KOp.hash rfl hash_prod () (.here ()) v

abbrev xF : Free KOp (false : Bool) oneAtom (.base ()) := .var 0 () rfl

section Source

theorem keep_src {n : Nat} {Δ : BoundCtx (Ty Unit) n} (v : Free KOp (false : Bool) Δ (.base ())) :
    DispSrc (false : Bool) Δ .unit (keepT v.term) :=
  .req KOp.keep v keep_eff .unit (fun sh => match sh with
    | .unit => .ret .unit .unit trivial)

theorem unit_src {n : Nat} {Δ : BoundCtx (Ty Unit) n} :
    DispSrc (false : Bool) Δ .unit (.unit : Tm Empty KOp n) :=
  .ret .unit .unit trivial

/-- `case test(hash(x)) of …` is a source witness, its key a pure output. -/
theorem caseProg_src : DispSrc (false : Bool) oneAtom .unit caseProg :=
  .case KOp.test (hashF xF) test_trg test_pure (.let₁ (.op .bv) .unit) .unit
    (fun sh => match sh with
      | .unit => keep_src xF)
    (fun sh => match sh with
      | .unit => unit_src)

/-- `let q = test(hash(x)) in case q of …` is a source witness. -/
theorem letProg_src : DispSrc (false : Bool) oneAtom .unit letProg :=
  .pureBind KOp.test (hashF xF) test_trg test_pure (.case .bv (.let₁ (.op .bv) .unit) .unit)
    (fun sh => match sh with
      | .inl .unit => by
        show DispSrc (false : Bool) oneAtom .unit (.case (.inl .unit) (keepT (.bv 1)) .unit)
        exact .caseInl (B := .unit) .unit
          (.let₁ (.op (.bv : HasType KOp Γ₀ (oneAtom.snoc .unit) (.bv 1) _)) .unit)
          (.unit : HasType KOp Γ₀ (oneAtom.snoc .unit) .unit .unit)
          (.beta .unit .unit (.let₁ (.op (.bv : HasType KOp Γ₀ (oneAtom.snoc .unit) (.bv 1) _)) .unit)
            (keep_src xF))
      | .inr .unit => by
        show DispSrc (false : Bool) oneAtom .unit (.case (.inr .unit) (keepT (.bv 1)) .unit)
        exact .caseInr (A := .unit) .unit
          (.let₁ (.op (.bv : HasType KOp Γ₀ (oneAtom.snoc .unit) (.bv 1) _)) .unit)
          (.unit : HasType KOp Γ₀ (oneAtom.snoc .unit) .unit .unit) (.beta .unit .unit .unit unit_src))

/-- **Completeness** for two independently given programs keyed on a pure
output. -/
theorem complete (d₁ : Derivation KOp Γ₀ oneAtom caseProg .unit) (d₂ : Derivation KOp Γ₀ oneAtom letProg .unit) :
    AbortEquiv (false : Bool) Γ₀ oneAtom caseProg letProg .unit ↔ ValidAt false d₁ d₂ :=
  DispSrcProofs.dispSrc_iff pureSum d₁ d₂ caseProg_src letProg_src

end Source

section Prune

abbrev shA : Shape (Ty.base () : Ty Unit) := .atom ()

/-- The pin `test(hash(x)) = inl ()`. -/
noncomputable abbrev c₁ : SCtx KOp (false : Bool) oneAtom .unit oneAtom :=
  SCtx.root.pinL KOp.test (hashF xF) test_trg Shape.unit (fun _ => .unit) (fun _ => .unit) .unit .unit

/-- Then the request `r ← ping(x)`. -/
noncomputable abbrev c₂ : SCtx KOp (false : Bool) oneAtom .unit twoAtom :=
  c₁.req KOp.ping (.bv 0) (.bv : HasType KOp Γ₀ oneAtom (.bv 0) (oneAtom.get 0)) shA (fun _ => .unit)
    (fun _ => .unit)

theorem c₂_ok : c₂.OK (false : Bool) := ⟨ping_eff, ⟨test_pure, trivial⟩, .bv, trivial⟩

theorem fill_eq (X : Tm Empty KOp 2) : c₂.fill X = progOf X := by
  have h1 : Shape.disp (instrTrg (τ := Ty Unit) KOp.ping) oneAtom
      (upd (F := fun s => Tm Empty KOp (s.extend oneAtom).1) (fun _ => Tm.unit) shA X) = X := by
    change upd (F := fun s => Tm Empty KOp (s.extend oneAtom).1) (fun _ => Tm.unit) shA X shA = X
    exact upd_self _ _ _
  have h2 : ∀ Y : Tm Empty KOp (Shape.unit.extend oneAtom).1,
      Shape.disp (Ty.unit : Ty Unit) oneAtom
        (upd (F := fun s => Tm Empty KOp (s.extend oneAtom).1) (fun _ => Tm.unit) Shape.unit Y) = Tm.lift Y :=
    fun Y => congrArg Tm.lift (upd_self (F := fun s => Tm Empty KOp (s.extend oneAtom).1) _ _ _)
  simp only [SCtx.fill]
  rw [h1]
  exact congrArg (fun z => (Tm.case (Tm.op KOp.test (Tm.op KOp.hash (Tm.bv 0))) z .unit : Tm Empty KOp 1))
    (h2 _)

/-- The known pin, carried past the request. -/
theorem known : ((⟨KOp.test, ((hashF xF).rename (Shape.unit.weaken oneAtom)).rename
      (shA.weaken (Shape.unit.extend oneAtom).2)⟩ : FreeReqProofs.FQuery KOp (false : Bool) twoAtom),
    ((Tm.inl (Shape.unit.symbol oneAtom).term : Tm Empty KOp 1).rename
      (shA.weaken (Shape.unit.extend oneAtom).2).toFun)) ∈ c₂.kn :=
  List.mem_map.mpr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩

abbrev Zr : Tm Empty KOp 3 := .case (.bv 0) (keepT (.bv 3)) .unit

theorem Zr_typed : HasType KOp Γ₀ (twoAtom.snoc (instrTrg (τ := Ty Unit) KOp.test)) Zr .unit :=
  .case .bv (.let₁ (.op .bv) .unit) .unit

theorem red : Equiv (false : Bool) Γ₀ twoAtom (.case (.inl .unit) (keepT (.bv 2)) .unit) pruned .unit :=
  (Equiv.caseBetaL (B := .unit) .unit (.let₁ (.op .bv) .unit)
    (.unit : HasType KOp Γ₀ (twoAtom.snoc .unit) .unit .unit)).trans
    (Equiv.letBeta .unit .unit (.let₁ (.op .bv) .unit))

/-- **A known key is read after an intervening request.** Under the pin
`test(hash(x)) = inl ()` and after `r ← ping(x)`, testing `test(hash(x))`
again takes its `inl` branch natively. -/
theorem retest_pruned : AbortEquiv (false : Bool) Γ₀ oneAtom (progOf retest) (progOf pruned) .unit := by
  rw [← fill_eq, ← fill_eq]
  have E : AbortEquiv (false : Bool) Γ₀ oneAtom (c₂.fill retest)
      (c₂.fill (.case (.inl .unit) (keepT (.bv 2)) .unit)) .unit :=
    ShapeTreeProofs.known_subst c₂ c₂_ok known Zr_typed
  exact E.trans (SCtx.fill_abort c₂ (.equiv red))

end Prune

section Collide

/-- Two pins on syntactically distinct keys over `x, y`: `test(hash(x)) = inl ()`
and then `test(y) = inr ()`. -/
noncomputable abbrev cd : SCtx KOp (false : Bool) twoAtom .unit
    (Shape.unit.extend (Shape.unit.extend twoAtom).2).2 :=
  (SCtx.root.pinL KOp.test (hashF (.var 1 () rfl : Free KOp (false : Bool) twoAtom (.base ()))) test_trg Shape.unit (fun _ => .unit) (fun _ => .unit)
    .unit .unit).pinR KOp.test (Free.var 0 () rfl : Free KOp (false : Bool) twoAtom (.base ())) test_trg .unit .unit Shape.unit (fun _ => .unit)
      (fun _ => .unit)

theorem cd_fresh : cd.Fresh := by
  refine ⟨?_, ?_, trivial⟩
  · intro h
    simp only [SCtx.kn, FreeReqProofs.liftF, List.map_nil, List.nil_append] at h
    obtain ⟨p, hp, hq⟩ := List.mem_map.mp h
    cases List.mem_singleton.mp hp
    have ht := congrArg (fun q : FreeReqProofs.FQuery KOp (false : Bool) _ => q.arg.term) hq
    cases ht
  · simp [SCtx.kn]

/-- **Distinct keys are realized at input environments.** -/
theorem cd_realizable (ρ : BoundEnv (CVal Unit KOp) (Shape.unit.extend (Shape.unit.extend twoAtom).2).2)
    (sep : Separated ρ) (inp : FreeReqProofs.Inputs ρ) :
    ∃ ch : Choice Unit KOp, ChoiceTotal false ch ∧ SCtx.compat false ch cd ρ :=
  SCtx.realize (ShapeTreeProofs.pureInhabited_of_pureSum pureSum) cd cd_fresh ρ sep inp

theorem collide_separated : Separated collideEnv := by
  intro i j a b hi hj h
  have hh : HEq (collideEnv i) (collideEnv j) :=
    (cast_heq _ _).symm.trans ((heq_of_eq h).trans (cast_heq _ _))
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso; cases eq_of_heq hh)

/-- **The keys collide at a merely separated environment.** Where `y` holds
the code of `hash(x)`, no choice is compatible with both pins: the two keys
are not identified, and realization is claimed only at input environments. -/
theorem cd_collide (ch : Choice Unit KOp) : ¬ SCtx.compat false ch cd collideEnv := by
  rintro ⟨⟨-, hL⟩, hR⟩
  have h₀ := hR.symm.trans hL
  have h₁ := eq_of_heq ((cast_heq _ _).symm.trans ((heq_of_eq (Option.some.inj h₀)).trans (cast_heq _ _)))
  cases h₁

end Collide

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.FreeKeyExample.ExampleProofs
