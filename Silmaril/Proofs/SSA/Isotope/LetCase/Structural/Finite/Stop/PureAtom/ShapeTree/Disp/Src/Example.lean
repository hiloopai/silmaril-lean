module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.Src.Example.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.Src

/-! # Proofs for source terms over a nested sum-of-product pure result -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SrcExample.ExampleProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)

theorem look_pure : IsPure (false : Bool) SOp.look := rfl
theorem ping_eff : ¬ IsPure (false : Bool) SOp.ping := fun h => by cases h
theorem send_eff : ¬ IsPure (false : Bool) SOp.send := fun h => by cases h
theorem keep_eff : ¬ IsPure (false : Bool) SOp.keep := fun h => by cases h

theorem pureSum : PureSum (α := Unit) (Φ := SOp) false := by
  intro f hf
  cases f with
  | look => exact ⟨⟨trivial, trivial⟩, trivial, trivial⟩
  | ping => exact absurd hf ping_eff
  | send => exact absurd hf send_eff
  | keep => exact absurd hf keep_eff

section Witnesses

variable {n : Nat} {Γ : BoundCtx (Ty Unit) n}

/-- A request on a symbol, as a request on its canonical symbolic value. -/
theorem req_sym {C : Ty Unit} (g : SOp) (a : Symbol Γ (instrSrc (τ := Ty Unit) g)) {k : Tm Empty SOp (n + 1)}
    (hg : ¬ IsPure (false : Bool) g) (hk : HasType SOp Γ₀ (Γ.snoc (instrTrg (τ := Ty Unit) g)) k C)
    (h : ∀ sh : Shape (instrTrg (τ := Ty Unit) g), DispSrc (false : Bool) (sh.extend Γ).2 C (sh.open Γ k)) :
    DispSrc (false : Bool) Γ C (.let₁ (.op g a.term) k) := by
  have h' := DispSrc.req (pe := (false : Bool)) g (Free.ofSymbol a) hg hk h
  rwa [MixedProofs.ofSymbol_term] at h'

theorem send_src (v : Symbol Γ S) : DispSrc (false : Bool) Γ .unit (sendT v.term) :=
  req_sym SOp.send v send_eff .unit (fun sh => match sh with
    | .unit => .ret .unit .unit trivial)

theorem lift_term {X A : Ty Unit} (v : Symbol Γ A) :
    (Tm.lift v.term : Tm Empty SOp (n + 1)) = (v.rename (BoundCtx.Renaming.succ Γ X)).term := by
  rw [Symbol.rename_term]
  rfl

/-- `r ← ping(x); send(v); ()`. -/
theorem pingSend_src (x : Symbol Γ (.base ())) (v : Symbol Γ S) :
    DispSrc (false : Bool) Γ .unit (.let₁ (.op .ping x.term) (sendT (Tm.lift v.term))) := by
  refine req_sym SOp.ping x ping_eff ?_ (fun sh => ?_)
  · rw [lift_term (X := .base ())]
    exact .let₁ (ControlLeavesProofs.reqTyped SOp.send _) .unit
  · match sh with
    | .atom () =>
      show DispSrc (false : Bool) (Γ.snoc (.base ())) .unit
        ((Shape.atom () : Shape (Ty.base () : Ty Unit)).open Γ (sendT (Tm.lift v.term)))
      rw [atom_open, lift_term (X := .base ())]
      exact send_src _

/-- `r ← ping(x); case look(x) of inl p ⇒ send(inl p); () | inr w ⇒ send(inr w); ()`. -/
theorem pingRetest_src (x : Symbol Γ (.base ())) :
    DispSrc (false : Bool) Γ .unit (.let₁ (.op .ping x.term)
      (.case (.op .look (Tm.lift x.term)) (sendT (.inl (.bv 0))) (sendT (.inr (.bv 0))))) := by
  have hl : ∀ {m : Nat} {Γ' : BoundCtx (Ty Unit) m},
      HasType SOp Γ₀ (Γ'.snoc prodTy) (sendT (.inl (.bv 0))) .unit :=
    .let₁ (.op (.inl .bv)) .unit
  have hr : ∀ {m : Nat} {Γ' : BoundCtx (Ty Unit) m},
      HasType SOp Γ₀ (Γ'.snoc innerTy) (sendT (.inr (.bv 0))) .unit :=
    .let₁ (.op (.inr .bv)) .unit
  refine req_sym SOp.ping x ping_eff ?_ (fun sh => ?_)
  · rw [lift_term (X := .base ())]
    exact .case (opDerivation look_trg (x.rename _).derivation).toHasType hl hr
  · match sh with
    | .atom () =>
      show DispSrc (false : Bool) (Γ.snoc (.base ())) .unit
        ((Shape.atom () : Shape (Ty.base () : Ty Unit)).open Γ
          (.case (.op .look (Tm.lift x.term)) (sendT (.inl (.bv 0))) (sendT (.inr (.bv 0)))))
      rw [atom_open, lift_term (X := .base ()),
        ← MixedProofs.ofSymbol_term (pe := (false : Bool)) (x.rename (BoundCtx.Renaming.succ Γ (.base ())))]
      exact .case SOp.look (Free.ofSymbol (x.rename _)) look_trg look_pure hl hr
        (fun sh => send_src (Symbol.inl (sh.symbol _))) (fun sh => send_src (Symbol.inr (sh.symbol _)))

abbrev x0 : Symbol oneAtom (.base ()) := .var 0 () rfl
/-- The key argument `x`, as a canonical symbolic value. -/
abbrev xF : Free SOp (false : Bool) oneAtom (.base ()) := .var 0 () rfl

theorem orig_src : DispSrc (false : Bool) oneAtom .unit orig :=
  .pureBind SOp.look xF look_trg look_pure (.let₁ (.op .bv) (.let₁ (.op .bv) .unit))
    (fun sh => pingSend_src (x0.rename (sh.weaken oneAtom)) (sh.symbol oneAtom))

theorem recon_src : DispSrc (false : Bool) oneAtom .unit recon :=
  .case SOp.look xF look_trg look_pure (.let₁ (.op .bv) (.let₁ (.op (.inl .bv)) .unit))
    (.let₁ (.op .bv) (.let₁ (.op (.inr .bv)) .unit))
    (fun sh => pingSend_src (x0.rename (sh.weaken oneAtom)) (Symbol.inl (sh.symbol oneAtom)))
    (fun sh => pingSend_src (x0.rename (sh.weaken oneAtom)) (Symbol.inr (sh.symbol oneAtom)))

theorem retest_src : DispSrc (false : Bool) oneAtom .unit retest :=
  .pureBind SOp.look xF look_trg look_pure
    (.let₁ (.op .bv) (.case (.op .bv) (.let₁ (.op (.inl .bv)) .unit) (.let₁ (.op (.inr .bv)) .unit)))
    (fun sh => pingRetest_src (x0.rename (sh.weaken oneAtom)))

end Witnesses

section Native

/-- The whole result sent after a request is the per-tag reconstruction. -/
theorem orig_recon : Equiv (false : Bool) Γ₀ oneAtom orig recon .unit :=
  ClosureProofs.sum_eta SOp.look x0 look_trg (.let₁ (.op .bv) (.let₁ (.op .bv) .unit))

/-- The same call tested again after the request is the bound result. -/
theorem retest_reuse : Equiv (false : Bool) Γ₀ oneAtom retest retestQ .unit :=
  ShapeTreeProofs.pure_reuse (K := .let₁ (.op .ping (.bv 2))
      (.case (.bv 1) (sendT (.inl (.bv 0))) (sendT (.inr (.bv 0))))) .look x0 look_pure
    (.let₁ (.op .bv) (.case .bv (.let₁ (.op (.inl .bv)) .unit) (.let₁ (.op (.inr .bv)) .unit)))

end Native

theorem complete (d₁ : Derivation SOp Γ₀ oneAtom orig .unit) (d₂ : Derivation SOp Γ₀ oneAtom retest .unit) :
    AbortEquiv (false : Bool) Γ₀ oneAtom orig retest .unit ↔ ValidAt false d₁ d₂ :=
  DispSrcProofs.dispSrc_iff pureSum d₁ d₂ orig_src retest_src

section Sep

open ShapeTreeProofs (SCtx)
open ClosureProofs (upd upd_self)

abbrev shP : Shape prodTy := .pair (.atom ()) (.atom ())
abbrev c3 : BoundCtx (Ty Unit) 3 := ((oneAtom.snoc (.base ())).snoc (.base ()))
/-- The pair branch of `keepOn i`. -/
abbrev La (i : Fin 4) : Tm Empty SOp 2 := .let₂ (.bv 0) (.let₁ (.op .keep (.bv i)) .unit)

theorem La_typed (i : Fin 4) (hi : (((oneAtom.snoc prodTy).snoc (.base ())).snoc (.base ())).get i = .base ()) :
    HasType SOp Γ₀ (oneAtom.snoc prodTy) (La i) .unit :=
  have h : HasType SOp Γ₀ (((oneAtom.snoc prodTy).snoc (.base ())).snoc (.base ())) (.bv i)
      ((((oneAtom.snoc prodTy).snoc (.base ())).snoc (.base ())).get i) := .bv
  have h' : HasType SOp Γ₀ (((oneAtom.snoc prodTy).snoc (.base ())).snoc (.base ())) (.bv i) (.base ()) := by
    rw [hi] at h; exact h
  .let₂ .bv (.let₁ (.op (f := SOp.keep) h') .unit)

theorem shape_eq (s : Shape prodTy) : s = shP :=
  match s with
  | .pair (.atom ()) (.atom ()) => rfl

/-- The pin `look(x) = inl (a, b)` with the `a`-branch kept for other shapes. -/
noncomputable abbrev cK : SCtx SOp false oneAtom .unit c3 :=
  SCtx.root.pinL SOp.look xF look_trg shP (fun s => s.open oneAtom (La 1))
    (fun s => s.open_typed (La_typed 1 rfl)) .unit .unit

theorem fill_keep (i : Fin 4) (hi : (((oneAtom.snoc prodTy).snoc (.base ())).snoc (.base ())).get i = .base ()) :
    AbortEquiv (false : Bool) Γ₀ oneAtom (keepOn i) (cK.fill (shP.open oneAtom (La i))) .unit := by
  have e : upd (F := fun s => Tm Empty SOp (s.extend oneAtom).1) (fun s => s.open oneAtom (La 1)) shP
      (shP.open oneAtom (La i)) = fun s => s.open oneAtom (La i) := funext fun s => by
    obtain rfl := shape_eq s
    exact upd_self _ _ _
  show AbortEquiv _ _ _ _ (Tm.case (.op SOp.look x0.term) (Shape.disp prodTy oneAtom (upd
    (F := fun s => Tm Empty SOp (s.extend oneAtom).1) (fun s => s.open oneAtom (La 1)) shP
      (shP.open oneAtom (La i)))) .unit) _
  rw [e]
  exact Refinement.case (Refinement.refl (opDerivation look_trg x0.derivation).toHasType)
    (ShapeDispProofs.disp_eta _ (La_typed i hi)) (Refinement.refl .unit)

abbrev ci (k : Nat) : CVal Unit SOp (.base ()) := (Code.input k : Code SOp)

/-- `x, b, a` read as `input 0, 1, 2`. -/
@[expose] noncomputable def env3 : BoundEnv (CVal Unit SOp) c3 :=
  ((BoundEnv.snoc (fun i => i.elim0) (ci 0) : BoundEnv (CVal Unit SOp) oneAtom).snoc (ci 1) :
    BoundEnv (CVal Unit SOp) (oneAtom.snoc (.base ()))).snoc (ci 2)

theorem env3_inputs : FreeReqProofs.Inputs env3 := by
  intro i a hi
  cases a
  fin_cases i <;> exact ⟨_, rfl⟩

theorem env3_separated : Separated env3 := by
  intro i j a b hi hj h
  have hh : HEq (env3 i) (env3 j) := (cast_heq _ _).symm.trans ((heq_of_eq h).trans (cast_heq _ _))
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso; exact absurd (Code.input.inj (eq_of_heq hh)) (by decide))

section Red

/-- Keeping the left component `a` is `keep(a)`. -/
theorem redA : Equiv (false : Bool) Γ₀ c3 (shP.open oneAtom (La 1))
    (.let₁ (.op .keep (Symbol.var 0 () rfl : Symbol c3 (.base ())).term) .unit) .unit := by
  have b0 : HasType SOp Γ₀ c3 (.bv 0) (.base ()) := .bv
  have b1 : HasType SOp Γ₀ c3 (.bv 1) (.base ()) := .bv
  have hk : HasType SOp Γ₀ ((c3.snoc (.base ())).snoc (.base ())) (.let₁ (.op SOp.keep (.bv 1)) .unit) .unit :=
    .let₁ (.op .bv) .unit
  refine (Equiv.pairBeta b0 b1 hk).trans ?_
  refine (Equiv.letBeta .bv b0 (.let₁ (.bv : HasType SOp Γ₀ (c3.snoc (.base ())) (.bv 2) _) hk)).trans ?_
  exact Equiv.letBeta .bv b1 (.let₁ (.op (.bv : HasType SOp Γ₀ (c3.snoc (.base ())) (.bv 1) _)) .unit)

/-- Keeping the right component `b` is `keep(b)`. -/
theorem redB : Equiv (false : Bool) Γ₀ c3 (shP.open oneAtom (La 0))
    (.let₁ (.op .keep (Symbol.var 1 () rfl : Symbol c3 (.base ())).term) .unit) .unit := by
  have b0 : HasType SOp Γ₀ c3 (.bv 0) (.base ()) := .bv
  have b1 : HasType SOp Γ₀ c3 (.bv 1) (.base ()) := .bv
  have hk : HasType SOp Γ₀ ((c3.snoc (.base ())).snoc (.base ())) (.let₁ (.op SOp.keep (.bv 0)) .unit) .unit :=
    .let₁ (.op .bv) .unit
  refine (Equiv.pairBeta b0 b1 hk).trans ?_
  refine (Equiv.letBeta .bv b0 (.let₁ (.bv : HasType SOp Γ₀ (c3.snoc (.base ())) (.bv 2) _) hk)).trans ?_
  exact Equiv.letBeta .bv b1 (.let₁ (.op (.bv : HasType SOp Γ₀ (c3.snoc (.base ())) (.bv 0) _)) .unit)

end Red

/-- **A changed nested component separates.** Keeping `a` or `b` of the
pair payload of `look(x)` are not valid: under the realized pin
`look(x) = inl (a, b)` at a separated environment the two requests carry
different atoms. -/
theorem keep_separates (dA : Derivation SOp Γ₀ oneAtom keepA .unit)
    (dB : Derivation SOp Γ₀ oneAtom keepB .unit) : ¬ ValidAt false dA dB := by
  intro h
  let eA : Derivation SOp Γ₀ c3 (shP.open oneAtom (La 1)) .unit :=
    Classical.choice (Derivation.ofHasType (shP.open_typed (La_typed 1 rfl)))
  let eB : Derivation SOp Γ₀ c3 (shP.open oneAtom (La 0)) .unit :=
    Classical.choice (Derivation.ofHasType (shP.open_typed (La_typed 0 rfl)))
  let DA : Derivation SOp Γ₀ oneAtom (cK.fill (shP.open oneAtom (La 1))) .unit :=
    Classical.choice (Derivation.ofHasType (SCtx.fill_typed cK eA.toHasType))
  let DB : Derivation SOp Γ₀ oneAtom (cK.fill (shP.open oneAtom (La 0))) .unit :=
    Classical.choice (Derivation.ofHasType (SCtx.fill_typed cK eB.toHasType))
  have H : ∀ ch : Choice Unit SOp, ChoiceTotal false ch → ∀ ρ : BoundEnv (CVal Unit SOp) oneAtom,
      Separated ρ → mrun (choiceModel false ch) DA ρ = mrun (choiceModel false ch) DB ρ :=
    fun ch htot ρ sep =>
      (ReplyQueryProofs.choiceRuns_of_abortEquiv DA dA (AbortEquiv.symm (fill_keep 1 rfl)) ch htot ρ sep).trans
        ((SumPayloadProofs.mrun_of_validAt (SumPayloadProofs.choice_pure htot) h ρ).trans
          (ReplyQueryProofs.choiceRuns_of_abortEquiv dB DB (fill_keep 0 rfl) ch htot ρ sep))
  obtain ⟨ch, htot, hcp⟩ := SCtx.realize (ShapeTreeProofs.pureInhabited_of_pureSum pureSum) cK ⟨fun h => by simp [SCtx.kn] at h, trivial⟩ env3
    env3_separated env3_inputs
  have run := SCtx.desc cK ⟨look_pure, trivial⟩ eA eB DA DB H ch htot env3 env3_separated hcp
  let uD : Derivation SOp Γ₀ (c3.snoc .unit) .unit .unit := .unit
  let kA : Derivation SOp Γ₀ c3 (.let₁ (.op .keep (Symbol.var 0 () rfl : Symbol c3 (.base ())).term) .unit) .unit :=
    .let₁ (.op (f := SOp.keep) (Symbol.var 0 () rfl : Symbol c3 (.base ())).derivation) uD
  let kB : Derivation SOp Γ₀ c3 (.let₁ (.op .keep (Symbol.var 1 () rfl : Symbol c3 (.base ())).term) .unit) .unit :=
    .let₁ (.op (f := SOp.keep) (Symbol.var 1 () rfl : Symbol c3 (.base ())).derivation) uD
  have r := (ReplyQueryProofs.choiceRuns_of_abortEquiv kA eA (.equiv redA.symm) ch htot env3 env3_separated).trans
    (run.trans (ReplyQueryProofs.choiceRuns_of_abortEquiv eB kB (.equiv redB) ch htot env3 env3_separated))
  have rA := ReplyQueryProofs.mrun_request (ch := ch) keep_eff (Symbol.var 0 () rfl : Symbol c3 (.base ())) uD env3
  have rB := ReplyQueryProofs.mrun_request (ch := ch) keep_eff (Symbol.var 1 () rfl : Symbol c3 (.base ())) uD env3
  obtain ⟨-, hx⟩ := ClosureProofs.heads (rA.symm.trans (r.trans rB))
  have hs := MultiQueryProofs.symbol_eval_injective (pe := (false : Bool)) env3_separated (eq_of_heq hx)
  exact absurd (Symbol.var.inj hs) (by decide)

/-- Native form. -/
theorem keep_separates_native : ¬ AbortEquiv (false : Bool) Γ₀ oneAtom keepA keepB .unit := by
  intro hab
  obtain ⟨dA⟩ := Derivation.ofHasType
    (.case (opDerivation look_trg x0.derivation).toHasType (La_typed 1 rfl) (.unit : HasType SOp Γ₀ (oneAtom.snoc innerTy) .unit .unit) :
      HasType SOp Γ₀ oneAtom keepA .unit)
  obtain ⟨dB⟩ := Derivation.ofHasType
    (.case (opDerivation look_trg x0.derivation).toHasType (La_typed 0 rfl) (.unit : HasType SOp Γ₀ (oneAtom.snoc innerTy) .unit .unit) :
      HasType SOp Γ₀ oneAtom keepB .unit)
  exact keep_separates dA dB (validAt_of_abortEquiv _ _ hab)

end Sep

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SrcExample.ExampleProofs
