module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TwoSeg.Example.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TwoSeg

/-! # Proofs for tests before and after a request -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TwoSeg.Example.ExampleProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open SumPayloadProofs (pinChoice leftChoice)

theorem relay_effectful : ¬ IsPure (false : Bool) SegOp.relay := fun h => by cases h
theorem send_effectful : ¬ IsPure (false : Bool) SegOp.send := fun h => by cases h

theorem pureSum : PureSum (α := Unit) (Φ := SegOp) false := by
  intro f hf
  cases f with
  | find => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | look => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | relay => cases hf
  | send => cases hf

theorem findOnly_pure : findOnly.TestsPure false := ⟨rfl, trivial, trivial⟩
theorem lookFind_pure : lookFind.TestsPure false := ⟨rfl, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩⟩

theorem sendLeaf_ok {m : Nat} {Θ : BoundCtx (Ty Unit) m} (j : Fin m) (hj : Θ.get j = .base ()) :
    (sendLeaf j hj).OK (false : Bool) := ⟨⟨send_effectful, trivial⟩, .unit, trivial⟩

theorem doneLeaf_ok {m : Nat} {Θ : BoundCtx (Ty Unit) m} :
    (doneLeaf (Θ := Θ)).OK (false : Bool) := ⟨trivial, .unit, trivial⟩

section Leaves

variable {n : Nat} {Γ : BoundCtx (Ty Unit) n}

theorem reply_keys {T : TestTree SegOp (Γ.snoc (.base ())) (Γ.snoc (.base ()))}
    (h : ∀ k ∈ T.keys, k = findR ∨ k = lookR) : ∀ k ∈ T.keys, k.UsesTop := fun k hk => by
  rcases h k hk with rfl | rfl <;> rfl

theorem relayFindLook_ok (j : Fin n) (hj : Γ.get j = .base ()) :
    (relayFindLook j hj).OK (false : Bool) :=
  ⟨relay_effectful, ⟨rfl, ⟨rfl, trivial, trivial⟩, trivial⟩, reply_keys (by
      intro k hk
      simp [relayFindLook, findLookR, TestTree.keys] at hk
      exact hk),
    ⟨⟨sendLeaf_ok _ _, sendLeaf_ok _ _⟩, doneLeaf_ok⟩⟩

theorem relayLookFind_ok (j : Fin n) (hj : Γ.get j = .base ()) :
    (relayLookFind j hj).OK (false : Bool) :=
  ⟨relay_effectful, ⟨rfl, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩⟩, reply_keys (by
      intro k hk
      simp [relayLookFind, lookFindR, TestTree.keys] at hk
      rcases hk with h | h <;> simp [h]),
    ⟨⟨sendLeaf_ok _ _, doneLeaf_ok⟩, ⟨sendLeaf_ok _ _, doneLeaf_ok⟩⟩⟩

theorem relayDone_ok (j : Fin n) (hj : Γ.get j = .base ()) : (relayDone j hj).OK (false : Bool) :=
  ⟨relay_effectful, trivial, (fun _ h => by cases h), doneLeaf_ok⟩

end Leaves

theorem oneFirst_ok : findOnly.ReqOK false oneFirst := ⟨relayFindLook_ok _ _, relayDone_ok _ _⟩

theorem twoFirst_ok : lookFind.ReqOK false twoFirst :=
  ⟨⟨relayLookFind_ok _ _, relayDone_ok _ _⟩, ⟨relayLookFind_ok _ _, relayDone_ok _ _⟩⟩

theorem twoFirstX_ok : lookFind.ReqOK false twoFirstX :=
  ⟨⟨relayLookFind_ok _ _, relayDone_ok _ _⟩, ⟨relayLookFind_ok _ _, relayDone_ok _ _⟩⟩

section Equal

theorem tfind {n : Nat} (Γ : BoundCtx (Ty Unit) n) (j : Fin n) (hj : Γ.get j = .base ()) :
    HasType SegOp Γ₀ Γ (.op .find (.bv j)) ansTy :=
  (opDerivation find_trg (varDerivation (Φ := SegOp) (Δ := Γ) j hj)).toHasType

theorem tlook {n : Nat} (Γ : BoundCtx (Ty Unit) n) (j : Fin n) (hj : Γ.get j = .base ()) :
    HasType SegOp Γ₀ Γ (.op .look (.bv j)) ansTy :=
  (opDerivation look_trg (varDerivation (Φ := SegOp) (Δ := Γ) j hj)).toHasType

theorem trelay {n : Nat} (Γ : BoundCtx (Ty Unit) n) (j : Fin n) (hj : Γ.get j = .base ()) :
    HasType SegOp Γ₀ Γ (.op .relay (.bv j)) (.base ()) :=
  (Derivation.op (f := SegOp.relay) (varDerivation (Φ := SegOp) (Δ := Γ) j hj) :
    Derivation SegOp Γ₀ Γ _ _).toHasType

theorem tsend {n : Nat} (Γ : BoundCtx (Ty Unit) n) (j : Fin n) (hj : Γ.get j = .base ()) :
    HasType SegOp Γ₀ Γ (.let₁ (.op .send (.bv j)) .unit) .unit :=
  .let₁ (Derivation.op (f := SegOp.send) (varDerivation (Φ := SegOp) (Δ := Γ) j hj) :
    Derivation SegOp Γ₀ Γ _ _).toHasType .unit

abbrev c1 : BoundCtx (Ty Unit) 2 := oneAtom.snoc (.base ())
abbrev c2 : BoundCtx (Ty Unit) 3 := c1.snoc (.base ())
abbrev c3 : BoundCtx (Ty Unit) 4 := c2.snoc (.base ())

/-- `find(r)`, then send `b` or stop, over `x, ·, a, r`. -/
abbrev afterReply : Tm Empty SegOp 4 := .case (.op .find (.bv 0)) (.let₁ (.op .send (.bv 0)) .unit) .unit

theorem afterReply_typed (Θ : BoundCtx (Ty Unit) 4) (h : Θ.get 0 = .base ()) :
    HasType SegOp Γ₀ Θ afterReply .unit :=
  .case (tfind Θ 0 h) (tsend (Θ.snoc (.base ())) 0 rfl) .unit

/-- The common program: `case find(x) of inl a ⇒ r ← relay(a); case find(r)
of inl b ⇒ send(b) | …`. -/
abbrev base : Tm Empty SegOp 1 :=
  .case (.op .find (.bv 0))
    (.let₁ (.op .relay (.bv 0)) (.case (.op .find (.bv 0)) (.let₁ (.op .send (.bv 0)) .unit) .unit))
    (.let₁ (.op .relay (.bv 1)) .unit)

theorem base_typed : HasType SegOp Γ₀ oneAtom base .unit :=
  .case (tfind _ 0 rfl) (.let₁ (trelay c1 0 rfl) (.case (tfind c2 0 rfl) (tsend c3 0 rfl) .unit))
    (.let₁ (trelay (oneAtom.snoc .unit) 1 rfl) .unit)

theorem oneFirst_base :
    Equiv false Γ₀ oneAtom (findOnly.term (.id _) (findOnly.toFillR oneFirst)) base .unit :=
  Equiv.case (.refl (tfind _ 0 rfl))
    (Equiv.let₁ (.refl (trelay c1 0 rfl)) (Equiv.case (.refl (tfind c2 0 rfl))
      (TestTreeProofs.case_insert (.op rfl .bv) (tlook c3 1 rfl) (tsend c3 0 rfl)) (.refl .unit)))
    (.refl (.let₁ (trelay (oneAtom.snoc .unit) 1 rfl) .unit))

theorem twoFirst_base :
    Equiv false Γ₀ oneAtom (lookFind.term (.id _) (lookFind.toFillR twoFirst)) base .unit := by
  have inner : ∀ X : Ty Unit,
      Equiv false Γ₀ ((oneAtom.snoc X).snoc (.base ()))
        (.let₁ (.op .relay (.bv 0)) (.case (.op .look (.bv 0)) (afterReply.rename Fin.succ)
          (afterReply.rename Fin.succ)))
        (.let₁ (.op .relay (.bv 0)) afterReply) .unit := fun X =>
    Equiv.let₁ (.refl (trelay _ 0 rfl)) (TestTreeProofs.case_insert (.op rfl .bv)
      (tlook _ 0 rfl) (afterReply_typed _ rfl))
  have branch : ∀ X : Ty Unit,
      Equiv false Γ₀ (oneAtom.snoc X)
        (.case (.op .find (.bv 1))
          (.let₁ (.op .relay (.bv 0)) (.case (.op .look (.bv 0)) (afterReply.rename Fin.succ)
            (afterReply.rename Fin.succ)))
          (.let₁ (.op .relay (.bv 2)) .unit))
        (base.rename Fin.succ) .unit := fun X =>
    Equiv.case (.refl (tfind _ 1 rfl)) (inner X)
      (.refl (.let₁ (trelay ((oneAtom.snoc X).snoc .unit) 2 rfl) .unit))
  exact (Equiv.case (.refl (tlook _ 0 rfl)) (branch _) (branch _)).trans
    (TestTreeProofs.case_insert (.op rfl .bv) (tlook _ 0 rfl) base_typed)

/-- **Same result, different orders before and after the request.** -/
theorem orders_equal :
    Equiv false Γ₀ oneAtom (findOnly.term (.id _) (findOnly.toFillR oneFirst))
      (lookFind.term (.id _) (lookFind.toFillR twoFirst)) .unit :=
  oneFirst_base.trans twoFirst_base.symm

end Equal

section Runs

/-- `find(input 0) = inl (input 5)`, `look(input 0) = inl (input 6)`. -/
noncomputable def ch : Choice Unit SegOp :=
  pinChoice (pinChoice leftChoice SegOp.look (Code.input 0) (Sum.inl (Code.input 6 : Code SegOp)))
    SegOp.find (Code.input 0) (Sum.inl (Code.input 5 : Code SegOp))

theorem ch_total : ChoiceTotal false ch :=
  AdaptiveSumProofs.pin_total (AdaptiveSumProofs.pin_total
    (fun g hg _ => SumPayloadProofs.leftChoice_total pureSum g hg) _ _ _) _ _ _

abbrev five : CVal Unit SegOp (.base ()) := (Code.input 5 : Code SegOp)
abbrev six : CVal Unit SegOp (.base ()) := (Code.input 6 : Code SegOp)

noncomputable def env : BoundEnv (CVal Unit SegOp) oneAtom :=
  BoundEnv.snoc (fun i => i.elim0) (Code.input 0 : CVal Unit SegOp (.base ()))

abbrev W₀ : BoundCtx.Renaming oneAtom oneAtom := BoundCtx.Renaming.id oneAtom
abbrev W₁ : BoundCtx.Renaming oneAtom (oneAtom.snoc (.base ())) :=
  W₀.comp (BoundCtx.Renaming.succ oneAtom (.base ()))

theorem find_root : (choiceModel false ch).eval SegOp.find
    ((Free.ofSymbol (Φ := SegOp) (pe := false) (findX.arg.rename W₀)).eval env) =
      pure (cast (congrArg (CVal Unit SegOp) find_trg.symm) (Sum.inl five)) :=
  SumPayloadProofs.eval_choice_sum rfl id _ (SumPayloadProofs.pinChoice_self _ _ _ _)

theorem find_inner : (choiceModel false ch).eval SegOp.find
    ((Free.ofSymbol (Φ := SegOp) (pe := false) (findX.arg.rename W₁)).eval (env.snoc six)) =
      pure (cast (congrArg (CVal Unit SegOp) find_trg.symm) (Sum.inl five)) :=
  SumPayloadProofs.eval_choice_sum rfl id _ (SumPayloadProofs.pinChoice_self _ _ _ _)

theorem look_root : (choiceModel false ch).eval SegOp.look
    ((Free.ofSymbol (Φ := SegOp) (pe := false) (lookX.arg.rename W₀)).eval env) =
      pure (cast (congrArg (CVal Unit SegOp) look_trg.symm) (Sum.inl six)) :=
  SumPayloadProofs.eval_choice_sum rfl id _
    ((SumPayloadProofs.pinChoice_other _ _ _ _ (fun h => by cases h.1)).trans
      (SumPayloadProofs.pinChoice_self _ _ _ _))

private theorem pending_arg_inj {X : Type} {f : SegOp}
    {x y : CVal Unit SegOp (instrSrc (τ := Ty Unit) f)}
    {k l : CVal Unit SegOp (instrTrg (τ := Ty Unit) f) → CObs Unit SegOp X}
    (h : (pending f x >>= k) = (pending f y >>= l)) : x = y := by
  have mine := (MixedProofs.request_log_one (k := k) (r := .error ⟨f, x⟩)).mpr rfl
  rw [h, MixedProofs.request_log_one] at mine
  exact eq_of_heq (CCall.mk.inj (Except.error.inj mine)).2

private theorem relay_run {n : Nat} {Γ : BoundCtx (Ty Unit) n} (L : ReqLeaf SegOp Γ .unit)
    (hL : L.g = SegOp.relay) (σ : BoundEnv (CVal Unit SegOp) Γ) :
    mrun (choiceModel false ch) L.derivation σ =
      (pending L.g ((Free.ofSymbol (Φ := SegOp) (pe := false) L.a).eval σ) >>= fun y =>
        mrun (choiceModel false ch) (L.next.derivation (.id _) (L.next.toFill L.fill)) (σ.snoc y)) :=
  ReplyQueryProofs.mrun_request (by rw [hL]; exact relay_effectful) L.a _ σ

/-- `oneFirst` relays `a = input 5`. -/
private theorem oneFirst_run :
    mrun (choiceModel false ch) (findOnly.derivation (.id _) (findOnly.toFillR oneFirst)) env =
      mrun (choiceModel false ch) (relayFindLook (Γ := oneAtom.snoc (.base ())) 0 rfl).derivation
        (env.snoc five) :=
  SumPayloadProofs.mrun_query_inl find_trg _ _ _ env find_root

/-- `twoFirstX` relays `x = input 0`. -/
private theorem twoFirstX_run :
    mrun (choiceModel false ch) (lookFind.derivation (.id _) (lookFind.toFillR twoFirstX)) env =
      mrun (choiceModel false ch)
        (relayLookFind (Γ := (oneAtom.snoc (.base ())).snoc (.base ())) 2 rfl).derivation
        ((env.snoc six).snoc five) :=
  (SumPayloadProofs.mrun_query_inl look_trg _ _ _ env look_root).trans
    (SumPayloadProofs.mrun_query_inl find_trg _ _ _ _ find_inner)

/-- **A changed reachable argument separates.** Relaying the selected
payload `a` is separated from relaying the input `x`. -/
theorem payload_ne_input :
    ¬ ValidAt false (findOnly.derivation (.id _) (findOnly.toFillR oneFirst))
      (lookFind.derivation (.id _) (lookFind.toFillR twoFirstX)) := by
  intro h
  have run₀ := SumPayloadProofs.mrun_of_validAt (M := choiceModel false ch)
    (SumPayloadProofs.choice_pure ch_total) h env
  have run := (relay_run _ rfl _).symm.trans (oneFirst_run.symm.trans
    (run₀.trans (twoFirstX_run.trans (relay_run _ rfl _))))
  have codes : (Code.input 5 : Code SegOp) = Code.input 0 := pending_arg_inj run
  cases codes

end Runs

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TwoSeg.Example.ExampleProofs
