module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeepSeg.Example.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeepSeg

/-! # Proofs for three test segments around two requests -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeepSeg.Example.ExampleProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open SumPayloadProofs (pinChoice leftChoice)

theorem relay_effectful : ¬ IsPure (false : Bool) DOp.relay := fun h => by cases h
theorem send_effectful : ¬ IsPure (false : Bool) DOp.send := fun h => by cases h

theorem pureSum : PureSum (α := Unit) (Φ := DOp) false := by
  intro f hf
  cases f with
  | find => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | look => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | relay => cases hf
  | send => cases hf

section OK

variable {n : Nat} {Γ : BoundCtx (Ty Unit) n}

theorem sendLeaf_ok {m : Nat} {Θ : BoundCtx (Ty Unit) m} (j : Fin m) (hj : Θ.get j = .base ()) :
    K₀.ok (sendLeaf j hj) := ⟨⟨send_effectful, trivial⟩, .unit, trivial⟩

theorem doneLeaf_ok {m : Nat} {Θ : BoundCtx (Ty Unit) m} :
    K₀.ok (doneLeaf (Θ := Θ)) := ⟨trivial, .unit, trivial⟩

theorem keys_top {T : TestTree DOp (Γ.snoc (.base ())) (Γ.snoc (.base ()))}
    (h : ∀ k ∈ T.keys, k = findN ∨ k = lookN) : ∀ k ∈ T.keys, k.UsesTop := fun k hk => by
  rcases h k hk with rfl | rfl <;> rfl

theorem seg3_keys : ∀ k ∈ (seg3 (Γ := Γ)).keys, k = findN ∨ k = lookN := by
  intro k hk
  simp [seg3, TestTree.keys] at hk
  exact .inl hk

theorem relaySeg3_ok (j : Fin n) (hj : Γ.get j = .base ()) : K₁.ok (relaySeg3 j hj) :=
  ⟨relay_effectful, ⟨rfl, trivial, trivial⟩, keys_top seg3_keys,
    ⟨sendLeaf_ok _ _, doneLeaf_ok⟩⟩

theorem relayStop₁_ok (j : Fin n) (hj : Γ.get j = .base ()) : K₁.ok (relayStop₁ j hj) :=
  ⟨relay_effectful, trivial, (fun _ h => by cases h), doneLeaf_ok⟩

theorem relayStop₂_ok (j : Fin n) (hj : Γ.get j = .base ()) (jx : Fin (n + 1))
    (hx : (Γ.snoc (.base ())).get jx = .base ()) : K₂.ok (relayStop₂ j hj jx hx) :=
  ⟨relay_effectful, trivial, (fun _ h => by cases h), relayStop₁_ok _ _⟩

theorem seg2FL_keys : ∀ k ∈ (seg2FL (Γ := Γ)).keys, k = findN ∨ k = lookN := by
  intro k hk
  simp [seg2FL, TestTree.keys] at hk
  exact hk

theorem seg2LF_keys : ∀ k ∈ (seg2LF (Γ := Γ)).keys, k = findN ∨ k = lookN := by
  intro k hk
  simp [seg2LF, TestTree.keys] at hk
  rcases hk with h | h <;> simp [h]

theorem seg2Base_keys : ∀ k ∈ (seg2Base (Γ := Γ)).keys, k = findN ∨ k = lookN := by
  intro k hk
  simp [seg2Base, TestTree.keys] at hk
  exact .inl hk

end OK

theorem base_ok : seg1F.LOK K₂ base :=
  ⟨⟨relay_effectful, ⟨rfl, trivial, trivial⟩, keys_top seg2Base_keys,
      ⟨relaySeg3_ok _ _, relayStop₁_ok _ _⟩⟩, relayStop₂_ok _ _ _ _⟩

theorem progA_ok : seg1F.LOK K₂ progA :=
  ⟨⟨relay_effectful, ⟨rfl, ⟨rfl, trivial, trivial⟩, trivial⟩, keys_top seg2FL_keys,
      ⟨⟨relaySeg3_ok _ _, relaySeg3_ok _ _⟩, relayStop₁_ok _ _⟩⟩, relayStop₂_ok _ _ _ _⟩

theorem progAr_ok : seg1F.LOK K₂ progAr :=
  ⟨⟨relay_effectful, ⟨rfl, ⟨rfl, trivial, trivial⟩, trivial⟩, keys_top seg2FL_keys,
      ⟨⟨relaySeg3_ok _ _, relaySeg3_ok _ _⟩, relayStop₁_ok _ _⟩⟩, relayStop₂_ok _ _ _ _⟩

theorem leafB_ok {X : Ty Unit} : K₂.ok (leafB (X := X)) :=
  ⟨relay_effectful, ⟨rfl, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩⟩, keys_top seg2LF_keys,
    ⟨⟨relaySeg3_ok _ _, relayStop₁_ok _ _⟩, ⟨relaySeg3_ok _ _, relayStop₁_ok _ _⟩⟩⟩

theorem progB_ok : seg1LF.LOK K₂ progB :=
  ⟨⟨leafB_ok, relayStop₂_ok _ _ _ _⟩, ⟨leafB_ok, relayStop₂_ok _ _ _ _⟩⟩

theorem seg1F_pure : seg1F.TestsPure false := ⟨rfl, trivial, trivial⟩
theorem seg1LF_pure : seg1LF.TestsPure false := ⟨rfl, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩⟩

section Equal

variable {n : Nat}

theorem tfind (Γ : BoundCtx (Ty Unit) n) (j : Fin n) (hj : Γ.get j = .base ()) :
    HasType DOp Γ₀ Γ (.op .find (.bv j)) ansTy :=
  (opDerivation find_trg (varDerivation (Φ := DOp) (Δ := Γ) j hj)).toHasType

theorem tlook (Γ : BoundCtx (Ty Unit) n) (j : Fin n) (hj : Γ.get j = .base ()) :
    HasType DOp Γ₀ Γ (.op .look (.bv j)) ansTy :=
  (opDerivation look_trg (varDerivation (Φ := DOp) (Δ := Γ) j hj)).toHasType

theorem trelay (Γ : BoundCtx (Ty Unit) n) (j : Fin n) (hj : Γ.get j = .base ()) :
    HasType DOp Γ₀ Γ (.op .relay (.bv j)) (.base ()) :=
  (Derivation.op (f := DOp.relay) (varDerivation (Φ := DOp) (Δ := Γ) j hj) :
    Derivation DOp Γ₀ Γ _ _).toHasType

theorem tsend (Γ : BoundCtx (Ty Unit) n) (j : Fin n) (hj : Γ.get j = .base ()) :
    HasType DOp Γ₀ Γ (.let₁ (.op .send (.bv j)) .unit) .unit :=
  .let₁ (Derivation.op (f := DOp.send) (varDerivation (Φ := DOp) (Δ := Γ) j hj) :
    Derivation DOp Γ₀ Γ _ _).toHasType .unit

/-- Segment 3 over the newest slot: `find(·)`, then send its payload or stop. -/
abbrev S3 (n : Nat) : Tm Empty DOp (n + 1) :=
  .case (.op .find (.bv 0)) (.let₁ (.op .send (.bv 0)) .unit) .unit

/-- Relay `j`, then segment 3. -/
abbrev R3 (n : Nat) (j : Fin n) : Tm Empty DOp n := .let₁ (.op .relay (.bv j)) (S3 n)

/-- Relay `j`, then stop. -/
abbrev Stop1 (n : Nat) (j : Fin n) : Tm Empty DOp n := .let₁ (.op .relay (.bv j)) .unit

/-- Segment 2 of the common program over the newest slot `r₁`; `jx` is the input. -/
abbrev T2 (n : Nat) (jx : Fin (n + 2)) : Tm Empty DOp (n + 1) :=
  .case (.op .find (.bv 0)) (R3 (n + 2) 0) (Stop1 (n + 2) jx)

theorem s3_typed (Γ : BoundCtx (Ty Unit) (n + 1)) (h : Γ.get 0 = .base ()) :
    HasType DOp Γ₀ Γ (S3 n) .unit :=
  .case (tfind Γ 0 h) (tsend (Γ.snoc (.base ())) 0 rfl) .unit

theorem r3_typed (Γ : BoundCtx (Ty Unit) n) (j : Fin n) (hj : Γ.get j = .base ()) :
    HasType DOp Γ₀ Γ (R3 n j) .unit :=
  .let₁ (trelay Γ j hj) (s3_typed _ rfl)

theorem stop1_typed (Γ : BoundCtx (Ty Unit) n) (j : Fin n) (hj : Γ.get j = .base ()) :
    HasType DOp Γ₀ Γ (Stop1 n j) .unit :=
  .let₁ (trelay Γ j hj) .unit

theorem t2_typed (Γ : BoundCtx (Ty Unit) (n + 1)) (h : Γ.get 0 = .base ()) (jx : Fin (n + 2))
    (hx : (Γ.snoc .unit).get jx = .base ()) : HasType DOp Γ₀ Γ (T2 n jx) .unit :=
  .case (tfind Γ 0 h) (r3_typed _ 0 rfl) (stop1_typed _ jx hx)

/-- The common program: `case find(x) of inl a ⇒ r₁ ← relay(a); case find(r₁)
of inl b ⇒ r₂ ← relay(b); case find(r₂) of inl c ⇒ send(c) | …`. -/
abbrev baseTm : Tm Empty DOp 1 :=
  .case (.op .find (.bv 0)) (.let₁ (.op .relay (.bv 0)) (T2 2 3))
    (.let₁ (.op .relay (.bv 1)) (Stop1 3 2))

theorem baseTm_typed : HasType DOp Γ₀ oneAtom baseTm .unit :=
  .case (tfind _ 0 rfl) (.let₁ (trelay c1 0 rfl) (t2_typed _ rfl 3 rfl))
    (.let₁ (trelay _ 1 rfl) (stop1_typed _ 2 rfl))

theorem base_term : seg1F.term (.id _) (seg1F.toFillL K₂ base) = baseTm := rfl

abbrev c2 : BoundCtx (Ty Unit) 3 := c1.snoc (.base ())
abbrev c3 : BoundCtx (Ty Unit) 4 := c2.snoc (.base ())

theorem progA_base :
    Equiv false Γ₀ oneAtom (seg1F.term (.id _) (seg1F.toFillL K₂ progA)) baseTm .unit :=
  Equiv.case (.refl (tfind _ 0 rfl))
    (Equiv.let₁ (.refl (trelay c1 0 rfl)) (Equiv.case (.refl (tfind c2 0 rfl))
      (TestTreeProofs.case_insert (.op rfl .bv) (tlook c3 1 rfl) (r3_typed c3 0 rfl))
      (.refl (stop1_typed _ 3 rfl))))
    (.refl (.let₁ (trelay _ 1 rfl) (stop1_typed _ 2 rfl)))

theorem progB_base :
    Equiv false Γ₀ oneAtom (seg1LF.term (.id _) (seg1LF.toFillL K₂ progB)) baseTm .unit := by
  have inner : ∀ X : Ty Unit,
      Equiv false Γ₀ ((oneAtom.snoc X).snoc (.base ()))
        (K₂.term (leafB (X := X))) (.let₁ (.op .relay (.bv 0)) (T2 3 4)) .unit := fun X =>
    Equiv.let₁ (.refl (trelay _ 0 rfl)) (TestTreeProofs.case_insert (.op rfl .bv)
      (tlook (ctxB X) 0 rfl) (t2_typed (ctxB X) rfl 4 rfl))
  have branch : ∀ X : Ty Unit,
      Equiv false Γ₀ (oneAtom.snoc X)
        (.case (.op .find (.bv 1)) (K₂.term (leafB (X := X)))
          (.let₁ (.op .relay (.bv 2)) (Stop1 4 3)))
        (baseTm.rename Fin.succ) .unit := fun X =>
    Equiv.case (.refl (tfind _ 1 rfl)) (inner X)
      (.refl (.let₁ (trelay ((oneAtom.snoc X).snoc .unit) 2 rfl) (stop1_typed _ 3 rfl)))
  exact (Equiv.case (.refl (tlook _ 0 rfl)) (branch _) (branch _)).trans
    (TestTreeProofs.case_insert (.op rfl .bv) (tlook _ 0 rfl) baseTm_typed)

/-- **Same result, different orders in two segments.** -/
theorem orders_equal :
    Equiv false Γ₀ oneAtom (seg1F.term (.id _) (seg1F.toFillL K₂ progA))
      (seg1LF.term (.id _) (seg1LF.toFillL K₂ progB)) .unit :=
  progA_base.trans progB_base.symm

end Equal

section Runs

abbrev five : CVal Unit DOp (.base ()) := (Code.input 5 : Code DOp)
abbrev seven : CVal Unit DOp (.base ()) := (Code.input 7 : Code DOp)
abbrev eight : CVal Unit DOp (.base ()) := (Code.input 8 : Code DOp)
abbrev nine : CVal Unit DOp (.base ()) := (Code.input 9 : Code DOp)

/-- `find(input 0) = inl (input 5)`, `find(input 7) = inl (input 8)`,
`look(input 7) = inl (input 9)`. -/
noncomputable def ch : Choice Unit DOp :=
  pinChoice (pinChoice (pinChoice leftChoice DOp.look (Code.input 7) (Sum.inl nine))
    DOp.find (Code.input 7) (Sum.inl eight)) DOp.find (Code.input 0) (Sum.inl five)

theorem ch_total : ChoiceTotal false ch :=
  AdaptiveSumProofs.pin_total (AdaptiveSumProofs.pin_total (AdaptiveSumProofs.pin_total
    (fun g hg _ => SumPayloadProofs.leftChoice_total pureSum g hg) _ _ _) _ _ _) _ _ _

noncomputable def env : BoundEnv (CVal Unit DOp) oneAtom :=
  BoundEnv.snoc (fun i => i.elim0) (Code.input 0 : CVal Unit DOp (.base ()))

noncomputable abbrev σ₂ : BoundEnv (CVal Unit DOp) c2 := (env.snoc five).snoc seven

theorem find_x : (choiceModel false ch).eval DOp.find
    ((Free.ofSymbol (Φ := DOp) (pe := false)
      ((⟨.find, .var 0 () rfl⟩ : Query DOp oneAtom).arg.rename (BoundCtx.Renaming.id oneAtom))).eval
        env) =
      pure (cast (congrArg (CVal Unit DOp) find_trg.symm) (Sum.inl five)) :=
  SumPayloadProofs.eval_choice_sum rfl id _ (SumPayloadProofs.pinChoice_self _ _ _ _)

theorem find_r₁ : (choiceModel false ch).eval DOp.find
    ((Free.ofSymbol (Φ := DOp) (pe := false)
      ((findN (Γ := c1)).arg.rename (BoundCtx.Renaming.id c2))).eval σ₂) =
      pure (cast (congrArg (CVal Unit DOp) find_trg.symm) (Sum.inl eight)) :=
  SumPayloadProofs.eval_choice_sum rfl id _
    ((SumPayloadProofs.pinChoice_other _ _ _ _ (fun h => by cases h.2)).trans
      (SumPayloadProofs.pinChoice_self _ _ _ _))

theorem look_r₁ : (choiceModel false ch).eval DOp.look
    ((Free.ofSymbol (Φ := DOp) (pe := false)
      ((lookN (Γ := c1)).arg.rename
        ((BoundCtx.Renaming.id c2).comp (BoundCtx.Renaming.succ c2 (.base ()))))).eval
        (σ₂.snoc eight)) =
      pure (cast (congrArg (CVal Unit DOp) look_trg.symm) (Sum.inl nine)) :=
  SumPayloadProofs.eval_choice_sum rfl id _
    ((SumPayloadProofs.pinChoice_other _ _ _ _ (fun h => by cases h.1)).trans
      ((SumPayloadProofs.pinChoice_other _ _ _ _ (fun h => by cases h.1)).trans
        (SumPayloadProofs.pinChoice_self _ _ _ _)))

private theorem pending_arg_inj {X : Type} {f : DOp}
    {x y : CVal Unit DOp (instrSrc (τ := Ty Unit) f)}
    {k l : CVal Unit DOp (instrTrg (τ := Ty Unit) f) → CObs Unit DOp X}
    (h : (pending f x >>= k) = (pending f y >>= l)) : x = y := by
  have mine := (MixedProofs.request_log_one (k := k) (r := .error ⟨f, x⟩)).mpr rfl
  rw [h, MixedProofs.request_log_one] at mine
  exact eq_of_heq (CCall.mk.inj (Except.error.inj mine)).2

private theorem relay_run {m : Nat} {Γ : BoundCtx (Ty Unit) m} {K : LeafKit DOp (Ty.unit : Ty Unit)}
    (L : ReqStep K Γ) (hL : L.g = DOp.relay) (σ : BoundEnv (CVal Unit DOp) Γ) :
    mrun (choiceModel false ch) ((reqKit (false : Bool) K).deriv L) σ =
      (pending L.g ((Free.ofSymbol (Φ := DOp) (pe := false) L.a).eval σ) >>= fun y =>
        mrun (choiceModel false ch) (L.next.derivation (.id _) (L.next.toFillL K L.fill))
          (σ.snoc y)) :=
  ReplyQueryProofs.mrun_request (by rw [hL]; exact relay_effectful) L.a _ σ

/-- Segment 1 of `progA` and `progAr` selects `a = input 5`. -/
private theorem seg1_run (F : seg1F.LFill K₂) :
    mrun (choiceModel false ch) (seg1F.derivation (.id _) (seg1F.toFillL K₂ F)) env =
      mrun (choiceModel false ch) (K₂.deriv F.1) (env.snoc five) :=
  SumPayloadProofs.mrun_query_inl find_trg _ _ _ env find_x

/-- Segment 2 of `progA` and `progAr` selects `b = input 8` and `look = input 9`. -/
private theorem seg2_run (F : seg2FL (Γ := c1).LFill K₁) :
    mrun (choiceModel false ch) (seg2FL.derivation (.id _) (seg2FL.toFillL K₁ F)) σ₂ =
      mrun (choiceModel false ch) (K₁.deriv F.1.1) ((σ₂.snoc eight).snoc nine) :=
  (SumPayloadProofs.mrun_query_inl find_trg _ _ _ σ₂ find_r₁).trans
    (SumPayloadProofs.mrun_query_inl look_trg _ _ _ _ look_r₁)

/-- **A changed second request separates.** After `find(x) = inl a`, the
common first request `relay(a)` with reply `r₁ = input 7`, and
`find(r₁) = inl b`, `progA` relays `b` while `progAr` relays `r₁`. -/
theorem second_request_separates :
    ¬ ValidAt false (seg1F.derivation (.id _) (seg1F.toFillL K₂ progA))
      (seg1F.derivation (.id _) (seg1F.toFillL K₂ progAr)) := by
  intro h
  have run₀ := SumPayloadProofs.mrun_of_validAt (M := choiceModel false ch)
    (SumPayloadProofs.choice_pure ch_total) h env
  have run₁ := ((relay_run progA.1 rfl _).symm.trans ((seg1_run progA).symm.trans
    (run₀.trans ((seg1_run progAr).trans (relay_run progAr.1 rfl _)))))
  have run₂ := ReplyQueryProofs.pending_cancel run₁ seven
  have run₃ := (relay_run progA.1.fill.1.1 rfl _).symm.trans ((seg2_run progA.1.fill).symm.trans
    (run₂.trans ((seg2_run progAr.1.fill).trans (relay_run progAr.1.fill.1.1 rfl _))))
  have codes : (Code.input 8 : Code DOp) = Code.input 7 := pending_arg_inj run₃
  cases codes

end Runs

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeepSeg.Example.ExampleProofs
