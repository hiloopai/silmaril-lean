module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Ragged.Example.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Ragged

/-! # Proofs for different request depths after an empty reply -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Ragged.Example.ExampleProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open SumPayloadProofs (pinChoice leftChoice)

theorem halt_effectful : ¬ IsPure (false : Bool) RagOp.halt := fun h => by cases h
theorem relay_effectful : ¬ IsPure (false : Bool) RagOp.relay := fun h => by cases h

theorem pureSum : PureSum (α := Unit) (Φ := RagOp) false := by
  intro f hf
  cases f with
  | find => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | look => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | halt => cases hf
  | relay => cases hf

theorem segFL_pure : segFL.TestsPure false := ⟨rfl, ⟨rfl, trivial, trivial⟩, trivial⟩
theorem segLF_pure : segLF.TestsPure false :=
  ⟨rfl, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩⟩

section OK

variable {n : Nat} {Θ : BoundCtx (Ty Unit) n}

theorem retAt_ok (k : Nat) :
    (raggedKit (Φ := RagOp) (C := (Ty.unit : Ty Unit)) (false : Bool) (k + 1)).ok (retAt (Θ := Θ) k) :=
  ⟨.unit, trivial⟩

theorem haltRelayLeaf_ok (ja : Fin n) (ha : Θ.get ja = .base ()) (jx : Fin (n + 1))
    (hx : (Θ.snoc .empty).get jx = .base ()) : K₂.ok (haltRelayLeaf ja ha jx hx) :=
  RaggedProofs.unroll_ok (haltRelaySpine ja ha jx hx) .unit .unit
    ⟨halt_effectful, relay_effectful, trivial⟩ .unit trivial

theorem haltLeaf_ok (ja : Fin n) (ha : Θ.get ja = .base ()) : K₁.ok (haltLeaf ja ha) :=
  RaggedProofs.unroll_ok (haltSpine ja ha) .unit .unit ⟨halt_effectful, trivial⟩ .unit trivial

end OK

theorem progP_ok : segFL.LOK K₂ progP :=
  ⟨⟨haltRelayLeaf_ok _ _ _ _, haltRelayLeaf_ok _ _ _ _⟩, retAt_ok 1⟩

theorem progQ_ok : segLF.LOK K₁ progQ :=
  ⟨⟨haltLeaf_ok _ _, retAt_ok 0⟩, ⟨haltLeaf_ok _ _, retAt_ok 0⟩⟩

theorem progR_ok : segLF.LOK K₁ progR :=
  ⟨⟨retAt_ok 0, retAt_ok 0⟩, ⟨haltLeaf_ok _ _, retAt_ok 0⟩⟩

section Equal

variable {n : Nat}

theorem tfind (Γ : BoundCtx (Ty Unit) n) (j : Fin n) (hj : Γ.get j = .base ()) :
    HasType RagOp Γ₀ Γ (.op .find (.bv j)) ansTy :=
  (opDerivation find_trg (varDerivation (Φ := RagOp) (Δ := Γ) j hj)).toHasType

theorem tlook (Γ : BoundCtx (Ty Unit) n) (j : Fin n) (hj : Γ.get j = .base ()) :
    HasType RagOp Γ₀ Γ (.op .look (.bv j)) ansTy :=
  (opDerivation look_trg (varDerivation (Φ := RagOp) (Δ := Γ) j hj)).toHasType

theorem thalt (Γ : BoundCtx (Ty Unit) n) (j : Fin n) (hj : Γ.get j = .base ()) :
    HasType RagOp Γ₀ Γ (.op .halt (.bv j)) .empty :=
  (Derivation.op (f := RagOp.halt) (varDerivation (Φ := RagOp) (Δ := Γ) j hj) :
    Derivation RagOp Γ₀ Γ _ _).toHasType

theorem trelay (Γ : BoundCtx (Ty Unit) n) (j : Fin n) (hj : Γ.get j = .base ()) :
    HasType RagOp Γ₀ Γ (.op .relay (.bv j)) (.base ()) :=
  (Derivation.op (f := RagOp.relay) (varDerivation (Φ := RagOp) (Δ := Γ) j hj) :
    Derivation RagOp Γ₀ Γ _ _).toHasType

abbrev c1 : BoundCtx (Ty Unit) 2 := oneAtom.snoc (.base ())

/-- `halt(a); relay(x); ()` over `x, a`. -/
abbrev haltRelayTm : Tm Empty RagOp 2 := .let₁ (.op .halt (.bv 0)) (.let₁ (.op .relay (.bv 2)) .unit)

/-- The common program: `case find(x) of inl a ⇒ halt(a) | inr ⇒ ()`. -/
abbrev baseTm : Tm Empty RagOp 1 := .case (.op .find (.bv 0)) (.let₁ (.op .halt (.bv 0)) .unit) .unit

theorem haltRelay_typed : HasType RagOp Γ₀ c1 haltRelayTm .unit :=
  .let₁ (thalt c1 0 rfl) (.let₁ (trelay _ 2 rfl) .unit)

theorem baseTm_typed : HasType RagOp Γ₀ oneAtom baseTm .unit :=
  .case (tfind _ 0 rfl) (.let₁ (thalt c1 0 rfl) .unit) .unit

/-- `progQ` omits nothing: its `look` test is inserted around `baseTm`. -/
theorem progQ_base :
    Equiv false Γ₀ oneAtom (segLF.term (.id _) (segLF.toFillL K₁ progQ)) baseTm .unit :=
  TestTreeProofs.case_insert (.op rfl .bv) (tlook _ 0 rfl) baseTm_typed

/-- In `progP`, the `look` test is removed, and the request after the empty
reply is dead. -/
theorem progP_base :
    AbortEquiv false Γ₀ oneAtom (segFL.term (.id _) (segFL.toFillL K₂ progP)) baseTm .unit := by
  have E : Equiv false Γ₀ oneAtom (segFL.term (.id _) (segFL.toFillL K₂ progP))
      (.case (.op .find (.bv 0)) haltRelayTm .unit) .unit :=
    Equiv.case (.refl (tfind _ 0 rfl))
      (TestTreeProofs.case_insert (.op rfl .bv) (tlook c1 1 rfl) haltRelay_typed)
      (.refl .unit)
  have dead : AbortEquiv false Γ₀ (c1.snoc .empty)
      (.let₁ (.op RagOp.relay (.bv 2)) .unit : Tm Empty RagOp 3) (.unit : Tm Empty RagOp 3) .unit :=
    DeadReplyProofs.dead_collapse (fun ρ => nomatch (ρ 0 : CVal Unit RagOp .empty))
      (Classical.choice (Derivation.ofHasType (.let₁ (trelay (c1.snoc .empty) 2 rfl) .unit)))
      (Classical.choice (Derivation.ofHasType (HasType.unit (Φ := RagOp) (Γ := Γ₀)
        (β := c1.snoc .empty))))
  have N : AbortEquiv false Γ₀ oneAtom _ _ .unit := .equiv E
  have R : AbortEquiv false Γ₀ c1 haltRelayTm (.let₁ (.op RagOp.halt (.bv 0)) .unit) .unit :=
    ReplyQueryProofs.request_congr (g := RagOp.halt) (.var 0 () rfl : Symbol c1 (.base ())) dead
  exact N.trans (Refinement.case (Refinement.refl (tfind _ 0 rfl)) R (Refinement.refl .unit))

/-- **Different depths and test orders agree after an empty reply.** -/
theorem depths_equal :
    AbortEquiv false Γ₀ oneAtom (segFL.term (.id _) (segFL.toFillL K₂ progP))
      (segLF.term (.id _) (segLF.toFillL K₁ progQ)) .unit :=
  progP_base.trans (AbortEquiv.symm (.equiv progQ_base))

end Equal

section Runs

/-- `find(input 0) = inl (input 5)`, `look(input 0) = inl (input 6)`. -/
noncomputable def ch : Choice Unit RagOp :=
  pinChoice (pinChoice leftChoice RagOp.look (Code.input 0) (Sum.inl (Code.input 6 : Code RagOp)))
    RagOp.find (Code.input 0) (Sum.inl (Code.input 5 : Code RagOp))

theorem ch_total : ChoiceTotal false ch :=
  AdaptiveSumProofs.pin_total (AdaptiveSumProofs.pin_total
    (fun g hg _ => SumPayloadProofs.leftChoice_total pureSum g hg) _ _ _) _ _ _

abbrev five : CVal Unit RagOp (.base ()) := (Code.input 5 : Code RagOp)
abbrev six : CVal Unit RagOp (.base ()) := (Code.input 6 : Code RagOp)

noncomputable def env : BoundEnv (CVal Unit RagOp) oneAtom :=
  BoundEnv.snoc (fun i => i.elim0) (Code.input 0 : CVal Unit RagOp (.base ()))

abbrev W₀ : BoundCtx.Renaming oneAtom oneAtom := BoundCtx.Renaming.id oneAtom
abbrev W₁ : BoundCtx.Renaming oneAtom (oneAtom.snoc (.base ())) :=
  W₀.comp (BoundCtx.Renaming.succ oneAtom (.base ()))

theorem find_root : (choiceModel false ch).eval RagOp.find
    ((Free.ofSymbol (Φ := RagOp) (pe := false) (findX.arg.rename W₀)).eval env) =
      pure (cast (congrArg (CVal Unit RagOp) find_trg.symm) (Sum.inl five)) :=
  SumPayloadProofs.eval_choice_sum rfl id _ (SumPayloadProofs.pinChoice_self _ _ _ _)

theorem find_inner : (choiceModel false ch).eval RagOp.find
    ((Free.ofSymbol (Φ := RagOp) (pe := false) (findX.arg.rename W₁)).eval (env.snoc six)) =
      pure (cast (congrArg (CVal Unit RagOp) find_trg.symm) (Sum.inl five)) :=
  SumPayloadProofs.eval_choice_sum rfl id _ (SumPayloadProofs.pinChoice_self _ _ _ _)

theorem look_root : (choiceModel false ch).eval RagOp.look
    ((Free.ofSymbol (Φ := RagOp) (pe := false) (lookX.arg.rename W₀)).eval env) =
      pure (cast (congrArg (CVal Unit RagOp) look_trg.symm) (Sum.inl six)) :=
  SumPayloadProofs.eval_choice_sum rfl id _
    ((SumPayloadProofs.pinChoice_other _ _ _ _ (fun h => by cases h.1)).trans
      (SumPayloadProofs.pinChoice_self _ _ _ _))

theorem look_inner : (choiceModel false ch).eval RagOp.look
    ((Free.ofSymbol (Φ := RagOp) (pe := false) (lookX.arg.rename W₁)).eval (env.snoc five)) =
      pure (cast (congrArg (CVal Unit RagOp) look_trg.symm) (Sum.inl six)) :=
  SumPayloadProofs.eval_choice_sum rfl id _
    ((SumPayloadProofs.pinChoice_other _ _ _ _ (fun h => by cases h.1)).trans
      (SumPayloadProofs.pinChoice_self _ _ _ _))

abbrev leafCtx : BoundCtx (Ty Unit) 3 := (oneAtom.snoc (.base ())).snoc (.base ())

/-- `progP` reaches `halt(a)` after `find(x) = inl a` and `look(x) = inl`. -/
private theorem progP_run :
    mrun (choiceModel false ch) (segFL.derivation (.id _) (segFL.toFillL K₂ progP)) env =
      mrun (choiceModel false ch) (K₂.deriv progP.1.1) ((env.snoc five).snoc six) :=
  (SumPayloadProofs.mrun_query_inl find_trg _ _ _ env find_root).trans
    (SumPayloadProofs.mrun_query_inl look_trg _ _ _ _ look_inner)

/-- `progR` returns after `look(x) = inl` and `find(x) = inl a`. -/
private theorem progR_run :
    mrun (choiceModel false ch) (segLF.derivation (.id _) (segLF.toFillL K₁ progR)) env =
      mrun (choiceModel false ch) (K₁.deriv progR.1.1) ((env.snoc six).snoc five) :=
  (SumPayloadProofs.mrun_query_inl look_trg _ _ _ env look_root).trans
    (SumPayloadProofs.mrun_query_inl find_trg _ _ _ _ find_inner)

/-- **A reachable request replaced by a return separates.** -/
theorem request_ne_return :
    ¬ ValidAt false (segFL.derivation (.id _) (segFL.toFillL K₂ progP))
      (segLF.derivation (.id _) (segLF.toFillL K₁ progR)) := by
  intro h
  have run₀ := SumPayloadProofs.mrun_of_validAt (M := choiceModel false ch)
    (SumPayloadProofs.choice_pure ch_total) h env
  have run := progP_run.symm.trans (run₀.trans progR_run)
  have req := ReplyQueryProofs.mrun_request (ch := ch) halt_effectful
    (.var 1 () rfl : Symbol leafCtx (.base ()))
    (K₁.deriv (unroll (α := Unit) (Φ := RagOp) (C := Ty.unit) (false : Bool)
      (Spine.step RagOp.relay (.var 3 () rfl : Symbol (leafCtx.snoc .empty) (.base ())) .done)
      .unit .unit))
    ((env.snoc five).snoc six)
  obtain ⟨v, hv⟩ := SpineAlignProofs.leaf_pure (pe := (false : Bool)) (ch := ch)
    (unitBody (Θ := leafCtx)).deriv (.unit) trivial ((env.snoc six).snoc five)
  exact SpineAlignProofs.pure_ne_pending (hv.symm.trans (run.symm.trans req))

end Runs

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Ragged.Example.ExampleProofs
