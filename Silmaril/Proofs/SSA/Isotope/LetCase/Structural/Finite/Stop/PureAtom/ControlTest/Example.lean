module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTest.Example.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTest

/-! # Proofs for opposite test orders after a request -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTest.Example.ExampleProofs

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

theorem keysOK : tree.KeysOK false .root :=
  ⟨rfl, by simp [TreePath.keys], ⟨relay_effectful, trivial⟩, trivial⟩

/-- The path to the left leaf, across the request. -/
abbrev leafPath : TreePath SegOp replyCtx :=
  (TreePath.root.left SegOp.find (.var 0 () rfl : Symbol oneAtom (.base ())) find_trg).req
    (instrTrg (τ := Ty Unit) SegOp.relay)

theorem key_ne {x : Query SegOp replyCtx}
    (hx : x.op ≠ SegOp.find ∨ x.arg.term ≠ (Tm.bv 2 : Tm Empty SegOp 3)) : x ∉ leafPath.keys := by
  intro hmem
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hmem
  rcases List.mem_append.mp hk with h | h
  · exact absurd h (by simp [TreePath.keys])
  · rw [List.mem_singleton] at h
    subst h
    rcases hx with h | h
    · exact h rfl
    · exact h rfl

theorem findR_ok : findR ∉ leafPath.keys := key_ne (.inr (fun h => by cases h))
theorem lookA_ok : lookA ∉ leafPath.keys := key_ne (.inl (fun h => by cases h))

theorem keys_ok {T : TestTree SegOp replyCtx replyCtx} (hT : ∀ k ∈ T.keys, k = findR ∨ k = lookA) :
    ∀ k ∈ T.keys, k ∉ leafPath.keys := fun k hk => by
  rcases hT k hk with rfl | rfl
  · exact findR_ok
  · exact lookA_ok

theorem findLook_keys : ∀ k ∈ findLook.keys, k = findR ∨ k = lookA := by
  intro k hk
  simp [findLook, TestTree.keys] at hk
  exact hk

theorem lookFind_keys : ∀ k ∈ lookFind.keys, k = findR ∨ k = lookA := by
  intro k hk
  simp [lookFind, TestTree.keys] at hk
  rcases hk with h | h <;> simp [h]

theorem sendLeaf_ok {n : Nat} {Γ : BoundCtx (Ty Unit) n} (j : Fin n) (hj : Γ.get j = .base ()) :
    ProdCalls (α := Unit) (false : Bool) (sendLeaf j hj).body := ⟨fun _ => trivial, trivial⟩

theorem fill_ok {L : TestLeaf SegOp replyCtx .unit} (hL : L.OK (false : Bool) leafPath) :
    tree.TestOK false .root (fill L) :=
  ⟨hL, trivial, trivial, fun _ h => by cases h⟩

theorem findLookIgnore_ok : findLookIgnore.OK (false : Bool) leafPath :=
  ⟨⟨rfl, ⟨rfl, trivial, trivial⟩, trivial⟩, ⟨⟨sendLeaf_ok _ _, sendLeaf_ok _ _⟩, trivial⟩,
    keys_ok findLook_keys⟩

theorem lookFindIgnore_ok : lookFindIgnore.OK (false : Bool) leafPath :=
  ⟨⟨rfl, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩⟩,
    ⟨⟨sendLeaf_ok _ _, trivial⟩, ⟨sendLeaf_ok _ _, trivial⟩⟩, keys_ok lookFind_keys⟩

theorem findLookFound_ok : findLookFound.OK (false : Bool) leafPath :=
  ⟨⟨rfl, ⟨rfl, trivial, trivial⟩, trivial⟩, ⟨⟨sendLeaf_ok _ _, trivial⟩, trivial⟩,
    keys_ok findLook_keys⟩

theorem lookFindLooked_ok : lookFindLooked.OK (false : Bool) leafPath :=
  ⟨⟨rfl, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩⟩,
    ⟨⟨sendLeaf_ok _ _, trivial⟩, ⟨trivial, trivial⟩⟩, keys_ok lookFind_keys⟩

section Equal

theorem tfind (n : Nat) (Γ : BoundCtx (Ty Unit) n) (j : Fin n) (hj : Γ.get j = .base ()) :
    HasType SegOp Γ₀ Γ (.op .find (.bv j)) ansTy :=
  (opDerivation find_trg (varDerivation (Φ := SegOp) (Δ := Γ) j hj)).toHasType

theorem tlook (n : Nat) (Γ : BoundCtx (Ty Unit) n) (j : Fin n) (hj : Γ.get j = .base ()) :
    HasType SegOp Γ₀ Γ (.op .look (.bv j)) ansTy :=
  (opDerivation look_trg (varDerivation (Φ := SegOp) (Δ := Γ) j hj)).toHasType

theorem tsend (n : Nat) (Γ : BoundCtx (Ty Unit) n) (j : Fin n) (hj : Γ.get j = .base ()) :
    HasType SegOp Γ₀ Γ (.op .send (.bv j)) .unit := (sendLeaf (Γ := Γ) j hj).deriv.toHasType

/-- The program testing only `find(r)` and sending its payload. -/
abbrev onlyFind : Tm Empty SegOp 3 := .case (.op .find (.bv 0)) (.op .send (.bv 0)) .unit

theorem onlyFind_typed : HasType SegOp Γ₀ replyCtx onlyFind .unit :=
  .case (tfind 3 replyCtx 0 rfl) (tsend 4 (replyCtx.snoc (.base ())) 0 rfl) .unit

/-- `find(r)` then an ignored `look(a)` is `onlyFind`. -/
theorem findLook_only :
    Equiv false Γ₀ replyCtx findLookIgnore.term onlyFind .unit := by
  change Equiv false Γ₀ replyCtx (.case (.op SegOp.find (.bv 0))
    (.case (.op SegOp.look (.bv 2)) (.op SegOp.send (.bv 1)) (.op SegOp.send (.bv 1))) .unit) _ _
  exact Equiv.case (.refl (tfind 3 replyCtx 0 rfl))
    (TestTreeProofs.case_insert (.op rfl .bv) (tlook 4 (replyCtx.snoc (.base ())) 2 rfl)
      (tsend 4 (replyCtx.snoc (.base ())) 0 rfl)) (.refl .unit)

/-- An outer `look(a)` with the same branches is `onlyFind`. -/
theorem lookFind_only :
    Equiv false Γ₀ replyCtx lookFindIgnore.term onlyFind .unit := by
  change Equiv false Γ₀ replyCtx (.case (.op SegOp.look (.bv 1)) (onlyFind.rename Fin.succ)
    (onlyFind.rename Fin.succ)) _ _
  exact TestTreeProofs.case_insert (.op rfl .bv) (tlook 3 replyCtx 1 rfl) onlyFind_typed

theorem te : HasType SegOp Γ₀ oneAtom (.op .find (.bv 0)) ansTy := tfind 1 oneAtom 0 rfl

theorem trelay : HasType SegOp Γ₀ payloadCtx (.op .relay (.bv 0)) (.base ()) :=
  (Derivation.op (f := SegOp.relay) (varDerivation (Φ := SegOp) (Δ := payloadCtx) 0 rfl) :
    Derivation SegOp Γ₀ payloadCtx _ _).toHasType

/-- **Opposite orders, same observable result.** -/
theorem orders_equal :
    Equiv false Γ₀ oneAtom (tree.testTerm (fill findLookIgnore)) (tree.testTerm (fill lookFindIgnore))
      .unit :=
  Equiv.case (.refl te) (Equiv.let₁ (.refl trelay) (findLook_only.trans lookFind_only.symm))
    (.refl .unit)

end Equal

section Runs

/-- `find(input 0) = inl (input 5)`, `find(input 7) = inl (input 8)`,
`look(input 5) = inl (input 6)`. -/
noncomputable def ch : Choice Unit SegOp :=
  pinChoice (pinChoice (pinChoice leftChoice SegOp.look (Code.input 5)
      (Sum.inl (Code.input 6 : Code SegOp)))
    SegOp.find (Code.input 7) (Sum.inl (Code.input 8 : Code SegOp)))
    SegOp.find (Code.input 0) (Sum.inl (Code.input 5 : Code SegOp))

theorem ch_total : ChoiceTotal false ch :=
  AdaptiveSumProofs.pin_total (AdaptiveSumProofs.pin_total (AdaptiveSumProofs.pin_total
    (fun g hg _ => SumPayloadProofs.leftChoice_total pureSum g hg) _ _ _) _ _ _) _ _ _

abbrev five : CVal Unit SegOp (.base ()) := (Code.input 5 : Code SegOp)
abbrev six : CVal Unit SegOp (.base ()) := (Code.input 6 : Code SegOp)
abbrev seven : CVal Unit SegOp (.base ()) := (Code.input 7 : Code SegOp)
abbrev eight : CVal Unit SegOp (.base ()) := (Code.input 8 : Code SegOp)

noncomputable def env : BoundEnv (CVal Unit SegOp) oneAtom :=
  BoundEnv.snoc (fun i => i.elim0) (Code.input 0 : CVal Unit SegOp (.base ()))

noncomputable abbrev σ : BoundEnv (CVal Unit SegOp) replyCtx := (env.snoc five).snoc seven

abbrev W₀ : BoundCtx.Renaming replyCtx replyCtx := BoundCtx.Renaming.id replyCtx
abbrev W₁ : BoundCtx.Renaming replyCtx (replyCtx.snoc (.base ())) :=
  W₀.comp (BoundCtx.Renaming.succ replyCtx (.base ()))

theorem outer_run : (choiceModel false ch).eval SegOp.find
    ((Free.ofSymbol (Φ := SegOp) (pe := false) (.var 0 () rfl : Symbol oneAtom (.base ()))).eval
      env) = pure (cast (congrArg (CVal Unit SegOp) find_trg.symm) (Sum.inl five)) :=
  SumPayloadProofs.eval_choice_sum rfl id _ (SumPayloadProofs.pinChoice_self _ _ _ _)

theorem find_root : (choiceModel false ch).eval SegOp.find
    ((Free.ofSymbol (Φ := SegOp) (pe := false) (findR.arg.rename W₀)).eval σ) =
      pure (cast (congrArg (CVal Unit SegOp) find_trg.symm) (Sum.inl eight)) :=
  SumPayloadProofs.eval_choice_sum rfl id _
    ((SumPayloadProofs.pinChoice_other _ _ _ _ (fun h => by cases h.2)).trans
      (SumPayloadProofs.pinChoice_self _ _ _ _))

theorem find_inner : (choiceModel false ch).eval SegOp.find
    ((Free.ofSymbol (Φ := SegOp) (pe := false) (findR.arg.rename W₁)).eval (σ.snoc six)) =
      pure (cast (congrArg (CVal Unit SegOp) find_trg.symm) (Sum.inl eight)) :=
  SumPayloadProofs.eval_choice_sum rfl id _
    ((SumPayloadProofs.pinChoice_other _ _ _ _ (fun h => by cases h.2)).trans
      (SumPayloadProofs.pinChoice_self _ _ _ _))

theorem look_root : (choiceModel false ch).eval SegOp.look
    ((Free.ofSymbol (Φ := SegOp) (pe := false) (lookA.arg.rename W₀)).eval σ) =
      pure (cast (congrArg (CVal Unit SegOp) look_trg.symm) (Sum.inl six)) :=
  SumPayloadProofs.eval_choice_sum rfl id _
    ((SumPayloadProofs.pinChoice_other _ _ _ _ (fun h => by cases h.1)).trans
      ((SumPayloadProofs.pinChoice_other _ _ _ _ (fun h => by cases h.1)).trans
        (SumPayloadProofs.pinChoice_self _ _ _ _)))

theorem look_inner : (choiceModel false ch).eval SegOp.look
    ((Free.ofSymbol (Φ := SegOp) (pe := false) (lookA.arg.rename W₁)).eval (σ.snoc eight)) =
      pure (cast (congrArg (CVal Unit SegOp) look_trg.symm) (Sum.inl six)) :=
  SumPayloadProofs.eval_choice_sum rfl id _
    ((SumPayloadProofs.pinChoice_other _ _ _ _ (fun h => by cases h.1)).trans
      ((SumPayloadProofs.pinChoice_other _ _ _ _ (fun h => by cases h.1)).trans
        (SumPayloadProofs.pinChoice_self _ _ _ _)))

private theorem pending_inj {x y : CVal Unit SegOp (instrSrc (τ := Ty Unit) SegOp.send)}
    (h : pending (α := Unit) SegOp.send x = pending SegOp.send y) : x = y := by
  have mine := (MixedProofs.mem_pending (f := SegOp.send) (x := x) (r := .error ⟨SegOp.send, x⟩)
    (w := 1)).mpr (.inl ⟨rfl, rfl⟩)
  rw [h] at mine
  rcases MixedProofs.mem_pending.mp mine with ⟨hc, _⟩ | ⟨_, hc, _⟩
  · exact eq_of_heq (CCall.mk.inj (Except.error.inj hc)).2
  · cases hc

private theorem send_run {n : Nat} {Γ : BoundCtx (Ty Unit) n}
    (ρ : BoundEnv (CVal Unit SegOp) Γ) (j : Fin n) (hj : Γ.get j = .base ()) :
    mrun (choiceModel false ch) (sendLeaf j hj).deriv ρ =
      pending (α := Unit) SegOp.send (cast (congrArg (CVal Unit SegOp) hj) (ρ j)) := by
  change (mrun _ (varDerivation j hj) ρ >>= (choiceModel false ch).eval SegOp.send) = _
  rw [SumPayloadProofs.mrun_var j hj ρ]
  erw [pure_bind]
  exact SumPayloadProofs.eval_choice_effectful (fun h => by cases h) _

/-- Up to the request at `a = input 5`. -/
private theorem prefix_run (L : TestLeaf SegOp replyCtx .unit) :
    mrun (choiceModel false ch) (tree.testDerivation (fill L)) env =
      (pending SegOp.relay five >>= fun y =>
        mrun (choiceModel false ch) L.derivation ((env.snoc five).snoc y)) :=
  (SumPayloadProofs.mrun_query_inl find_trg _ _ _ env outer_run).trans
    (ReplyQueryProofs.mrun_request (ch := ch) relay_effectful (Δ := payloadCtx) (.var 0 () rfl)
      L.derivation (env.snoc five))

/-- `findLook` at the reply `r = input 7`: `b = input 8`, then `c = input 6`. -/
private theorem findLook_run :
    mrun (choiceModel false ch) findLookFound.derivation σ =
      mrun (choiceModel false ch) (sendLeaf (Γ := (replyCtx.snoc (.base ())).snoc (.base ())) 1 rfl).deriv
        ((σ.snoc eight).snoc six) :=
  (SumPayloadProofs.mrun_query_inl find_trg _ _ _ σ find_root).trans
    (SumPayloadProofs.mrun_query_inl look_trg _ _ _ _ look_inner)

/-- `lookFind` at the reply `r = input 7`: `c = input 6`, then `b = input 8`. -/
private theorem lookFind_run :
    mrun (choiceModel false ch) lookFindLooked.derivation σ =
      mrun (choiceModel false ch) (sendLeaf (Γ := (replyCtx.snoc (.base ())).snoc (.base ())) 1 rfl).deriv
        ((σ.snoc six).snoc eight) :=
  (SumPayloadProofs.mrun_query_inl look_trg _ _ _ σ look_root).trans
    (SumPayloadProofs.mrun_query_inl find_trg _ _ _ _ find_inner)

/-- **Different payloads separate.** After the request, sending the
reply-keyed `find(r)` payload is separated from sending the `look(a)`
payload, even though both programs test both keys. -/
theorem find_ne_look :
    ¬ ValidAt false (tree.testDerivation (fill findLookFound))
      (tree.testDerivation (fill lookFindLooked)) := by
  intro h
  have run₀ := SumPayloadProofs.mrun_of_validAt (M := choiceModel false ch)
    (SumPayloadProofs.choice_pure ch_total) h env
  have run := (prefix_run findLookFound).symm.trans (run₀.trans (prefix_run lookFindLooked))
  have after := ReplyQueryProofs.pending_cancel run seven
  have codes := pending_inj ((send_run _ 1 rfl).symm.trans (findLook_run.symm.trans
    (after.trans (lookFind_run.trans (send_run _ 1 rfl)))))
  cases codes

end Runs

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTest.Example.ExampleProofs
