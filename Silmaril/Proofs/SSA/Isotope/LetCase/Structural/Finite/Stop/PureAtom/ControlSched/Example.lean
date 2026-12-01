module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlSched.Example.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlSched

/-! # Proofs for scheduled spines after a lookup -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlSched.Example.ExampleProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open SumPayloadProofs (pinChoice leftChoice)

theorem relay_effectful : ¬ IsPure (false : Bool) SchedOp.relay := fun h => by cases h
theorem send_effectful : ¬ IsPure (false : Bool) SchedOp.send := fun h => by cases h

theorem pureSum : PureSum (α := Unit) (Φ := SchedOp) false := by
  intro f hf
  cases f with
  | find => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | look => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | relay => cases hf
  | send => cases hf

theorem keysOK : tree.KeysOK false .root := ⟨rfl, by simp [TreePath.keys], trivial, trivial⟩

theorem good_of_op {n : Nat} {Γ : BoundCtx (Ty Unit) n} {x : Query SchedOp Γ}
    (h : x.op = .find ∨ x.op = .look) :
    IsPure (false : Bool) x.op ∧ ¬ ProdTy (instrTrg (τ := Ty Unit) x.op) := by
  rcases h with h | h <;> rw [h] <;> exact ⟨rfl, fun h => h⟩

theorem pick_ok (f l p : Fin 5) :
    Pure (false : Bool) (pick f l p) ∧ ProdCalls (α := Unit) (false : Bool) (pick f l p) :=
  ⟨.case .bv .bv (.case .bv .bv .bv), trivial, trivial, trivial, trivial, trivial⟩

theorem early_ok : early.OK (false : Bool) := by
  refine ⟨⟨relay_effectful, trivial⟩, fun x hx => good_of_op ?_, pick_ok 0 2 3⟩
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact .inr rfl
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact .inl rfl

theorem late_ok : late.OK (false : Bool) := by
  refine ⟨⟨relay_effectful, trivial⟩, fun x hx => good_of_op ?_, pick_ok 0 1 3⟩
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨i, _⟩ := List.mem_ofFn.mp hx
    exact i.elim0
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    cases i using Fin.cases with
    | zero => exact .inr rfl
    | succ i => exact .inl rfl

theorem sendLeaf_ok (j : Fin 3) (hj : replyCtx.get j = .base ()) : (sendLeaf j hj).OK (false : Bool) := by
  refine ⟨⟨relay_effectful, send_effectful, trivial⟩, fun x hx => good_of_op ?_, .unit, trivial⟩
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact .inr rfl
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact .inl rfl
    · obtain ⟨i, _⟩ := List.mem_ofFn.mp hx
      exact i.elim0

/-- The left-branch path. -/
abbrev leftPath : TreePath SchedOp payloadCtx :=
  TreePath.root.left SchedOp.find (.var 0 () rfl : Symbol oneAtom (.base ())) find_trg

theorem reply_key_ne {x : Query SchedOp replyCtx}
    (hx : x.op ≠ SchedOp.find ∨ x.arg.term ≠ (Tm.bv 2 : Tm Empty SchedOp 3)) :
    x ∉ (relaySpine.path leftPath).keys := by
  intro hmem
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hmem
  rcases List.mem_append.mp hk with h | h
  · exact absurd h (by simp [TreePath.keys])
  · rw [List.mem_singleton] at h
    subst h
    rcases hx with h | h
    · exact h rfl
    · exact h rfl

theorem send_key_ne (j : Fin 3) (hj : replyCtx.get j = .base ()) {x : Query SchedOp (replyCtx.snoc .unit)}
    (hx : x.op ≠ SchedOp.find ∨ x.arg.term ≠ (Tm.bv 3 : Tm Empty SchedOp 4)) :
    x ∉ ((sendSpine j hj).path leftPath).keys := by
  intro hmem
  obtain ⟨k₁, hk₁, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hk₁
  rcases List.mem_append.mp hk with h | h
  · exact absurd h (by simp [TreePath.keys])
  · rw [List.mem_singleton] at h
    subst h
    rcases hx with h | h
    · exact h rfl
    · exact h rfl

theorem early_avoids : early.Avoids leftPath := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact reply_key_ne (.inl (fun h => by cases h))
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact reply_key_ne (.inr (fun h => by cases h))

theorem late_avoids : late.Avoids leftPath := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨i, _⟩ := List.mem_ofFn.mp hx
    exact i.elim0
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    cases i using Fin.cases with
    | zero => exact reply_key_ne (.inl (fun h => by cases h))
    | succ i => exact reply_key_ne (.inr (fun h => by cases h))

theorem sendLeaf_avoids (j : Fin 3) (hj : replyCtx.get j = .base ()) :
    (sendLeaf j hj).Avoids leftPath := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact send_key_ne j hj (.inl (fun h => by cases h))
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact send_key_ne j hj (.inr (fun h => by cases h))
    · obtain ⟨i, _⟩ := List.mem_ofFn.mp hx
      exact i.elim0

theorem plain_ok {C : Ty Unit} {t : Tm Empty SchedOp 2}
    (d : Derivation SchedOp Γ₀ (oneAtom.snoc .unit) t C) (hp : Pure (false : Bool) t)
    (hc : ProdCalls (α := Unit) (false : Bool) t) (P : TreePath SchedOp (oneAtom.snoc .unit)) :
    (plain d).OK (false : Bool) ∧ (plain d).Avoids P :=
  ⟨⟨trivial, fun _ hx => (List.mem_ofFn.mp hx).choose.elim0, hp, hc⟩,
    fun _ hx => (List.mem_ofFn.mp hx).choose.elim0⟩

theorem fillAtom_ok {L : SchedLeaf SchedOp payloadCtx (.base ())} (hL : L.OK (false : Bool))
    (hA : L.Avoids leftPath) : tree.SchedOK false .root (fillAtom L) :=
  ⟨⟨hL, hA⟩, plain_ok (varDerivation (Φ := SchedOp) (Δ := oneAtom.snoc .unit) 1 rfl) .bv trivial _⟩

theorem fillUnit_ok {L : SchedLeaf SchedOp payloadCtx .unit} (hL : L.OK (false : Bool))
    (hA : L.Avoids leftPath) : tree.SchedOK false .root (fillUnit L) :=
  ⟨⟨hL, hA⟩, plain_ok _ .unit trivial _⟩

section Equal

theorem lookFind_pure : ∀ j, IsPure (false : Bool) (lookFind j).op :=
  Fin.cases rfl (fun _ => rfl)

def earlySel : earlySched.Sel lookFind := (⟨fun _ => 0, fun _ => rfl⟩, ⟨fun _ => 1, fun _ => rfl⟩)

def lateSel : lateSched.Sel lookFind :=
  (⟨Fin.elim0, fun i => i.elim0⟩, ⟨id, Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))⟩)

/-- **Moving a payload-keyed query across a request.** Both schedules replay
to the same request-first program. -/
theorem early_late : Equiv false Γ₀ payloadCtx early.term late.term (.base ()) := by
  have E := SpineProofs.spine_normal (pe := (false : Bool)) earlySched
    (fun x hx => (early_ok.2.1 x hx).1) lookFind earlySel lookFind_pure early.deriv
  have E' := SpineProofs.spine_normal (pe := (false : Bool)) lateSched
    (fun x hx => (late_ok.2.1 x hx).1) lookFind lateSel lookFind_pure late.deriv
  have same : early.body.rename (earlySched.slots lookFind earlySel
      (SpineProofs.initSlots relaySpine lookFind)) =
      late.body.rename (lateSched.slots lookFind lateSel
        (SpineProofs.initSlots relaySpine lookFind)) := rfl
  rw [same] at E
  exact E.trans E'.symm

theorem te : HasType SchedOp Γ₀ oneAtom (.op .find (.bv 0)) ansTy :=
  (opDerivation find_trg (varDerivation (Φ := SchedOp) (Δ := oneAtom) 0 rfl)).toHasType

theorem moved_equal :
    Equiv false Γ₀ oneAtom (tree.schedTerm (fillAtom early)) (tree.schedTerm (fillAtom late))
      (.base ()) :=
  Equiv.case (.refl te) early_late (.refl (varDerivation (Φ := SchedOp)
    (Δ := oneAtom.snoc .unit) 1 rfl).toHasType)

end Equal

section Runs

/-- `find(input 0) = inl (input 5)`. -/
noncomputable def ch : Choice Unit SchedOp :=
  pinChoice leftChoice SchedOp.find (Code.input 0) (Sum.inl (Code.input 5 : Code SchedOp))

theorem ch_total : ChoiceTotal false ch :=
  AdaptiveSumProofs.pin_total (fun g hg _ => SumPayloadProofs.leftChoice_total pureSum g hg) _ _ _

abbrev five : CVal Unit SchedOp (.base ()) := (Code.input 5 : Code SchedOp)
abbrev seven : CVal Unit SchedOp (.base ()) := (Code.input 7 : Code SchedOp)

noncomputable def env : BoundEnv (CVal Unit SchedOp) oneAtom :=
  BoundEnv.snoc (fun i => i.elim0) (Code.input 0 : CVal Unit SchedOp (.base ()))

theorem outer_run : (choiceModel false ch).eval SchedOp.find
    ((Free.ofSymbol (Φ := SchedOp) (pe := false) (.var 0 () rfl : Symbol oneAtom (.base ()))).eval
      env) = pure (cast (congrArg (CVal Unit SchedOp) find_trg.symm) (Sum.inl five)) :=
  SumPayloadProofs.eval_choice_sum rfl id _ (SumPayloadProofs.pinChoice_self _ _ _ _)

private theorem tree_run (L : SchedLeaf SchedOp payloadCtx .unit) :
    mrun (choiceModel false ch) (tree.schedDerivation (fillUnit L)) env =
      mrun (choiceModel false ch) L.derivation (env.snoc five) :=
  SumPayloadProofs.mrun_query_inl find_trg _ _ _ env outer_run

private theorem pending_arg_inj {X : Type} {f : SchedOp}
    {x y : CVal Unit SchedOp (instrSrc (τ := Ty Unit) f)}
    {k l : CVal Unit SchedOp (instrTrg (τ := Ty Unit) f) → CObs Unit SchedOp X}
    (h : (pending f x >>= k) = (pending f y >>= l)) : x = y := by
  have mine := (MixedProofs.request_log_one (k := k) (r := .error ⟨f, x⟩)).mpr rfl
  rw [h, MixedProofs.request_log_one] at mine
  exact eq_of_heq (CCall.mk.inj (Except.error.inj mine)).2

/-- The common list after `relay; send`. -/
def sendKeys : Fin 2 → Query SchedOp (replyCtx.snoc .unit) :=
  Fin.cases ⟨.look, .var 2 () rfl⟩ (fun _ => ⟨.find, .var 1 () rfl⟩)

theorem sendKeys_pure : ∀ j, IsPure (false : Bool) (sendKeys j).op := Fin.cases rfl (fun _ => rfl)

def sendSel (j : Fin 3) (hj : replyCtx.get j = .base ()) : (sendSched j hj).Sel sendKeys :=
  (⟨fun _ => 0, fun _ => rfl⟩, (⟨fun _ => 1, fun _ => rfl⟩, ⟨Fin.elim0, fun i => i.elim0⟩))

/-- The request-first run of a separated leaf. -/
private theorem leaf_run (j : Fin 3) (hj : replyCtx.get j = .base ()) (σ : BoundEnv (CVal Unit SchedOp) payloadCtx) :
    mrun (choiceModel false ch) (sendLeaf j hj).derivation σ =
      mrun (choiceModel false ch) ((sendSpine j hj).requestsDerivation (bindDerivation sendKeys
        ((sendLeaf j hj).deriv.rename (SpineProofs.slotsRen (sendSched j hj) sendKeys (sendSel j hj)))))
        σ := by
  have E := SpineProofs.spine_normal (pe := (false : Bool)) (sendSched j hj)
    (fun x hx => ((sendLeaf_ok j hj).2.1 x hx).1) sendKeys (sendSel j hj) sendKeys_pure
    (sendLeaf j hj).deriv
  exact SumPayloadProofs.mrun_of_validAt (SumPayloadProofs.choice_pure ch_total)
    (validAt_of_abortEquiv _ _ (.equiv E)) σ

/-- **Different payloads separate.** Sending the reply `r` is separated from
sending the case payload `a`, after the same scheduled lookups. -/
theorem reply_ne_payload :
    ¬ ValidAt false (tree.schedDerivation (fillUnit sendReply))
      (tree.schedDerivation (fillUnit sendPayload)) := by
  intro h
  have run₀ := SumPayloadProofs.mrun_of_validAt (M := choiceModel false ch)
    (SumPayloadProofs.choice_pure ch_total) h env
  have run₁ := (leaf_run 0 rfl _).symm.trans ((tree_run sendReply).symm.trans
    (run₀.trans ((tree_run sendPayload).trans (leaf_run 1 rfl _))))
  have relay := fun (j : Fin 3) (hj : replyCtx.get j = .base ()) =>
    ReplyQueryProofs.mrun_request (ch := ch) relay_effectful (Δ := payloadCtx) (.var 0 () rfl)
      ((Spine.step SchedOp.send (.var j () hj) .done).requestsDerivation (bindDerivation sendKeys
        ((sendLeaf j hj).deriv.rename (SpineProofs.slotsRen (sendSched j hj) sendKeys
          (sendSel j hj))))) (env.snoc five)
  have run₂ := ReplyQueryProofs.pending_cancel
    ((relay 0 rfl).symm.trans (run₁.trans (relay 1 rfl))) seven
  have send := fun (j : Fin 3) (hj : replyCtx.get j = .base ()) =>
    ReplyQueryProofs.mrun_request (ch := ch) send_effectful (Δ := replyCtx) (.var j () hj)
      (bindDerivation sendKeys ((sendLeaf j hj).deriv.rename (SpineProofs.slotsRen (sendSched j hj)
        sendKeys (sendSel j hj)))) ((env.snoc five).snoc seven)
  have hx := pending_arg_inj ((send 0 rfl).symm.trans (run₂.trans (send 1 rfl)))
  have codes : (Code.input 7 : Code SchedOp) = Code.input 5 := hx
  cases codes

end Runs

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlSched.Example.ExampleProofs
