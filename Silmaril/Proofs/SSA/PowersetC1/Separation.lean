module

public import Silmaril.SSA.PowersetC1.Defs
public import Silmaril.SSA.PowersetC1.Finite
import Silmaril.SSA.AssertionPowerset.Ghost.Thms

/-! The test by spare resources uses PowersetComparison's invariance
theorem for Neel Krishnaswami's powerset control rules. -/

public section

namespace Silmaril.SSA.PowersetC1.Proofs

open _root_.SSA SSA.SepAlg AssertionPowerset HeapTheory PowersetComparison Silmaril.Relational.UB
open PowersetC1.Finite

universe u

theorem triple_inter {H X : Type u} [SepAlg H] {U : Set H} {k : Beh H X} {P Q : Post H X}
    (p : Triple U k P) (q : Triple U k Q) : Triple U k (fun x => P x ∩ Q x) := by
  intro h hh g w j
  obtain ⟨safe, hp⟩ := (Catastrophic.wp_iff _).mp (p hh g w j)
  obtain ⟨_, hq⟩ := (Catastrophic.wp_iff _).mp (q hh g w j)
  refine (Catastrophic.wp_iff _).mpr ⟨safe, fun z hz => ?_⟩
  obtain ⟨s, ps, js⟩ := hp z hz
  obtain ⟨t, qt, jt⟩ := hq z hz
  exact ⟨s, ⟨ps, join_cancel jt js ▸ qt⟩, js⟩

variable (D : Data) [DecidableEq D.Loc] (c : Call D)

theorem valid_left : (spec D (fun _ => ret (.inl ()))).Valid := by
  rintro (_ | f) a e
  · cases e with
    | inl x => exact triple_ret ((probe D a).post (.inl x)) (.inl ())
    | inr x => exact triple_ret ((probe D a).post (.inr x)) (.inl ())
  · exact valid D f a e

private theorem var_arg (γ : (spec D c).Env [argTy D]) :
    (spec D c).interp.interpP (.var .z : Tm (sig D) .pure [argTy D] ((sig D).esrc none)) γ = γ.2 := by
  simp only [Interp.interpP, Interp.var]
  rfl

private theorem jump_typing (e : Bit) (v : Tm (sig D) .pure [bitTy D, argTy D] (bitTy D))
    (Q : (spec D c).Refine [argTy D] (.lab (.arr (bitTy D))))
    (post : ∀ γ b, (probe D γ.2).post e b ⊆ Q γ ((spec D c).interp.interpP v (γ, b))) :
    Typing (spec D c) (I := Unit)
      (.op none (.var .z) (.app .stoup v) : Reg (sig D) [argTy D] (.arr (bitTy D)))
      (fun _ _ _ => {emp}) (fun _ => Q) := by
  let a : Witness (spec D c) Unit (Γ := [argTy D]) none (.var .z) :=
    ⟨fun _ _ => e, fun _ _ => {emp}⟩
  have k : Typing (spec D c) (.app .stoup v) a.post (extend (fun _ => Q)) := by
    refine .conseq (.app v (.stoup (extend (fun _ => Q)))) ?_ le_rfl
    intro _ δ _
    change star _ {emp} ⊆ _
    rw [star_emp]
    change (probe D ((spec D c).interp.interpP (Γ := [argTy D]) (.var .z) δ.1)).post e δ.2 ⊆ _
    rw [var_arg]
    exact post δ.1 δ.2
  refine .conseq (.op a k) ?_ le_rfl
  intro _ _ _
  change {emp} ⊆ star {emp} {emp}
  rw [star_emp]

theorem finite_typed :
    Typing (spec D c) (I := Unit) (forward D) (fun _ _ _ => {emp}) (fun _ _ _ => {emp}) ∧
    Typing (spec D c) (I := Unit) (constant D) (fun _ _ _ => {emp}) (fun _ _ _ => {emp}) :=
  ⟨jump_typing D c (.inl ()) _ _ (fun _ _ => le_rfl),
   jump_typing D c (.inl ()) _ _ (fun _ _ => le_rfl)⟩

theorem typed_post (e : Bit) :
    Typing (spec D c) (I := Unit) (forward D) (fun _ _ _ => {emp})
      (fun _ γ => (probe D γ.2).post e) := by
  apply jump_typing D c e
  intro γ b
  simp only [Interp.interpP, Interp.var]
  exact le_rfl

theorem not_typed_inter (a : Input D) :
    ¬ (spec D c).Typed (forward D) (fun _ _ => {emp})
      (fun γ b => (probe D γ.2).post (.inl ()) b ∩ (probe D γ.2).post (.inr ()) b) := by
  intro h
  obtain ⟨e, g, inp, out⟩ := (Spec.op_inversion ..).mp (h ((), a) .unit) emp rfl
  change emp ∈ star {emp} {g} at inp
  rw [star_comm, star_emp] at inp
  subst g
  have k := Spec.der_need (out (Sum.inr ()))
  rw [star_emp] at k
  simp only [Spec.need, Spec.eval, Interp.interpL, Interp.interpP, Interp.var] at k
  change (probe D ((spec D c).interp.interpP (Γ := [argTy D]) (.var .z) ((), a))).post
    (e : Bit) (.inr ()) ⊆ {emp} ∩ {Heap.cell a.1 a.2} at k
  rw [var_arg] at k
  have eq : emp = Heap.cell a.1 a.2 := by
    cases e with
    | inl => exact (k (a := emp) rfl).2
    | inr => exact (k (a := Heap.cell a.1 a.2) rfl).1.symm
  have bad := congrArg (fun u : D.State => u.get a.1) eq
  rw [Heap.cell, Heap.get_put] at bad
  cases bad

theorem typed :
    (spec D c).Typed (forward D) (fun _ _ => {emp}) (fun _ _ => {emp}) ∧
    (spec D c).Typed (constant D) (fun _ _ => {emp}) (fun _ _ => {emp}) :=
  ⟨Finite.specialize_typing (finite_typed D c).1 (), Finite.specialize_typing (finite_typed D c).2 ()⟩

theorem only_left (ok : (spec D c).Valid) (a : Input D) :
    Triple {emp} (c a) (fun b => {h | b = .inl () ∧ h = emp}) := by
  have h := triple_inter (ok none a (.inl ())) (ok none a (.inr ()))
  refine triple_mono h (fun _ m => m) ?_
  rintro (_ | _) w ⟨h₀, h₁⟩
  · exact ⟨rfl, h₀⟩
  · change w = emp at h₀
    change w = Heap.cell a.1 a.2 at h₁
    have eq := congrArg (fun u : D.State => u.get a.1) (h₀.symm.trans h₁)
    rw [Heap.cell, Heap.get_put] at eq
    cases eq

theorem equivalent (ok : (spec D c).Valid) :
    (spec D c).Equivalent (forward D) (constant D) (fun _ _ => {emp}) (fun _ _ => {emp}) := by
  rintro γ ⟨⟩
  obtain ⟨p, q⟩ := typed D c
  refine ⟨Spec.der_sound ok (p γ .unit), Spec.der_sound ok (q γ .unit), ?_⟩
  simp only [forward, constant, Spec.run, Spec.eval, Interp.interpL, Interp.interpP, Interp.var]
  change Agree {emp} (seq (c γ.2) ret) (seq (c γ.2) (fun _ => ret (.inl ())))
  apply agree_seq (only_left D c ok γ.2) (fun _ _ _ _ _ => rfl)
  rintro b _ ⟨rfl, _⟩ _ _ _
  rfl

private noncomputable def extra : Call D := fun a =>
  seq (Ghost.inhale {Heap.cell a.1 a.2}) fun _ => ret (.inr ())

private theorem valid_extra : ValidUp (spec D (extra D)) := by
  rintro (_ | f) a e
  · change Triple (star {emp} Set.univ)
      (seq (Ghost.inhale {Heap.cell a.1 a.2}) (fun _ => ret (Sum.inr ()))) (upPost ((probe D a).post e))
    apply triple_seq (triple_frame (Ghost.inhale_valid {Heap.cell a.1 a.2}) Set.univ)
    intro _
    apply triple_mono (triple_ret (upPost ((probe D a).post e)) (.inr ())) _ (fun _ _ h => h)
    cases e with
    | inl => exact fun w _ => ⟨emp, w, rfl, trivial, join_comm (join_emp w)⟩
    | inr => exact fun _ h => h
  · exact triple_frame (valid D f a e) Set.univ

private theorem distinct (a : Input D) :
    seq (extra D a) ret emp ≠ seq (extra D a) (fun _ => ret (.inl ())) emp := by
  intro e
  simp only [extra, seq_assoc, ret_seq] at e
  let P : Bit × D.State → Prop := fun z => z.1 = .inl ()
  have t : Catastrophic.wp P (seq (Ghost.inhale {Heap.cell a.1 a.2})
      (fun _ => ret (.inl ())) emp) := by
    rw [seq, Catastrophic.wp_bind]
    rintro _ _ _ rfl
    rfl
  rw [← e, seq, Catastrophic.wp_bind] at t
  have := t ((), Heap.cell a.1 a.2) ⟨_, rfl, join_emp _⟩
  cases this _ rfl

theorem not_at (a : Input D) {U : Set D.State} (hu : emp ∈ U)
    {Q : Post D.State Bit} {fr : Bool} {G : (spec D c).Schemas}
    (hg : ∀ {L} (p q : (spec D c).Point L) F, G p q F → uniform D c p q F) :
    ¬ (spec D c).EqDer G false fr
      ⟨forward D, ((), a), .unit⟩ ⟨constant D, ((), a), .unit⟩ U Q := by
  intro h
  let d : Actions (spec D c) := (spec D (extra D)).impl.eop
  have m : (replace (spec D c) d).Models (transport d G) := by
    rintro _ _ _ _ ⟨p, q, k, rfl, rfl⟩
    exact hg p q _ k (extra D)
  have e := equal_up (C := replace (spec D c) d) (valid_extra D) m (change_model d h)
  have eq := e.2.2 emp ⟨emp, emp, hu, trivial, join_emp _⟩ emp emp (join_emp _)
  simp only [forward, constant, point, Spec.Point.eval, Spec.eval, Interp.interpL,
    Interp.interpP, Interp.var] at eq
  exact distinct D a eq

end Silmaril.SSA.PowersetC1.Proofs
