module

public import Silmaril.SSA.PowersetComparison.Closure.Defs

/-! New invariance argument for Neel Krishnaswami's powerset control rules.
The two inductions use AssertionPowerset's region and equation soundness APIs. -/

public section

namespace Silmaril.SSA.PowersetComparison.Proofs

open _root_.SSA SSA.SepAlg AssertionPowerset

variable {H X Y : Type} [SepAlg H] {S : Sig} {C : Spec H S} {U : Set H}

private theorem up_frame (P F : Set H) : up (star P F) = star (up P) F := by
  rw [up, up, Spec.star_assoc, Spec.star_assoc, star_comm F]

private theorem post_frame (P : Post H X) (F : Set H) :
    upPost (fun x => star (P x) F) = fun x => star (upPost P x) F :=
  funext fun x => up_frame (P x) F

private theorem up_sum (K : Post H X) (I : Post H Y) :
    upPost (Sum.elim K I) = Sum.elim (upPost K) (upPost I) := by
  funext y
  cases y <;> rfl

private theorem region_up (ok : ValidUp C) {Q : Post H X} {c : Beh H X}
    (d : Region (C.actions Set.univ) U c Q) : Triple (up U) c (upPost Q) := by
  induction d with
  | pure Q x => exact triple_ret (upPost Q) x
  | op a h =>
    obtain ⟨f, _, v, e, rfl⟩ := h
    exact ok f v e
  | bind _ _ i j => exact triple_seq i j
  | @loop _ _ I Q c _ x i =>
    rw [up_sum] at i
    exact triple_dagger (I := upPost I) i x
  | frame F _ i => rw [up_frame, post_frame]; exact triple_frame i F
  | conseq _ h k i =>
    exact triple_mono i (Spec.star_mono_left h _) (fun x => Spec.star_mono_left (k x) _)
  | cover _ i =>
    rintro _ ⟨p, f, hp, _, j⟩
    exact i p hp ⟨p, f, rfl, trivial, j⟩

variable {L : S.LTy} {Q : Post H (C.Exit L)} {fr : Bool}

/-- A derivation remains sound if all the contracts are interpreted
up to an arbitrary spare part, including at recursive exits. -/
theorem typed_up (ok : ValidUp C) {Γ : Ctx S} {P : S.CTy} {t : LTm S Γ L P}
    {γ : C.Env Γ} {x : C.Arg P} (d : C.Der fr t γ x U Q) :
    Triple (up U) (C.run t γ x) (upPost Q) := by
  exact region_up ok (Spec.der_region d (Set.subset_univ _))

/-- Without extensionality, every equation is invariant under this
weakening, provided the signature equations are still valid. -/
theorem equal_up (ok : ValidUp C) {G : C.Schemas} (m : C.Models G) {p q : C.Point L}
    (d : C.EqDer G false fr p q U Q) : Equal (up U) p.eval.1 q.eval.1 (upPost Q) := by
  induction d with
  | refl h => exact ⟨typed_up ok h, typed_up ok h, fun _ _ _ _ _ => rfl⟩
  | symm _ i => exact ⟨i.2.1, i.1, fun a ha g w j => (i.2.2 a ha g w j).symm⟩
  | trans _ _ i k =>
    exact ⟨i.1, k.2.1, fun a ha g w j => (i.2.2 a ha g w j).trans (k.2.2 a ha g w j)⟩
  | step h t =>
    rw [← Spec.step_eval h]
    exact ⟨typed_up ok t, typed_up ok t, fun _ _ _ _ _ => rfl⟩
  | schema h sub a b =>
    exact ⟨typed_up ok a, typed_up ok b, fun u hu =>
      agree_frame (agree_frame (m _ _ _ h) Set.univ) Set.univ u (Spec.star_mono_left sub _ hu)⟩
  | frame F _ _ i => rw [up_frame, post_frame]; exact equal_frame i F
  | cover h i =>
    refine ⟨typed_up ok (Spec.eqder_typed (.cover h)).1,
      typed_up ok (Spec.eqder_typed (.cover h)).2, ?_⟩
    rintro u ⟨p, f, hp, _, j⟩
    exact (i p hp).2.2 u ⟨p, f, rfl, trivial, j⟩
  | conseq _ h k i =>
    have e := Spec.star_mono_left h Set.univ
    have t := fun x => Spec.star_mono_left (k x) Set.univ
    exact ⟨triple_mono i.1 e t, triple_mono i.2.1 e t, fun u hu => i.2.2 u (e hu)⟩
  | test h => cases h
  | slet K _ _ t s =>
    simp only [Spec.Point.eval, Spec.eval_slet]
    exact equal_seq t s
  | fix K I _ _ s t =>
    simp only [Spec.Point.eval, Spec.eval_fix]
    rw [up_sum] at t
    exact equal_seq (equal_dagger (I := upPost I) t _) s
  | sim K I J s t d h _ i =>
    have u := fun y => typed_up ok (t y)
    have v := fun y => typed_up ok (d y)
    rw [up_sum] at u v
    exact Spec.fix_sim (K := upPost K) (I := upPost I) (J := upPost J)
      (fun y => typed_up ok (s y)) u v (fun y => typed_up ok (h y)) (fun y => (i y).2.2) _
  | @op Γ L γ Q f v v' r r' e F eq _ i =>
    change Equal _ (seq (C.impl.eop f (C.interp.interpP v γ)) (fun y => C.run r (γ, y) .unit))
      (seq (C.impl.eop f (C.interp.interpP v' γ)) (fun y => C.run r' (γ, y) .unit)) _
    rw [← eq, up_frame]
    simp only [up_frame] at i
    have t := triple_frame (ok f _ e) F
    exact equal_seq ⟨t, t, fun _ _ _ _ _ => rfl⟩ i

end Silmaril.SSA.PowersetComparison.Proofs
