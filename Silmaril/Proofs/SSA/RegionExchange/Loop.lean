module

public import Silmaril.Proofs.SSA.RegionExchange.Carry

@[expose] public section

namespace Silmaril.SSA.RegionExchange.Proofs

open _root_.SSA AssertionPowerset AssertionPowerset.Spec SSA.SepAlg
universe u
variable {H : Type u} [SepAlg H] {S : Sig} {C : Spec H S} {G : C.Schemas}
    {Γ Δ : Ctx S} {L M N : S.LTy} {P : S.CTy} {A B : S.Ty}
    {γ : C.Env Γ} {x : C.Arg P} {U V : Set H}
    {Q : Post H (C.Exit L)} {K : Post H (C.Exit M)}

variable {I : Post H (C.Exit N)} {D : Post H (C.Exit (.arr B))}
    {t : Lbl S Γ (.prod M N) N} {s : Reg S Γ (.arr B)} {k : Lbl S (B :: Γ) L M}

theorem frame_body (dt : ∀ a, TypedAt (atC t γ a) (I a) (Sum.elim K I)) (F : Set H)
    (a : C.Exit N) : TypedAt (atC t γ a) (star (I a) F)
      (Sum.elim (fun y => star (K y) F) (fun z => star (I z) F)) :=
  ((dt a).frame F).conseq le_rfl (by intro v; cases v <;> exact le_rfl)

/-- From the delayed exit, enter the extended loop by executing the other
region. With its result fixed, enter the very same loop purely. -/
theorem loop_local (ds : TypedAt (atC s γ .unit) V D)
    (ht : ∀ a, Moves G (atC t γ a) (atC s γ .unit) (I a) V (Sum.elim K I) D)
    (dk : ∀ b y, TypedAt (atC (C := C) k (γ, b) y) (star (K y) (D b)) Q)
    (x : C.Exit N) :
    E G (bind (atC (loop t) γ x) (fun y => bind (atC s γ .unit) (fun b => atC k (γ, b) y)))
      (bind (atC s γ .unit) (fun b => bind (atC (loop t) γ x) (atC k (γ, b)))) (star (I x) V) Q := by
  let J : Post H (C.Exit (State B N)) := fun z => star (I z.2) (D z.1)
  have dt := fun a => (ht a).lhs
  have dc (b : C.Exit (.arr B)) (a : C.Exit N) :
      TypedAt (atC (C := C) (carry B N) (γ, b) a) (star (I a) (D b)) J := by
    rw [at_carry]
    exact typed_pure (Q := J) (b, a)
  have dk' (b : C.Exit (.arr B)) (v : C.Exit (.prod M N)) :
      TypedAt (atC (C := C) (sides k (carry B N)) (γ, b) v)
        (star (Sum.elim K I v) (D b)) (Sum.elim Q J) := by
    have h := typed_sides (dk b) (dc b) v
    cases v <;> exact h
  have dd (z : C.Exit (State B N)) : TypedAt (atC (body t k) γ z) (J z) (Sum.elim Q J) := by
    obtain ⟨b, a⟩ := z
    rw [at_body]
    exact TypedAt.bind (label _ _) ((dt a).frame (D b)) (dk' b)
  have df (y : C.Exit M) : TypedAt (atC (delay s k) γ y) (star (K y) V) Q := by
    rw [at_delay]
    exact TypedAt.bind ((binary k γ).col y) (ds.frame_left (K y)) (fun b => dk b y)
  have dh (a : C.Exit N) : TypedAt (atC (delay s (carry B N)) γ a) (star (I a) V) J := by
    rw [at_delay]
    exact TypedAt.bind ((binary _ γ).col a) (ds.frame_left (I a)) (fun b => dc b a)
  -- Both exits and recursive edges move the second region across one body.
  have e := simulate (G := G) (frame_body dt V) df dd dh (fun a => by
    rw [sides_delay, delay_carry_bind]
    simp only [at_body]
    exact (ht a).eqn _ (binary _ γ) dk') x
  rw [at_delay, delay_carry_bind] at e
  -- The pure inclusion of the fixed-result slice needs no exchange premise.
  have j (b : C.Exit (.arr B)) :
      E G (bind (atC (loop t) γ x) (atC (C := C) k (γ, b)))
        (atC (loop (body t k)) γ (b, x)) (star (I x) (D b)) Q := by
    have uncarry := simulate (G := G) (t := t.wk) (d := (body t k).wk)
      (γ := (γ, b)) (I := fun a => star (I a) (D b)) (K := fun y => star (K y) (D b))
      (fun a => by rw [at_wk]; exact frame_body dt (D b) a) (dk b)
      (fun z => by rw [at_wk]; exact dd z) (dc b) (fun a => by
        rw [at_wk, at_weaken, at_carry, bind_pure _ (label _ γ), ← at_body]
        exact E.refl (dd (b, a))) x
    rw [at_loop_wk, at_loop_wk, at_carry, bind_pure _ (label _ γ)] at uncarry
    exact uncarry
  exact e.trans (E.bind (carry_label _ γ x) ((binary k γ).start ⟨_, rfl⟩)
    (E.refl (ds.frame_left (I x))) (fun b => (j b).symm))

theorem Moves.loop {r : Code C (.arr B)} (dr : TypedAt r V D)
    (ht : ∀ a, Moves G (atC t γ a) r (I a) V (Sum.elim K I) D) (x : C.Exit N) :
    Moves G (atC (loop t) γ x) r (I x) V K D := by
  refine ⟨typed_cls.mpr (.fix K I (fun _ => .stoup) (fun a => typed_cls.mp (ht a).lhs)),
    dr, fun {_} k {_} hk dk => ?_⟩
  obtain ⟨_, f, s, δ, rfl, rfl⟩ := hk.together dr.term
  obtain ⟨_, ρ, σ, θ, hρ, hσ⟩ := common γ δ
  have h := loop_local (t := t.ren ρ) (s := s.ren σ) (k := f.ren σ.lift) (γ := θ)
    (G := G) (I := I) (K := K) (D := D) (V := V)
    (by rw [at_rename σ hσ]; exact dr)
    (by rw [at_rename ρ hρ, at_rename σ hσ]; exact ht)
    (fun b y => by rw [at_lift σ hσ]; exact dk b y) x
  simpa only [at_loop_ren ρ hρ, at_rename σ hσ, at_lift σ hσ] using h

end Silmaril.SSA.RegionExchange.Proofs
