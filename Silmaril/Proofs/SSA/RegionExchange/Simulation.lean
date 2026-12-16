module

public import Silmaril.Proofs.SSA.RegionExchange.Paths

@[expose] public section

namespace Silmaril.SSA.RegionExchange.Proofs

open _root_.SSA AssertionPowerset AssertionPowerset.Spec SSA.SepAlg
universe u
variable {H : Type u} [SepAlg H] {S : Sig} {C : Spec H S} {G : C.Schemas}
    {Γ Δ : Ctx S} {L M N : S.LTy} {P : S.CTy} {A B : S.Ty}
    {γ : C.Env Γ} {x : C.Arg P} {U V : Set H}
    {Q : Post H (C.Exit L)} {K : Post H (C.Exit M)}

variable {O : S.LTy}

theorem at_left (t : Lbl S Γ L M) (s : Lbl S Γ L N) (γ : C.Env Γ) (x : C.Exit M) :
    atC (.pair t s) γ (.inl x) = atC t γ x := step (.left t s)

theorem at_right (t : Lbl S Γ L M) (s : Lbl S Γ L N) (γ : C.Env Γ) (x : C.Exit N) :
    atC (.pair t s) γ (.inr x) = atC s γ x := step (.right t s)

theorem at_fst (t : Lbl S Γ L (.prod M N)) (γ : C.Env Γ) (x : C.Exit M) :
    atC (.fst t) γ x = atC t γ (.inl x) := step (.fst t)

theorem at_snd (t : Lbl S Γ L (.prod M N)) (γ : C.Env Γ) (x : C.Exit N) :
    atC (.snd t) γ x = atC t γ (.inr x) := step (.snd t)

def loop (t : Lbl S Γ (.prod M N) N) : Lbl S Γ M N := .fix .stoup t

theorem at_fix (f : Lbl S Γ L M) (t : Lbl S Γ (.prod M N) N) (γ : C.Env Γ) (x : C.Exit N) :
    atC (.fix f t) γ x = bind (atC (loop t) γ x) (atC f γ) := by
  rw [← at_sub, loop, LTm.ssubst, LTm.stoup_ssubst]

theorem at_loop_ren (ρ : Ren Γ Δ) {δ : C.Env Δ} (h : C.interp.ren ρ δ = γ)
    (t : Lbl S Γ (.prod M N) N) : atC (loop (t.ren ρ)) δ = atC (loop t) γ := by
  simpa only [loop, LTm.ren] using at_rename ρ h (loop t)

theorem at_loop_wk (t : Lbl S Γ (.prod M N) N) (γ : C.Env Γ) (b : C.Exit (.arr B)) :
    atC (C := C) (loop (t.wk (B := B))) (γ, b) = atC (loop t) γ :=
  at_loop_ren Ren.wk (by rw [Interp.ren_wk]; rfl) t

def sides (f : Lbl S Γ L M) (h : Lbl S Γ O N) : Lbl S Γ (.prod L O) (.prod M N) :=
  .pair (f.ssubst (.fst .stoup)) (h.ssubst (.snd .stoup))

variable {t : Lbl S Γ (.prod M N) N} {f : Lbl S Γ L M} {h : Lbl S Γ O N}
    {d : Lbl S Γ (.prod L O) O} {I : Post H (C.Exit N)} {J : Post H (C.Exit O)}

theorem typed_sides (df : ∀ y, TypedAt (atC f γ y) (K y) Q)
    (dh : ∀ a, TypedAt (atC h γ a) (I a) J) (v : C.Exit (.prod M N)) :
    TypedAt (atC (sides f h) γ v) (Sum.elim K I v) (Sum.elim Q J) := by
  cases v with
  | inl y =>
    rw [sides, at_left, at_sub]
    refine TypedAt.bind (label _ γ) (df y) (fun z => ?_)
    rw [at_fst, at_id]
    exact typed_pure (L := .prod L O) (Q := Sum.elim Q J) (.inl z)
  | inr a =>
    rw [sides, at_right, at_sub]
    refine TypedAt.bind (label _ γ) (dh a) (fun z => ?_)
    rw [at_snd, at_id]
    exact typed_pure (L := .prod L O) (Q := Sum.elim Q J) (.inr z)

theorem at_back (f : Lbl S Γ L M) (h : Lbl S Γ O N) (γ : C.Env Γ) :
    atC ((sides f .stoup).ssubst (back h)) γ = atC (sides f h) γ := by
  funext v
  cases v with
  | inl y =>
    simp only [sides, LTm.ssubst, at_left, LTm.ssubst_ssubst]
    rw [at_sub, at_sub]
    congr 1
    funext z
    rw [at_fst, back, at_left]
  | inr a =>
    simp only [sides, LTm.ssubst, at_right, at_snd, back]

/-- Push the final continuation into the body with fix-nat, then simulate
the recursive edge. Both arms of the square may perform effects. -/
theorem simulate (dt : ∀ a, TypedAt (atC t γ a) (I a) (Sum.elim K I))
    (df : ∀ y, TypedAt (atC f γ y) (K y) Q)
    (dd : ∀ b, TypedAt (atC d γ b) (J b) (Sum.elim Q J))
    (dh : ∀ a, TypedAt (atC h γ a) (I a) J)
    (sq : ∀ a, E G (bind (atC t γ a) (atC (sides f h) γ))
      (bind (atC h γ a) (atC d γ)) (I a) (Sum.elim Q J)) (x : C.Exit N) :
    E G (bind (atC (loop t) γ x) (atC f γ))
      (bind (atC h γ x) (atC (loop d) γ)) (I x) Q := by
  let c := t.ssubst (sides f .stoup)
  have nat : atC (.fix f t) γ x = atC (loop c) γ x := by
    have e := step (C := C) (.plain (γ := γ) (x := x) (.fix_nat .stoup f t))
    rw [LTm.ssubst_stoup] at e
    exact e
  rw [← at_fix, nat, ← at_sub]
  apply eq_cls.mpr
  refine .sim Q I J (fun _ => .stoup) ?_ (fun b => typed_cls.mp (dd b))
    (fun a => typed_cls.mp (dh a)) ?_
  · intro a
    apply (typed_cls (p := ⟨c, γ, a⟩)).mp
    change TypedAt (atC c γ a) _ _
    unfold c; rw [at_sub]
    exact TypedAt.bind (label _ γ) (dt a) (typed_sides df (fun _ => typed_cls.mpr .stoup))
  · intro a
    apply eq_cls.mp
    change E G (atC (c.ssubst (back h)) γ a) (atC (h.ssubst d) γ a) _ _
    unfold c
    rw [LTm.ssubst_ssubst, at_sub, at_sub, at_back]
    exact sq a

end Silmaril.SSA.RegionExchange.Proofs
