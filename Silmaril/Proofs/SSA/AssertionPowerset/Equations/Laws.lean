module

public import Silmaril.SSA.AssertionPowerset.Equations.Defs

public section

namespace Silmaril.SSA.AssertionPowerset.Spec.Proofs

open _root_.SSA SSA.SepAlg
universe u
variable {H : Type u} [SepAlg H] {S : Sig} {C : Spec H S} {G : C.Schemas}
    {Γ Δ : Ctx S} {L E M N : S.LTy} {P : S.CTy} {p q : C.Point L} {γ : C.Env Γ}
    {U : Set H} {Q : Post H (C.Exit L)} {ext fr : Bool}

private theorem ssubst_der {x : C.Arg P} {s : Lbl S Γ L M} {t : LTm S Γ M P}
    {K : Post H (C.Exit M)} (dt : C.Der false t γ x U K) (ds : ∀ y, C.Der false s γ y (K y) Q) :
    C.Der false (t.ssubst s) γ x U Q :=
  (step_der (.plain (.slet_beta s t)) U Q).mp (.slet K dt ds)

theorem eqder_typed (d : C.EqDer G ext fr p q U Q) : p.der U Q ∧ q.der U Q := by
  induction d with
  | refl h => exact ⟨h, h⟩
  | symm _ i => exact i.symm
  | trans _ _ a b => exact ⟨a.1, b.2⟩
  | step h t => exact ⟨t, (step_der h ..).mp t⟩
  | schema _ _ a b | test _ a b _ => exact ⟨a, b⟩
  | frame F _ _ i => exact ⟨frame_free i.1 F, frame_free i.2 F⟩
  | cover _ i => exact ⟨.cover (fun h hh => (i h hh).1), .cover (fun h hh => (i h hh).2)⟩
  | conseq _ h k i => exact ⟨.conseq i.1 h k, .conseq i.2 h k⟩
  | slet K _ _ t s => exact ⟨.slet K t.1 (fun y => (s y).1), .slet K t.2 (fun y => (s y).2)⟩
  | fix K I _ _ s t =>
    exact ⟨.fix K I (fun y => (s y).1) (fun y => (t y).1),
      .fix K I (fun y => (s y).2) (fun y => (t y).2)⟩
  | sim K I J s t d h _ _ =>
    exact ⟨.fix K I s t, ssubst_der (h _) (fun _ => .fix K J s d)⟩
  | @op Γ L γ Q f v v' r r' e F eq _ i =>
    refine ⟨.op e F (fun y => (i y).1), der_iff.mpr ?_⟩
    change _ ⊆ (C.contract f (C.interp.interpP v' γ)).req (fun x => C.need r' (γ, x) .unit Q)
    rw [← eq]
    exact fun _ h => ⟨e, F, h, fun y => der_need (i y).2⟩

theorem back_run (h : Lbl S Γ N M) :
    C.run (back (K := E) h) γ = liftSim (C.run h γ) := by
  funext a
  cases a with
  | inl _ => rfl
  | inr y =>
    change (C.eval (h.ssubst (.snd .stoup)) γ y).1 = _
    rw [eval_ssubst]
    rfl

theorem fix_sim {s : Lbl S Γ L E} {t : Lbl S Γ (.prod E M) M}
    {d : Lbl S Γ (.prod E N) N} {h : Lbl S Γ N M}
    {K : Post H (C.Exit E)} {I : Post H (C.Exit M)} {J : Post H (C.Exit N)}
    (ts : ∀ y, Triple (K y) (C.run s γ y) Q)
    (tc : Invariant I (C.run t γ) K) (td : Invariant J (C.run d γ) K)
    (tm : ∀ a, Triple (I a) (C.run h γ a) J)
    (sq : ∀ a, Agree (I a) (C.run (t.ssubst (back h)) γ a) (C.run (h.ssubst d) γ a))
    (x : C.Exit M) :
    Equal (I x) (C.run (.fix s t) γ x) (C.run (h.ssubst (.fix s d)) γ x) Q := by
  have square (a : C.Exit M) : Agree (I a) (seq (C.run t γ a) (liftSim (C.run h γ)))
      (seq (C.run h γ a) (C.run d γ)) := by
    have e := sq a
    unfold run at e
    rw [eval_ssubst, eval_ssubst] at e
    rwa [← back_run (E := E) h]
  have e := equal_seq (equal_simulation tc td tm square x)
    (fun y => show Equal (K y) (C.run s γ y) (C.run s γ y) Q from ⟨ts y, ts y, fun _ _ _ _ _ => rfl⟩)
  have de : C.run (.fix s d) γ = fun y => seq (dagger (C.run d γ) y) (C.run s γ) :=
    funext fun y => congrArg Prod.fst (eval_fix s d y)
  unfold run
  rw [eval_fix, eval_ssubst, de, ← seq_assoc]
  exact e

theorem eqder_sound (cv : C.Valid) (gv : C.Models G) (e : C.EqDer G ext fr p q U Q) :
    Equal U p.eval.1 q.eval.1 Q := by
  induction e with
  | refl h => exact ⟨der_sound cv h, der_sound cv h, fun _ _ _ _ _ => rfl⟩
  | symm _ i => exact ⟨i.2.1, i.1, fun a ha g w j => (i.2.2 a ha g w j).symm⟩
  | trans _ _ i k =>
    exact ⟨i.1, k.2.1, fun a ha g w j => (i.2.2 a ha g w j).trans (k.2.2 a ha g w j)⟩
  | step h t =>
    rw [← step_eval h]
    exact ⟨der_sound cv t, der_sound cv t, fun _ _ _ _ _ => rfl⟩
  | schema h sub a b =>
    exact ⟨der_sound cv a, der_sound cv b,
      fun u hu => agree_frame (gv _ _ _ h) Set.univ u (sub hu)⟩
  | frame F _ _ ih => exact equal_frame ih F
  | cover _ i => exact ⟨fun h hh => (i h hh).1 rfl, fun h hh => (i h hh).2.1 rfl,
      fun h hh => (i h hh).2.2 h rfl⟩
  | conseq _ h k i => exact ⟨triple_mono i.1 h k, triple_mono i.2.1 h k, fun a ha => i.2.2 a (h ha)⟩
  | test _ a b tests => exact equal_iff_tests.mpr ⟨der_sound cv a, der_sound cv b, tests⟩
  | slet K _ _ t s =>
    simp only [Point.eval, eval_slet]
    exact equal_seq t s
  | fix K I _ _ s t =>
    simp only [Point.eval, eval_fix]
    exact equal_seq (equal_dagger t _) s
  | sim K I J s t d h _ i =>
    exact fix_sim (fun y => der_sound cv (s y)) (fun y => der_sound cv (t y))
      (fun y => der_sound cv (d y)) (fun y => der_sound cv (h y)) (fun y => (i y).2.2) _
  | @op Γ L γ Q f v v' r r' e F eq _ i =>
    change Equal _ (seq (C.impl.eop f (C.interp.interpP v γ)) (fun y => C.run r (γ, y) .unit))
      (seq (C.impl.eop f (C.interp.interpP v' γ)) (fun y => C.run r' (γ, y) .unit)) Q
    rw [← eq]
    have t := triple_frame (cv f _ e) F
    exact equal_seq ⟨t, t, fun _ _ _ _ _ => rfl⟩ i

variable {t s : LTm S Γ L P} {W : C.Refine Γ P} {R : C.Refine Γ (.lab L)}

theorem proves_typed (d : C.Proves G ext t s W R) : C.Typed t W R ∧ C.Typed s W R :=
  ⟨fun γ x => der_iff.mpr (der_need (eqder_typed (d γ x)).1),
    fun γ x => der_iff.mpr (der_need (eqder_typed (d γ x)).2)⟩

theorem proves_sound (cv : C.Valid) (gv : C.Models G) (e : C.Proves G ext t s W R) :
    C.Equivalent t s W R :=
  fun γ x => eqder_sound cv gv (e γ x)

theorem proves_test_iff (cv : C.Valid) (gv : C.Models G) :
    C.Proves G true t s W R ↔ C.Typed t W R ∧ C.Typed s W R ∧ C.Equivalent t s W R := by
  constructor
  · exact fun d => ⟨(proves_typed d).1, (proves_typed d).2, proves_sound cv gv d⟩
  · rintro ⟨a, b, e⟩ γ x
    exact .test rfl (remove_frame (a γ x)) (remove_frame (b γ x)) (equal_iff_tests.mp (e γ x)).2.2

theorem complete_iff_typing (cv : C.Valid) (gv : C.Models G) :
    (∀ t s : LTm S Γ L P, C.Equivalent t s W R → C.Proves G true t s W R) ↔
      (∀ t : LTm S Γ L P, C.Correct t W R → C.Typed t W R) := by
  constructor
  · intro h r a
    exact (proves_typed (h r r (fun γ x => ⟨a γ x, a γ x, fun _ _ _ _ _ => rfl⟩))).1
  · intro h a b e
    exact (proves_test_iff cv gv).mpr
      ⟨h a (fun γ x => (e γ x).1), h b (fun γ x => (e γ x).2.1), e⟩

theorem lift_steps {p' q' : C.Point L} (a : Step p p') (b : Step q q')
    (e : C.EqDer G ext fr p' q' U Q) : C.EqDer G ext fr p q U Q := by
  obtain ⟨l, r⟩ := eqder_typed e
  exact .trans (.step a ((step_der a ..).mpr l)) (.trans e (.symm (.step b ((step_der b ..).mpr r))))

theorem proves_ren (ρ : Ren Γ Δ) (e : C.Proves G ext t s W R) :
    C.Proves G ext (t.ren ρ) (s.ren ρ) (W ∘ C.interp.ren ρ) (R ∘ C.interp.ren ρ) :=
  fun δ x => lift_steps (.ren ρ t) (.ren ρ s) (e (C.interp.ren ρ δ) x)

theorem proves_subst (σ : Subst Γ Δ) (e : C.Proves G ext t s W R) :
    C.Proves G ext (t.subst σ) (s.subst σ) (W ∘ C.interp.subst σ) (R ∘ C.interp.subst σ) :=
  fun δ x => lift_steps (.subst σ t) (.subst σ s) (e (C.interp.subst σ δ) x)

theorem proves_ssubst {a b : LTm S Γ M P} {u v : Lbl S Γ L M} {K : C.Refine Γ (.lab M)}
    (e : C.Proves G ext a b W K) (d : C.Proves G ext u v K R) :
    C.Proves G ext (a.ssubst u) (b.ssubst v) W R := by
  intro γ x
  have m := EqDer.slet (K γ) (e γ x) (d γ)
  exact .trans (.symm (.step (.plain (.slet_beta u a)) (eqder_typed m).1))
    (.trans m (.step (.plain (.slet_beta v b)) (eqder_typed m).2))

end Silmaril.SSA.AssertionPowerset.Spec.Proofs
