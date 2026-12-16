module

public import Silmaril.SSA.AssertionPowerset.Equations.Thms

public section

namespace Silmaril.SSA.AssertionPowerset.Spec.Proofs

open _root_.SSA SSA.SepAlg
universe u
variable {H : Type u} [SepAlg H] {S : Sig} {C : Spec H S} {G : C.Schemas}
    {Γ Δ : Ctx S} {L E M N : S.LTy} {P : S.CTy} {p q : C.Point L} {γ : C.Env Γ}
    {U : Set H} {Q : Post H (C.Exit L)} {ext fr : Bool}

private theorem extend {F V : Set H} (e : U ⊆ star V Set.univ) : star U F ⊆ star V Set.univ := by
  rintro h ⟨u, f, hu, _, j⟩
  obtain ⟨v, a, hv, _, k⟩ := e hu
  obtain ⟨af, _, l⟩ := join_assoc k j
  exact ⟨v, af, hv, trivial, l⟩

private theorem sum_star {X Y : Type u} (R : Post H X) (I : Post H Y) (F : Set H) :
    (fun x => star (Sum.elim R I x) F) =
      Sum.elim (fun x => star (R x) F) (fun y => star (I y) F) := by
  funext x
  cases x <;> rfl

theorem eq_frame_free (e : C.EqDer G ext false p q U Q) (F : Set H) :
    C.EqDer G ext false p q (star U F) (fun x => star (Q x) F) := by
  induction e with
  | refl h => exact .refl (frame_free h F)
  | symm _ i => exact .symm i
  | trans _ _ i j => exact .trans i j
  | step h a => exact .step h (frame_free a F)
  | schema h sub a b => exact .schema h (extend sub) (frame_free a F) (frame_free b F)
  | frame _ h => cases h
  | cover _ i =>
    apply EqDer.cover
    rintro w ⟨a, g, ha, hg, j⟩
    exact .conseq (i a ha) (Set.singleton_subset_iff.mpr ⟨a, g, rfl, hg, j⟩) le_rfl
  | conseq _ h k i => exact .conseq i (star_mono_left h F) (fun x => star_mono_left (k x) F)
  | test flag a b tests =>
    refine .test flag (frame_free a F) (frame_free b F) ?_
    rw [star_assoc]
    rintro w ⟨u, g, hu, _, j⟩
    exact tests w ⟨u, g, hu, trivial, j⟩
  | slet K _ _ t s => exact .slet (fun y => star (K y) F) t s
  | fix K I _ _ s t =>
    exact .fix (fun y => star (K y) F) (fun y => star (I y) F) s
      (fun y => .conseq (t y) le_rfl (sum_star K I F).le)
  | sim K I J s t d h _ i =>
    refine .sim (fun y => star (K y) F) (fun y => star (I y) F) (fun y => star (J y) F)
      (fun y => frame_free (s y) F) ?_ ?_ (fun y => frame_free (h y) F)
      (fun y => .conseq (i y) le_rfl (sum_star K J F).le)
    · exact fun y => .conseq (frame_free (t y) F) le_rfl (sum_star K I F).le
    · exact fun y => .conseq (frame_free (d y) F) le_rfl (sum_star K J F).le
  | op e A eq _ i =>
    rw [star_assoc]
    exact .op e (star A F) eq fun y => by rw [← star_assoc]; exact i y

theorem eq_remove_frame (d : C.EqDer G ext fr p q U Q) : C.EqDer G ext false p q U Q := by
  induction d with
  | refl h => exact .refl h
  | symm _ i => exact .symm i
  | trans _ _ i j => exact .trans i j
  | step h t => exact .step h t
  | schema h k a b => exact .schema h k a b
  | test flag a b t => exact .test flag a b t
  | frame F _ _ i => exact eq_frame_free i F
  | cover _ i => exact .cover i
  | conseq _ h k i => exact .conseq i h k
  | slet K _ _ t s => exact .slet K t s
  | fix K I _ _ s t => exact .fix K I s t
  | sim K I J s t d h _ i => exact .sim K I J s t d h i
  | op e F eq _ i => exact .op e F eq i

theorem eq_union {A : Type*} (F : A → Set H) :
    C.EqDer G ext fr p q (⋃ a, F a) Q ↔ ∀ a, C.EqDer G ext fr p q (F a) Q := by
  refine ⟨fun h a => .conseq h (Set.subset_iUnion _ _) le_rfl, fun h => .cover ?_⟩
  intro w hw
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hw
  exact .conseq (h a) (Set.singleton_subset_iff.mpr ha) le_rfl

end Silmaril.SSA.AssertionPowerset.Spec.Proofs
