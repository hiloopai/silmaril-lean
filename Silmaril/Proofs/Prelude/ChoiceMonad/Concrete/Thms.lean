module

public import Silmaril.Prelude.ChoiceMonad.Concrete.Defs

/-! # Laws for the genuine nonempty-set monad -/

@[expose] public section

namespace Silmaril.Proofs.Prelude.ChoiceMonad.Concrete

universe u

open Set
open Silmaril

variable {α β γ : Type u}

@[simp] theorem NSet.mem_bind (s : NSet α) (f : α → NSet β) (b : β) :
    b ∈ NSet.bind s f ↔ ∃ a ∈ s, b ∈ f a := by
  simp [NSet.bind]

@[simp] theorem NSet.coe_bind (s : NSet α) (f : α → NSet β) :
    (NSet.bind s f : Set β) = ⋃ a ∈ (s : Set α), (f a : Set β) := rfl

@[simp] theorem NSet.bind_pure (s : NSet α) : NSet.bind s NSet.singleton = s := by
  apply SetLike.coe_injective
  ext b
  simp [NSet.bind, NSet.singleton]

@[simp] theorem NSet.pure_bind (a : α) (f : α → NSet β) :
    NSet.bind (NSet.singleton a) f = f a := by
  apply SetLike.coe_injective
  ext b
  simp [NSet.bind, NSet.singleton]

theorem NSet.bind_assoc (s : NSet α) (f : α → NSet β) (g : β → NSet γ) :
    NSet.bind (NSet.bind s f) g = NSet.bind s (fun a => NSet.bind (f a) g) := by
  apply SetLike.coe_injective
  ext c
  simp only [NSet.coe_bind, mem_iUnion]
  constructor
  · rintro ⟨b, ⟨a, ha, hb⟩, hc⟩
    exact ⟨a, ha, b, hb, hc⟩
  · rintro ⟨a, ha, b, hb, hc⟩
    exact ⟨b, ⟨a, ha, hb⟩, hc⟩

theorem NSet.map_eq_image (s : NSet α) (f : α → β) :
    f <$> s = NSet.image f s := by
  change NSet.bind s (fun a => NSet.singleton (f a)) = NSet.image f s
  apply SetLike.coe_injective
  ext b
  change b ∈ NSet.bind s (fun a => NSet.singleton (f a)) ↔ b ∈ NSet.image f s
  rw [NSet.mem_bind]
  constructor
  · rintro ⟨a, ha, hb⟩
    exact ⟨a, ha, Set.mem_singleton_iff.mp hb |>.symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, Set.mem_singleton_iff.mpr rfl⟩

theorem NSet.bind_mono {s t : NSet α} {f g : α → NSet β}
    (hst : s ≤ t) (hfg : ∀ a, f a ≤ g a) : NSet.bind s f ≤ NSet.bind t g := by
  intro b hb
  rcases NSet.mem_bind s f b |>.mp hb with ⟨a, ha, hba⟩
  exact NSet.mem_bind t g b |>.mpr ⟨a, hst ha, hfg a hba⟩

theorem NSet.coe_pure (a : α) :
    ((pure a : NSet α) : Set α) = (pure a : SetM α) := rfl

theorem NSet.coe_pure_setM (a : α) :
    ((pure a : NSet α) : Set α) = SetM.run (pure a : SetM α) := rfl

theorem NSet.coe_map (s : NSet α) (f : α → β) :
    ((f <$> s : NSet β) : Set β) = f <$> (s : Set α) := by
  rw [NSet.map_eq_image]
  rfl

theorem NSet.coe_map_setM (s : NSet α) (f : α → β) :
    ((f <$> s : NSet β) : Set β) =
      SetM.run (f <$> ((s : Set α) : SetM α)) := by
  exact NSet.coe_map s f

theorem NSet.coe_bind_setM (s : NSet α) (f : α → NSet β) :
    ((NSet.bind s f : Set β)) =
      SetM.run (((s : Set α) : SetM α) >>= fun a => ((f a : Set β) : SetM β)) := by
  rfl

theorem NSet.lawfulMonad : LawfulMonad NSet :=
  LawfulMonad.mk' _
    (id_map := by
      intro α s
      apply SetLike.coe_injective
      ext b
      simp [Functor.map, NSet.bind, NSet.singleton])
    (pure_bind := NSet.pure_bind) (bind_assoc := NSet.bind_assoc)

end Silmaril.Proofs.Prelude.ChoiceMonad.Concrete

