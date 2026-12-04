module

public import Silmaril.Prelude.ChoiceMonad.Concrete.Defs

/-! # Laws for the genuine nonempty-set monad -/

@[expose] public section

namespace Silmaril.Proofs.Prelude.ChoiceMonad.Concrete

universe u

open Set
open Silmaril

variable {α β γ : Type u}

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

instance : LawfulMonad NSet :=
  LawfulMonad.mk' _
    (id_map := by
      intro α s
      apply SetLike.coe_injective
      ext b
      simp [Functor.map, NSet.bind, NSet.singleton])
    (pure_bind := NSet.pure_bind) (bind_assoc := NSet.bind_assoc)

end Silmaril.Proofs.Prelude.ChoiceMonad.Concrete

