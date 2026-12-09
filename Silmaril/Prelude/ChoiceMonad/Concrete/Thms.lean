module

public import Silmaril.Prelude.ChoiceMonad.Concrete.Defs
import Silmaril.Proofs.Prelude.ChoiceMonad.Concrete.Thms

/-! # The genuine nonempty-set monad laws -/

@[expose] public section

namespace Silmaril.NSet

universe u

variable {α β γ : Type u}

@[simp] theorem mem_bind (s : NSet α) (f : α → NSet β) (b : β) :
    b ∈ NSet.bind s f ↔ ∃ a ∈ s, b ∈ f a :=
  Silmaril.Proofs.Prelude.ChoiceMonad.Concrete.NSet.mem_bind s f b

@[simp] theorem coe_bind (s : NSet α) (f : α → NSet β) :
    (NSet.bind s f : Set β) = ⋃ a ∈ (s : Set α), (f a : Set β) :=
  Silmaril.Proofs.Prelude.ChoiceMonad.Concrete.NSet.coe_bind s f

theorem bind_assoc (s : NSet α) (f : α → NSet β) (g : β → NSet γ) :
    NSet.bind (NSet.bind s f) g = NSet.bind s (fun a => NSet.bind (f a) g) :=
  Silmaril.Proofs.Prelude.ChoiceMonad.Concrete.NSet.bind_assoc s f g

theorem map_eq_image (s : NSet α) (f : α → β) :
    f <$> s = NSet.image f s :=
  Silmaril.Proofs.Prelude.ChoiceMonad.Concrete.NSet.map_eq_image s f

theorem bind_mono {s t : NSet α} {f g : α → NSet β}
    (hst : s ≤ t) (hfg : ∀ a, f a ≤ g a) : NSet.bind s f ≤ NSet.bind t g :=
  Silmaril.Proofs.Prelude.ChoiceMonad.Concrete.NSet.bind_mono hst hfg

theorem coe_pure (a : α) :
    ((pure a : NSet α) : Set α) = (pure a : SetM α) :=
  Silmaril.Proofs.Prelude.ChoiceMonad.Concrete.NSet.coe_pure a

theorem coe_pure_setM (a : α) :
    ((pure a : NSet α) : Set α) = SetM.run (pure a : SetM α) :=
  Silmaril.Proofs.Prelude.ChoiceMonad.Concrete.NSet.coe_pure_setM a

theorem coe_map (s : NSet α) (f : α → β) :
    ((f <$> s : NSet β) : Set β) = f <$> (s : Set α) :=
  Silmaril.Proofs.Prelude.ChoiceMonad.Concrete.NSet.coe_map s f

theorem coe_map_setM (s : NSet α) (f : α → β) :
    ((f <$> s : NSet β) : Set β) =
      SetM.run (f <$> ((s : Set α) : SetM α)) :=
  Silmaril.Proofs.Prelude.ChoiceMonad.Concrete.NSet.coe_map_setM s f

theorem coe_bind_setM (s : NSet α) (f : α → NSet β) :
    ((NSet.bind s f : Set β)) =
      SetM.run (((s : Set α) : SetM α) >>= fun a => ((f a : Set β) : SetM β)) :=
  Silmaril.Proofs.Prelude.ChoiceMonad.Concrete.NSet.coe_bind_setM s f

instance : LawfulMonad NSet :=
  Silmaril.Proofs.Prelude.ChoiceMonad.Concrete.NSet.lawfulMonad

end Silmaril.NSet
