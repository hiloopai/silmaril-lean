module

public import Silmaril.Prelude.ChoiceMonad.Defs

@[expose] public section

namespace Silmaril.Proofs.Prelude.ChoiceMonad

universe u

open Function Set
open Silmaril

theorem no_nset_prime_map_proof
    (map : {α β : Type} → (α → β) → NSet' α → NSet' β)
    (map_comp : ∀ {α β γ : Type} (f : α → β) (g : β → γ) (s : NSet' α),
      map (g ∘ f) s = map g (map f s))
    (image_of_nonempty : ∀ {α β : Type} (_hα : Nonempty α) (f : α → β)
      (s : NSet' α), (map f s : Set β) = f '' (s : Set α)) : False := by
  let e : NSet' Empty := NSet'.univ
  let g : Empty → Unit := fun x => nomatch x
  let z : Unit → Bool := fun _ => false
  let o : Unit → Bool := fun _ => true
  let u : NSet' Unit := map g e
  have hu : (u : Set Unit).Nonempty := u.nonempty
  have hmap : map z u = map o u := by
    calc
      map z u = map (z ∘ g) e := (map_comp g z e).symm
      _ = map (o ∘ g) e := by congr 1; funext x; exact nomatch x
      _ = map o u := map_comp g o e
  have hz := image_of_nonempty (α := Unit) (β := Bool) (f := z) (s := u) ⟨()⟩
  have ho := image_of_nonempty (α := Unit) (β := Bool) (f := o) (s := u) ⟨()⟩
  have hcar : (z '' (u : Set Unit)) = (o '' (u : Set Unit)) := by
    exact hz.symm.trans (congrArg (fun s : NSet' Bool => (s : Set Bool)) hmap) |>.trans ho
  rcases hu with ⟨x, hx⟩
  cases x
  have hfalse : false ∈ z '' (u : Set Unit) := ⟨(), hx, rfl⟩
  have hfalse' : false ∈ o '' (u : Set Unit) := hcar ▸ hfalse
  rcases hfalse' with ⟨x, _, hx⟩
  cases x
  cases hx

theorem leftInverse_bind_pure_proof {T : Type u → Type u}
    [Monad T] [LawfulMonad T] {α : Type u} {β : Type u}
    (f : α → β) (k : β → T α)
    (hk : ∀ a, k (f a) = pure a) :
    Function.LeftInverse (fun x : T β => x >>= k) (fun x : T α => f <$> x) := by
  intro x
  calc
    (f <$> x) >>= k = (x >>= fun a => pure (f a)) >>= k := by
      rw [LawfulMonad.bind_pure_comp]
    _ = x >>= fun a => pure (f a) >>= k := by
      rw [LawfulMonad.bind_assoc]
    _ = x >>= fun a => k (f a) := by simp
    _ = x >>= pure := by
      congr 1
      funext a
      exact hk a
    _ = x := by simp

end Silmaril.Proofs.Prelude.ChoiceMonad
