module

public import Silmaril.Machine.ArchFragment.Layout.Defs

/-!
# Proofs: schema layouts and instruction families

Restated in `Silmaril/Machine/ArchFragment/Layout/Thms.lean`.
-/

@[expose] public section

namespace Silmaril.Proofs.Machine.ArchFragment

open Silmaril.Machine Silmaril.Machine.ArchFragment Silmaril.Machine.RegisterFragment

theorem ofSchema_put {State Key : Type} (Val : Key → Type)
    (fields : RegisterFrame State (∀ k, Val k)) (F : Key → Bool) (s : State)
    (l : Storage Val F) :
    ((Layout.ofSchema Val fields).frame F).put s l =
      fields.put s fun k => if h : F k = true then l ⟨k, h⟩ else fields.get s k := by
  rfl

theorem ofSchema_put_update {State Key : Type} [DecidableEq Key] (Val : Key → Type)
    (fields : RegisterFrame State (∀ k, Val k)) (F : Key → Bool) (s : State) (l : Storage Val F)
    {k : Key} (h : F k = true) (v : Val k) :
    ((Layout.ofSchema Val fields).frame F).put s (Function.update l ⟨k, h⟩ v) =
      writeKey fields (((Layout.ofSchema Val fields).frame F).put s l) k v := by
  rw [ofSchema_put, ofSchema_put, writeKey, fields.get_put, fields.put_put]
  congr 1
  funext k'
  by_cases hk : k' = k
  · subst hk
    simp [h]
  · have hne : ∀ h', (⟨k', h'⟩ : {k // F k = true}) ≠ ⟨k, h⟩ :=
      fun _ e => hk (congrArg Subtype.val e)
    by_cases hf : F k' = true
    · simp [hf, hk, hne]
    · simp [hf, hk]

variable {M : Type → Type} [Functor M] (A : Arch M)

theorem familyMap_mono {S T : A.Inst → Bool} (h : ∀ i, S i = true → T i = true) :
    A.familyMap S ≤ A.familyMap T := by
  intro i g hg
  simp only [Arch.familyMap] at hg ⊢
  split at hg
  · simpa [h i ‹_›] using hg
  · cases hg

theorem familyMap_compatible (S T : A.Inst → Bool) :
    PMap.Compatible (A.familyMap S) (A.familyMap T) := by
  intro i a b ha hb
  simp only [Arch.familyMap] at ha hb
  split at ha <;> split at hb <;> simp_all

theorem familyMap_join (S T : A.Inst → Bool) :
    PMap.join (A.familyMap S) (A.familyMap T) = A.familyMap fun i => S i || T i := by
  funext i
  simp only [PMap.join, Arch.familyMap]
  by_cases hs : S i = true <;> by_cases ht : T i = true <;> simp [hs, ht]

end Silmaril.Proofs.Machine.ArchFragment
