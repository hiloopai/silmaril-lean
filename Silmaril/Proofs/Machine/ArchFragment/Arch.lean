module

public import Silmaril.Machine.ArchFragment.Arch.Defs

/-!
# Proofs: architecture fragments

Restated in `Silmaril/Machine/ArchFragment/Arch/Thms.lean`.
-/

@[expose] public section

namespace Silmaril.Proofs.Machine.ArchFragment

open Silmaril.Machine Silmaril.Machine.ArchFragment Silmaril.Machine.RegisterFragment
open Silmaril.Machine.RegisterLayout

theorem comp_subset_put {State Key : Type} {Val : Key → Type}
    (fields : RegisterFrame State (∀ k, Val k)) (p : Key → Bool) (s : State)
    (l : ∀ k : {k // p k = true}, Val k.1) :
    (fields.comp (RegisterFrame.subset Val fun k => p k = true)).put s l =
      fields.put s fun k => if h : p k = true then l ⟨k, h⟩ else fields.get s k := by
  rfl

theorem comp_subset_put_update {State Key : Type} [DecidableEq Key] {Val : Key → Type}
    (fields : RegisterFrame State (∀ k, Val k)) (p : Key → Bool) (s : State)
    (l : ∀ k : {k // p k = true}, Val k.1) {k : Key} (h : p k = true) (v : Val k) :
    (fields.comp (RegisterFrame.subset Val fun k => p k = true)).put s
        (Function.update l ⟨k, h⟩ v) =
      writeKey fields
        ((fields.comp (RegisterFrame.subset Val fun k => p k = true)).put s l) k v := by
  rw [comp_subset_put, comp_subset_put, writeKey, fields.get_put, fields.put_put]
  congr 1
  funext k'
  by_cases hk : k' = k
  · subst hk
    simp [h]
  · have hne : ∀ h', (⟨k', h'⟩ : {k // p k = true}) ≠ ⟨k, h⟩ :=
      fun _ e => hk (congrArg Subtype.val e)
    by_cases hf : p k' = true
    · simp [hf, hk, hne]
    · simp [hf, hk]

variable {M : Type → Type} [Functor M] (A : Arch M)

theorem sem_eq_subset [LawfulFunctor M] (i : A.Inst) :
    A.sem i = (A.fields.comp (RegisterFrame.subset A.schema.Val fun k =>
      A.footprint i k = true)).liftM (A.step i) := by
  show A.regs.liftM ((Footprint.frame A.schema.V (A.schema.fp (A.footprint i))).liftM
    ((isoFrame (A.schema.localEquiv (A.footprint i))).liftM (A.step i))) = _
  rw [← RegisterFrame.comp_liftM, ← RegisterFrame.comp_liftM, RegisterFrame.comp_assoc,
    Schema.frame_comp_localEquiv, Arch.regs, RegisterFrame.comp_assoc,
    ← RegisterFrame.comp_assoc (isoFrame _), isoFrame_symm_comp, RegisterFrame.id_comp]

theorem sem_get_of_not_mem [LawfulFunctor M] (i : A.Inst) (s : A.State) {k : A.schema.Key}
    (hk : A.footprint i k = false) :
    (fun t => A.fields.get t k) <$> A.sem i s =
      (fun _ => A.fields.get s k) <$>
        A.step i ((A.fields.comp (RegisterFrame.subset A.schema.Val fun k =>
          A.footprint i k = true)).get s) := by
  rw [sem_eq_subset, RegisterFrame.liftM, ← comp_map]
  congr 1
  funext l
  show A.fields.get (A.fields.put s _) k = _
  rw [A.fields.get_put]
  exact RegisterFrame.subset_put_of_not_mem (P := fun k => A.footprint i k = true)
    (regs := A.fields.get s) (x := l)
    (h := by simp [hk])

theorem promote_single [LawfulFunctor M] (i : A.Inst) :
    (A.single i).promote (A.schema.incl (A.footprint i)) = A.point i := by
  show LayoutFrag.mk _ _ _ = LayoutFrag.mk _ _ _
  congr 1
  funext _
  exact A.schema.incl_liftM (A.footprint i) (A.step i)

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
