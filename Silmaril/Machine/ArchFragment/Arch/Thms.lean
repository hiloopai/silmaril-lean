module

public import Silmaril.Machine.ArchFragment.Arch.Defs
import Silmaril.Proofs.Machine.ArchFragment.Arch

/-!
# Laws of architecture fragments

* **Typed keys.** `sem_eq_subset`: the whole-state step, framed through the `Finmap` schema
  and the published footprint frame, is the step framed by `RegisterFrame.subset` of the
  footprint on the typed register file. Every instruction is proved through it.
  `comp_subset_put`, `comp_subset_put_update`: that frame puts back the keys of the footprint,
  and an update of one key is `writeKey`.
* **Untouched registers.** `sem_get_of_not_mem`: every outcome keeps each key outside the
  footprint; `toLayoutFrag_sem_of_not_mem`: on the schema, each register outside the footprint
  (`Footprint.frame_liftM_of_not_mem`).
* **Carrier independence.** `sem_eq_widen`: running an instruction inside any larger footprint
  `G` (`Footprint.widen`) and framing `G` into the state is the same whole-state step.
* **Promotion.** `promote_single`: the instruction on its footprint's own layout, promoted along
  `Schema.incl` (`LayoutFrag.promote`), is the instruction on the schema.
* **Families.** `familyMap_mono`, `familyMap_compatible`, `familyMap_join`, `isLUB_familyMap`.
-/

@[expose] public section

namespace Silmaril.Machine.ArchFragment

open RegisterFragment RegisterLayout

section TypedKeys

variable {State Key : Type} {Val : Key → Type} (fields : RegisterFrame State (∀ k, Val k))

theorem comp_subset_put (p : Key → Bool) (s : State) (l : ∀ k : {k // p k = true}, Val k.1) :
    (fields.comp (RegisterFrame.subset Val fun k => p k = true)).put s l =
      fields.put s fun k => if h : p k = true then l ⟨k, h⟩ else fields.get s k :=
  rfl

/-- Updating one key of a footprint's storage and putting it back is writing that key. -/
theorem comp_subset_put_update [DecidableEq Key] (p : Key → Bool) (s : State)
    (l : ∀ k : {k // p k = true}, Val k.1) {k : Key} (h : p k = true) (v : Val k) :
    (fields.comp (RegisterFrame.subset Val fun k => p k = true)).put s
        (Function.update l ⟨k, h⟩ v) =
      writeKey fields ((fields.comp (RegisterFrame.subset Val fun k => p k = true)).put s l) k v :=
  Proofs.Machine.ArchFragment.comp_subset_put_update fields p s l h v

end TypedKeys

namespace Arch

variable {M : Type → Type} [Functor M] (A : Arch M)

/-- **The schema framing is the typed-key framing.** -/
theorem sem_eq_subset [LawfulFunctor M] (i : A.Inst) :
    A.sem i = (A.fields.comp (RegisterFrame.subset A.schema.Val fun k =>
      A.footprint i k = true)).liftM (A.step i) :=
  Proofs.Machine.ArchFragment.sem_eq_subset A i

theorem sem_apply [LawfulFunctor M] (i : A.Inst) (s : A.State) :
    A.sem i s =
      (A.fields.comp (RegisterFrame.subset A.schema.Val fun k => A.footprint i k = true)).put s <$>
        A.step i ((A.fields.comp (RegisterFrame.subset A.schema.Val fun k =>
          A.footprint i k = true)).get s) := by
  rw [sem_eq_subset]; rfl

/-- Every outcome keeps each key outside the instruction's footprint. -/
theorem sem_get_of_not_mem [LawfulFunctor M] (i : A.Inst) (s : A.State) {k : A.schema.Key}
    (hk : A.footprint i k = false) :
    (fun t => A.fields.get t k) <$> A.sem i s =
      (fun _ => A.fields.get s k) <$>
        A.step i ((A.fields.comp (RegisterFrame.subset A.schema.Val fun k =>
          A.footprint i k = true)).get s) :=
  Proofs.Machine.ArchFragment.sem_get_of_not_mem A i s hk

/-- On the schema, every outcome keeps each register outside the footprint. -/
theorem toLayoutFrag_sem_of_not_mem [LawfulFunctor M] (i : A.Inst)
    (x : RegisterSubset A.schema.V A.schema.layout) {r : Reg A.schema.layout} (h : r ∉ A.fp i) :
    (fun t => t r) <$> A.toLayoutFrag.sem i x =
      (fun _ => x r) <$> A.localStep i ((Footprint.frame A.schema.V (A.fp i)).get x) :=
  Footprint.frame_liftM_of_not_mem _ _ x h

/-- The whole-state step does not depend on the footprint it is run in. -/
theorem sem_eq_widen [LawfulFunctor M] (i : A.Inst) {G : Footprint A.schema.layout}
    (h : A.fp i ≤ G) :
    A.sem i = (A.regs.comp (Footprint.frame A.schema.V G)).liftM
      ((Footprint.widen A.schema.V h).liftM (A.localStep i)) := by
  show A.regs.liftM ((Footprint.frame _ (A.fp i)).liftM (A.localStep i)) = _
  rw [RegisterFrame.comp_liftM, ← RegisterFrame.comp_liftM (Footprint.frame _ G),
    Footprint.frame_comp_widen]

/-- **Promotion**: the instruction on its footprint's own layout, renamed into the schema. -/
theorem promote_single [LawfulFunctor M] (i : A.Inst) :
    (A.single i).promote (A.schema.incl (A.footprint i)) = A.point i :=
  Proofs.Machine.ArchFragment.promote_single A i

theorem familyMap_mono {S T : A.Inst → Bool} (h : ∀ i, S i = true → T i = true) :
    A.familyMap S ≤ A.familyMap T :=
  Proofs.Machine.ArchFragment.familyMap_mono A h

theorem familyMap_compatible (S T : A.Inst → Bool) :
    PMap.Compatible (A.familyMap S) (A.familyMap T) :=
  Proofs.Machine.ArchFragment.familyMap_compatible A S T

theorem familyMap_join (S T : A.Inst → Bool) :
    PMap.join (A.familyMap S) (A.familyMap T) = A.familyMap fun i => S i || T i :=
  Proofs.Machine.ArchFragment.familyMap_join A S T

/-- The family of a union is the least upper bound of the two families. -/
theorem isLUB_familyMap (S T : A.Inst → Bool) :
    IsLUB {A.familyMap S, A.familyMap T} (A.familyMap fun i => S i || T i) := by
  rw [← familyMap_join]
  exact PMap.isLUB_join (A.familyMap_compatible S T)

end Arch

end Silmaril.Machine.ArchFragment
