module

public import Silmaril.Machine.ArchFragment.Layout.Defs
import Silmaril.Proofs.Machine.ArchFragment.Layout

/-!
# Laws of architecture fragments

* **Schema layouts.** `ofSchema_get`, `ofSchema_put`: the frame of a footprint reads the keys it
  names and puts them back, keeping every other key and the rest of the state;
  `ofSchema_put_update`: an update of one key of the footprint is `writeKey` on the whole state.
* **Untouched registers.** `Arch.untouched_sem`: every outcome of an instruction on the whole
  state keeps the untouched part of its footprint's frame (PR #10010's `untouched_liftM`).
* **Carrier independence.** `Arch.sem_eq_widen`: running an instruction inside any larger
  footprint `G` and framing `G` into the state is the same whole-state step.
* **Families.** `Arch.familyMap_mono`: more ids give a larger partial map;
  `Arch.familyMap_compatible`: any two families agree where both are defined, because both are
  restrictions of one semantics; `Arch.familyMap_join`: the join of two families is the family
  of the union, and `Arch.isLUB_familyMap` makes it their least upper bound.
-/

@[expose] public section

namespace Silmaril.Machine.ArchFragment

open RegisterFragment

section Schema

variable {State Key : Type} (Val : Key → Type) (fields : RegisterFrame State (∀ k, Val k))

@[simp] theorem ofSchema_get (F : Key → Bool) (s : State) (k : {k // F k = true}) :
    ((Layout.ofSchema Val fields).frame F).get s k = fields.get s k.1 := rfl

theorem ofSchema_put (F : Key → Bool) (s : State) (l : Storage Val F) :
    ((Layout.ofSchema Val fields).frame F).put s l =
      fields.put s fun k => if h : F k = true then l ⟨k, h⟩ else fields.get s k :=
  Proofs.Machine.ArchFragment.ofSchema_put Val fields F s l

/-- Updating one key of a footprint's storage and putting it back is writing that key. -/
theorem ofSchema_put_update [DecidableEq Key] (F : Key → Bool) (s : State) (l : Storage Val F)
    {k : Key} (h : F k = true) (v : Val k) :
    ((Layout.ofSchema Val fields).frame F).put s (Function.update l ⟨k, h⟩ v) =
      writeKey fields (((Layout.ofSchema Val fields).frame F).put s l) k v :=
  Proofs.Machine.ArchFragment.ofSchema_put_update Val fields F s l h v

theorem ofSchema_put_get (F : Key → Bool) (s : State) :
    ((Layout.ofSchema Val fields).frame F).put s (((Layout.ofSchema Val fields).frame F).get s) =
      s :=
  RegisterFrame.put_get _ s

end Schema

namespace Arch

variable {M : Type → Type} [Functor M] (A : Arch M)

theorem sem_apply (i : A.Inst) (s : A.layout.State) :
    A.sem i s = (A.layout.frame (A.footprint i)).put s <$>
      A.step i ((A.layout.frame (A.footprint i)).get s) := rfl

/-- Every outcome keeps the registers outside the instruction's footprint. -/
theorem untouched_sem [LawfulFunctor M] (i : A.Inst) (s : A.layout.State) :
    (A.layout.frame (A.footprint i)).untouched <$> A.sem i s =
      (fun _ => (A.layout.frame (A.footprint i)).untouched s) <$>
        A.step i ((A.layout.frame (A.footprint i)).get s) :=
  RegisterFrame.untouched_liftM _ _ s

/-- The whole-state step does not depend on the carrier it is run in. -/
theorem sem_eq_widen [LawfulFunctor M] (i : A.Inst) {G : A.layout.Fp} (h : A.footprint i ≤ G) :
    A.sem i = (A.layout.frame G).liftM ((A.layout.widen h).liftM (A.step i)) := by
  rw [sem, ← A.layout.frame_comp_widen h, RegisterFrame.comp_liftM]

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
