module

public import Silmaril.SSA.RALockRegistry.Support.Thms

/-! Nominal indexing of Neel Krishnaswami's view locks, Parallel §9.4(d).
See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockRegistry.Proofs

open Nom RA Machine SepAlg RALockTranslation Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A : Type} [DecidableEq A] [Infinite A]
  {I : HInv A (Val A)} {k : Heap A}

/-- The map of names to families is equivariant under permutations
fixing the invariant's parameters. No additional key parameter is needed. -/
theorem family_map (I : HInv A (Val A)) :
    FunSupports (↑I.s : Set A) (fun l : A => viewLock (El := One) I l () ()) := by
  have push (π : FinPerm A) (hπ : ∀ a ∈ I.s, π a = a) (l : A) (p : WStore A (Val A))
      (hp : p ∈ (viewLock (El := One) I l () ()).sat ()) :
      π • p ∈ (viewLock (El := One) I (π l) () ()).sat () := by
    obtain ⟨-, σ, hi, h⟩ := hp
    exact ⟨rfl, _, I.smul π hπ σ hi, SC.smul π h⟩
  intro π hπ l
  apply Fam.ext
  funext b
  cases b
  ext p
  rw [Fam.smul_sat, Set.mem_smul_set_iff_inv_smul_mem]
  constructor
  · intro hp
    have := push π hπ l _ hp
    rwa [smul_inv_smul] at this
  · intro hp
    have hinv : ∀ a ∈ I.s, π⁻¹ a = a := by
      intro a ha
      exact (congrArg (fun x => π⁻¹ x) (hπ a ha).symm).trans (FinPerm.inv_apply_self π a)
    have := push π⁻¹ hinv (π l) _ hp
    rwa [FinPerm.inv_apply_self] at this

/-- All keys off the domain yield distinct, realizable entries. -/
theorem family_injective (hk : k ∈ guard I) :
    Function.Injective (fun l : {l : A // k.val l = none} =>
      (⟨(), viewLock (El := One) I l.val () ()⟩ : Σ s : Unit, Fam A (One s) (WStore A (Val A)))) := by
  intro a b he
  have h := congrArg (fun f : Σ s : Unit, Fam A (One s) (WStore A (Val A)) => f.2.sat ()) he
  obtain ⟨w, hw⟩ := (scA_nonempty_iff a.val k).mpr a.property
  have hm : w ∈ (viewLock (El := One) I b.val () ()).sat () :=
    h ▸ (show w ∈ (viewLock (El := One) I a.val () ()).sat () from ⟨rfl, _, hk, hw⟩)
  obtain ⟨-, σ, -, U, hb, -, -⟩ := hm
  obtain ⟨V, -, -, ht⟩ := hw
  apply Subtype.ext
  by_contra hn
  rcases ht b.val (Ne.symm hn) with ⟨-, hv⟩ | ⟨_, _, _, -, hv, -⟩ <;> cases hb.symm.trans hv

end SSA.RALockRegistry.Proofs
