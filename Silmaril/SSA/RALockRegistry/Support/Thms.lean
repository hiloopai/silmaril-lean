module

public import Silmaril.SSA.RALockRegistry.Support.Defs
import Silmaril.Proofs.SSA.RALockRegistry.Support

/-! Finite support of Neel Krishnaswami's view-lock families and the
discrete free-lock table in Parallel §§8 and 9.4(d).
See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockRegistry

open Nom RA Machine SepAlg RALockTranslation
open scoped Pointwise

variable {A V Srt L X : Type} [DecidableEq A] [Infinite A] [Nominal A V]
  {El : Srt → Type} [∀ s, Nominal A (El s)] [DecidableEq L] [Nominal A X]
  {I : HInv A V} {l a : A} {s : Srt} {e : El s} {g : Registry A L El} {i : L}
  {F : Finset L} {B D : Finset A}

/-- Every realization contains the entire footprint. -/
theorem footprint_part {p : WStore A V} {b : El s} (hp : p ∈ (viewLock I l s e).sat b) :
    footprint I l ⊆ (↑(supp (𝔸 := A) p) : Set A) :=
  Proofs.footprint_part hp

/-- Empty families can erase their parameters. For a realizable family
even its least support includes the footprint. -/
theorem footprint_family (hp : ((viewLock I l s e).sat e).Nonempty) :
    footprint I l ⊆ (↑(supp (𝔸 := A) (viewLock I l s e)) : Set A) :=
  Proofs.footprint_family hp

/-- The common support premise of plan_parallel bounds every usable
key and every guarded address, even for an infinite index type. -/
theorem registration_bound (hD : ∀ j, supp (g.family j) ⊆ D) (hi : (g.locks.R i).Nonempty) :
    footprint (g.inv i) (g.key i) ⊆ (↑D : Set A) :=
  Proofs.registration_bound hD hi

/-- A free entry requires the footprint in the shared store. -/
theorem free_part {w : WStore A (Val A)}
    (hw : (w, Free.some F) ∈ LockInv g.locks) (hi : i ∈ F) :
    footprint (g.inv i) (g.key i) ⊆ (↑(supp (𝔸 := A) w) : Set A) :=
  Proofs.free_part hw hi

/-- Supporting the whole shared invariant already forces a common bound.
The free-index component is discrete even if the indices are names. -/
theorem invariant_bound (hD : Supports (↑D : Set A) (LockInv g.locks))
    (hi : (g.locks.R i).Nonempty) : footprint (g.inv i) (g.key i) ⊆ (↑D : Set A) :=
  Proofs.invariant_bound hD hi

omit [Nominal A X] in
/-- Framing a private post preserves the shared invariant on the whole. -/
theorem shared_post {Q : Set (X × WStore A (Val A))} {z : X × (WStore A (Val A) × Free L)}
    (hm : z ∈ starPost (upPost L Q) (LockInv g.locks)) : z.2 ∈ LockInv g.locks :=
  Proofs.shared_post hm

/-- Even a postcondition that selects just some free sets must name
the footprint of each free lock it admits. -/
theorem post_bound {Q : Set (X × (WStore A (Val A) × Free L))}
    (hQ : ∀ z ∈ Q, z.2 ∈ LockInv g.locks) (hD : Supports (↑D : Set A) Q)
    {x : X} {w : WStore A (Val A)} (hm : (x, w, Free.some F) ∈ Q) (hi : i ∈ F) :
    footprint (g.inv i) (g.key i) ⊆ (↑D : Set A) :=
  Proofs.post_bound hQ hD hm hi

/-- A free lock's view key and domain are public in the actual restricted
exit. None can be a name bound along the run, even with an external frame. -/
theorem exit_public {c : Tree (raLockSig A (Val A) El).R X}
    {P : Set (WStore A (Val A) × Free L)} {Q : Set (X × (WStore A (Val A) × Free L))}
    (hQ : ∀ z ∈ Q, z.2 ∈ LockInv g.locks) (tr : (lockMachine g.locks).Triple c P Q)
    {p f w : WStore A (Val A) × Free L} (hp : p ∈ P) (hj : Join p f w)
    {x : X} {v : WStore A (Val A)}
    (hex : (lockMachine g.locks).Exits c w B x (v, Free.some F)) (hi : i ∈ F) :
    footprint (g.inv i) (g.key i) ⊆ (↑(supp (𝔸 := A) (Res.mk B (x, v, Free.some F))) : Set A) :=
  Proofs.exit_public hQ tr hp hj hex hi

end SSA.RALockRegistry
