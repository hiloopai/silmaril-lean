module

public import Silmaril.SSA.LocalDivergence.Relay.Machine.Thms
public import Silmaril.SSA.LocalDivergence.Relay.Program.Defs
public import Silmaril.SSA.LocalDivergence.Relay.Sem.Thms

/-!
# One safety step for relay instructions

A supported instruction supports its continuation once the result is known.
For reads and writes, exclusive ownership of the register rules out interference
from the frame. These are instances of Neel Krishnaswami's safety rules.
See NOTICES/KrishnaswamiSSA for source revision and attribution.
-/

public section
namespace SSA.LocalDivergence.Relay.Proofs.Safety
open Nom SepAlg
open scoped ProdAlg

variable {X : Type} [Nominal ℤ X] {R : SafeRelD ℤ sig World Formula X}
  {Q : Finset ℤ → Set (X × PartR)} {Sp : Finset ℤ → Set PartR} {D : Finset ℤ}
  {c : Code X} {p : PartR}

/-- Support at the enlarged name set of an action step. -/
theorem supportsAfter {k : sig.Kind} {v : sig.Arg k} {κ : sig.Ret k → Code X}
    (hs : Supports (↑D : Set ℤ) (Tree.node (R := (thrSigF ℤ Formula sig).R) ⟨.inl k, v⟩ κ))
    (b : sig.Ret k) (w w' : World) : Supports (↑(D ∪ supp w ∪ supp (b, w')) : Set ℤ) (κ b) := by
  apply Tree.supports_sub_of_supports hs (Finset.subset_union_left.trans Finset.subset_union_left)
  apply supports_mono _ (supp_supports b)
  rw [supp_prod]
  exact Finset.subset_union_left.trans Finset.subset_union_right

theorem stepBlocked (hs : Supports (↑D : Set ℤ) (blocked : Code X)) :
    engine.SafeDF sem R Q Sp D blocked p := by
  apply Machine.safeDF_base hs
  exact fun _ _ _ => ⟨wait_safe, fun _ b => b.elim⟩

theorem stepRead {f : Msg → Code X} {m : Msg}
    (hs : Supports (↑D : Set ℤ) (readMsg f)) (hp : p.1 = some ⟨m⟩)
    (next : ∀ E : Finset ℤ, Supports (↑E : Set ℤ) (f m) → R Q Sp E (f m) p) :
    engine.SafeDF sem R Q Sp D (readMsg f) p := by
  apply Machine.safeDF_base hs
  intro g w hj
  have hw := (join_register.mp (hp ▸ hj)).2
  refine ⟨read_safe_iff.mpr (by simp [hw]), fun B b w' hb _ => ?_⟩
  obtain ⟨_, h, rfl⟩ := actStep_read.mp hb
  have : b = m := congrArg Excl.val (Option.some.inj (h.symm.trans hw))
  subst b
  exact ⟨p.1, hj, next _ (supportsAfter hs m _ _)⟩

theorem stepWrite {m : Msg}
    (hs : Supports (↑D : Set ℤ) (writeMsg m c)) (hp : p.1 ≠ none)
    (next : ∀ E : Finset ℤ, Supports (↑E : Set ℤ) c → R Q Sp E c (some ⟨m⟩, p.2)) :
    engine.SafeDF sem R Q Sp D (writeMsg m c) p := by
  apply Machine.safeDF_base hs
  intro g w hj
  obtain ⟨_, hm⟩ := Option.ne_none_iff_exists'.mp hp
  obtain ⟨rfl, hw⟩ := join_register.mp (hm ▸ hj)
  refine ⟨write_safe_iff.mpr (by simp [hw]), fun B b w' hb _ => ?_⟩
  cases b
  obtain ⟨_, _, rfl⟩ := actStep_write.mp hb
  exact ⟨some ⟨m⟩, join_emp _, next _ (supportsAfter hs () _ _)⟩

theorem stepLock {f : ℤ → Code X} {φ : Formula} {r t : PartR}
    (hs : Supports (↑D : Set ℤ) (newLock φ f)) (hr : r ∈ sem φ) (hj : Join r t p)
    (next : ∀ ℓ p', Join t (cell World ℓ (LCell.full false φ)) p' →
      Supports (↑(insert ℓ D) : Set ℤ) (f ℓ) → R Q Sp (insert ℓ D) (f ℓ) p') :
    engine.SafeDF sem R Q Sp D (newLock φ f) p := by
  refine Machine.safeDF_newlock hs (precise φ) hr hj fun ℓ _ p' hp' => next ℓ p' hp' ?_
  exact Tree.supports_sub_of_supports hs (Finset.subset_insert ℓ D)
    (fun _ h => h ℓ (Finset.mem_insert_self ℓ D))

theorem stepAcquire {ℓ : ℤ} {cl : LCell Formula} {t : PartR}
    (hs : Supports (↑D : Set ℤ) (acquire ℓ c)) (hh : cl.held = false)
    (hj : Join t (cell World ℓ cl) p)
    (next : ∀ r ∈ sem cl.fml, ∀ s p', Join t (cell World ℓ (cl.setHeld true)) s → Join s r p' →
      Supports (↑(D ∪ supp r) : Set ℤ) c → R Q Sp (D ∪ supp r) c p') :
    engine.SafeDF sem R Q Sp D (acquire ℓ c) p := by
  refine Machine.safeDF_acquire hs hh hj fun r hr s p' h₁ h₂ => next r hr s p' h₁ h₂ ?_
  exact Tree.supports_sub_of_supports (r := PUnit.unit) hs Finset.subset_union_left (fun _ _ => rfl)

theorem stepRelease {i : ℕ} {r t s : PartR}
    (hs : Supports (↑D : Set ℤ) (release c)) (hj : Join t (handling wire i true) p)
    (hr : r ∈ sem .channel) (hrj : Join r s t)
    (next : ∀ p', Join s (handling wire i false) p' →
      Supports (↑D : Set ℤ) c → R Q Sp D c p') :
    engine.SafeDF sem R Q Sp D (release c) p := by
  refine Machine.safeDF_release (cl := fraction i true .channel) hs rfl hj hr hrj
    fun p' hp' => next p' hp' ?_
  exact Tree.supports_sub_of_supports (r := PUnit.unit) hs subset_rfl (fun _ _ => rfl)

end SSA.LocalDivergence.Relay.Proofs.Safety
