module

public import Silmaril.SSA.LocalDivergence.Relay.Bound.Defs
public import Silmaril.SSA.LocalDivergence.Relay.Sem.Thms
import Silmaril.Proofs.SSA.LocalDivergence.Relay.Bound

/-!
# Unforgeability of relay certificates at a reserved name

In Neel Krishnaswami's pool calculus, a thread or the environment can
allocate a certificate lock only by depositing a credential share. Once
the credential name is known, it cannot be allocated again. The bound
allows arbitrary certificates already in the initial table.
See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

public section
namespace SSA.LocalDivergence.Relay
open Nom Pool SepAlg
open scoped ProdAlg

variable {T : Tbl ℤ World Formula} {x y ℓ : ℤ} {n k : ℕ} {z : PartR}

/-- A share identifies its credential in the table. -/
theorem seal_lock {c : Credit} {i : ℕ} (ha : T.Agree z) (hc : Sub (sealPart y c i) z) :
    ∃ e, T.lk.val y = some (.credential c, e) :=
  Proofs.Bound.seal_lock ha hc

/-- A badge witnesses a held certificate of the stated level and key. -/
theorem badge_lock (ha : T.Agree z) (hb : Sub (badge ℓ y x k) z) :
    T.lk.val ℓ = some (.sign y x k, .held) :=
  Proofs.Bound.badge_lock ha hb

theorem payload_lock (ha : T.Agree z) (hp : Sub (payload (.proof ℓ y x k)) z) :
    T.lk.val ℓ = some (.sign y x k, .held) :=
  badge_lock ha ((attachment_sub_payload _).trans hp)

/-- Take the maximum of the finite capacity at `y` and the successors
of all existing certificate levels for `y, x`. -/
theorem exists_bounded (h : ∀ e, T.lk.val y ≠ some (.credential (.inr x), e)) :
    ∃ n, Bounded T y x n :=
  Proofs.Bound.exists_bounded h

variable {X : Type} {σ σ' : Config X} {g g' : PartR}
  {M : Machine ℤ sig World} {B N : Finset ℤ} {t wire : ℤ}

/-- A lock at a name outside the fresh set already had the same formula. -/
theorem lock_origin {a : ℤ} {f : Formula} {e : LockE PartR}
    (hs : Step M sem σ g t B N σ') (ha : a ∉ B) (he : σ'.lk.val a = some (f, e)) :
    ∃ d, σ.lk.val a = some (f, d) :=
  Proofs.Bound.lock_origin hs ha he

/-- A proof message in a fitting whole carries its badge. -/
theorem Bounded.payload (hB : Bounded σ.toTbl y x n) (hf : FitsAt sem σ g z)
    (hp : Sub (payload (.proof ℓ y x k)) z) : k < n :=
  hB.sign (payload_lock hf.agree hp)

/-- The same bound applies to a proof message available for acquisition. -/
theorem Bounded.channel (hB : Bounded σ.toTbl y x n) (hf : Fits sem σ g)
    (hc : σ.lk.val wire = some (.channel, .free (Relay.payload (.proof ℓ y x k)))) : k < n := by
  obtain ⟨z, hz⟩ := hf
  exact hB.payload hz (Proofs.Bound.free_sub hz hc)

theorem Bounded.step (hB : Bounded σ.toTbl y x n) (hf : FitsAt sem σ g z)
    (hs : Step M sem σ g t B N σ') (hy : y ∉ B) : Bounded σ'.toTbl y x n :=
  Proofs.Bound.step hB hf hs hy

theorem Bounded.move {m : MvLbl ℤ World Formula X}
    (hB : Bounded σ.toTbl y x n) (hf : FitsAt sem σ g z)
    (hm : Move sem σ g m σ' g') (hy : y ∉ m.made) : Bounded σ'.toTbl y x n :=
  Proofs.Bound.move hB hf hm hy

variable [Nominal ℤ X] {E : Env ℤ World Formula X} [MulAction (FinPerm ℤ) E.Q]
  {G : Finset ℤ} {s s' : Finset ℤ × Config X × E.Q}

/-- The bound survives any interleaving of thread steps and named environment moves. -/
theorem Bounded.reach (hB : Bounded s.2.1.toTbl y x n) (hE : E.Named G) (hy : y ∈ s.1)
    (hr : (sys M sem E).Reach s s') : Bounded s'.2.1.toTbl y x n :=
  Proofs.Bound.reach hB hE hy hr

/-- Without the matching credential at the reserved name, one bound
excludes certificates at every level `k ≥ n` throughout every run. -/
theorem exists_bounded_reach (hE : E.Named G) (hy : y ∈ s.1)
    (h : ∀ e, s.2.1.lk.val y ≠ some (.credential (.inr x), e)) :
    ∃ n, ∀ {s'}, (sys M sem E).Reach s s' → Bounded s'.2.1.toTbl y x n := by
  obtain ⟨n, hn⟩ := exists_bounded h
  exact ⟨n, fun hr => hn.reach hE hy hr⟩

end SSA.LocalDivergence.Relay
