module

public import Silmaril.SSA.LocalDivergence.Relay.Machine.Thms
public import Silmaril.SSA.LocalDivergence.Relay.Program.Defs
public import Silmaril.SSA.LocalDivergence.Relay.Sem.Defs
public import Silmaril.SSA.Krishnaswami.Thread.PoolLaw.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolFork.Thms
import Silmaril.Proofs.SSA.LocalDivergence.Relay.Turns

/-!
# Pool steps of the relay

The instructions take ordinary steps of Neel Krishnaswami's pool calculus.
See NOTICES/KrishnaswamiSSA for attribution and source revision.
For table operations the step witnesses include the table action, so the
same resource reasoning applies to constructed and observed steps.
-/

public section
namespace SSA.LocalDivergence.Relay

open Nom Pool SepAlg
variable {X : Type} {σ σ' : Config X} {g p z : PartR} {t x : ℤ} {B N D : Finset ℤ}

/-! ## Effects on the active thread -/

theorem blocked_inv (h : Step engine sem σ g t B N σ')
    (ht : σ.pool.val t = some (blocked, p)) : False :=
  Proofs.blocked_inv h ht

theorem read_inv {f : Msg → Code X} {m : Msg} (h : Step engine sem σ g t B N σ')
    (ht : σ.pool.val t = some (readMsg f, p)) (hw : p.1 = some ⟨m⟩) :
    B = ∅ ∧ N = supp m ∧ σ' = σ.setThr t (f m) p :=
  Proofs.read_inv h ht hw

theorem write_inv {m : Msg} {c : Code X} (h : Step engine sem σ g t B N σ')
    (ht : σ.pool.val t = some (writeMsg m c, p)) (hw : p.1 ≠ none) :
    B = ∅ ∧ N = supp p.1 ∪ supp m ∧ σ' = σ.setThr t c (some ⟨m⟩, p.2) :=
  Proofs.write_inv h ht hw

theorem chooseKey_inv {f : ℤ × ℕ → Code X} (h : Step engine sem σ g t B N σ')
    (ht : σ.pool.val t = some (chooseKey f, p)) :
    ∃ x n, B = {x} ∧ σ' = σ.setThr t (f (x, n)) p :=
  Proofs.chooseKey_inv h ht

/-- The names learned by a pick depend only on the key and the register. -/
theorem chooseKey_at_inv {f : ℤ × ℕ → Code X} (hF : FitsAt sem σ g z)
    (h : Step engine sem σ g t B N σ') (ht : σ.pool.val t = some (chooseKey f, p)) :
    ∃ x n, B = {x} ∧ x ∉ supp z.1 ∧ N = insert x (supp z.1) ∧
      σ' = σ.setThr t (f (x, n)) p :=
  Proofs.chooseKey_at_inv hF h ht

/-- A pick can be replayed with a different capacity and the same key. -/
theorem step_chooseKey_at {f : ℤ × ℕ → Code X} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (chooseKey f, p)) (hx : x ∉ supp z.1) (n : ℕ) :
    Step engine sem σ g t {x} (insert x (supp z.1)) (σ.setThr t (f (x, n)) p) :=
  Proofs.step_chooseKey_at hF ht hx n

/-! ## Steps of a good pool -/

variable [Nominal ℤ X]

theorem step_chooseKey {f : ℤ × ℕ → Code X} (hG : Good engine sem D σ g)
    (hs : Supports (↑D : Set ℤ) σ) (hg : supp g ⊆ D)
    (ht : σ.pool.val t = some (chooseKey f, p)) (hx : x ∉ D) (n : ℕ) :
    ∃ N, D ∪ N = insert x D ∧ Step engine sem σ g t {x} N (σ.setThr t (f (x, n)) p) :=
  Proofs.step_chooseKey hG hs hg ht hx n

theorem step_read {f : Msg → Code X} {m : Msg} (hG : Good engine sem D σ g)
    (ht : σ.pool.val t = some (readMsg f, p)) (hw : p.1 = some ⟨m⟩) :
    Step engine sem σ g t ∅ (supp m) (σ.setThr t (f m) p) :=
  Proofs.step_read hG ht hw

theorem step_write {m : Msg} {c : Code X} (hG : Good engine sem D σ g)
    (ht : σ.pool.val t = some (writeMsg m c, p)) :
    Step engine sem σ g t ∅ (supp p.1 ∪ supp m) (σ.setThr t c (some ⟨m⟩, p.2)) :=
  Proofs.step_write hG ht

theorem step_acquire {ℓ : ℤ} {c : Code X} {R : Formula} {r : PartR}
    (hG : Good engine sem D σ g) (ht : σ.pool.val t = some (acquire ℓ c, p))
    (hl : σ.lk.val ℓ = some (R, .free r)) :
    ∃ p', TAct sem σ.toTbl p (.acquire ℓ r) (σ.toTbl.lkIns ℓ (R, .held)) p' ∧
      Step engine sem σ g t ∅ (supp r) ((σ.withTbl (σ.toTbl.lkIns ℓ (R, .held))).setThr t c p') :=
  Proofs.step_acquire hG ht hl

theorem step_release {c : Code X} {R : Formula}
    (hG : Good engine sem D σ g) (ht : σ.pool.val t = some (release c, p))
    (hl : σ.lk.val wire = some (R, .held)) :
    ∃ r p', TAct sem σ.toTbl p (.release wire r) (σ.toTbl.lkIns wire (R, .free r)) p' ∧
      Step engine sem σ g t ∅ ∅ ((σ.withTbl (σ.toTbl.lkIns wire (R, .free r))).setThr t c p') :=
  Proofs.step_release hG ht hl

theorem step_newLock {R : Formula} {f : ℤ → Code X} (hG : Good engine sem D σ g)
    (hs : Supports (↑D : Set ℤ) σ) (ht : σ.pool.val t = some (newLock R f, p)) (hx : x ∉ D) :
    ∃ r p', TAct sem σ.toTbl p (.newlock x R r) (σ.toTbl.lkIns x (R, .free r)) p' ∧
      Step engine sem σ g t {x} {x}
        ((σ.withTbl (σ.toTbl.lkIns x (R, .free r))).setThr t (f x) p') :=
  Proofs.step_newLock hG hs ht hx

theorem step_spawn {R : Formula} {child next : Code X} (hG : Good engine sem D σ g)
    (hs : Supports (↑D : Set ℤ) σ) (hg : supp g ⊆ D)
    (ht : σ.pool.val t = some (spawn R child next, p)) (hx : x ∉ D) :
    ∃ pc pp p', pc ∈ sem R ∧ Join pc pp p ∧
      TAct sem σ.toTbl pp (.fork x .done) (σ.toTbl.thIns x (.done, .running)) p' ∧
      Step engine sem σ g t {x} {x}
        ((((σ.setThr x child pc).withTbl (σ.toTbl.thIns x (.done, .running))).setThr t
          next p').setTok x .done) :=
  Proofs.step_spawn hG hs hg ht hx

end SSA.LocalDivergence.Relay
