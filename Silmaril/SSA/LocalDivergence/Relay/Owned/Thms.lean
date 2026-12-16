module

public import Silmaril.SSA.LocalDivergence.Relay.Owned.Defs
public import Silmaril.SSA.LocalDivergence.Relay.Sem.Thms
import Silmaril.Proofs.SSA.LocalDivergence.Relay.Owned

/-!
# Preserving worker resources

The splits for the safety rules also prescribe the result of every actual lock
action, even when the action selects a smaller share. The retained half of the
credential identifies the credit of any half received from a certificate.

See NOTICES/KrishnaswamiSSA for attribution to Neel Krishnaswami and source revision.
-/

public section
namespace SSA.LocalDivergence.Relay
open Pool SepAlg
open scoped ProdAlg

variable {T T' : Tbl ℤ World Formula} {p p' r : PartR} {ℓ : ℤ}

section Lock
variable {q p₀ p₁ : PartR} {c : LCell Formula}

/-- Express an acquisition with the chosen share of the same cell. -/
theorem acquire_split (h : TAct sem T p (.acquire ℓ r) T' p')
    (hj : Join p₀ (cell World ℓ c) p) :
    T.lk.val ℓ = some (c.fml, .free r) ∧ T' = T.lkIns ℓ (c.fml, .held) ∧
      ∃ p₁, Join p₀ (cell World ℓ (c.setHeld true)) p₁ ∧ Join p₁ r p' :=
  Proofs.Owned.acquire_split h hj

/-- Express a release with the chosen held share and its precise deposit. -/
theorem release_split (h : TAct sem T p (.release ℓ r) T' p') (hc : c.held = true)
    (hj : Join p₀ (cell World ℓ c) p) (hr : q ∈ sem c.fml) (hk : Join q p₁ p₀) :
    r = q ∧ T.lk.val ℓ = some (c.fml, .held) ∧ T' = T.lkIns ℓ (c.fml, .free q) ∧
      Join p₁ (cell World ℓ (c.setHeld false)) p' :=
  Proofs.Owned.release_split h hc hj hr hk

end Lock

namespace Owned
variable {w : Worker} {i n : ℕ} {a : ℤ} {task : Task} {m : Msg} {k : Phase}

theorem of_send (h : p ∈ sem (.send wire w.id w.credit i)) : Owned w i (.take task) p :=
  ⟨_, Sub.of_join_left (join_emp _), join_comm h⟩

theorem full (h : Owned w i k p) (hk : ∀ a n task ℓ, k ≠ .collect a n task ℓ) :
    Sub (sealPart w.id w.credit 0) p :=
  Proofs.Owned.full h hk

theorem half (h : Owned w i k p) : Sub (sealPart w.id w.credit 1) p :=
  Proofs.Owned.half h

theorem certificate (h : Owned w i (.collect a n task ℓ) p) :
    Sub (cell World ℓ (LCell.full false (.sign w.id a n))) p := by
  obtain ⟨_, _, hj⟩ := h
  exact Sub.of_join_right hj

/-! ## Splits for the safety rules -/

theorem take_split (h : Owned w i (.take task) p) :
    ∃ p₀, Join p₀ (handling wire i false) p ∧
      ∀ r ∈ sem .channel, ∀ p₁ p', Join p₀ (handling wire i true) p₁ → Join p₁ r p' →
        Owned w i (.look task) p' :=
  Proofs.Owned.take_split h

theorem look_read (h : Owned w i (.look task) p) :
    ∃ m, p.1 = some ⟨m⟩ ∧ Sub (payload m) p ∧ Owned w i (respond w task m) p :=
  Proofs.Owned.look_read h

theorem make_split (h : Owned w i (.make a n task) p) :
    sealPart w.id w.credit 1 ∈ sem (.sign w.id a n) ∧
      ∃ p₀, Join (sealPart w.id w.credit 1) p₀ p ∧
        ∀ ℓ p', Join p₀ (cell World ℓ (LCell.full false (.sign w.id a n))) p' →
          Owned w i (.collect a n task ℓ) p' :=
  Proofs.Owned.make_split h

theorem collect_split (h : Owned w i (.collect a n task ℓ) p) :
    ∃ p₀, Join p₀ (cell World ℓ (LCell.full false (.sign w.id a n))) p ∧
      ∀ r ∈ sem (.sign w.id a n), ∀ p₁ p', Join p₀ (badge ℓ w.id a n) p₁ → Join p₁ r p' →
        r = sealPart w.id w.credit 1 ∧ Owned w i (.write (.proof ℓ w.id a n) task) p' :=
  Proofs.Owned.collect_split h

theorem write_update (h : Owned w i (.write m task) p) :
    p.1 ≠ none ∧ Owned w i (.give m task) (some ⟨m⟩, p.2) :=
  Proofs.Owned.write_update h

theorem give_split (h : Owned w i (.give m task) p) :
    ∃ p₀ p₁, Join p₀ (handling wire i true) p ∧ Join (payload m) p₁ p₀ ∧
      ∀ p', Join p₁ (handling wire i false) p' → Owned w i (.take task) p' :=
  Proofs.Owned.give_split h

/-! ## Arbitrary table actions -/

theorem take_act (h : Owned w i (.take task) p) (hg : T.Good sem)
    (hs : TAct sem T p (.acquire wire r) T' p') :
    T.lk.val wire = some (.channel, .free r) ∧ T' = T.lkIns wire (.channel, .held) ∧
      Sub r p' ∧ Owned w i (.look task) p' :=
  Proofs.Owned.take_act h hg hs

theorem make_act (h : Owned w i (.make a n task) p)
    (hs : TAct sem T p (.newlock ℓ (.sign w.id a n) r) T' p') :
    r = sealPart w.id w.credit 1 ∧ Owned w i (.collect a n task ℓ) p' :=
  Proofs.Owned.make_act h hs

theorem collect_act (h : Owned w i (.collect a n task ℓ) p) (hg : T.Good sem)
    (hs : TAct sem T p (.acquire ℓ r) T' p') :
    T.lk.val ℓ = some (.sign w.id a n, .free r) ∧ T' = T.lkIns ℓ (.sign w.id a n, .held) ∧
      r = sealPart w.id w.credit 1 ∧ Owned w i (.write (.proof ℓ w.id a n) task) p' :=
  Proofs.Owned.collect_act h hg hs

theorem give_act (h : Owned w i (.give m task) p)
    (hs : TAct sem T p (.release wire r) T' p') :
    r = payload m ∧ T.lk.val wire = some (.channel, .held) ∧
      T' = T.lkIns wire (.channel, .free (payload m)) ∧ Owned w i (.take task) p' :=
  Proofs.Owned.give_act h hs

end Owned
end SSA.LocalDivergence.Relay
