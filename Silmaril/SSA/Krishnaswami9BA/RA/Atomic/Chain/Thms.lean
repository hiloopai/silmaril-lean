module

public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Chain.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.RA.Atomic.Chain

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Chain.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace RAV

namespace Atomic

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

omit [Infinite 𝔸] in
theorem Chain.insert {m : Mem 𝔸} (hm : Chain m) (l : 𝔸) {h' : Hist 𝔸} (hc : h'.Chain) :
    Chain (m.insert l ⟨h'⟩) :=
  Chain.proof_insert hm l hc

omit [Infinite 𝔸] in
theorem Chain.erase {m : Mem 𝔸} (hm : Chain m) (l : 𝔸) : Chain (FMap.erase m l) :=
  Chain.proof_erase hm l

omit [Infinite 𝔸] in
theorem Chain.wr {m : Mem 𝔸} (hm : Chain m) (l : 𝔸) (t : ℕ) (ht : 0 < t) (v : Val 𝔸)
    (V : RA.View 𝔸) : Chain (wr m l t ht v V) :=
  Chain.proof_wr hm l t ht v V

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- A memory in which every history has one entry is a chain: the memories of step 1. -/
theorem chain_of_one {m : Mem 𝔸}
    (hm : ∀ l h, m.val l = some ⟨h⟩ → ∃ t, ∃ ht : 0 < t, ∃ e, h = Hist.one t ht e) : Chain m :=
  fun l h e => by
    obtain ⟨t, ht, e', rfl⟩ := hm l h e
    exact Hist.chain_one t ht e'

/-! ## (A2): in a chain, an update and `unshare` read the last entry -/

/-- In a chain, an outcome of `cas`.  A failure returns the value of an entry `e` that the view
may read.  A `cas` that writes has read the last entry: its value is `w`, and the new entry is
right after it. -/
theorem cas_mem_chain {l : 𝔸} {w w' : Val 𝔸} {V V' : RA.View 𝔸} {m m' : Mem 𝔸} {h : Hist 𝔸}
    {B : Finset 𝔸} {b : Val 𝔸 ⊕ PUnit.{1}}
    {O : Set (Res 𝔸 (((Val 𝔸 ⊕ PUnit.{1}) × RA.View 𝔸) × Mem 𝔸))} (hc : h.Chain)
    (e : m.val l = some ⟨h⟩) (hstep : (mach 𝔸).step ⟨.inr .cas, ((l, w, w'), V)⟩ m = some O)
    (hmem : Res.mk B ((b, V'), m') ∈ O) (hsub : B ⊆ supp ((b, V'), m')) :
    (∃ t e, h.Reads (V.ts l) t e ∧ e.1 ≠ w ∧ b = Sum.inl e.1 ∧ V' = V ⊔ e.2 ∧ m' = m) ∨
      (h.lastVal = w ∧ b = Sum.inr PUnit.unit ∧ V' = casVw l V h.last h.lastTs ∧
        m' = m.insert l ⟨h.add (h.lastTs + 1) (Nat.succ_pos _) (w', V')⟩) :=
  proof_cas_mem_chain hc e hstep hmem hsub

/-- In a chain, an outcome of `xchg`: it has read the last entry.  The result is the last value,
and the new entry is right after the last. -/
theorem xchg_mem_chain {l : 𝔸} {w' : Val 𝔸} {V V' : RA.View 𝔸} {m m' : Mem 𝔸} {h : Hist 𝔸}
    {B : Finset 𝔸} {b : Val 𝔸} {O : Set (Res 𝔸 ((Val 𝔸 × RA.View 𝔸) × Mem 𝔸))} (hc : h.Chain)
    (e : m.val l = some ⟨h⟩) (hstep : (mach 𝔸).step ⟨.inr .xchg, ((l, w'), V)⟩ m = some O)
    (hmem : Res.mk B ((b, V'), m') ∈ O) (hsub : B ⊆ supp ((b, V'), m')) :
    b = h.lastVal ∧ V' = casVw l V h.last h.lastTs ∧
      m' = m.insert l ⟨h.add (h.lastTs + 1) (Nat.succ_pos _) (w', V')⟩ :=
  proof_xchg_mem_chain hc e hstep hmem hsub

/-- In a chain, an outcome of `unshare`: it has read the last entry.  The result is the last
value, and the location has one entry with it, above the history and the view. -/
theorem unshare_mem_chain {l : 𝔸} {V V' : RA.View 𝔸} {m m' : Mem 𝔸} {h : Hist 𝔸} {B : Finset 𝔸}
    {b : Val 𝔸} {O : Set (Res 𝔸 ((Val 𝔸 × RA.View 𝔸) × Mem 𝔸))} (hc : h.Chain)
    (e : m.val l = some ⟨h⟩) (hstep : (mach 𝔸).step ⟨.inr .unshare, (l, V)⟩ m = some O)
    (hmem : Res.mk B ((b, V'), m') ∈ O) (hsub : B ⊆ supp ((b, V'), m')) :
    b = h.lastVal ∧ ∃ t', ∃ ht' : 0 < t', (V ⊔ h.lastVw).ts l < t' ∧ h.lastTs < t' ∧
      V' = (V ⊔ h.lastVw).set l t' ∧ m' = wr m l t' ht' h.lastVal (V ⊔ h.lastVw) :=
  proof_unshare_mem_chain hc e hstep hmem hsub

/-! ## (A2): every step keeps the chain -/

/-- Every step of the machine keeps the chain. -/
theorem Chain.step {m : Mem 𝔸} (hm : Chain m) (k : (asig 𝔸).Kind) (a : (asig 𝔸).Arg k)
    (V : RA.View 𝔸) (B : Finset 𝔸) (b : (asig 𝔸).Ret k) (V' : RA.View 𝔸) (m' : Mem 𝔸)
    (hs : (mach 𝔸).ActStep (⟨k, (a, V)⟩ : (asigV 𝔸).Act) m B (b, V') m') : Chain m' :=
  Chain.proof_step hm k a V B b V' m' hs

/-! ## No update is lost -/

/-- From a chain, two `cas` at one location that expect the same value do not both write, unless
the first wrote that value again: the second has read the entry that the first wrote. -/
theorem no_lost_update {l : 𝔸} {w w₁ w₂ : Val 𝔸} {V₁ V₁' V₂ V₂' : RA.View 𝔸} {m m₁ m₂ : Mem 𝔸}
    {B₁ B₂ : Finset 𝔸} (hm : Chain m)
    (h1 : (mach 𝔸).ActStep (⟨.inr .cas, ((l, w, w₁), V₁)⟩ : (asigV 𝔸).Act) m B₁
      (Sum.inr PUnit.unit, V₁') m₁)
    (h2 : (mach 𝔸).ActStep (⟨.inr .cas, ((l, w, w₂), V₂)⟩ : (asigV 𝔸).Act) m₁ B₂
      (Sum.inr PUnit.unit, V₂') m₂) : w₁ = w :=
  proof_no_lost_update hm h1 h2

end Atomic

end RAV

end SSA
