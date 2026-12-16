module

public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Chain.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Chain.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

namespace RAV

namespace Atomic

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

omit [Infinite 𝔸] in
theorem Chain.proof_insert {m : Mem 𝔸} (hm : Chain m) (l : 𝔸) {h' : Hist 𝔸} (hc : h'.Chain) :
    Chain (m.insert l ⟨h'⟩) := fun a h e => by
  by_cases ha : a = l
  · rw [ha, FMap.val_insert_self] at e
    obtain rfl : h' = h := Excl.mk.inj (Option.some.inj e)
    exact hc
  · rw [FMap.val_insert_of_ne _ ha] at e
    exact hm a h e

omit [Infinite 𝔸] in
theorem Chain.proof_erase {m : Mem 𝔸} (hm : Chain m) (l : 𝔸) : Chain (FMap.erase m l) := fun a h e => by
  by_cases ha : a = l
  · rw [ha, FMap.val_erase_self] at e
    cases e
  · rw [FMap.val_erase_of_ne _ ha] at e
    exact hm a h e

omit [Infinite 𝔸] in
theorem Chain.proof_wr {m : Mem 𝔸} (hm : Chain m) (l : 𝔸) (t : ℕ) (ht : 0 < t) (v : Val 𝔸)
    (V : RA.View 𝔸) : Chain (wr m l t ht v V) :=
  hm.proof_insert l (Hist.chain_one t ht _)

theorem proof_cas_mem_chain {l : 𝔸} {w w' : Val 𝔸} {V V' : RA.View 𝔸} {m m' : Mem 𝔸} {h : Hist 𝔸}
    {B : Finset 𝔸} {b : Val 𝔸 ⊕ PUnit.{1}}
    {O : Set (Res 𝔸 (((Val 𝔸 ⊕ PUnit.{1}) × RA.View 𝔸) × Mem 𝔸))} (hc : h.Chain)
    (e : m.val l = some ⟨h⟩) (hstep : (mach 𝔸).step ⟨.inr .cas, ((l, w, w'), V)⟩ m = some O)
    (hmem : Res.mk B ((b, V'), m') ∈ O) (hsub : B ⊆ supp ((b, V'), m')) :
    (∃ t e, h.Reads (V.ts l) t e ∧ e.1 ≠ w ∧ b = Sum.inl e.1 ∧ V' = V ⊔ e.2 ∧ m' = m) ∨
      (h.lastVal = w ∧ b = Sum.inr PUnit.unit ∧ V' = casVw l V h.last h.lastTs ∧
        m' = m.insert l ⟨h.add (h.lastTs + 1) (Nat.succ_pos _) (w', V')⟩) := by
  obtain ⟨-, -, t, e₁, hr, hx⟩ := cas_mem e hstep hmem hsub
  rcases hx with ⟨hne, hb, hV, hm⟩ | ⟨hw, hn, hb, hV, hm⟩
  · exact Or.inl ⟨t, e₁, hr, hne, hb, hV, hm⟩
  · obtain ⟨rfl, rfl⟩ := hc.reads_eq_last hr hn
    exact Or.inr ⟨hw, hb, hV, hm⟩

theorem proof_xchg_mem_chain {l : 𝔸} {w' : Val 𝔸} {V V' : RA.View 𝔸} {m m' : Mem 𝔸} {h : Hist 𝔸}
    {B : Finset 𝔸} {b : Val 𝔸} {O : Set (Res 𝔸 ((Val 𝔸 × RA.View 𝔸) × Mem 𝔸))} (hc : h.Chain)
    (e : m.val l = some ⟨h⟩) (hstep : (mach 𝔸).step ⟨.inr .xchg, ((l, w'), V)⟩ m = some O)
    (hmem : Res.mk B ((b, V'), m') ∈ O) (hsub : B ⊆ supp ((b, V'), m')) :
    b = h.lastVal ∧ V' = casVw l V h.last h.lastTs ∧
      m' = m.insert l ⟨h.add (h.lastTs + 1) (Nat.succ_pos _) (w', V')⟩ := by
  obtain ⟨-, -, t, e₁, hr, hn, hb, hV, hm⟩ := xchg_mem e hstep hmem hsub
  obtain ⟨rfl, rfl⟩ := hc.reads_eq_last hr hn
  exact ⟨hb, hV, hm⟩

theorem proof_unshare_mem_chain {l : 𝔸} {V V' : RA.View 𝔸} {m m' : Mem 𝔸} {h : Hist 𝔸} {B : Finset 𝔸}
    {b : Val 𝔸} {O : Set (Res 𝔸 ((Val 𝔸 × RA.View 𝔸) × Mem 𝔸))} (hc : h.Chain)
    (e : m.val l = some ⟨h⟩) (hstep : (mach 𝔸).step ⟨.inr .unshare, (l, V)⟩ m = some O)
    (hmem : Res.mk B ((b, V'), m') ∈ O) (hsub : B ⊆ supp ((b, V'), m')) :
    b = h.lastVal ∧ ∃ t', ∃ ht' : 0 < t', (V ⊔ h.lastVw).ts l < t' ∧ h.lastTs < t' ∧
      V' = (V ⊔ h.lastVw).set l t' ∧ m' = wr m l t' ht' h.lastVal (V ⊔ h.lastVw) := by
  obtain ⟨-, -, t, e₁, t', ht', hr, hn, h1, h2, hb, hV, hm⟩ := unshare_mem e hstep hmem hsub
  obtain ⟨rfl, rfl⟩ := hc.reads_eq_last hr hn
  exact ⟨hb, t', ht', h1, h2, hV, hm⟩

theorem Chain.proof_step {m : Mem 𝔸} (hm : Chain m) (k : (asig 𝔸).Kind) (a : (asig 𝔸).Arg k)
    (V : RA.View 𝔸) (B : Finset 𝔸) (b : (asig 𝔸).Ret k) (V' : RA.View 𝔸) (m' : Mem 𝔸)
    (hs : (mach 𝔸).ActStep (⟨k, (a, V)⟩ : (asigV 𝔸).Act) m B (b, V') m') : Chain m' := by
  obtain ⟨O, hstep, hmem, hsub, -⟩ := hs
  rcases k with (_ | _ | _ | _ | _) | (_ | _ | _ | _)
  · obtain ⟨h, e, -⟩ := RAV.read_ne_none (ne_none_of_eq_some hstep)
    obtain ⟨-, -, -, -, rfl⟩ := RAV.read_mem e hstep hmem hsub
    exact hm
  · obtain ⟨l, v⟩ : 𝔸 × Val 𝔸 := a
    obtain ⟨h, e, -⟩ := RAV.write_ne_none (ne_none_of_eq_some hstep)
    obtain ⟨-, -, t, ht, -, -, -, rfl⟩ := RAV.write_mem e hstep hmem hsub
    exact hm.proof_wr l t ht v V
  · obtain ⟨-, -, -, -, t, ht, -, rfl⟩ := RAV.alloc_mem hstep hmem hsub
    exact hm.proof_wr _ t ht _ V
  · obtain ⟨h, e, -⟩ := RAV.free_ne_none (ne_none_of_eq_some hstep)
    obtain ⟨-, -, -, rfl⟩ := RAV.free_mem e hstep hmem hsub
    exact hm.proof_erase _
  · obtain ⟨-, -, rfl⟩ := RAV.flip_mem (u := a) hstep hmem hsub
    exact hm
  · obtain ⟨-, -, -, -, t, ht, -, rfl⟩ := RAV.alloc_mem hstep hmem hsub
    exact hm.proof_wr _ t ht _ V
  · obtain ⟨l, w, w'⟩ : 𝔸 × Val 𝔸 × Val 𝔸 := a
    obtain ⟨h, e, -⟩ := cas_ne_none (ne_none_of_eq_some hstep)
    rcases proof_cas_mem_chain (hm l h e) e hstep hmem hsub with ⟨-, -, -, -, -, -, rfl⟩ | ⟨-, -, -, rfl⟩
    · exact hm
    · exact hm.proof_insert l ((hm l h e).add_succ _)
  · obtain ⟨l, w'⟩ : 𝔸 × Val 𝔸 := a
    obtain ⟨h, e, -⟩ := xchg_ne_none (ne_none_of_eq_some hstep)
    obtain ⟨-, -, rfl⟩ := proof_xchg_mem_chain (hm l h e) e hstep hmem hsub
    exact hm.proof_insert l ((hm l h e).add_succ _)
  · obtain ⟨h, e, -⟩ := unshare_ne_none (ne_none_of_eq_some hstep)
    obtain ⟨-, t', ht', -, -, -, rfl⟩ := proof_unshare_mem_chain (hm _ h e) e hstep hmem hsub
    exact hm.proof_wr _ t' ht' _ _

theorem proof_no_lost_update {l : 𝔸} {w w₁ w₂ : Val 𝔸} {V₁ V₁' V₂ V₂' : RA.View 𝔸} {m m₁ m₂ : Mem 𝔸}
    {B₁ B₂ : Finset 𝔸} (hm : Chain m)
    (h1 : (mach 𝔸).ActStep (⟨.inr .cas, ((l, w, w₁), V₁)⟩ : (asigV 𝔸).Act) m B₁
      (Sum.inr PUnit.unit, V₁') m₁)
    (h2 : (mach 𝔸).ActStep (⟨.inr .cas, ((l, w, w₂), V₂)⟩ : (asigV 𝔸).Act) m₁ B₂
      (Sum.inr PUnit.unit, V₂') m₂) : w₁ = w := by
  have hm₁ : Chain m₁ := hm.proof_step (.inr .cas) (l, w, w₁) V₁ B₁ (Sum.inr PUnit.unit) V₁' m₁ h1
  obtain ⟨O₁, hstep₁, hmem₁, hsub₁, -⟩ := h1
  obtain ⟨O₂, hstep₂, hmem₂, hsub₂, -⟩ := h2
  obtain ⟨h, e, -⟩ := cas_ne_none (ne_none_of_eq_some hstep₁)
  rcases proof_cas_mem_chain (hm l h e) e hstep₁ hmem₁ hsub₁ with ⟨_, _, -, -, hb, -, -⟩ | ⟨-, -, -, rfl⟩
  · cases hb
  · have e₁ : (m.insert l ⟨h.add (h.lastTs + 1) (Nat.succ_pos _) (w₁, V₁')⟩).val l =
        some ⟨h.add (h.lastTs + 1) (Nat.succ_pos _) (w₁, V₁')⟩ := FMap.val_insert_self _ _ _
    rcases proof_cas_mem_chain (hm₁ l _ e₁) e₁ hstep₂ hmem₂ hsub₂ with ⟨_, _, -, -, hb, -, -⟩ | ⟨hw, -⟩
    · cases hb
    · rw [Hist.lastVal_add _ _ _ (Nat.lt_succ_self _)] at hw
      exact hw

end Atomic

end RAV

end SSA
