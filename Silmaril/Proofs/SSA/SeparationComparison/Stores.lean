module

public import Silmaril.SSA.SeparationComparison.RA.Defs

/-! New proofs for (W2) in Neel Krishnaswami's *ssa-v2*, parallel §§9.2–9.4.
See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.SeparationComparison.Proofs
open Nom SepAlg Machine RA
open scoped Pointwise

variable {𝔸 𝕍 : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 𝕍]

private theorem neither {p w : Store 𝔸 𝕍} {π : FinPerm 𝔸} {C C' : Finset 𝔸}
    (hd : Disjoint C' (supp p ∪ supp w)) (hc : ∀ a ∈ C, π a ∈ C')
    (fix : ∀ a, a ∉ C → a ∉ C' → π a = a) {x : 𝔸}
    (hx : x ∈ supp p) (hy : π x ∈ supp w) : π x = x :=
  fix x (fun e => Finset.disjoint_left.mp hd (hc x e) (Finset.mem_union_right _ hy))
    (fun e => Finset.disjoint_left.mp hd e (Finset.mem_union_left _ hx))

theorem raw_w2 : NomSepAlg.W2 𝔸 (Store 𝔸 𝕍) := by
  rintro p w π C C' ⟨v, j⟩ hd hc _ fix
  refine ⟨_, Store.join_iff.mpr ⟨fun a => ?_, rfl⟩⟩
  by_cases e : w.val a = none
  · exact .inl e
  right
  rw [Store.smul_val]
  suffices p.val (π⁻¹ a) = none by rw [this]; rfl
  by_contra ep
  have hh : π (π⁻¹ a) ∈ supp w := by
    rw [FinPerm.apply_inv_self]
    exact Store.val_ne_none_mem_supp w e
  have eq := neither hd hc fix (Store.val_ne_none_mem_supp p ep) hh
  rw [FinPerm.apply_inv_self] at eq
  exact ep (eq ▸ Store.join_none j e)

omit [Infinite 𝔸] in
private theorem cases_join {p w v : Store 𝔸 𝕍} (j : Join p w v)
    {a : 𝔸} {c : Cell 𝔸 𝕍} (e : v.val a = some c) :
    p.val a = some c ∨ w.val a = some c := by
  rw [j.2, Store.union_val] at e
  cases he : p.val a with
  | none => exact .inr (by simpa [he] using e)
  | some c => exact .inl (by simpa [he] using e)

omit [Infinite 𝔸] in
theorem wf_join_iff {p w v : Store 𝔸 𝕍} (j : Join p w v) :
    WF v ↔ WF p ∧ WF w ∧ Cross p w ∧ Cross w p := by
  constructor
  · intro wf
    exact ⟨wf.down j, wf.down (join_comm j),
      fun a c V ep ev x H ew => wf _ _ _ (Store.join_val j ep) ev _ _ (Store.join_val (join_comm j) ew),
      fun a c V ew ev x H ep => wf _ _ _ (Store.join_val (join_comm j) ew) ev _ _ (Store.join_val j ep)⟩
  · rintro ⟨hp, hw, pw, wp⟩ a c V e ev x H ex
    rcases cases_join j e with ep | ew <;> rcases cases_join j ex with xp | xw
    · exact hp _ _ _ ep ev _ _ xp
    · exact pw _ _ _ ep ev _ _ xw
    · exact wp _ _ _ ew ev _ _ xp
    · exact hw _ _ _ ew ev _ _ xw

theorem initialized_w2 (p w : WStore 𝔸 𝕍) (π : FinPerm 𝔸) (C C' : Finset 𝔸)
    (zp : HasZero p.1) (zw : HasZero w.1) (fit : ∃ v, Join w p v)
    (hd : Disjoint C' (supp p ∪ supp w)) (hc : ∀ a ∈ C, π a ∈ C')
    (hc' : ∀ a ∈ C', π a ∈ C) (fix : ∀ a, a ∉ C → a ∉ C' → π a = a) :
    ∃ v, Join w (π • p) v := by
  obtain ⟨v, j⟩ := fit
  change Join w.1 p.1 v.1 at j
  rw [StInv.supp_val, StInv.supp_val] at hd
  obtain ⟨v', j'⟩ := raw_w2 p.1 w.1 π C C' ⟨_, j⟩ hd hc hc' fix
  obtain ⟨_, _, wp, pw⟩ := (wf_join_iff j).mp v.wf
  have same {x : 𝔸} (hx : π⁻¹ x ∈ supp p.1) (hy : x ∈ supp w.1) : π⁻¹ x = x := by
    have h := neither hd hc fix hx (by rwa [FinPerm.apply_inv_self])
    rwa [FinPerm.apply_inv_self, eq_comm] at h
  have wf : WF v' := by
    refine (wf_join_iff j').mpr ⟨w.wf, p.wf.smul π, ?_, ?_⟩
    · intro a c U ec hv x H ex
      have ey := congrArg (fun o => π⁻¹ • o) ex
      rw [Store.smul_val, inv_smul_smul] at ey
      change p.1.val (π⁻¹ x) = some (.hist (π⁻¹ • H)) at ey
      have target : (π⁻¹ • H).msg (U.ts x) ≠ none := by
        by_cases hx : x ∈ supp w.1
        · rw [same (Store.mem_supp_of_val ey) hx] at ey
          exact wp _ _ _ ec hv _ _ ey
        · rw [hasView_ts_zero ec hv hx]
          exact zp _ _ ey
      intro bad
      apply target
      rw [Hist.smul_msg, bad]
      rfl
    · intro a c U ec hv x H ex
      have ea := congrArg (fun o => π⁻¹ • o) ec
      rw [Store.smul_val, inv_smul_smul] at ea
      change p.1.val (π⁻¹ a) = some (π⁻¹ • c) at ea
      have hm : (π⁻¹ • c).HasView (π⁻¹ • U) :=
        Cell.hasView_of_smul (π := π) (by rwa [smul_inv_smul])
      rw [← View.smul_ts_apply π⁻¹ U x]
      by_cases hx : π⁻¹ x ∈ supp p.1
      · rw [same hx (Store.mem_supp_of_val ex)]
        exact pw _ _ _ ea hm _ _ ex
      · rw [hasView_ts_zero ea hm hx]
        exact zw _ _ ex
  exact ⟨⟨v', wf⟩, j'⟩

theorem not_wstore_w2 (τ x : 𝔸) (hn : τ ≠ x) (v : 𝕍) :
    ¬ NomSepAlg.W2 𝔸 (WStore 𝔸 𝕍) := by
  let V := View.zero.set x 1
  let H := Hist.empty.add 1 (v, V)
  let p : Store 𝔸 𝕍 := Store.empty.put τ (some (.view V))
  let w : Store 𝔸 𝕍 := Store.empty.put x (some (.hist H))
  have j : Join w p (w.union p) := by
    refine Store.join_iff.mpr ⟨fun a => ?_, rfl⟩
    by_cases ha : a = x
    · exact .inr (by simp [p, Store.put_val, ha, hn.symm])
    · exact .inl (by simp [w, Store.put_val, ha])
  have wf : WF (w.union p) := by
    intro a c U ec ev y K ek
    have eq : U = V := by
      rcases cases_join j ec with e | e
      · simp [w, Store.put_val] at e
        obtain ⟨_, rfl⟩ := e
        obtain ⟨t, u, et⟩ := ev
        simp [H, Hist.add, Hist.empty] at et
        exact et.2.2.symm
      · simp [p, Store.put_val] at e
        obtain ⟨_, rfl⟩ := e
        exact ev
    rcases cases_join j ek with e | e
    · simp [w, Store.put_val] at e
      obtain ⟨rfl, rfl⟩ := e
      simp [eq, V, H]
    · simp [p, Store.put_val] at e
  let P : WStore 𝔸 𝕍 := ⟨p, wf.down (join_comm j)⟩
  let W : WStore 𝔸 𝕍 := ⟨w, wf.down j⟩
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (supp (𝔸 := 𝔸) P ∪ supp W)
  let π := FinPerm.swap x l
  intro h
  obtain ⟨u, hu⟩ := h P W π {x} {l} ⟨⟨_, wf⟩, j⟩ (Finset.disjoint_singleton_left.mpr hl)
    (by simp [π]) (by simp [π])
    (fun a hx hl' => FinPerm.swap_apply_of_ne_of_ne (by simpa using hx) (by simpa using hl'))
  change Join w (π • p) u.1 at hu
  have ew : w.val x = some (.hist H) := Store.put_val_self _ _ _
  have ep : (π • p).val (π τ) = some (.view (π • V)) := by
    rw [Store.smul_val, FinPerm.inv_apply_self, show p.val τ = _ from Store.put_val_self _ _ _]
    rfl
  have ev := u.wf _ _ _ (Store.join_val (join_comm hu) ep) rfl _ _ (Store.join_val hu ew)
  have ne : l ≠ x := fun he => hl (Finset.mem_union_right _ (by
    rw [StInv.supp_val, he]
    exact Store.mem_supp_of_val ew))
  have ts : (π • V).ts x = 0 := by
    change V.ts (π⁻¹ x) = 0
    simp [π, V, View.set, ne]
  exact ev (by simp [ts, H, Hist.add, Hist.empty])

end SSA.SeparationComparison.Proofs
