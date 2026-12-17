module

public import Silmaril.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEInv.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSidesPEStepA.lean
   Revision 2d0080c609ab86c94ceec0991a2a93b69b488fdf. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V2d0080c6.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.Vc314fd3e.SC.Pool
open _root_.SSA.Veacde6ef.SC.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {own : W → Finset 𝔸}

namespace PEStep

variable {π : FinPerm 𝔸} {u u' : 𝔸}

theorem proof_inv_of_fix
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {π : FinPerm 𝔸}
    {x : 𝔸} (h : π x = x) : π⁻¹ x = x := by
  conv_lhs => rw [← h]
  exact FinPerm.inv_apply_self π x

theorem proof_mixMap_at {β : Type u} [SMul (FinPerm 𝔸) β] {P : Finset 𝔸} {m : FMap 𝔸 β} {x : 𝔸}
    (h : x ∉ P → π x = x ∧ (m.val x).map (fun b => π • b) = m.val x) :
    (mixMap P π m).val x = m.val x := by
  rw [mixMap_val]
  by_cases hx : x ∈ P
  · rw [ite_eq_left hx]
  · obtain ⟨h1, h2⟩ := h hx
    have hinv := proof_inv_of_fix h1
    rw [ite_eq_right hx, hinv, ite_eq_right hx, FMap.smul_val, hinv, h2]

theorem proof_mixMap_changed
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {π : FinPerm 𝔸}
    {β : Type u} [SMul (FinPerm 𝔸) β] {P P₁ : Finset 𝔸} {m m' : FMap 𝔸 β}
    (hP : ∀ y, y ∈ P₁ ↔ y ∈ P ∨ m'.val y ≠ m.val y) {y : 𝔸} (hy : m'.val y ≠ m.val y) :
    (mixMap P₁ π m').val y = m'.val y := by
  rw [mixMap_val, ite_eq_left ((hP y).2 (Or.inr hy))]

theorem proof_mixMap_same
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {π : FinPerm 𝔸}
    {β : Type u} [SMul (FinPerm 𝔸) β] {P P₁ : Finset 𝔸} {m m' : FMap 𝔸 β}
    (hP : ∀ y, y ∈ P₁ ↔ y ∈ P ∨ m'.val y ≠ m.val y)
    (hfix : ∀ y, m'.val y ≠ m.val y → π y = y) {y : 𝔸} (hy : m'.val y = m.val y) :
    (mixMap P₁ π m').val y = (mixMap P π m).val y := by
  have hiff : ∀ x, m'.val x = m.val x → (x ∈ P₁ ↔ x ∈ P) := fun x hx => by
    rw [hP x]; simp [hx]
  have hy' : m'.val (π⁻¹ y) = m.val (π⁻¹ y) := by
    by_contra hne
    have h1 := hfix _ hne
    rw [FinPerm.apply_inv_self] at h1
    rw [← h1] at hne
    exact hne hy
  simp only [mixMap_val, hiff y hy, hiff _ hy', FMap.smul_val, hy', hy]

theorem proof_mixTbl_eq {PL PT PL₁ PT₁ : Finset 𝔸} {T T' T'' : Tbl 𝔸 W Fml}
    (hPL : ∀ ℓ, ℓ ∈ PL₁ ↔ ℓ ∈ PL ∨ T'.lk.val ℓ ≠ T.lk.val ℓ)
    (hPT : ∀ a, a ∈ PT₁ ↔ a ∈ PT ∨ T'.th.val a ≠ T.th.val a)
    (hxL : ∀ ℓ, T'.lk.val ℓ ≠ T.lk.val ℓ → π ℓ = ℓ)
    (hxT : ∀ a, T'.th.val a ≠ T.th.val a → π a = a)
    (h1 : ∀ ℓ, T'.lk.val ℓ ≠ T.lk.val ℓ → T''.lk.val ℓ = T'.lk.val ℓ)
    (h2 : ∀ ℓ, T'.lk.val ℓ = T.lk.val ℓ → T''.lk.val ℓ = (mixTbl π PL PT T).lk.val ℓ)
    (h3 : ∀ a, T'.th.val a ≠ T.th.val a → T''.th.val a = T'.th.val a)
    (h4 : ∀ a, T'.th.val a = T.th.val a → T''.th.val a = (mixTbl π PL PT T).th.val a) :
    mixTbl π PL₁ PT₁ T' = T'' := by
  obtain ⟨lk, th⟩ := T''
  show (⟨mixMap PL₁ π T'.lk, mixMap PT₁ π T'.th⟩ : Tbl 𝔸 W Fml) = ⟨lk, th⟩
  congr 1
  · refine FMap.ext_val (funext fun y => ?_)
    by_cases hy : T'.lk.val y = T.lk.val y
    · rw [proof_mixMap_same hPL hxL hy]; exact (h2 y hy).symm
    · rw [proof_mixMap_changed hPL hy]; exact (h1 y hy).symm
  · refine FMap.ext_val (funext fun y => ?_)
    by_cases hy : T'.th.val y = T.th.val y
    · rw [proof_mixMap_same hPT hxT hy]; exact (h4 y hy).symm
    · rw [proof_mixMap_changed hPT hy]; exact (h3 y hy).symm

variable {PL PT PL₁ PT₁ : Finset 𝔸} {T : Tbl 𝔸 W Fml} {x : 𝔸}

theorem proof_eq_of_ins
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {x : 𝔸}
    {β : Type u} {m : FMap 𝔸 β} {b : β} {y : 𝔸}
    (h : (m.insert x b).val y ≠ m.val y) : y = x := by
  by_contra hne
  exact h (FMap.val_insert_of_ne m hne b)

theorem proof_eq_of_del
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {x : 𝔸}
    {β : Type u} {m : FMap 𝔸 β} {y : 𝔸}
    (h : (m.erase x).val y ≠ m.val y) : y = x := by
  by_contra hne
  exact h (FMap.val_erase_of_ne m hne)

theorem proof_mixTbl_lkIns {e : Fml × LockE (Part 𝔸 W Fml)}
    (hPL : ∀ ℓ, ℓ ∈ PL₁ ↔ ℓ ∈ PL ∨ (T.lkIns x e).lk.val ℓ ≠ T.lk.val ℓ)
    (hPT : ∀ a, a ∈ PT₁ ↔ a ∈ PT ∨ (T.lkIns x e).th.val a ≠ T.th.val a) (hx : π x = x)
    (hc : T.lk.val x ≠ some e) :
    mixTbl π PL₁ PT₁ (T.lkIns x e) = (mixTbl π PL PT T).lkIns x e := by
  refine proof_mixTbl_eq hPL hPT (fun ℓ h => (proof_eq_of_ins h) ▸ hx) (fun a h => (h rfl).elim)
    (fun ℓ h => ?_) (fun ℓ h => ?_) (fun a h => (h rfl).elim) (fun a _ => rfl)
  · obtain rfl := proof_eq_of_ins h
    simp [Tbl.lkIns]
  · by_cases hℓ : ℓ = x
    · subst hℓ
      simp only [Tbl.lkIns, FMap.val_insert_self] at h
      exact (hc h.symm).elim
    · simp [Tbl.lkIns, hℓ]

theorem proof_mixTbl_lkDel
    (hPL : ∀ ℓ, ℓ ∈ PL₁ ↔ ℓ ∈ PL ∨ (T.lkDel x).lk.val ℓ ≠ T.lk.val ℓ)
    (hPT : ∀ a, a ∈ PT₁ ↔ a ∈ PT ∨ (T.lkDel x).th.val a ≠ T.th.val a) (hx : π x = x)
    (hc : T.lk.val x ≠ none) :
    mixTbl π PL₁ PT₁ (T.lkDel x) = (mixTbl π PL PT T).lkDel x := by
  refine proof_mixTbl_eq hPL hPT (fun ℓ h => (proof_eq_of_del h) ▸ hx) (fun a h => (h rfl).elim)
    (fun ℓ h => ?_) (fun ℓ h => ?_) (fun a h => (h rfl).elim) (fun a _ => rfl)
  · obtain rfl := proof_eq_of_del h
    simp [Tbl.lkDel]
  · by_cases hℓ : ℓ = x
    · subst hℓ
      simp only [Tbl.lkDel, FMap.val_erase_self] at h
      exact (hc h.symm).elim
    · simp [Tbl.lkDel, hℓ]

theorem proof_mixTbl_thIns {e : Fml × ThrE (Part 𝔸 W Fml)}
    (hPL : ∀ ℓ, ℓ ∈ PL₁ ↔ ℓ ∈ PL ∨ (T.thIns x e).lk.val ℓ ≠ T.lk.val ℓ)
    (hPT : ∀ a, a ∈ PT₁ ↔ a ∈ PT ∨ (T.thIns x e).th.val a ≠ T.th.val a) (hx : π x = x)
    (hc : T.th.val x ≠ some e) :
    mixTbl π PL₁ PT₁ (T.thIns x e) = (mixTbl π PL PT T).thIns x e := by
  refine proof_mixTbl_eq hPL hPT (fun a h => (h rfl).elim) (fun ℓ h => (proof_eq_of_ins h) ▸ hx)
    (fun a h => (h rfl).elim) (fun a _ => rfl) (fun ℓ h => ?_) (fun ℓ h => ?_)
  · obtain rfl := proof_eq_of_ins h
    simp [Tbl.thIns]
  · by_cases hℓ : ℓ = x
    · subst hℓ
      simp only [Tbl.thIns, FMap.val_insert_self] at h
      exact (hc h.symm).elim
    · simp [Tbl.thIns, hℓ]

theorem proof_mixTbl_thDel
    (hPL : ∀ ℓ, ℓ ∈ PL₁ ↔ ℓ ∈ PL ∨ (T.thDel x).lk.val ℓ ≠ T.lk.val ℓ)
    (hPT : ∀ a, a ∈ PT₁ ↔ a ∈ PT ∨ (T.thDel x).th.val a ≠ T.th.val a) (hx : π x = x)
    (hc : T.th.val x ≠ none) :
    mixTbl π PL₁ PT₁ (T.thDel x) = (mixTbl π PL PT T).thDel x := by
  refine proof_mixTbl_eq hPL hPT (fun a h => (h rfl).elim) (fun ℓ h => (proof_eq_of_del h) ▸ hx)
    (fun a h => (h rfl).elim) (fun a _ => rfl) (fun ℓ h => ?_) (fun ℓ h => ?_)
  · obtain rfl := proof_eq_of_del h
    simp [Tbl.thDel]
  · by_cases hℓ : ℓ = x
    · subst hℓ
      simp only [Tbl.thDel, FMap.val_erase_self] at h
      exact (hc h.symm).elim
    · simp [Tbl.thDel, hℓ]

theorem proof_agL {T : Tbl 𝔸 W Fml} {y : 𝔸}
    (h : y ∉ PL → π y = y ∧ ∀ e, T.lk.val y = some e → π • e = e) :
    (mixTbl π PL PT T).lk.val y = T.lk.val y := by
  show (mixMap PL π T.lk).val y = _
  refine proof_mixMap_at fun hy => ⟨(h hy).1, ?_⟩
  cases e : T.lk.val y with
  | none => rfl
  | some e' => simp [(h hy).2 e' e]

theorem proof_agT {T : Tbl 𝔸 W Fml} {y : 𝔸}
    (h : y ∉ PT → π y = y ∧ ∀ e, T.th.val y = some e → π • e = e) :
    (mixTbl π PL PT T).th.val y = T.th.val y := by
  show (mixMap PT π T.th).val y = _
  refine proof_mixMap_at fun hy => ⟨(h hy).1, ?_⟩
  cases e : T.th.val y with
  | none => rfl
  | some e' => simp [(h hy).2 e' e]

theorem proof_tact_mix {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p')
    (hPL : ∀ ℓ, ℓ ∈ PL₁ ↔ ℓ ∈ PL ∨ T'.lk.val ℓ ≠ T.lk.val ℓ)
    (hPT : ∀ a, a ∈ PT₁ ↔ a ∈ PT ∨ T'.th.val a ≠ T.th.val a)
    (hfL : ∀ ℓ, T'.lk.val ℓ ≠ T.lk.val ℓ → π ℓ = ℓ)
    (hfT : ∀ a, T'.th.val a ≠ T.th.val a → π a = a)
    (hxL : ∀ ℓ, T'.lk.val ℓ ≠ T.lk.val ℓ → ℓ ∉ PL → ∀ e, T.lk.val ℓ = some e → π • e = e)
    (hxT : ∀ a, T'.th.val a ≠ T.th.val a → a ∉ PT → ∀ e, T.th.val a = some e → π • e = e) :
    TAct sem (mixTbl π PL PT T) p l (mixTbl π PL₁ PT₁ T') p' := by
  have gL : ∀ ℓ, T'.lk.val ℓ ≠ T.lk.val ℓ → (mixTbl π PL PT T).lk.val ℓ = T.lk.val ℓ :=
    fun ℓ hc => proof_agL fun hn => ⟨hfL ℓ hc, hxL ℓ hc hn⟩
  have gT : ∀ a, T'.th.val a ≠ T.th.val a → (mixTbl π PL PT T).th.val a = T.th.val a :=
    fun a hc => proof_agT fun hn => ⟨hfT a hc, hxT a hc hn⟩
  cases h with
  | fork a Q hn hj =>
    have hc : (T.thIns a (Q, .running)).th.val a ≠ T.th.val a := by simp [Tbl.thIns, hn]
    rw [proof_mixTbl_thIns hPL hPT (hfT a hc) (by rw [hn]; simp)]
    exact TAct.fork a Q ((gT a hc).trans hn) hj
  | stop a Q pq hth hpq hj =>
    have hc : (T.thIns a (Q, .stopped pq)).th.val a ≠ T.th.val a := by simp [Tbl.thIns, hth]
    rw [proof_mixTbl_thIns hPL hPT (hfT a hc) (by rw [hth]; simp)]
    exact TAct.stop a Q pq ((gT a hc).trans hth) hpq hj
  | join a Q pq hj hth hj2 =>
    have hc : (T.thDel a).th.val a ≠ T.th.val a := by simp [Tbl.thDel, hth]
    rw [proof_mixTbl_thDel hPL hPT (hfT a hc) (by rw [hth]; simp)]
    exact TAct.join a Q pq hj ((gT a hc).trans hth) hj2
  | detach a Q e hj hemp hth hpart =>
    have hc : (T.thDel a).th.val a ≠ T.th.val a := by simp [Tbl.thDel, hth]
    rw [proof_mixTbl_thDel hPL hPT (hfT a hc) (by rw [hth]; simp)]
    exact TAct.detach a Q e hj hemp ((gT a hc).trans hth) hpart
  | newlock ℓ R pR hpre hn hpR hj hj2 =>
    have hc : (T.lkIns ℓ (R, .free pR)).lk.val ℓ ≠ T.lk.val ℓ := by simp [Tbl.lkIns, hn]
    rw [proof_mixTbl_lkIns hPL hPT (hfL ℓ hc) (by rw [hn]; simp)]
    exact TAct.newlock ℓ R pR hpre ((gL ℓ hc).trans hn) hpR hj hj2
  | acquire ℓ cl r hh hj hlk hj1 hj2 =>
    have hc : (T.lkIns ℓ (cl.fml, .held)).lk.val ℓ ≠ T.lk.val ℓ := by simp [Tbl.lkIns, hlk]
    rw [proof_mixTbl_lkIns hPL hPT (hfL ℓ hc) (by rw [hlk]; simp)]
    exact TAct.acquire ℓ cl r hh hj ((gL ℓ hc).trans hlk) hj1 hj2
  | release ℓ cl pR hh hj hlk hpR hj1 hj2 =>
    have hc : (T.lkIns ℓ (cl.fml, .free pR)).lk.val ℓ ≠ T.lk.val ℓ := by simp [Tbl.lkIns, hlk]
    rw [proof_mixTbl_lkIns hPL hPT (hfL ℓ hc) (by rw [hlk]; simp)]
    exact TAct.release ℓ cl pR hh hj ((gL ℓ hc).trans hlk) hpR hj1 hj2
  | destroy ℓ R r hj hlk hj2 =>
    have hc : (T.lkDel ℓ).lk.val ℓ ≠ T.lk.val ℓ := by simp [Tbl.lkDel, hlk]
    rw [proof_mixTbl_lkDel hPL hPT (hfL ℓ hc) (by rw [hlk]; simp)]
    exact TAct.destroy ℓ R r hj ((gL ℓ hc).trans hlk) hj2

end PEStep

end SSA.V2d0080c6.SC.Pool
