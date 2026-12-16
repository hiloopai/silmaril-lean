module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Inv.Thms
public import Silmaril.SSA.KrishnaswamiDec16.RA.Can.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/CurStep.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped ProdAlg

namespace FMap

variable {𝔸 : Type*} [DecidableEq 𝔸] {β : Type*}

theorem proof_insert_cases {m : FMap 𝔸 β} {a x : 𝔸} {b y : β} (h : (m.insert a b).val x = some y) :
    (x = a ∧ y = b) ∨ (x ≠ a ∧ m.val x = some y) := by
  by_cases e : x = a
  · subst e
    rw [val_insert_self] at h
    exact Or.inl ⟨rfl, (Option.some.inj h).symm⟩
  · rw [val_insert_of_ne _ e] at h
    exact Or.inr ⟨e, h⟩

theorem proof_erase_cases {m : FMap 𝔸 β} {a x : 𝔸} {y : β} (h : (m.erase a).val x = some y) :
    x ≠ a ∧ m.val x = some y := by
  by_cases e : x = a
  · subst e
    rw [val_erase_self] at h
    cases h
  · rw [val_erase_of_ne _ e] at h
    exact ⟨e, h⟩

end FMap

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

omit [Infinite 𝔸] in
theorem Views.proof_le_view_setView (𝒱 : Views 𝔸) (i : Thr 𝔸) {V : RA.View 𝔸} (h : 𝒱.view i ≤ V)
    (j : Thr 𝔸) : 𝒱.view j ≤ (𝒱.setView i V).view j := by
  by_cases e : j = i
  · subst e
    rw [Views.view_setView_self]
    exact h
  · rw [Views.view_setView_of_ne _ e]

open Pool

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {Mem : Type} [NomSepAlg 𝔸 Mem] {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W}
  {Fml : Type} [Nominal 𝔸 Fml] {X : Type} [Nominal 𝔸 X] {R : Over M Mem} {t₀ : 𝔸}
  {𝒱 : Views 𝔸} {σ : Cfg 𝔸 S W Fml X} {m : Mem}

omit [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
theorem proof_curAt_insert {pool : FMap 𝔸 (Tree (thrSigF 𝔸 Fml S).R X × Part 𝔸 W Fml)} {t : 𝔸}
    {c' : Tree (thrSigF 𝔸 Fml S).R X} {p' : Part 𝔸 W Fml} {𝒱' : Views 𝔸} {m' : Mem}
    (ht : R.CurAt (𝒱'.view (untid t₀ t)) p'.1 m')
    (hold : ∀ t' c p, t' ≠ t → pool.val t' = some (c, p) →
      R.CurAt (𝒱'.view (untid t₀ t')) p.1 m') :
    ∀ t' c p, (pool.insert t (c', p')).val t' = some (c, p) →
      R.CurAt (𝒱'.view (untid t₀ t')) p.1 m' := by
  intro t' c p h
  rcases FMap.proof_insert_cases h with ⟨rfl, e⟩ | ⟨hne, h'⟩
  · obtain ⟨-, rfl⟩ := Prod.mk.inj e
    exact ht
  · exact hold t' c p hne h'

namespace CurAll

variable {g : Part 𝔸 W Fml} {t : 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p p' : Part 𝔸 W Fml}

omit [Nominal 𝔸 X] in
theorem proof_base (hC : CurAll R t₀ 𝒱 σ m) {e : Part 𝔸 W Fml} {k : S.Kind} {v : S.Arg k}
    {B : Finset 𝔸} {b : S.Ret k} {V' : RA.View 𝔸} {m' : Mem} {h' : W}
    (hp : σ.pool.val t = some (c, p))
    (he : BigJoin (σ.part g) (σ.slots.erase (.thr t)) e) (hpe : Join p.1 e.1 (R.erase m))
    (hne : M.step ⟨k, v⟩ p.1 ≠ none)
    (hact : R.MR.ActStep (⟨k, (v, 𝒱.view (untid t₀ t))⟩ : (S.withView 𝔸).Act) m B (b, V') m')
    (hj' : Join h' e.1 (R.erase m')) :
    CurAll R t₀ (𝒱.setView (untid t₀ t) V') (σ.setThr t c' (h', p.2)) m' := by
  obtain ⟨pR, ⟨q, hq⟩, epR, hcur⟩ := hC.thr t c p hp
  have hjR := join_comm hq
  have hle := (R.act_erase k v _ m B b V' m' hact).2
  obtain ⟨pR', hjR', hcur', -, -⟩ :=
    R.act_cur k v hcur hjR (by rw [epR]; exact hne) B b V' m' hact
  have heq : R.erase q = e.1 := R.erase_frame hjR (by rw [epR]; exact hpe)
  have heR' : R.erase pR' = h' := join_cancel (R.erase_join hjR') (by rw [heq]; exact hj')
  have hfr : ∀ {V : RA.View 𝔸} {h : W}, R.CurAt V h m → Sub h e.1 → R.CurAt V h m' :=
    fun hc hs => hc.frame hjR (by rw [heq]; exact hs) hjR'
  refine ⟨proof_curAt_insert ?_ fun t' c₁ p₁ hne' h => ?_, fun ℓ Rf r h => ?_, fun a Q p₁ h => ?_⟩
  · rw [Views.view_setView_self]
    exact ⟨pR', Sub.of_join_left hjR', heR', hcur'⟩
  · rw [Views.view_setView_of_ne _ (untid_ne hne')]
    exact hfr (hC.thr _ _ _ h) (sub_thr_of_others he h hne')
  · rw [Views.lock_setView]
    exact hfr (hC.lock ℓ Rf r h) (sub_lock_of_others he h)
  · exact (hfr (hC.ent a Q p₁ h) (sub_ent_of_others he h)).mono
      (Views.proof_le_view_setView _ _ hle _)

omit [Nominal 𝔸 X] in
theorem proof_fork (hC : CurAll R t₀ 𝒱 σ m) {a : 𝔸} {ca : Tree (thrSigF 𝔸 Fml S).R X}
    {pc pp : Part 𝔸 W Fml} {Qf : Fml} (hp : σ.pool.val t = some (c, p)) (hsplit : Join pc pp p)
    (hpp' : Join pp (hdl W a Qf) p') (hta : t ≠ a) :
    CurAll R t₀ (𝒱.setView (untid t₀ a) (𝒱.view (untid t₀ t)))
      ((((σ.setThr a ca pc).withTbl (σ.toTbl.thIns a (Qf, .running))).setThr t c' p').setTok
        a Qf) m := by
  have hV := hC.thr t c p hp
  have e1 : p'.1 = pp.1 := join_func hpp'.1 (join_emp pp.1)
  refine ⟨proof_curAt_insert ?_ fun t' c₁ p₁ _ => proof_curAt_insert ?_ (fun t'' c₂ p₂ hne h => ?_) t' c₁ p₁,
    fun ℓ Rf r h => ?_, fun b Q p₁ h => ?_⟩
  · rw [Views.view_setView_of_ne _ (untid_ne hta), e1]
    exact hV.sub (Sub.of_join_right hsplit.1)
  · rw [Views.view_setView_self]
    exact hV.sub (Sub.of_join_left hsplit.1)
  · rw [Views.view_setView_of_ne _ (untid_ne hne)]
    exact hC.thr _ _ _ h
  · rw [Views.lock_setView]
    exact hC.lock ℓ Rf r h
  · rcases FMap.proof_insert_cases (m := σ.th) h with ⟨-, e⟩ | ⟨hne, h'⟩
    · cases e
    · rw [Views.view_setView_of_ne _ (untid_ne hne)]
      exact hC.ent b Q p₁ h'

omit [Nominal 𝔸 X] in
theorem proof_join (hC : CurAll R t₀ 𝒱 σ m) {a : 𝔸} {p₀ pq : Part 𝔸 W Fml} {Qa : Fml}
    (hp : σ.pool.val t = some (c, p)) (hj : Join p₀ (hdl W a Qa) p)
    (hth : σ.th.val a = some (Qa, .stopped pq)) (hp' : Join p₀ pq p') (hap : a ∉ σ.pool.dom)
    (ha₀ : a ≠ t₀) (hsub : Sub p'.1 (R.erase m)) :
    CurAll R t₀
      ((𝒱.setView (untid t₀ t) (𝒱.view (untid t₀ t) ⊔ 𝒱.view (Sum.inl a))).dropThr a)
      ((σ.withTbl (σ.toTbl.thDel a)).setThr t c' p') m := by
  have ea : untid t₀ a = Sum.inl a := untid_of_ne ha₀
  have hta : t ≠ a := fun e => hap (e ▸ FMap.mem_dom_of_eq_some hp)
  have hna : ∀ {b : 𝔸}, b ≠ a → untid t₀ b ≠ Sum.inl a := fun h => ea ▸ untid_ne h
  have hVa := hC.ent a Qa pq hth
  rw [ea] at hVa
  refine ⟨proof_curAt_insert ?_ fun t' c₁ p₁ hne h => ?_, fun ℓ Rf r h => ?_, fun b Q p₁ h => ?_⟩
  · rw [Views.view_dropThr_of_ne _ (hna hta), Views.view_setView_self]
    exact ((hC.thr t c p hp).sub (Sub.of_join_left hj.1)).mono (RA.View.le_sup_left _ _) |>.join
      (hVa.mono (RA.View.le_sup_right _ _)) hp'.1 hsub
  · have hne' : t' ≠ a := fun e => hap (e ▸ FMap.mem_dom_of_eq_some h)
    rw [Views.view_dropThr_of_ne _ (hna hne'), Views.view_setView_of_ne _ (untid_ne hne)]
    exact hC.thr _ _ _ h
  · rw [Views.lock_dropThr, Views.lock_setView]
    exact hC.lock ℓ Rf r h
  · obtain ⟨hne, h'⟩ := FMap.proof_erase_cases (m := σ.th) h
    rw [Views.view_dropThr_of_ne _ (hna hne)]
    exact (hC.ent b Q p₁ h').mono (Views.proof_le_view_setView _ _ (RA.View.le_sup_left _ _) _)

omit [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
theorem proof_detach (hC : CurAll R t₀ 𝒱 σ m) {a : 𝔸} (hp : σ.pool.val t = some (c, p))
    (hs : Sub p'.1 p.1) :
    CurAll R t₀ 𝒱 ((σ.withTbl (σ.toTbl.thDel a)).setThr t c' p') m := by
  refine ⟨proof_curAt_insert ?_ fun t' c₁ p₁ _ h => hC.thr _ _ _ h, fun ℓ Rf r h => hC.lock ℓ Rf r h,
    fun b Q p₁ h => ?_⟩
  · exact (hC.thr t c p hp).sub hs
  · exact hC.ent b Q p₁ (FMap.proof_erase_cases (m := σ.th) h).2

omit [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
theorem proof_setLock (hC : CurAll R t₀ 𝒱 σ m) {ℓ : 𝔸} {r : Part 𝔸 W Fml} {Rf : Fml}
    (hp : σ.pool.val t = some (c, p)) (hr : Sub r.1 p.1) (hs : Sub p'.1 p.1) :
    CurAll R t₀ (𝒱.setLock ℓ (𝒱.view (untid t₀ t)))
      ((σ.withTbl (σ.toTbl.lkIns ℓ (Rf, .free r))).setThr t c' p') m := by
  have hV := hC.thr t c p hp
  refine ⟨proof_curAt_insert ?_ fun t' c₁ p₁ _ h => ?_, fun ℓ' Rf' r' h => ?_, fun b Q p₁ h => ?_⟩
  · rw [Views.view_setLock]
    exact hV.sub hs
  · rw [Views.view_setLock]
    exact hC.thr _ _ _ h
  · rcases FMap.proof_insert_cases (m := σ.lk) h with ⟨rfl, e⟩ | ⟨hne, h'⟩
    · obtain ⟨-, e'⟩ := Prod.mk.inj e
      obtain rfl : r' = r := LockE.free.inj e'
      rw [Views.lock_setLock_self]
      exact hV.sub hr
    · rw [Views.lock_setLock_of_ne _ hne]
      exact hC.lock ℓ' Rf' r' h'
  · rw [Views.view_setLock]
    exact hC.ent b Q p₁ h

omit [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
theorem proof_take (hC : CurAll R t₀ 𝒱 σ m) {ℓ : 𝔸} {r : Part 𝔸 W Fml} {Rf : Fml} {h₀ : W}
    (hp : σ.pool.val t = some (c, p)) (hl : σ.lk.val ℓ = some (Rf, .free r)) (hs : Sub h₀ p.1)
    (hj : Join h₀ r.1 p'.1) (hsub : Sub p'.1 (R.erase m)) :
    R.CurAt (𝒱.view (untid t₀ t) ⊔ 𝒱.lock ℓ) p'.1 m :=
  (((hC.thr t c p hp).sub hs).mono (RA.View.le_sup_left _ _)).join
    ((hC.lock ℓ Rf r hl).mono (RA.View.le_sup_right _ _)) hj hsub

omit [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
theorem proof_acquire (hC : CurAll R t₀ 𝒱 σ m) {ℓ : 𝔸} {r : Part 𝔸 W Fml} {Rf : Fml} {h₀ : W}
    (hp : σ.pool.val t = some (c, p)) (hl : σ.lk.val ℓ = some (Rf, .free r)) (hs : Sub h₀ p.1)
    (hj : Join h₀ r.1 p'.1) (hsub : Sub p'.1 (R.erase m)) :
    CurAll R t₀ ((𝒱.setView (untid t₀ t) (𝒱.view (untid t₀ t) ⊔ 𝒱.lock ℓ)).dropLock ℓ)
      ((σ.withTbl (σ.toTbl.lkIns ℓ (Rf, .held))).setThr t c' p') m := by
  refine ⟨proof_curAt_insert ?_ fun t' c₁ p₁ hne h => ?_, fun ℓ' Rf' r' h => ?_, fun b Q p₁ h => ?_⟩
  · rw [Views.view_dropLock, Views.view_setView_self]
    exact hC.proof_take hp hl hs hj hsub
  · rw [Views.view_dropLock, Views.view_setView_of_ne _ (untid_ne hne)]
    exact hC.thr _ _ _ h
  · rcases FMap.proof_insert_cases (m := σ.lk) h with ⟨-, e⟩ | ⟨hne, h'⟩
    · cases e
    · rw [Views.lock_dropLock_of_ne _ hne, Views.lock_setView]
      exact hC.lock ℓ' Rf' r' h'
  · rw [Views.view_dropLock]
    exact (hC.ent b Q p₁ h).mono (Views.proof_le_view_setView _ _ (RA.View.le_sup_left _ _) _)

omit [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
theorem proof_destroy (hC : CurAll R t₀ 𝒱 σ m) {ℓ : 𝔸} {r : Part 𝔸 W Fml} {Rf : Fml} {h₀ : W}
    (hp : σ.pool.val t = some (c, p)) (hl : σ.lk.val ℓ = some (Rf, .free r)) (hs : Sub h₀ p.1)
    (hj : Join h₀ r.1 p'.1) (hsub : Sub p'.1 (R.erase m)) :
    CurAll R t₀ ((𝒱.setView (untid t₀ t) (𝒱.view (untid t₀ t) ⊔ 𝒱.lock ℓ)).dropLock ℓ)
      ((σ.withTbl (σ.toTbl.lkDel ℓ)).setThr t c' p') m := by
  refine ⟨proof_curAt_insert ?_ fun t' c₁ p₁ hne h => ?_, fun ℓ' Rf' r' h => ?_, fun b Q p₁ h => ?_⟩
  · rw [Views.view_dropLock, Views.view_setView_self]
    exact hC.proof_take hp hl hs hj hsub
  · rw [Views.view_dropLock, Views.view_setView_of_ne _ (untid_ne hne)]
    exact hC.thr _ _ _ h
  · obtain ⟨hne, h'⟩ := FMap.proof_erase_cases (m := σ.lk) h
    rw [Views.lock_dropLock_of_ne _ hne, Views.lock_setView]
    exact hC.lock ℓ' Rf' r' h'
  · rw [Views.view_dropLock]
    exact (hC.ent b Q p₁ h).mono (Views.proof_le_view_setView _ _ (RA.View.le_sup_left _ _) _)

omit [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
theorem proof_leave (hC : CurAll R t₀ 𝒱 σ m) {σ' : Cfg 𝔸 S W Fml X}
    (hpool : σ'.pool = σ.pool.erase t) (hlk : σ'.lk = σ.lk)
    (hth : ∀ a Q p, σ'.th.val a = some (Q, .stopped p) →
      σ.th.val a = some (Q, .stopped p) ∨ ∃ c, σ.pool.val a = some (c, p)) :
    CurAll R t₀ 𝒱 σ' m := by
  refine ⟨fun t' c₁ p₁ h => ?_, fun ℓ Rf r h => ?_, fun a Q p₁ h => ?_⟩
  · rw [hpool] at h
    exact hC.thr _ _ _ (FMap.proof_erase_cases h).2
  · rw [hlk] at h
    exact hC.lock ℓ Rf r h
  · rcases hth a Q p₁ h with h' | ⟨c₁, h'⟩
    · exact hC.ent a Q p₁ h'
    · exact hC.thr _ _ _ h'

end CurAll

end RAV

end SSA
