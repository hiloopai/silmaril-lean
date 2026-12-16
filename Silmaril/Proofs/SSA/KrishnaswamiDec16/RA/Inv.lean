module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Inv.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Inv.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
  {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W}

namespace Over

variable (R : Over M Mem)

variable {R}

namespace CurAt

variable {V V' : RA.View 𝔸} {h h₁ h₂ : W} {m m' : Mem}

theorem proof_sub (hc : R.CurAt V h m) (hs : Sub h₁ h) : R.CurAt V h₁ m := by
  obtain ⟨p, hp, rfl, hcur⟩ := hc
  obtain ⟨r, hr⟩ := hs
  obtain ⟨p₀, p₁, hj, -, e₁⟩ := R.erase_split hr
  exact ⟨p₁, (Sub.of_join_right hj).trans hp, e₁, ((R.cur_join hj).1 hcur).2⟩

theorem proof_join (hc₁ : R.CurAt V h₁ m) (hc₂ : R.CurAt V h₂ m) (hj : Join h₁ h₂ h)
    (hs : Sub h (R.erase m)) : R.CurAt V h m := by
  obtain ⟨p, hp, rfl⟩ := R.sub_of_erase hs
  obtain ⟨p₁, p₂, hjp, e₁, e₂⟩ := R.erase_split hj
  obtain ⟨q₁, hq₁, e₁', c₁⟩ := hc₁
  obtain ⟨q₂, hq₂, e₂', c₂⟩ := hc₂
  obtain rfl := R.part_unique hq₁ ((Sub.of_join_left hjp).trans hp) (e₁'.trans e₁.symm)
  obtain rfl := R.part_unique hq₂ ((Sub.of_join_right hjp).trans hp) (e₂'.trans e₂.symm)
  exact ⟨p, hp, rfl, (R.cur_join hjp).2 ⟨c₁, c₂⟩⟩

theorem proof_frame {p p' g : Mem} (hc : R.CurAt V h m) (hj : Join p g m)
    (hs : Sub h (R.erase g)) (hj' : Join p' g m') : R.CurAt V h m' := by
  obtain ⟨p₁, hp₁, rfl⟩ := R.sub_of_erase hs
  obtain ⟨q, hq, e, c⟩ := hc
  obtain rfl := R.part_unique hq (hp₁.trans (Sub.of_join_right hj)) e
  exact ⟨q, hp₁.trans (Sub.of_join_right hj'), rfl, c⟩

end CurAt

end Over

omit [Infinite 𝔸] in
theorem proof_untid_self (t₀ : 𝔸) : untid t₀ t₀ = Thr.main := RA.ifp rfl

omit [Infinite 𝔸] in
theorem proof_untid_of_ne {t₀ t : 𝔸} (h : t ≠ t₀) : untid t₀ t = Sum.inl t := RA.ifn h

omit [Infinite 𝔸] in
theorem proof_untid_inj {t₀ t t' : 𝔸} (h : untid t₀ t = untid t₀ t') : t = t' := by
  unfold untid at h
  by_cases ht : t = t₀ <;> by_cases ht' : t' = t₀
  · rw [ht, ht']
  · rw [RA.ifp ht, RA.ifn ht'] at h; cases h
  · rw [RA.ifn ht, RA.ifp ht'] at h; cases h
  · rw [RA.ifn ht, RA.ifn ht'] at h; exact Sum.inl.inj h

section Inv

open Pool

variable {Fml : Type} [Nominal 𝔸 Fml] {X : Type} [Nominal 𝔸 X]
  {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml} {D : Finset 𝔸}
  {σs : St 𝔸 S X} {σ : Cfg 𝔸 S W Fml X}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_untid_tid (hc : Corr t₀ D σs σ) {i : Thr 𝔸} (hi : i ∈ σs.threads) :
    untid t₀ (tid t₀ i) = i := by
  cases i with
  | inl a =>
    exact proof_untid_of_ne fun e => hc.fresh (e ▸ St.inl_mem_threads.1 hi)
  | inr u => exact proof_untid_self t₀

variable {R : Over M Mem}

theorem RInv.proof_init {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml} {m : Mem}
    {V : RA.View 𝔸} (hs : M.SafeDRev sem Q (fun _ => ∅) D c k)
    (hF : FitsAt sem (Cfg.closed t₀ c k) g (R.erase m, τ)) (hτ : τ.2.2.dom ⊆ D) (ht₀ : t₀ ∈ D)
    (hc : R.CurAt V k.1 m) :
    RInv R sem t₀ g D (St.init (Tree.forget c), Views.init V) m (Cfg.closed t₀ c k) := by
  refine ⟨RelRev.init hs hF hτ ht₀, fun t c' p h => ?_, fun ℓ Rf r h => ?_, fun a Q p h => ?_⟩
  · by_cases ht : t = t₀
    · subst ht
      have h' : some (c, k) = some (c', p) := (FMap.val_single_self _ _).symm.trans h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h')
      rw [proof_untid_self]
      exact hc
    · have h' : (FMap.single t₀ (c, k)).val t = some (c', p) := h
      rw [FMap.val_single_of_ne ht] at h'
      cases h'
  · cases h
  · cases h

theorem RInv.proof_not_fault {c : St 𝔸 S X × Views 𝔸} {m : Mem}
    (hI : RInv R sem t₀ g D c m σ) (hsc : ¬ M.PoolFault c.1 (R.erase m)) :
    ¬ RPoolFault R.MR c m := by
  obtain ⟨σs, 𝒱⟩ := c
  intro hf
  rcases hf.cases R with h | ⟨i, k, v, κ, htr, hf, -⟩
  · exact hsc h
  · obtain ⟨v₁, κ', p, hp, hv, -⟩ := hI.rel.corr.node htr (fun h => nomatch h)
    obtain rfl : v₁ = v := hv
    have hne := ((hI.rel.safe _ _ _ hp).unfold.base k v₁ κ' rfl emp p.1 (join_emp _)).1
    have hcur := hI.cur.thr _ _ _ hp
    rw [proof_untid_tid hI.rel.corr (St.mem_threads.2 ⟨_, htr⟩)] at hcur
    obtain ⟨pR, ⟨q, hq⟩, e, hc⟩ := hcur
    exact R.act_safe k v₁ hc (join_comm hq) (by rw [e]; exact hne) hf

end Inv

end RAV

end SSA
