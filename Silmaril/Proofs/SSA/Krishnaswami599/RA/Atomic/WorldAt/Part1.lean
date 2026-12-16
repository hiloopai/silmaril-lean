module

public import Silmaril.SSA.Krishnaswami599.RA.Atomic.WorldAt.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/WorldAt.lean
   Revision 59941fd89ed929b22063cc40433ed7d1e2c1b3ea. See docs/ssa/guides/ssa-krishnaswami-599.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

private theorem join_xchg {L : Type} [SepAlg L] {a f af b w : L} (h1 : Join a f af)
    (h2 : Join af b w) : ∃ ab, Join a b ab ∧ Join ab f w := by
  obtain ⟨fb, h3, h4⟩ := join_assoc h1 h2
  exact join_assoc' h4 (join_comm h3)

section Tokens

variable {l : 𝔸} {z : APart 𝔸 Fam Fml}

theorem proof_join_hpt_of_not_mem (h : Hist 𝔸) (hl : l ∉ z.1.1.dom) :
    Join z (hpt Fam Fml l h) ((z.1.1.insert l ⟨h⟩, z.1.2), z.2) :=
  ⟨⟨FMap.join_single_of_not_mem hl, join_emp z.1.2⟩, join_emp z.2⟩

theorem proof_join_hpt_erase {h : Hist 𝔸} (e : z.1.1.val l = some ⟨h⟩) :
    Join (((z.1.1.erase l, z.1.2), z.2) : APart 𝔸 Fam Fml) (hpt Fam Fml l h) z :=
  ⟨⟨FMap.join_erase_single e, join_emp z.1.2⟩, join_emp z.2⟩

theorem proof_hpt_sub {h : Hist 𝔸} (hs : Sub (hpt Fam Fml l h) z) : z.1.1.val l = some ⟨h⟩ := by
  obtain ⟨r, ⟨hr, -⟩, -⟩ := hs
  have h1 := hr l
  rw [show (hpt Fam Fml l h).1.1.val l = some ⟨h⟩ from FMap.val_single_self l _] at h1
  cases hrl : r.1.1.val l with
  | none => rw [hrl] at h1; exact h1
  | some x =>
    rw [hrl] at h1
    obtain ⟨c, hc, -⟩ := OJoin.some_some_iff.1 h1
    exact (Excl.not_cjoin hc).elim

theorem proof_hpt_replace {e : APart 𝔸 Fam Fml} {h : Hist 𝔸} (hj : Join e (hpt Fam Fml l h) z)
    (h' : Hist 𝔸) : Join e (hpt Fam Fml l h') ((z.1.1.insert l ⟨h'⟩, z.1.2), z.2) := by
  obtain rfl : e = _ := join_cancel hj (proof_join_hpt_erase (proof_hpt_sub ⟨e, hj⟩))
  refine ⟨⟨FMap.join_iff.2 fun x => ?_, join_emp z.1.2⟩, join_emp z.2⟩
  by_cases hx : x = l
  · subst hx
    show OJoin ((z.1.1.erase x).val x) ((FMap.single x (⟨h'⟩ : Excl (Hist 𝔸))).val x)
      ((z.1.1.insert x ⟨h'⟩).val x)
    rw [FMap.val_erase_self, FMap.val_single_self, FMap.val_insert_self]
    exact OJoin.none_left _
  · show OJoin ((z.1.1.erase l).val x) ((FMap.single l (⟨h'⟩ : Excl (Hist 𝔸))).val x)
      ((z.1.1.insert l ⟨h'⟩).val x)
    rw [FMap.val_erase_of_ne _ hx, FMap.val_single_of_ne hx, FMap.val_insert_of_ne _ hx]
    exact OJoin.none_right _

theorem proof_join_acell_of_not_mem (c : ACell Fam) (hl : l ∉ z.1.2.dom) :
    Join z (acell Fml l c) ((z.1.1, z.1.2.insert l c), z.2) :=
  ⟨⟨join_emp z.1.1, FMap.join_single_of_not_mem hl⟩, join_emp z.2⟩

theorem proof_join_acell_erase {c : ACell Fam} (e : z.1.2.val l = some c) :
    Join (((z.1.1, z.1.2.erase l), z.2) : APart 𝔸 Fam Fml) (acell Fml l c) z :=
  ⟨⟨join_emp z.1.1, FMap.join_erase_single e⟩, join_emp z.2⟩

theorem proof_acell_sub {c : ACell Fam} (hs : Sub (acell Fml l c) z) :
    ∃ cz, z.1.2.val l = some cz ∧ (cz = c ∨ ∃ c₀, Cell.cjoin c₀ c cz) := by
  obtain ⟨r, ⟨-, hr⟩, -⟩ := hs
  have h1 := hr l
  rw [show (acell Fml l c).1.2.val l = some c from FMap.val_single_self l _] at h1
  cases hrl : r.1.2.val l with
  | none => rw [hrl] at h1; exact ⟨c, h1, Or.inl rfl⟩
  | some c₀ =>
    rw [hrl] at h1
    obtain ⟨cz, hc, e⟩ := OJoin.some_some_iff.1 h1
    exact ⟨cz, e, Or.inr ⟨c₀, hc⟩⟩

theorem proof_acell_sub_full {c : ACell Fam} {Q : Fam} {t : ℕ} (hs : Sub (acell Fml l c) z)
    (hz : z.1.2.val l = some (ACell.full Q t)) : c.fam = Q ∧ c.t0 = t := by
  obtain ⟨cz, e, hc⟩ := proof_acell_sub hs
  obtain rfl : ACell.full Q t = cz := Option.some.inj (hz.symm.trans e)
  rcases hc with rfl | ⟨c₀, h1, h2, h3, h4, -⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨h1.symm.trans h3.symm, h2.symm.trans h4.symm⟩

theorem proof_acell_full_sub {Q : Fam} {t : ℕ} (hs : Sub (acell Fml l (ACell.full Q t)) z) :
    z.1.2.val l = some (ACell.full Q t) := by
  obtain ⟨cz, e, hc⟩ := proof_acell_sub hs
  rcases hc with rfl | ⟨c₀, hc⟩
  · exact e
  · exact (ACell.not_cjoin_full hc).elim

end Tokens

variable (semR : RSem 𝔸 (CMem 𝔸 Fam) Fml) (app : Fam → Val 𝔸 → Fml)

variable {semR app}

private theorem world_take {L : Type} [SepAlg L] {p Gx z x G fl rest hp ρ : L}
    (A : Join p Gx z) (B : Join x G Gx) (C : Join fl rest x) (Dj : Join hp ρ fl) :
    ∃ rG pρ E₀, Join rest G rG ∧ Join p ρ pρ ∧ Join pρ rG E₀ ∧ Join E₀ hp z := by
  obtain ⟨ρr, h1, h2⟩ := join_assoc Dj C
  obtain ⟨ρrG, h3, h4⟩ := join_assoc h2 B
  obtain ⟨E₀, h5, h6⟩ := join_assoc' A (join_comm h4)
  obtain ⟨rG, h7, h8⟩ := join_assoc h1 h3
  obtain ⟨pρ, h9, h10⟩ := join_assoc' h5 h8
  exact ⟨rG, pρ, E₀, h7, h9, h10, h6⟩

private theorem world_put {L : Type} [SepAlg L] {rest G rG pQ' p' pρ E₀ hp' z' : L}
    (h7 : Join rest G rG) (hq : Join pQ' p' pρ) (h10 : Join pρ rG E₀) (hz : Join E₀ hp' z') :
    ∃ fl' x' Gx', Join hp' pQ' fl' ∧ Join fl' rest x' ∧ Join x' G Gx' ∧ Join p' Gx' z' := by
  obtain ⟨u, k1, k2⟩ := join_assoc (join_comm hq) h10
  obtain ⟨Gx', k3, k4⟩ := join_assoc k2 hz
  obtain ⟨qr, k5, k6⟩ := join_assoc' k1 h7
  obtain ⟨x', k7, k8⟩ := join_xchg k6 k3
  obtain ⟨fl', k9, k10⟩ := join_xchg k5 k7
  exact ⟨fl', x', Gx', join_comm k9, k10, k8, k4⟩

theorem AtInv.proof_at {x G Gx p z : APart 𝔸 Fam Fml} {l : 𝔸} {c : ACell Fam}
    (hI : AtInv semR app x z.1) (hxG : Join x G Gx) (hj : Join p Gx z)
    (hc : Sub (acell Fml l c) p) :
    ∃ (locs : Finset 𝔸) (part : 𝔸 → APart 𝔸 Fam Fml) (h : Hist 𝔸)
      (ρ rest rG pρ E₀ : APart 𝔸 Fam Fml), l ∈ locs ∧ BigJoin part (locs.erase l) rest ∧
      (∀ l' ∈ locs, l' ≠ l → ∃ (Q : Fam) (h : Hist 𝔸) (ρ : APart 𝔸 Fam Fml),
        AtOk semR app l' Q h ρ (part l') ∧ z.1.2.val l' = some (ACell.full Q h.firstTs)) ∧
      (∀ l' ∉ locs, z.1.2.val l' = none) ∧ AtOk semR app l c.fam h ρ (part l) ∧
      c.t0 = h.firstTs ∧ z.1.2.val l = some (ACell.full c.fam h.firstTs) ∧
      z.1.1.val l = some ⟨h⟩ ∧ Join rest G rG ∧ Join p ρ pρ ∧ Join pρ rG E₀ ∧
      Join E₀ (hpt Fam Fml l h) z := by
  obtain ⟨locs, part, hbig, hok, hnone⟩ := hI
  have hcz : Sub (acell Fml l c) z := Sub.trans hc ⟨Gx, join_comm hj⟩
  have hl : l ∈ locs := by
    by_contra hl
    obtain ⟨cz, e, -⟩ := proof_acell_sub hcz
    rw [hnone l hl] at e
    cases e
  obtain ⟨Q, h, ρ, hOk, hcell⟩ := hok l hl
  obtain ⟨rfl, ht0⟩ := proof_acell_sub_full hcz hcell
  obtain ⟨rest, hrest, C⟩ := hbig.take hl
  obtain ⟨rG, pρ, E₀, h7, h9, h10, hE⟩ := world_take hj hxG C hOk.join
  exact ⟨locs, part, h, ρ, rest, rG, pρ, E₀, hl, hrest, fun l' hl' _ => hok l' hl', hnone, hOk,
    ht0, hcell, proof_hpt_sub ⟨E₀, hE⟩, h7, h9, h10, hE⟩

theorem proof_atInv_update {locs : Finset 𝔸} {part : 𝔸 → APart 𝔸 Fam Fml}
    {rest rG pρ E₀ z G : APart 𝔸 Fam Fml} {l : 𝔸} {Q : Fam} {h : Hist 𝔸} (hl : l ∈ locs)
    (hrest : BigJoin part (locs.erase l) rest)
    (hoth : ∀ l' ∈ locs, l' ≠ l → ∃ (Q : Fam) (h : Hist 𝔸) (ρ : APart 𝔸 Fam Fml),
      AtOk semR app l' Q h ρ (part l') ∧ z.1.2.val l' = some (ACell.full Q h.firstTs))
    (hnone : ∀ l' ∉ locs, z.1.2.val l' = none)
    (hcell : z.1.2.val l = some (ACell.full Q h.firstTs)) (h7 : Join rest G rG)
    (h10 : Join pρ rG E₀) (hE : Join E₀ (hpt Fam Fml l h) z) {h' : Hist 𝔸}
    {pQ' p' : APart 𝔸 Fam Fml} (hq : Join pQ' p' pρ) (hf : h'.firstTs = h.firstTs)
    (hch : h'.Chain) (hlast : pQ' ∈ semR (app Q h'.lastVal) h'.lastVw)
    (hsat : ∀ t e, h'.msg t = some e → Sat semR (app Q e.1))
    (hprec : ∀ u, RPrecise semR (app Q u)) :
    ∃ x' Gx' : APart 𝔸 Fam Fml, Join x' G Gx' ∧
      Join p' Gx' ((z.1.1.insert l ⟨h'⟩, z.1.2), z.2) ∧
      AtInv semR app x' (z.1.1.insert l ⟨h'⟩, z.1.2) := by
  obtain ⟨fl', x', Gx', k1, k2, k3, k4⟩ := world_put h7 hq h10 (proof_hpt_replace hE h')
  refine ⟨x', Gx', k3, k4, locs, Function.update part l fl', BigJoin.replace hl hrest k2,
    fun l' hl' => ?_, hnone⟩
  by_cases e : l' = l
  · subst e
    refine ⟨Q, h', pQ', ⟨?_, hch, hlast, hsat, hprec⟩, ?_⟩
    · rw [Function.update_self]
      exact k1
    · rw [hf]
      exact hcell
  · rw [Function.update_of_ne e]
    exact hoth l' hl' e

theorem proof_actStep_supp {a : (asigV 𝔸).Act} {m m' : Mem 𝔸} {B : Finset 𝔸}
    {b : (asigV 𝔸).Ret a.kind} (h : (mach 𝔸).ActStep a m B b m') :
    supp (𝔸 := 𝔸) (b, m') ⊆ supp a ∪ supp m ∪ B := by
  obtain ⟨O, hstep, hmem, -, -⟩ := h
  have := noInvent a m O hstep _ hmem
  rw [Res.supp_mk] at this
  intro x hx
  by_cases hB : x ∈ B
  · exact Finset.mem_union_right _ hB
  · exact Finset.mem_union_left _ (this (Finset.mem_sdiff.2 ⟨hx, hB⟩))

theorem proof_supp_actV (k : (asig 𝔸).Kind) (a : (asig 𝔸).Arg k) (V : RA.View 𝔸) :
    supp (𝔸 := 𝔸) (⟨k, (a, V)⟩ : (asigV 𝔸).Act) = supp a ∪ supp V :=
  (ActSig.supp_act _).trans (supp_prod a V)

private theorem supp_cmem (zm : CMem 𝔸 Fam) : supp (𝔸 := 𝔸) zm = supp zm.1 ∪ supp zm.2 :=
  supp_prod zm.1 zm.2

private theorem supp_apart (z : APart 𝔸 Fam Fml) :
    supp (𝔸 := 𝔸) z = supp z.1.1 ∪ supp z.1.2 ∪ supp z.2 := by
  rw [show supp (𝔸 := 𝔸) z = supp z.1 ∪ supp z.2 from supp_prod z.1 z.2, supp_cmem]

theorem proof_actStep_names {k : (asig 𝔸).Kind} {a : (asig 𝔸).Arg k} {V V' : RA.View 𝔸}
    {z : APart 𝔸 Fam Fml} {D B : Finset 𝔸} {b : (asig 𝔸).Ret k} {m' : Mem 𝔸}
    (h : (mach 𝔸).ActStep (⟨k, (a, V)⟩ : (asigV 𝔸).Act) z.1.1 B (b, V') m')
    (hz : supp (𝔸 := 𝔸) z ⊆ D) (hV : supp (𝔸 := 𝔸) V ⊆ D) (ha : supp (𝔸 := 𝔸) a ⊆ D) :
    supp (𝔸 := 𝔸) m' ⊆ D ∪ B ∧ supp (𝔸 := 𝔸) V' ⊆ D ∪ B := by
  have h0 : supp (𝔸 := 𝔸) (((b, V'), m') : ((asig 𝔸).Ret k × RA.View 𝔸) × Mem 𝔸) ⊆ D ∪ B := by
    refine (proof_actStep_supp h).trans (Finset.union_subset_union_left (Finset.union_subset ?_ ?_))
    · exact (le_of_eq (proof_supp_actV k a V)).trans (Finset.union_subset ha hV)
    · exact ((Finset.subset_union_left.trans Finset.subset_union_left).trans
        (le_of_eq (supp_apart z).symm)).trans hz
  have e : supp (𝔸 := 𝔸) (((b, V'), m') : ((asig 𝔸).Ret k × RA.View 𝔸) × Mem 𝔸) =
      supp b ∪ supp V' ∪ supp m' := by
    rw [supp_prod, supp_prod]
  rw [e] at h0
  exact ⟨Finset.subset_union_right.trans h0,
    (Finset.subset_union_right.trans Finset.subset_union_left).trans h0⟩

variable {D : Finset 𝔸} {V : RA.View 𝔸} {p x G Gx z : APart 𝔸 Fam Fml}

theorem proof_extra_allocAt {v : Val 𝔸} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml 𝔸}
    (hI : AtInv semR app x z.1) (hxG : Join x G Gx) (hj : Join p Gx z)
    (hz : supp (𝔸 := 𝔸) z ⊆ D) (hV : supp (𝔸 := 𝔸) V ⊆ D) (hv : supp (𝔸 := 𝔸) v ⊆ D)
    (hc : allocAtHolds599 semR app v D V p K) :
    (mach 𝔸).step (⟨.inr .allocAt, (v, V)⟩ : (asigV 𝔸).Act) z.1.1 ≠ none ∧
      ∀ (B : Finset 𝔸) (b : 𝔸) (V' : RA.View 𝔸) (m' : Mem 𝔸),
        (mach 𝔸).ActStep (⟨.inr .allocAt, (v, V)⟩ : (asigV 𝔸).Act) z.1.1 B (b, V') m' →
        Disjoint B D → Goes G z semR app D K b V' m' := by
  obtain ⟨Q, hQD, hprec, pQ, p₀, hjp, hgo⟩ := hc
  refine ⟨by rw [step_allocAt, RAV.step_alloc]; exact Option.some_ne_none _,
    fun B b V' m' hstep hB => ?_⟩
  obtain ⟨hn1, hn2⟩ := proof_actStep_names hstep hz hV hv
  obtain ⟨O, hO, hmemO, hsub, -⟩ := hstep
  rw [step_allocAt] at hO
  obtain ⟨rfl, -, -, -, t, ht, rfl, rfl⟩ := RAV.alloc_mem hO hmemO hsub
  have hbD : b ∉ D := Finset.disjoint_singleton_left.1 hB
  obtain ⟨hpQ, hgo'⟩ := hgo b hbD t ht
  obtain ⟨locs, part, hbig, hok, hnone⟩ := hI
  have hz' := supp_apart z
  have hb1 : b ∉ z.1.1.dom := fun h' => hbD (hz (by
    rw [hz']
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (FMap.dom_subset_supp _ h'))))
  have hb2 : b ∉ z.1.2.dom := fun h' => hbD (hz (by
    rw [hz']
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (FMap.dom_subset_supp _ h'))))
  have hbl : b ∉ locs := fun h' => by
    obtain ⟨Q', h', ρ', -, e⟩ := hok b h'
    exact hb2 (FMap.mem_dom_of_eq_some e)
  have D1 := proof_join_hpt_of_not_mem (Fam := Fam) (Fml := Fml) (z := z)
    (Hist.one t ht (v, V.set b t)) hb1
  have D2 := proof_join_acell_of_not_mem (Fml := Fml)
    (z := ((z.1.1.insert b ⟨Hist.one t ht (v, V.set b t)⟩, z.1.2), z.2)) (ACell.full Q t) hb2
  obtain ⟨Gh, s1, s2⟩ := join_xchg (join_comm hj) D1
  obtain ⟨pa, s3, s4⟩ := join_assoc s2 D2
  obtain ⟨p', s5, s6⟩ := join_assoc hjp s3
  obtain ⟨Gx', s7, s8⟩ := join_assoc' s4 s6
  obtain ⟨fl, s9, s10⟩ := join_assoc s1 s7
  obtain ⟨x', s11, s12⟩ := join_xchg hxG s10
  refine ⟨insert b D, p', x', Gx',
    (z.1.1.insert b ⟨Hist.one t ht (v, V.set b t)⟩, z.1.2.insert b (ACell.full Q t)),
    Finset.subset_insert b D, hgo' p' s5, s12, join_comm s8, rfl, ?_, ?_, ?_⟩
  · refine ⟨insert b locs, Function.update part b fl, BigJoin.put hbl hbig (join_comm s11),
      fun l hl => ?_, fun l hl => ?_⟩
    · by_cases e : l = b
      · subst e
        refine ⟨Q, Hist.one t ht (v, V.set l t), pQ, ⟨?_, Hist.chain_one t ht _, ?_, ?_, hprec⟩, ?_⟩
        · rw [Function.update_self]
          exact s9
        · rw [Hist.lastVal_one, Hist.lastVw_one]
          exact hpQ
        · intro t' e' he'
          have ht' : t' = t := Hist.one_msg_ne ht _ (by rw [he']; exact Option.some_ne_none e')
          subst ht'
          rw [Hist.one_msg_self] at he'
          obtain rfl := Option.some.inj he'
          exact ⟨_, _, hpQ⟩
        · show (z.1.2.insert l (ACell.full Q t)).val l = _
          rw [FMap.val_insert_self, Hist.firstTs_one]
      · obtain ⟨Q', h', ρ', hok', e'⟩ := hok l ((Finset.mem_insert.1 hl).resolve_left e)
        refine ⟨Q', h', ρ', ?_, ?_⟩
        · rw [Function.update_of_ne e]
          exact hok'
        · show (z.1.2.insert b (ACell.full Q t)).val l = _
          rw [FMap.val_insert_of_ne _ e]
          exact e'
    · rw [Finset.mem_insert, not_or] at hl
      show (z.1.2.insert b (ACell.full Q t)).val l = _
      rw [FMap.val_insert_of_ne _ hl.1]
      exact hnone l hl.2
  · have hDb : D ∪ {b} ⊆ insert b D := Finset.union_subset (Finset.subset_insert b D)
      (Finset.singleton_subset_iff.2 (Finset.mem_insert_self b D))
    rw [supp_cmem]
    refine Finset.union_subset (hn1.trans hDb) ((FMap.supp_insert_subset _ _ _).trans
      (Finset.insert_subset_insert b (Finset.union_subset ?_ ?_)))
    · exact ((Finset.subset_union_right.trans Finset.subset_union_left).trans
        (le_of_eq hz'.symm)).trans hz
    · rw [ACell.supp_eq]
      exact hQD
  · exact hn2.trans (Finset.union_subset (Finset.subset_insert b D)
      (Finset.singleton_subset_iff.2 (Finset.mem_insert_self b D)))

theorem proof_extra_cas {a : 𝔸 × Val 𝔸 × Val 𝔸} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml (Val 𝔸 ⊕ PUnit.{1})}
    (hI : AtInv semR app x z.1) (hxG : Join x G Gx) (hj : Join p Gx z)
    (hz : supp (𝔸 := 𝔸) z ⊆ D) (hV : supp (𝔸 := 𝔸) V ⊆ D) (ha : supp (𝔸 := 𝔸) a ⊆ D)
    (hc : casHolds semR app a D V p K) :
    (mach 𝔸).step (⟨.inr .cas, (a, V)⟩ : (asigV 𝔸).Act) z.1.1 ≠ none ∧
      ∀ (B : Finset 𝔸) (b : Val 𝔸 ⊕ PUnit.{1}) (V' : RA.View 𝔸) (m' : Mem 𝔸),
        (mach 𝔸).ActStep (⟨.inr .cas, (a, V)⟩ : (asigV 𝔸).Act) z.1.1 B (b, V') m' →
        Disjoint B D → Goes G z semR app D K b V' m' := by
  obtain ⟨l, w, w'⟩ := a
  obtain ⟨c, p₀, hjp, ht0, hfail, hsucc⟩ := hc
  obtain ⟨locs, part, h, ρ, rest, rG, pρ, E₀, hl, hrest, hoth, hnone, hok, hc0, hcell, hmem, h7,
    h9, h10, hE⟩ := hI.proof_at hxG hj ⟨p₀, hjp⟩
  have hV0 : h.firstTs ≤ V.ts l := hc0 ▸ ht0
  refine ⟨by rw [step_cas, acc_some hmem hV0]; exact Option.some_ne_none _,
    fun B b V' m' hstep _ => ?_⟩
  obtain ⟨hn1, hn2⟩ := proof_actStep_names hstep hz hV ha
  obtain ⟨O, hO, hmemO, hsub, -⟩ := hstep
  obtain ⟨-, rfl, -⟩ := cas_mem hmem hO hmemO hsub
  rw [Finset.union_empty] at hn1 hn2
  have hz1 : supp (𝔸 := 𝔸) z.1.2 ⊆ D :=
    ((Finset.subset_union_right.trans Finset.subset_union_left).trans
      (le_of_eq (supp_apart z).symm)).trans hz
  rcases cas_mem_chain hok.chain hmem hO hmemO hsub with
    ⟨t, e, hr, hne, rfl, rfl, rfl⟩ | ⟨hw, rfl, rfl, rfl⟩
  · exact ⟨D ∪ supp e.1 ∪ supp e.2, p, x, Gx, z.1,
      Finset.subset_union_left.trans Finset.subset_union_left,
      hfail e.1 hne (hok.sat t e hr.1) e.2, hxG, hj, rfl, hI,
      ((Finset.subset_union_left.trans (le_of_eq (supp_prod z.1 z.2).symm)).trans hz).trans
        (Finset.subset_union_left.trans Finset.subset_union_left),
      hn2.trans (Finset.subset_union_left.trans Finset.subset_union_left)⟩
  · have hρ : ρ ∈ semR (app c.fam w) h.lastVw := hw ▸ hok.last
    obtain ⟨pQ', p', hq, hpQ', hK⟩ := hsucc h.lastVw h.lastTs ρ hρ pρ h9
    have hpQ'' : pQ' ∈ semR (app c.fam w') (casVw l V h.last h.lastTs) := hpQ'
    obtain ⟨x', Gx', hx', hp', hI'⟩ := proof_atInv_update hl hrest hoth hnone hcell h7 h10 hE hq
      (h' := h.add (h.lastTs + 1) (Nat.succ_pos _) (w', casVw l V h.last h.lastTs))
      (Hist.firstTs_add _ _ (Nat.lt_succ_self _)) (hok.chain.add_succ _)
      (by rw [Hist.lastVal_add _ _ _ (Nat.lt_succ_self _),
            Hist.lastVw_add _ _ _ (Nat.lt_succ_self _)]
          exact hpQ'')
      (fun t e he => by
        rw [Hist.add_msg] at he
        by_cases et : t = h.lastTs + 1
        · rw [RA.ifp et] at he
          obtain rfl := Option.some.inj he
          exact ⟨_, _, hpQ''⟩
        · rw [RA.ifn et] at he
          exact hok.sat t e he)
      hok.prec
    refine ⟨D ∪ supp ρ ∪ supp h.lastVw, p', x', Gx', (_, z.1.2),
      Finset.subset_union_left.trans Finset.subset_union_left, hK, hx', hp', rfl, hI', ?_,
      hn2.trans (Finset.subset_union_left.trans Finset.subset_union_left)⟩
    rw [supp_cmem]
    exact (Finset.union_subset hn1 hz1).trans
      (Finset.subset_union_left.trans Finset.subset_union_left)

theorem proof_extra_xchg {a : 𝔸 × Val 𝔸} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml (Val 𝔸)}
    (hI : AtInv semR app x z.1) (hxG : Join x G Gx) (hj : Join p Gx z)
    (hz : supp (𝔸 := 𝔸) z ⊆ D) (hV : supp (𝔸 := 𝔸) V ⊆ D) (ha : supp (𝔸 := 𝔸) a ⊆ D)
    (hc : xchgHolds semR app a D V p K) :
    (mach 𝔸).step (⟨.inr .xchg, (a, V)⟩ : (asigV 𝔸).Act) z.1.1 ≠ none ∧
      ∀ (B : Finset 𝔸) (b : Val 𝔸) (V' : RA.View 𝔸) (m' : Mem 𝔸),
        (mach 𝔸).ActStep (⟨.inr .xchg, (a, V)⟩ : (asigV 𝔸).Act) z.1.1 B (b, V') m' →
        Disjoint B D → Goes G z semR app D K b V' m' := by
  obtain ⟨l, w'⟩ := a
  obtain ⟨c, p₀, hjp, ht0, hgo⟩ := hc
  obtain ⟨locs, part, h, ρ, rest, rG, pρ, E₀, hl, hrest, hoth, hnone, hok, hc0, hcell, hmem, h7,
    h9, h10, hE⟩ := hI.proof_at hxG hj ⟨p₀, hjp⟩
  have hV0 : h.firstTs ≤ V.ts l := hc0 ▸ ht0
  refine ⟨by rw [step_xchg, acc_some hmem hV0]; exact Option.some_ne_none _,
    fun B b V' m' hstep _ => ?_⟩
  obtain ⟨hn1, hn2⟩ := proof_actStep_names hstep hz hV ha
  obtain ⟨O, hO, hmemO, hsub, -⟩ := hstep
  obtain ⟨-, rfl, -⟩ := xchg_mem hmem hO hmemO hsub
  rw [Finset.union_empty] at hn1 hn2
  have hz1 : supp (𝔸 := 𝔸) z.1.2 ⊆ D :=
    ((Finset.subset_union_right.trans Finset.subset_union_left).trans
      (le_of_eq (supp_apart z).symm)).trans hz
  obtain ⟨rfl, rfl, rfl⟩ := xchg_mem_chain hok.chain hmem hO hmemO hsub
  obtain ⟨pQ', p', hq, hpQ', hK⟩ := hgo h.lastVw h.lastTs h.lastVal ρ hok.last pρ h9
  have hpQ'' : pQ' ∈ semR (app c.fam w') (casVw l V h.last h.lastTs) := hpQ'
  obtain ⟨x', Gx', hx', hp', hI'⟩ := proof_atInv_update hl hrest hoth hnone hcell h7 h10 hE hq
    (h' := h.add (h.lastTs + 1) (Nat.succ_pos _) (w', casVw l V h.last h.lastTs))
    (Hist.firstTs_add _ _ (Nat.lt_succ_self _)) (hok.chain.add_succ _)
    (by rw [Hist.lastVal_add _ _ _ (Nat.lt_succ_self _),
          Hist.lastVw_add _ _ _ (Nat.lt_succ_self _)]
        exact hpQ'')
    (fun t e he => by
      rw [Hist.add_msg] at he
      by_cases et : t = h.lastTs + 1
      · rw [RA.ifp et] at he
        obtain rfl := Option.some.inj he
        exact ⟨_, _, hpQ''⟩
      · rw [RA.ifn et] at he
        exact hok.sat t e he)
    hok.prec
  refine ⟨D ∪ supp ρ ∪ supp h.lastVw ∪ supp h.lastVal, p', x', Gx', (_, z.1.2),
    (Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left,
    hK, hx', hp', rfl, hI', ?_,
    hn2.trans ((Finset.subset_union_left.trans Finset.subset_union_left).trans
      Finset.subset_union_left)⟩
  rw [supp_cmem]
  exact (Finset.union_subset hn1 hz1).trans
    ((Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left)

theorem proof_extra_unshare {l : 𝔸} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml (Val 𝔸)}
    (hI : AtInv semR app x z.1) (hxG : Join x G Gx) (hj : Join p Gx z)
    (hz : supp (𝔸 := 𝔸) z ⊆ D) (hV : supp (𝔸 := 𝔸) V ⊆ D) (ha : supp (𝔸 := 𝔸) l ⊆ D)
    (hc : unshareHolds semR app l D V p K) :
    (mach 𝔸).step (⟨.inr .unshare, (l, V)⟩ : (asigV 𝔸).Act) z.1.1 ≠ none ∧
      ∀ (B : Finset 𝔸) (b : Val 𝔸) (V' : RA.View 𝔸) (m' : Mem 𝔸),
        (mach 𝔸).ActStep (⟨.inr .unshare, (l, V)⟩ : (asigV 𝔸).Act) z.1.1 B (b, V') m' →
        Disjoint B D → Goes G z semR app D K b V' m' := by
  obtain ⟨Q, t₀, p₀, hjp, ht0, hgo⟩ := hc
  obtain ⟨locs, part, h, ρ, rest, rG, pρ, E₀, hl, hrest, hoth, hnone, hok, hc0, hcell, hmem, h7,
    h9, h10, hE⟩ := hI.proof_at hxG hj ⟨p₀, hjp⟩
  have hc0' : t₀ = h.firstTs := hc0
  subst hc0'
  refine ⟨by rw [step_unshare, acc_some hmem ht0]; exact Option.some_ne_none _,
    fun B b V' m' hstep _ => ?_⟩
  obtain ⟨hn1, hn2⟩ := proof_actStep_names hstep hz hV ha
  obtain ⟨O, hO, hmemO, hsub, -⟩ := hstep
  obtain ⟨-, rfl, -⟩ := unshare_mem hmem hO hmemO hsub
  rw [Finset.union_empty] at hn1 hn2
  have hz1 : supp (𝔸 := 𝔸) z.1.2 ⊆ D :=
    ((Finset.subset_union_right.trans Finset.subset_union_left).trans
      (le_of_eq (supp_apart z).symm)).trans hz
  obtain ⟨rfl, t', ht', hlt, -, rfl, rfl⟩ := unshare_mem_chain hok.chain hmem hO hmemO hsub
  have hz₁ := proof_hpt_replace hE (Hist.one t' ht' (h.lastVal, (V ⊔ h.lastVw).set l t'))
  obtain ⟨p₀ρ, s1, s2⟩ := join_xchg hjp h9
  obtain ⟨a1, s3, s4⟩ := join_xchg s2 h10
  obtain ⟨E₁, s5, s6⟩ := join_xchg s4 hz₁
  obtain rfl : E₁ = _ := join_cancel s6 (proof_join_acell_erase
    (z := ((z.1.1.insert l ⟨Hist.one t' ht' (h.lastVal, (V ⊔ h.lastVw).set l t')⟩, z.1.2), z.2))
    hcell)
  obtain ⟨p', s7, s8⟩ := join_xchg s3 s5
  refine ⟨D ∪ supp ρ ∪ supp h.lastVw ∪ supp h.lastVal, p', rest, rG, (_, z.1.2.erase l),
    (Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left,
    hgo h.lastVw h.lastVal ρ hok.last t' ht' hlt p₀ρ p' s1 s7, h7, s8, rfl,
    ⟨locs.erase l, part, hrest, fun l' hl' => ?_, fun l' hl' => ?_⟩, ?_,
    hn2.trans ((Finset.subset_union_left.trans Finset.subset_union_left).trans
      Finset.subset_union_left)⟩
  · obtain ⟨hne, hl''⟩ := Finset.mem_erase.1 hl'
    obtain ⟨Q', h', ρ', hok', e'⟩ := hoth l' hl'' hne
    exact ⟨Q', h', ρ', hok', by
      show (z.1.2.erase l).val l' = _
      rw [FMap.val_erase_of_ne _ hne]
      exact e'⟩
  · show (z.1.2.erase l).val l' = none
    by_cases e : l' = l
    · rw [e, FMap.val_erase_self]
    · rw [FMap.val_erase_of_ne _ e]
      exact hnone l' fun h' => hl' (Finset.mem_erase.2 ⟨e, h'⟩)
  · rw [supp_cmem]
    exact (Finset.union_subset hn1 ((FMap.supp_erase_subset _ _).trans hz1)).trans
      ((Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left)

variable (semR app) in
theorem proof_atExt_extra : ∀ {k : (asig 𝔸).Kind} {C : XCl 𝔸 (asig 𝔸) (CMem 𝔸 Fam) Fml k}, atFam599 semR app k = some C →
    ∀ {v : (asig 𝔸).Arg k} {D : Finset 𝔸} {V : RA.View 𝔸} {p x G Gx z : Part 𝔸 (CMem 𝔸 Fam) Fml}
      {K : XCont 𝔸 (CMem 𝔸 Fam) Fml ((asig 𝔸).Ret k)},
      AtInv semR app x z.1 → Join x G Gx → Join p Gx z → supp (𝔸 := 𝔸) z ⊆ D → supp (𝔸 := 𝔸) V ⊆ D →
      supp (𝔸 := 𝔸) v ⊆ D → C.holds v D V p K →
      (mach 𝔸).step (⟨k, (v, V)⟩ : ((asig 𝔸).withView 𝔸).Act) ((besideC 𝔸 Fam).mem z.1) ≠ none ∧
        ∀ (B : Finset 𝔸) (b : (asig 𝔸).Ret k) (V' : RA.View 𝔸) (m' : Mem 𝔸),
          (mach 𝔸).ActStep (⟨k, (v, V)⟩ : ((asig 𝔸).withView 𝔸).Act) ((besideC 𝔸 Fam).mem z.1) B (b, V') m' →
          Disjoint B D →
          ∃ (D' : Finset 𝔸) (p' x' Gx' : Part 𝔸 (CMem 𝔸 Fam) Fml) (zm' : (CMem 𝔸 Fam)), D ⊆ D' ∧ K D' V' b p' ∧
            Join x' G Gx' ∧ Join p' Gx' (zm', z.2) ∧ (besideC 𝔸 Fam).mem zm' = m' ∧ AtInv semR app x' zm' ∧
            supp (𝔸 := 𝔸) zm' ⊆ D' ∧ supp (𝔸 := 𝔸) V' ⊆ D' :=
  fun {k C} hk {v D V p x G Gx z K} hI hxG hj hz hV hv hC => by
    rcases k with k | (_ | _ | _ | _)
    · cases hk
    · obtain rfl := Option.some.inj hk
      exact proof_extra_allocAt hI hxG hj hz hV hv hC
    · obtain rfl := Option.some.inj hk
      exact proof_extra_cas hI hxG hj hz hV hv hC
    · obtain rfl := Option.some.inj hk
      exact proof_extra_xchg hI hxG hj hz hV hv hC
    · obtain rfl := Option.some.inj hk
      exact proof_extra_unshare hI hxG hj hz hV hv hC

end Atomic

end RAV

end SSA
