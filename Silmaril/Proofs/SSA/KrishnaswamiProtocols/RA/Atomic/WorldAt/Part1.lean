module

public import Silmaril.SSA.Krishnaswami599.RA.Atomic.WorldAt.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.WorldStep.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.Clauses.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/WorldAt.lean
   Revision 1e57f9a6d08ccf249e943f48566cb0243248574f. See docs/ssa/ssa-v2/krishnaswami-protocols.md. -/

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

variable (semR : RSem 𝔸 (CMem 𝔸 Fam) Fml) (app : Fam → Val 𝔸 → Fml)

variable {semR app}

private theorem supp_cmem (zm : CMem 𝔸 Fam) : supp (𝔸 := 𝔸) zm = supp zm.1 ∪ supp zm.2 :=
  supp_prod zm.1 zm.2

private theorem supp_apart (z : APart 𝔸 Fam Fml) :
    supp (𝔸 := 𝔸) z = supp z.1.1 ∪ supp z.1.2 ∪ supp z.2 := by
  rw [show supp (𝔸 := 𝔸) z = supp z.1 ∪ supp z.2 from supp_prod z.1 z.2, supp_cmem]

variable {D : Finset 𝔸} {V : RA.View 𝔸} {p x G Gx z : APart 𝔸 Fam Fml}

theorem Protocols.proof_extra_allocAt {v : Val 𝔸} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml 𝔸}
    (hI : AtInv semR app x z.1) (hxG : Join x G Gx) (hj : Join p Gx z)
    (hz : supp (𝔸 := 𝔸) z ⊆ D) (hV : supp (𝔸 := 𝔸) V ⊆ D) (hv : supp (𝔸 := 𝔸) v ⊆ D)
    (hc : Protocols.allocAtHolds semR app v D V p K) :
    (mach 𝔸).step (⟨.inr .allocAt, (v, V)⟩ : (asigV 𝔸).Act) z.1.1 ≠ none ∧
      ∀ (B : Finset 𝔸) (b : 𝔸) (V' : RA.View 𝔸) (m' : Mem 𝔸),
        (mach 𝔸).ActStep (⟨.inr .allocAt, (v, V)⟩ : (asigV 𝔸).Act) z.1.1 B (b, V') m' →
        Disjoint B D → Goes G z semR app D K b V' m' := by
  refine ⟨by rw [step_allocAt, RAV.step_alloc]; exact Option.some_ne_none _,
    fun B b V' m' hstep hB => ?_⟩
  obtain ⟨hn1, hn2⟩ := actStep_names hstep hz hV hv
  obtain ⟨O, hO, hmemO, hsub, -⟩ := hstep
  rw [step_allocAt] at hO
  obtain ⟨rfl, -, -, -, t, ht, rfl, rfl⟩ := RAV.alloc_mem hO hmemO hsub
  have hbD : b ∉ D := Finset.disjoint_singleton_left.1 hB
  obtain ⟨Q, hprec, pQ, p₀, hjp, hpQ, hgo'⟩ := hc b hbD t ht
  have hDQ : D ⊆ insert b (D ∪ supp Q) :=
    Finset.subset_union_left.trans (Finset.subset_insert b _)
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
  have D1 := join_hpt_of_not_mem (Fam := Fam) (Fml := Fml) (z := z)
    (Hist.one t ht (v, V.set b t)) hb1
  have D2 := join_acell_of_not_mem (Fml := Fml)
    (z := ((z.1.1.insert b ⟨Hist.one t ht (v, V.set b t)⟩, z.1.2), z.2)) (ACell.full Q t) hb2
  obtain ⟨Gh, s1, s2⟩ := join_xchg (join_comm hj) D1
  obtain ⟨pa, s3, s4⟩ := join_assoc s2 D2
  obtain ⟨p', s5, s6⟩ := join_assoc hjp s3
  obtain ⟨Gx', s7, s8⟩ := join_assoc' s4 s6
  obtain ⟨fl, s9, s10⟩ := join_assoc s1 s7
  obtain ⟨x', s11, s12⟩ := join_xchg hxG s10
  refine ⟨insert b (D ∪ supp Q), p', x', Gx',
    (z.1.1.insert b ⟨Hist.one t ht (v, V.set b t)⟩, z.1.2.insert b (ACell.full Q t)),
    hDQ, hgo' p' s5, s12, join_comm s8, rfl, ?_, ?_, ?_⟩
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
  · have hDb : D ∪ {b} ⊆ insert b (D ∪ supp Q) := Finset.union_subset hDQ
      (Finset.singleton_subset_iff.2 (Finset.mem_insert_self b _))
    rw [supp_cmem]
    refine Finset.union_subset (hn1.trans hDb) ((FMap.supp_insert_subset _ _ _).trans
      (Finset.insert_subset_insert b (Finset.union_subset ?_ ?_)))
    · exact (((Finset.subset_union_right.trans Finset.subset_union_left).trans
        (le_of_eq hz'.symm)).trans hz).trans Finset.subset_union_left
    · rw [ACell.supp_eq]
      exact Finset.subset_union_right
  · exact hn2.trans (Finset.union_subset hDQ
      (Finset.singleton_subset_iff.2 (Finset.mem_insert_self b _)))

variable (semR app) in
@[expose]
def Protocols.proof_atExt : WExt (besideC 𝔸 Fam) (Protocols.atFam semR app) where
  Inv := AtInv semR app
  base _ hI hstep := hI.congr (ActStep.ofC hstep).1
  extra := fun {k C} hk {v D V p x G Gx z K} hI hxG hj hz hV hv hC => by
    rcases k with k | (_ | _ | _ | _)
    · cases hk
    · obtain rfl := Option.some.inj hk
      exact Protocols.proof_extra_allocAt hI hxG hj hz hV hv hC
    · obtain rfl := Option.some.inj hk
      exact extra_cas hI hxG hj hz hV hv hC
    · obtain rfl := Option.some.inj hk
      exact extra_xchg hI hxG hj hz hV hv hC
    · obtain rfl := Option.some.inj hk
      exact extra_unshare hI hxG hj hz hV hv hC

end Atomic

end RAV

end SSA
