module

public import Silmaril.SSA.AtomicVisibility.Accounting.Defs
public import Silmaril.Proofs.SSA.AtomicVisibility.Change

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/RA/Atomic/WorldAt.lean`.
Adapt the (RA-K) product constructions from the public 59941fd8 and
1e57f9a6 ports. Keep the *given* decomposition when opening the reserve,
and return the exact joins used to discharge the continuation.
-/

public section

namespace SSA.AtomicVisibility.Proofs

open Nom SepAlg RAV RAV.Atomic
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]
  {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml}
  {r : Reserve 𝔸 Fam Fml}

theorem join_xchg {L : Type} [SepAlg L] {a f af b w : L} (h1 : Join a f af)
    (h2 : Join af b w) : ∃ ab, Join a b ab ∧ Join ab f w := by
  obtain ⟨fb, h3, h4⟩ := join_assoc h1 h2
  exact join_assoc' h4 (join_comm h3)

private theorem supp_cmem (zm : CMem 𝔸 Fam) : supp (𝔸 := 𝔸) zm = supp zm.1 ∪ supp zm.2 :=
  supp_prod zm.1 zm.2

private theorem supp_apart (z : APart 𝔸 Fam Fml) :
    supp (𝔸 := 𝔸) z = supp z.1.1 ∪ supp z.1.2 ∪ supp z.2 := by
  rw [show supp (𝔸 := 𝔸) z = supp z.1 ∪ supp z.2 from supp_prod z.1 z.2, supp_cmem]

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

private theorem extract {x G Gx p z : APart 𝔸 Fam Fml} {l : 𝔸} {c : ACell Fam}
    (hI : r.Valid semR app x z.1) (hxG : Join x G Gx) (hj : Join p Gx z)
    (hc : Sub (acell Fml l c) p) :
    ∃ (h : Hist 𝔸)
      (ρ rest rG pρ E₀ : APart 𝔸 Fam Fml), l ∈ r.locs ∧ BigJoin r.part (r.locs.erase l) rest ∧
      AtOk semR app l c.fam h ρ (r.part l) ∧
      c.t0 = h.firstTs ∧ z.1.2.val l = some (ACell.full c.fam h.firstTs) ∧
      z.1.1.val l = some ⟨h⟩ ∧ Join rest G rG ∧ Join p ρ pρ ∧ Join pρ rG E₀ ∧
      Join E₀ (hpt Fam Fml l h) z := by
  obtain ⟨hbig, hok, hnone⟩ := hI
  have hcz : Sub (acell Fml l c) z := Sub.trans hc ⟨Gx, join_comm hj⟩
  have hl : l ∈ r.locs := by
    by_contra hl
    obtain ⟨cz, e, -⟩ := acell_sub hcz
    rw [hnone l hl] at e
    cases e
  obtain ⟨Q, h, ρ, hOk, hcell⟩ := hok l hl
  obtain ⟨rfl, ht0⟩ := acell_sub_full hcz hcell
  obtain ⟨rest, hrest, C⟩ := hbig.take hl
  obtain ⟨rG, pρ, E₀, h7, h9, h10, hE⟩ := world_take hj hxG C hOk.join
  exact ⟨h, ρ, rest, rG, pρ, E₀, hl, hrest, hOk,
    ht0, hcell, hpt_sub ⟨E₀, hE⟩, h7, h9, h10, hE⟩

variable {D : Finset 𝔸} {V : RA.View 𝔸} {p x G Gx z : APart 𝔸 Fam Fml}

/-- The result of the extension clause, retaining the reserve and the transfer. -/
@[expose] def Next (G z : APart 𝔸 Fam Fml) (semR : RSem 𝔸 (CMem 𝔸 Fam) Fml) (app : Fam → Val 𝔸 → Fml)
    (D : Finset 𝔸) {R : Type} (K : XCont 𝔸 (CMem 𝔸 Fam) Fml R) (b : R) (V' : RA.View 𝔸)
    (m' : Mem 𝔸) (r : Reserve 𝔸 Fam Fml) (p : APart 𝔸 Fam Fml) (V : RA.View 𝔸) : Prop :=
  ∃ (D' : Finset 𝔸) (p' x' Gx' : APart 𝔸 Fam Fml) (zm' : CMem 𝔸 Fam), D ⊆ D' ∧ K D' V' b p' ∧
    Join x' G Gx' ∧ Join p' Gx' (zm', z.2) ∧ zm'.1 = m' ∧ Accounting.Retained D z.1.2 zm'.2 ∧
    (∃ r' : Reserve 𝔸 Fam Fml, ((p' = p ∧ r' = r) ∨ Change r p V r' p' V') ∧
      r'.Valid semR app x' zm') ∧ supp (𝔸 := 𝔸) zm' ⊆ D' ∧ supp (𝔸 := 𝔸) V' ⊆ D'

/-- Both read-modify-write operations append in exactly the same way. -/
private theorem append {l : 𝔸} {c : ACell Fam} {h : Hist 𝔸} {v : Val 𝔸}
    {ρ rest rG pρ E₀ p₀ pQ' p' : APart 𝔸 Fam Fml}
    (hl : l ∈ r.locs) (hrest : BigJoin r.part (r.locs.erase l) rest)
    (hI : r.Valid semR app x z.1)
    (hok : AtOk semR app l c.fam h ρ (r.part l))
    (hcell : z.1.2.val l = some (ACell.full c.fam h.firstTs))
    (h7 : Join rest G rG) (h10 : Join pρ rG E₀) (hE : Join E₀ (hpt Fam Fml l h) z)
    (hjp : Join p₀ (acell Fml l c) p) (h9 : Join p ρ pρ) (hq : Join pQ' p' pρ)
    (hpQ : pQ' ∈ semR (app c.fam v) (casVw l V h.last h.lastTs)) :
    let U := casVw l V h.last h.lastTs
    let zm' := (z.1.1.insert l ⟨h.add (h.lastTs + 1) (Nat.succ_pos _) (v, U)⟩, z.1.2)
    ∃ x' Gx' : APart 𝔸 Fam Fml, Join x' G Gx' ∧ Join p' Gx' (zm', z.2) ∧
      ∃ r', Change r p V r' p' U ∧ r'.Valid semR app x' zm' := by
  let U := casVw l V h.last h.lastTs
  let h' := h.add (h.lastTs + 1) (Nat.succ_pos _) (v, U)
  obtain ⟨fl', x', Gx', k1, k2, k3, k4⟩ := world_put h7 hq h10 (hpt_replace hE h')
  refine ⟨x', Gx', k3, k4, ⟨r.locs, Function.update r.part l fl'⟩,
    .update hl (share_token hjp) hok.join h9 hq k1, BigJoin.replace hl hrest k2, ?_, hI.2.2⟩
  intro l' hl'
  by_cases e : l' = l
  · subst l'
    refine ⟨c.fam, h', pQ', ⟨?_, hok.chain.add_succ _, ?_, ?_, hok.prec⟩, ?_⟩
    · simpa only [Function.update_self] using k1
    · unfold h'
      rw [Hist.lastVal_add _ _ _ (Nat.lt_succ_self _),
        Hist.lastVw_add _ _ _ (Nat.lt_succ_self _)]
      exact hpQ
    · intro t e he
      unfold h' at he
      rw [Hist.add_msg] at he
      by_cases et : t = h.lastTs + 1
      · rw [RA.ifp et] at he
        obtain rfl := Option.some.inj he
        exact ⟨_, _, hpQ⟩
      · rw [RA.ifn et] at he
        exact hok.sat t e he
    · simpa only [h', Hist.firstTs_add _ _ (Nat.lt_succ_self _)] using hcell
  · simpa only [Function.update_of_ne e] using hI.2.1 l' hl'

theorem extra_allocAt {v : Val 𝔸} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml 𝔸}
    (hI : r.Valid semR app x z.1) (hxG : Join x G Gx) (hj : Join p Gx z)
    (hz : supp (𝔸 := 𝔸) z ⊆ D) (hV : supp (𝔸 := 𝔸) V ⊆ D) (hv : supp (𝔸 := 𝔸) v ⊆ D)
    (hc : Protocols.allocAtHolds semR app v D V p K) :
    ∀ (B : Finset 𝔸) (b : 𝔸) (V' : RA.View 𝔸) (m' : Mem 𝔸),
        (Atomic.mach 𝔸).ActStep (⟨.inr .allocAt, (v, V)⟩ : (asigV 𝔸).Act) z.1.1 B (b, V') m' →
        Disjoint B D → Next G z semR app D K b V' m' r p V := by
  intro B b V' m' hstep hB
  obtain ⟨hn1, hn2⟩ := actStep_names hstep hz hV hv
  obtain ⟨O, hO, hmemO, hsub, -⟩ := hstep
  rw [step_allocAt] at hO
  obtain ⟨rfl, -, -, -, t, ht, rfl, rfl⟩ := RAV.alloc_mem hO hmemO hsub
  have hbD : b ∉ D := Finset.disjoint_singleton_left.1 hB
  obtain ⟨Q, hprec, pQ, p₀, hjp, hpQ, hgo'⟩ := hc b hbD t ht
  have hDQ : D ⊆ insert b (D ∪ supp Q) :=
    Finset.subset_union_left.trans (Finset.subset_insert b _)
  obtain ⟨locs, part⟩ := r
  obtain ⟨hbig, hok, hnone⟩ := hI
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
    hDQ, hgo' p' s5, s12, join_comm s8, rfl,
    fun a ha _ => FMap.val_insert_of_ne _ (show a ≠ b from fun eq => hbD (eq ▸ ha)) _, ?_, ?_, ?_⟩
  · refine ⟨⟨insert b locs, Function.update part b fl⟩, .inr (.alloc hbl hjp s5 s9),
      BigJoin.put hbl hbig (join_comm s11),
      fun l hl => ?_, fun l hl => ?_⟩
    · by_cases e : l = b
      · subst e
        refine ⟨Q, Hist.one t ht (v, V.set l t), pQ, ⟨?_, Hist.chain_one t ht _, ?_, ?_, hprec⟩, ?_⟩
        · simp only [Function.update_self]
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
        · simp only [Function.update_of_ne e]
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

theorem extra_cas {a : 𝔸 × Val 𝔸 × Val 𝔸} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml (Val 𝔸 ⊕ PUnit.{1})}
    (hI : r.Valid semR app x z.1) (hxG : Join x G Gx) (hj : Join p Gx z)
    (hz : supp (𝔸 := 𝔸) z ⊆ D) (hV : supp (𝔸 := 𝔸) V ⊆ D) (ha : supp (𝔸 := 𝔸) a ⊆ D)
    (hc : casHolds semR app a D V p K) :
    ∀ (B : Finset 𝔸) (b : Val 𝔸 ⊕ PUnit.{1}) (V' : RA.View 𝔸) (m' : Mem 𝔸),
        (Atomic.mach 𝔸).ActStep (⟨.inr .cas, (a, V)⟩ : (asigV 𝔸).Act) z.1.1 B (b, V') m' →
        Disjoint B D → Next G z semR app D K b V' m' r p V := by
  obtain ⟨l, w, w'⟩ := a
  obtain ⟨c, p₀, hjp, ht0, hfail, hsucc⟩ := hc
  obtain ⟨h, ρ, rest, rG, pρ, E₀, hl, hrest, hok, hc0, hcell, hmem, h7,
    h9, h10, hE⟩ := extract hI hxG hj ⟨p₀, hjp⟩
  intro B b V' m' hstep _
  obtain ⟨hn1, hn2⟩ := actStep_names hstep hz hV ha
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
      hfail e.1 hne (hok.sat t e hr.1) e.2, hxG, hj, rfl, fun _ _ _ => rfl, ⟨r, .inl ⟨rfl, rfl⟩, hI⟩,
      ((Finset.subset_union_left.trans (le_of_eq (supp_prod z.1 z.2).symm)).trans hz).trans
        (Finset.subset_union_left.trans Finset.subset_union_left),
      hn2.trans (Finset.subset_union_left.trans Finset.subset_union_left)⟩
  · have hρ : ρ ∈ semR (app c.fam w) h.lastVw := hw ▸ hok.last
    obtain ⟨pQ', p', hq, hpQ', hK⟩ := hsucc h.lastVw h.lastTs ρ hρ pρ h9
    have hpQ'' : pQ' ∈ semR (app c.fam w') (casVw l V h.last h.lastTs) := hpQ'
    obtain ⟨x', Gx', hx', hp', r', ch, hI'⟩ :=
      append hl hrest hI hok hcell h7 h10 hE hjp h9 hq hpQ''
    refine ⟨D ∪ supp ρ ∪ supp h.lastVw, p', x', Gx', (_, z.1.2),
      Finset.subset_union_left.trans Finset.subset_union_left, hK, hx', hp', rfl, fun _ _ _ => rfl,
      ⟨r', .inr ch, hI'⟩, ?_,
      hn2.trans (Finset.subset_union_left.trans Finset.subset_union_left)⟩
    rw [supp_cmem]
    exact (Finset.union_subset hn1 hz1).trans
      (Finset.subset_union_left.trans Finset.subset_union_left)

theorem extra_xchg {a : 𝔸 × Val 𝔸} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml (Val 𝔸)}
    (hI : r.Valid semR app x z.1) (hxG : Join x G Gx) (hj : Join p Gx z)
    (hz : supp (𝔸 := 𝔸) z ⊆ D) (hV : supp (𝔸 := 𝔸) V ⊆ D) (ha : supp (𝔸 := 𝔸) a ⊆ D)
    (hc : xchgHolds semR app a D V p K) :
    ∀ (B : Finset 𝔸) (b : Val 𝔸) (V' : RA.View 𝔸) (m' : Mem 𝔸),
        (Atomic.mach 𝔸).ActStep (⟨.inr .xchg, (a, V)⟩ : (asigV 𝔸).Act) z.1.1 B (b, V') m' →
        Disjoint B D → Next G z semR app D K b V' m' r p V := by
  obtain ⟨l, w'⟩ := a
  obtain ⟨c, p₀, hjp, ht0, hgo⟩ := hc
  obtain ⟨h, ρ, rest, rG, pρ, E₀, hl, hrest, hok, hc0, hcell, hmem, h7,
    h9, h10, hE⟩ := extract hI hxG hj ⟨p₀, hjp⟩
  intro B b V' m' hstep _
  obtain ⟨hn1, hn2⟩ := actStep_names hstep hz hV ha
  obtain ⟨O, hO, hmemO, hsub, -⟩ := hstep
  obtain ⟨-, rfl, -⟩ := xchg_mem hmem hO hmemO hsub
  rw [Finset.union_empty] at hn1 hn2
  have hz1 : supp (𝔸 := 𝔸) z.1.2 ⊆ D :=
    ((Finset.subset_union_right.trans Finset.subset_union_left).trans
      (le_of_eq (supp_apart z).symm)).trans hz
  obtain ⟨rfl, rfl, rfl⟩ := xchg_mem_chain hok.chain hmem hO hmemO hsub
  obtain ⟨pQ', p', hq, hpQ', hK⟩ := hgo h.lastVw h.lastTs h.lastVal ρ hok.last pρ h9
  have hpQ'' : pQ' ∈ semR (app c.fam w') (casVw l V h.last h.lastTs) := hpQ'
  obtain ⟨x', Gx', hx', hp', r', ch, hI'⟩ :=
    append hl hrest hI hok hcell h7 h10 hE hjp h9 hq hpQ''
  refine ⟨D ∪ supp ρ ∪ supp h.lastVw ∪ supp h.lastVal, p', x', Gx', (_, z.1.2),
    (Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left,
    hK, hx', hp', rfl, fun _ _ _ => rfl, ⟨r', .inr ch, hI'⟩, ?_,
    hn2.trans ((Finset.subset_union_left.trans Finset.subset_union_left).trans
      Finset.subset_union_left)⟩
  rw [supp_cmem]
  exact (Finset.union_subset hn1 hz1).trans
    ((Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left)

theorem extra_unshare {l : 𝔸} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml (Val 𝔸)}
    (hI : r.Valid semR app x z.1) (hxG : Join x G Gx) (hj : Join p Gx z)
    (hz : supp (𝔸 := 𝔸) z ⊆ D) (hV : supp (𝔸 := 𝔸) V ⊆ D) (ha : supp (𝔸 := 𝔸) l ⊆ D)
    (hc : unshareHolds semR app l D V p K) :
    ∀ (B : Finset 𝔸) (b : Val 𝔸) (V' : RA.View 𝔸) (m' : Mem 𝔸),
        (Atomic.mach 𝔸).ActStep (⟨.inr .unshare, (l, V)⟩ : (asigV 𝔸).Act) z.1.1 B (b, V') m' →
        Disjoint B D → Next G z semR app D K b V' m' r p V := by
  obtain ⟨Q, t₀, p₀, hjp, ht0, hgo⟩ := hc
  obtain ⟨h, ρ, rest, rG, pρ, E₀, hl, hrest, hok, hc0, hcell, hmem, h7,
    h9, h10, hE⟩ := extract hI hxG hj ⟨p₀, hjp⟩
  have hc0' : t₀ = h.firstTs := hc0
  subst hc0'
  intro B b V' m' hstep _
  obtain ⟨hn1, hn2⟩ := actStep_names hstep hz hV ha
  obtain ⟨O, hO, hmemO, hsub, -⟩ := hstep
  obtain ⟨-, rfl, -⟩ := unshare_mem hmem hO hmemO hsub
  rw [Finset.union_empty] at hn1 hn2
  have hz1 : supp (𝔸 := 𝔸) z.1.2 ⊆ D :=
    ((Finset.subset_union_right.trans Finset.subset_union_left).trans
      (le_of_eq (supp_apart z).symm)).trans hz
  obtain ⟨rfl, t', ht', hlt, -, rfl, rfl⟩ := unshare_mem_chain hok.chain hmem hO hmemO hsub
  have hz₁ := hpt_replace hE (Hist.one t' ht' (h.lastVal, (V ⊔ h.lastVw).set l t'))
  obtain ⟨p₀ρ, s1, s2⟩ := join_xchg hjp h9
  obtain ⟨a1, s3, s4⟩ := join_xchg s2 h10
  obtain ⟨E₁, s5, s6⟩ := join_xchg s4 hz₁
  obtain rfl : E₁ = _ := join_cancel s6 (join_acell_erase
    (z := ((z.1.1.insert l ⟨Hist.one t' ht' (h.lastVal, (V ⊔ h.lastVw).set l t')⟩, z.1.2), z.2))
    hcell)
  obtain ⟨p', s7, s8⟩ := join_xchg s3 s5
  refine ⟨D ∪ supp ρ ∪ supp h.lastVw ∪ supp h.lastVal, p', rest, rG, (_, z.1.2.erase l),
    (Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left,
    hgo h.lastVw h.lastVal ρ hok.last t' ht' hlt p₀ρ p' s1 s7, h7, s8, rfl,
    fun a _ live => FMap.val_erase_of_ne _ (show a ≠ l from fun eq =>
      live (eq ▸ FMap.val_erase_self _ _)),
    ⟨⟨r.locs.erase l, r.part⟩, .inr (.retire hl hok.join hjp s1 s7
      ((RA.View.le_sup_right V h.lastVw).trans (RA.View.le_set hlt.le))),
      hrest, fun l' hl' => ?_, fun l' hl' => ?_⟩, ?_,
    hn2.trans ((Finset.subset_union_left.trans Finset.subset_union_left).trans
      Finset.subset_union_left)⟩
  · obtain ⟨hne, hl''⟩ := Finset.mem_erase.1 hl'
    obtain ⟨Q', h', ρ', hok', e'⟩ := hI.2.1 l' hl''
    exact ⟨Q', h', ρ', hok', by
      show (z.1.2.erase l).val l' = _
      rw [FMap.val_erase_of_ne _ hne]
      exact e'⟩
  · show (z.1.2.erase l).val l' = none
    by_cases e : l' = l
    · rw [e, FMap.val_erase_self]
    · rw [FMap.val_erase_of_ne _ e]
      exact hI.2.2 l' fun h' => hl' (Finset.mem_erase.2 ⟨e, h'⟩)
  · rw [supp_cmem]
    exact (Finset.union_subset hn1 ((FMap.supp_erase_subset _ _).trans hz1)).trans
      ((Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left)

theorem extra {k : (Atomic.asig 𝔸).Kind} {C : XCl 𝔸 (Atomic.asig 𝔸) (CMem 𝔸 Fam) Fml k}
    {v : (Atomic.asig 𝔸).Arg k} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml ((Atomic.asig 𝔸).Ret k)}
    (hk : Protocols.atFam semR app k = some C)
    (hI : r.Valid semR app x z.1) (hxG : Join x G Gx) (hj : Join p Gx z)
    (hz : supp (𝔸 := 𝔸) z ⊆ D) (hV : supp (𝔸 := 𝔸) V ⊆ D) (hv : supp (𝔸 := 𝔸) v ⊆ D)
    (hC : C.holds v D V p K) :
    ∀ B b V' m', (Atomic.mach 𝔸).ActStep ⟨k, (v, V)⟩ z.1.1 B (b, V') m' →
      Disjoint B D → Next G z semR app D K b V' m' r p V := by
  rcases k with k | (_ | _ | _ | _)
  · cases hk
  · obtain rfl := Option.some.inj hk
    exact extra_allocAt hI hxG hj hz hV hv hC
  · obtain rfl := Option.some.inj hk
    exact extra_cas hI hxG hj hz hV hv hC
  · obtain rfl := Option.some.inj hk
    exact extra_xchg hI hxG hj hz hV hv hC
  · obtain rfl := Option.some.inj hk
    exact extra_unshare hI hxG hj hz hV hv hC

end SSA.AtomicVisibility.Proofs
