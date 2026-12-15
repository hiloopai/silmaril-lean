module

public import Silmaril.SSA.Krishnaswami.Ghost.Triples.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ghost/Triples.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

section Sets

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {A W : Type*} [Nominal 𝔸 A] [NomSepAlg 𝔸 W]

theorem Fam.Functional.proof_supp_witness {𝓟 : Fam 𝔸 A W} (hf : 𝓟.Functional) {p : W} {a : A}
    (hp : p ∈ 𝓟.sat a) : supp (𝔸 := 𝔸) a ⊆ supp 𝓟 ∪ supp p := by
  refine supp_subset fun π hπ => ?_
  have h1 : π • p ∈ 𝓟.sat (π • a) :=
    Fam.smul_mem (fun b hb => hπ b (by simp [hb])) hp
  rw [smul_eq_of_fixes_supp (x := p) fun b hb => hπ b (by simp [hb])] at h1
  exact hf (join_comm (join_emp p)) (join_comm (join_emp p)) h1 hp

theorem proof_supports_inhalePost (𝓟 : Fam 𝔸 A W) {F : Set W} {sF : Finset 𝔸}
    (hF : Supports (↑sF : Set 𝔸) F) :
    Supports (↑(supp (𝔸 := 𝔸) 𝓟 ∪ sF) : Set 𝔸) (inhalePost 𝓟 F) := by
  refine supports_set fun π hπ q hq => ?_
  obtain ⟨p, f, hp, hf, hj⟩ := hq
  exact ⟨π • p, π • f, Fam.smul_mem (fun b hb => hπ b (by simp [Finset.mem_coe.1 hb])) hp,
    Supports.smul_mem hF (fun b hb => hπ b (by simp [Finset.mem_coe.1 hb])) hf,
    NomSepAlg.join_smul π hj⟩

theorem proof_inhaleSet_rep (hW1 : NomSepAlg.W1 𝔸 W) {𝓟 : Fam 𝔸 A W} {F : Set W} {sF : Finset 𝔸}
    (hF : Supports (↑sF : Set 𝔸) F) {h g w : W} (hh : h ∈ F) (hj : Join h g w)
    {o : Res 𝔸 (A × W)} (ho : o ∈ inhaleSet 𝓟 w) :
    ∃ B₁ x₁ h' w₁, o = Res.mk B₁ (x₁, w₁) ∧ Disjoint B₁ (supp g) ∧
      Avoids B₁ (inhalePost 𝓟 F) ∧ Join h' g w₁ ∧ (x₁, h') ∈ inhalePost 𝓟 F := by
  have hsupp := inhaleSet_supp ho
  obtain ⟨a, p, wp, hp, hjp, hd, rfl⟩ := ho
  have hw := hW1 _ _ _ hj
  obtain ⟨hp', h1, h2⟩ := join_assoc (join_comm hj) hjp
  have hdisj : Disjoint (supp (𝔸 := 𝔸) (a, p) \ supp 𝓟) (supp 𝓟 ∪ supp w) :=
    Finset.disjoint_union_right.2 ⟨Finset.sdiff_disjoint, hd⟩
  obtain ⟨ρ, hρ, hρd⟩ := exists_fresh_perm _ _ (supp 𝓟 ∪ sF ∪ supp g) hdisj
  have hρw : ρ • w = w := smul_eq_of_fixes_supp fun b hb => hρ b (by simp [hb])
  have hρh : ρ • h = h := smul_eq_of_fixes_supp fun b hb => hρ b (by simp [hw, hb])
  have hρg : ρ • g = g := smul_eq_of_fixes_supp fun b hb => hρ b (by simp [hw, hb])
  have hρo : ρ • Res.mk (supp (𝔸 := 𝔸) (a, p) \ supp 𝓟) (a, wp) = Res.mk _ (a, wp) :=
    smul_eq_of_fixes_supp fun b hb => hρ b (hsupp hb)
  refine ⟨(supp (𝔸 := 𝔸) (a, p) \ supp 𝓟).map ρ.toEmbedding, ρ • a, ρ • hp', ρ • wp,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hρo, Res.smul_mk]
    rfl
  · exact hρd.mono_right (by intro b; simp only [Finset.mem_union]; tauto)
  · exact ⟨_, proof_supports_inhalePost 𝓟 hF, hρd.mono_right Finset.subset_union_left⟩
  · have := NomSepAlg.join_smul ρ h2
    rw [hρg] at this
    exact join_comm this
  · have := NomSepAlg.join_smul ρ h1
    rw [hρh] at this
    exact ⟨ρ • p, h, Fam.smul_mem (fun b hb => hρ b (by simp [hb])) hp, hh, join_comm this⟩

theorem proof_exhaleSet_eq {𝓟 : Fam 𝔸 A W} (hd : 𝓟.Determinate) {w w₀ p : W} {e : A}
    (hj : Join w₀ p w) (hp : p ∈ 𝓟.sat e) (hW1 : NomSepAlg.W1 𝔸 W) :
    exhaleSet 𝓟 w = {Res.mk ∅ (e, w₀)} := by
  have hs : supp (𝔸 := 𝔸) e \ (supp 𝓟 ∪ supp w) = ∅ := by
    rw [Finset.sdiff_eq_empty_iff_subset, hW1 _ _ _ hj]
    exact (hd.functional.proof_supp_witness hp).trans (by intro b; simp only [Finset.mem_union]; tauto)
  ext o
  constructor
  · rintro ⟨a, w', p', hj', hp', rfl⟩
    obtain ⟨rfl, rfl⟩ := hd hj' hj hp' hp
    rw [hs]
    rfl
  · rintro rfl
    exact ⟨e, w₀, p, hj, hp, by rw [hs]⟩

theorem proof_observeSet_eq {𝓟 : Fam 𝔸 A W} (hd : 𝓟.Functional) {w w₀ p : W} {e : A}
    (hj : Join w₀ p w) (hp : p ∈ 𝓟.sat e) (hW1 : NomSepAlg.W1 𝔸 W) :
    observeSet 𝓟 w = {Res.mk ∅ (e, w)} := by
  have hs : supp (𝔸 := 𝔸) e \ (supp 𝓟 ∪ supp w) = ∅ := by
    rw [Finset.sdiff_eq_empty_iff_subset, hW1 _ _ _ hj]
    exact (hd.proof_supp_witness hp).trans (by intro b; simp only [Finset.mem_union]; tauto)
  ext o
  constructor
  · rintro ⟨a, w', p', hj', hp', rfl⟩
    obtain rfl := hd hj' hj hp' hp
    rw [hs]
    rfl
  · rintro rfl
    exact ⟨e, w₀, p, hj, hp, by rw [hs]⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_orFault_singleton {β : Type*} (o : β) : orFault ({o} : Set β) = some {o} := by
  unfold orFault
  simp

theorem proof_newSet_rep {w : W} {o : Res 𝔸 (𝔸 × W)} (ho : o ∈ newSet w) (D : Finset 𝔸) :
    ∃ l : 𝔸, l ∉ D ∧ l ∉ supp w ∧ o = Res.mk {l} (l, w) := by
  have hsupp := newSet_supp ho
  obtain ⟨l, hl, rfl⟩ := ho
  obtain ⟨ρ, hρ, hρd⟩ := exists_fresh_perm {l} (supp w) (D ∪ supp w)
    (Finset.disjoint_singleton_left.2 hl)
  have hρw : ρ • w = w := smul_eq_of_fixes_supp hρ
  have hρo : ρ • Res.mk {l} (l, w) = Res.mk {l} (l, w) :=
    smul_eq_of_fixes_supp fun b hb => hρ b (hsupp hb)
  rw [Finset.map_singleton, Finset.disjoint_singleton_left, Finset.mem_union] at hρd
  refine ⟨ρ l, fun h => hρd (Or.inl h), fun h => hρd (Or.inr h), ?_⟩
  rw [← hρo, Res.smul_mk, Finset.map_singleton]
  show Res.mk {ρ l} (ρ l, ρ • w) = _
  rw [hρw]

theorem proof_newSet_eq {w : W} {l : 𝔸} (hl : l ∉ supp w) :
    newSet (𝔸 := 𝔸) w = {Res.mk {l} (l, w)} := by
  ext o
  constructor
  · rintro ⟨l', hl', rfl⟩
    refine Res.mk_eq_mk.2 ⟨FinPerm.swap l' l, ?_, fun a ha => ?_⟩
    · have hw : FinPerm.swap l' l • w = w := smul_eq_of_fixes_supp fun b hb =>
        FinPerm.swap_apply_of_ne_of_ne (fun h => hl' (h ▸ hb)) (fun h => hl (h ▸ hb))
      show (FinPerm.swap l' l l', FinPerm.swap l' l • w) = (l, w)
      rw [hw, FinPerm.swap_apply_left]
    · rw [supp_prod, supp_name, Finset.mem_union, Finset.mem_singleton] at ha
      simp only [Finset.mem_singleton]
      by_cases h : a = l'
      · subst h
        simp
      · have hal : a ≠ l := fun h' => by
          subst h'
          rcases ha with ha | ha
          · exact h ha
          · exact hl ha
        simp [h, FinPerm.swap_apply_of_ne_of_ne h hal, hal]
  · rintro rfl
    exact ⟨l, hl, rfl⟩

theorem proof_newSet_nonempty (w : W) : (newSet (𝔸 := 𝔸) w).Nonempty := by
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (supp (𝔸 := 𝔸) w)
  exact ⟨_, l, hl, rfl⟩

end Sets

section Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}

theorem proof_triple_exhale (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {𝓟 : Fam 𝔸 (El s) W}
    (hd : 𝓟.Determinate) (e : El s) {F : Set W} {sF : Finset 𝔸}
    (hF : Supports (↑sF : Set 𝔸) F) :
    (M₀.withGhost El).TripleTotal (exhaleT S₀ s 𝓟) (star (𝓟.sat e) F)
      {q | q.2 ∈ F ∧ q.1 = e} := by
  have hQ : Supports (↑(sF ∪ supp e) : Set 𝔸) {q : El s × W | q.2 ∈ F ∧ q.1 = e} := by
    refine supports_set fun π hπ q hq => ⟨Supports.smul_mem hF (fun b hb => hπ b (by
      simp [Finset.mem_coe.1 hb])) hq.1, ?_⟩
    show π • q.1 = e
    rw [hq.2]
    exact smul_eq_of_fixes_supp fun b hb => hπ b (by simp [hb])
  refine Machine.TripleTotal.op fun h hh g w hj => ?_
  obtain ⟨p, f, hp, hf, hjpf⟩ := hh
  obtain ⟨fg, h1, h2⟩ := join_assoc hjpf hj
  have hset := proof_exhaleSet_eq hd (join_comm h2) hp hW1
  refine ⟨{Res.mk ∅ (e, fg)}, ?_, Set.singleton_ne_empty _, ?_⟩
  · show orFault (exhaleSet (A := El s) 𝓟 w) = _
    rw [hset, proof_orFault_singleton]
    rfl
  · rintro o rfl
    exact ⟨∅, e, f, fg, rfl, Finset.disjoint_empty_left _, ⟨_, hQ, Finset.disjoint_empty_left _⟩,
      h1, hf, rfl⟩

theorem proof_triple_observe (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {𝓟 : Fam 𝔸 (El s) W}
    (hd : 𝓟.Functional) (e : El s) {P : Set W} {sP : Finset 𝔸}
    (hP : Supports (↑sP : Set 𝔸) P) (hPe : P ⊆ star (𝓟.sat e) Set.univ) :
    (M₀.withGhost El).TripleTotal (observeT S₀ s 𝓟) P {q | q.2 ∈ P ∧ q.1 = e} := by
  have hQ : Supports (↑(sP ∪ supp e) : Set 𝔸) {q : El s × W | q.2 ∈ P ∧ q.1 = e} := by
    refine supports_set fun π hπ q hq => ⟨Supports.smul_mem hP (fun b hb => hπ b (by
      simp [Finset.mem_coe.1 hb])) hq.1, ?_⟩
    show π • q.1 = e
    rw [hq.2]
    exact smul_eq_of_fixes_supp fun b hb => hπ b (by simp [hb])
  refine Machine.TripleTotal.op fun h hh g w hj => ?_
  obtain ⟨p, f, hp, -, hjpf⟩ := hPe hh
  obtain ⟨fg, h1, h2⟩ := join_assoc hjpf hj
  have hset := proof_observeSet_eq hd (join_comm h2) hp hW1
  refine ⟨{Res.mk ∅ (e, w)}, ?_, Set.singleton_ne_empty _, ?_⟩
  · show orFault (observeSet (A := El s) 𝓟 w) = _
    rw [hset, proof_orFault_singleton]
    rfl
  · rintro o rfl
    exact ⟨∅, e, h, w, rfl, Finset.disjoint_empty_left _, ⟨_, hQ, Finset.disjoint_empty_left _⟩,
      hj, hh, rfl⟩

omit [Infinite 𝔸] in
theorem proof_supports_newPost {P : Set W} {sP : Finset 𝔸} (hP : Supports (↑sP : Set 𝔸) P)
    (D : Finset 𝔸) : Supports (↑(sP ∪ D) : Set 𝔸) {q : 𝔸 × W | q.2 ∈ P ∧ q.1 ∉ D} := by
  refine supports_set fun π hπ q hq => ⟨Supports.smul_mem hP (fun b hb => hπ b (by
    simp [Finset.mem_coe.1 hb])) hq.1, fun hmem => hq.2 ?_⟩
  have h1 : π (π q.1) = π q.1 := hπ _ (by simp [show π q.1 ∈ D from hmem])
  have h2 : π q.1 = q.1 := π.toPerm.injective h1
  rw [← h2]
  exact hmem

theorem proof_triple_new {P : Set W} {sP : Finset 𝔸} (hP : Supports (↑sP : Set 𝔸) P) (D : Finset 𝔸) :
    (M₀.withGhost El).TripleTotal (newT 𝔸 S₀ El W) P {q | q.2 ∈ P ∧ q.1 ∉ D} := by
  have hQ := proof_supports_newPost hP D
  refine Machine.TripleTotal.op fun h hh g w hj => ?_
  refine ⟨newSet w, rfl, (proof_newSet_nonempty w).ne_empty, fun o ho => ?_⟩
  obtain ⟨l, hl, -, rfl⟩ := proof_newSet_rep ho (sP ∪ D ∪ supp g)
  simp only [Finset.mem_union, not_or] at hl
  exact ⟨{l}, l, h, w, rfl, Finset.disjoint_singleton_left.2 hl.2,
    ⟨_, hQ, Finset.disjoint_singleton_left.2 (by simp [hl.1.1, hl.1.2])⟩, hj, hh, hl.1.2⟩

theorem proof_det_exhale (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {𝓟 : Fam 𝔸 (El s) W}
    (hd : 𝓟.Determinate) (e : El s) (F : Set W) :
    (M₀.withGhost El).Det (exhaleT S₀ s 𝓟) (star (𝓟.sat e) F) := by
  rintro h ⟨p, f, hp, hf, hjpf⟩ g w hj
  obtain ⟨fg, h1, h2⟩ := join_assoc hjpf hj
  have hset := proof_exhaleSet_eq hd (join_comm h2) hp hW1
  refine Machine.oneOut_op (o := Res.mk ∅ (e, fg)) ?_
  show orFault (exhaleSet (A := El s) 𝓟 w) = _
  rw [hset, proof_orFault_singleton]
  rfl

theorem proof_ro_observe (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {𝓟 : Fam 𝔸 (El s) W}
    (hd : 𝓟.Functional) (e : El s) {P : Set W} (hPe : P ⊆ star (𝓟.sat e) Set.univ) :
    (M₀.withGhost El).Ro (observeT S₀ s 𝓟) P := by
  intro h hh g w hj
  obtain ⟨p, f, hp, -, hjpf⟩ := hPe hh
  obtain ⟨fg, h1, h2⟩ := join_assoc hjpf hj
  have hset := proof_observeSet_eq hd (join_comm h2) hp hW1
  refine Machine.roOut_op (x := e) ?_
  show orFault (observeSet (A := El s) 𝓟 w) = _
  rw [hset, proof_orFault_singleton]
  rfl

theorem proof_det_new (P : Set W) : (M₀.withGhost El).Det (newT 𝔸 S₀ El W) P := by
  intro h _ g w _
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (supp (𝔸 := 𝔸) w)
  refine Machine.oneOut_op (o := Res.mk {l} (l, w)) ?_
  show some (newSet w) = _
  rw [proof_newSet_eq hl]
  rfl

theorem proof_nb_exhale (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {𝓟 : Fam 𝔸 (El s) W}
    (hd : 𝓟.Determinate) (e : El s) (F : Set W) {D₀ : Finset 𝔸} (hD : supp 𝓟 ⊆ D₀) :
    (M₀.withGhost El).Nb D₀ (exhaleT S₀ s 𝓟) (star (𝓟.sat e) F) := by
  refine Machine.Nb.op ?_
  rintro h ⟨p, f, hp, hf, hjpf⟩ g w hj
  obtain ⟨fg, h1, h2⟩ := join_assoc hjpf hj
  have hset := proof_exhaleSet_eq hd (join_comm h2) hp hW1
  refine ⟨{Res.mk ∅ (e, fg)}, ?_, Set.singleton_ne_empty _, fun B x w' hmem _ => ?_⟩
  · show orFault (exhaleSet (A := El s) 𝓟 w) = _
    rw [hset, proof_orFault_singleton]
    rfl
  · obtain ⟨heq, -⟩ := Res.eq_of_mk_eq_mk_empty (Set.mem_singleton_iff.1 hmem)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    refine ⟨f, h1, ?_⟩
    have he := hd.functional.proof_supp_witness hp
    have hh := hW1 _ _ _ hjpf
    intro b hb
    rw [supp_prod, Finset.mem_union] at hb
    have he' := @he b
    have hD' := @hD b
    simp only [Finset.mem_union, hh] at he' ⊢
    tauto

theorem proof_nb_observe (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {𝓟 : Fam 𝔸 (El s) W}
    (hd : 𝓟.Functional) (e : El s) {P : Set W} (hPe : P ⊆ star (𝓟.sat e) Set.univ)
    {D₀ : Finset 𝔸} (hD : supp 𝓟 ⊆ D₀) :
    (M₀.withGhost El).Nb D₀ (observeT S₀ s 𝓟) P := by
  refine Machine.Nb.op ?_
  intro h hh g w hj
  obtain ⟨p, f, hp, -, hjpf⟩ := hPe hh
  obtain ⟨fg, h1, h2⟩ := join_assoc hjpf hj
  have hset := proof_observeSet_eq hd (join_comm h2) hp hW1
  refine ⟨{Res.mk ∅ (e, w)}, ?_, Set.singleton_ne_empty _, fun B x w' hmem _ => ?_⟩
  · show orFault (observeSet (A := El s) 𝓟 w) = _
    rw [hset, proof_orFault_singleton]
    rfl
  · obtain ⟨heq, -⟩ := Res.eq_of_mk_eq_mk_empty (Set.mem_singleton_iff.1 hmem)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    refine ⟨h, hj, ?_⟩
    have he := hd.proof_supp_witness hp
    have hps : supp (𝔸 := 𝔸) p ⊆ supp h := by
      rw [hW1 _ _ _ hjpf]
      exact Finset.subset_union_left
    intro b hb
    rw [supp_prod, Finset.mem_union] at hb
    have he' := @he b
    have hD' := @hD b
    have hps' := @hps b
    simp only [Finset.mem_union] at he' ⊢
    tauto

theorem proof_nb_new (hW1 : NomSepAlg.W1 𝔸 W) (P : Set W) (D₀ : Finset 𝔸) :
    (M₀.withGhost El).Nb D₀ (newT 𝔸 S₀ El W) P := by
  refine Machine.Nb.op ?_
  intro h hh g w hj
  refine ⟨newSet w, rfl, (proof_newSet_nonempty w).ne_empty, fun B x w' hmem hB => ?_⟩
  obtain ⟨l, hl, -, heq⟩ := proof_newSet_rep hmem (D₀ ∪ supp h ∪ supp g)
  refine Machine.nb_rep hW1 heq hB (Finset.disjoint_singleton_left.2 hl) hj ?_
  intro b hb
  have hb' : b ∈ supp (𝔸 := 𝔸) ((l, h) : 𝔸 × W) := hb
  rw [supp_prod, supp_name, Finset.mem_union, Finset.mem_singleton] at hb'
  simp only [Finset.mem_union, Finset.mem_singleton]
  tauto

end Machine

end SSA
