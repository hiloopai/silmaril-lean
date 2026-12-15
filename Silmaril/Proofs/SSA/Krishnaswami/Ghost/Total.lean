module

public import Silmaril.SSA.Krishnaswami.Ghost.Total.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ghost/Total.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

universe u

section Exchange

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸]

theorem Nom.proof_exists_exchange (C D : Finset 𝔸) :
    ∃ (π : FinPerm 𝔸) (C' : Finset 𝔸), Disjoint C' (D ∪ C) ∧ (∀ a ∈ C, π a ∈ C') ∧
      (∀ a ∈ C', π a ∈ C) ∧ ∀ a, a ∉ C → a ∉ C' → π a = a := by
  induction C using Finset.induction_on generalizing D with
  | empty => exact ⟨1, ∅, by simp, by simp, by simp, fun a _ _ => rfl⟩
  | @insert c C hc ih =>
    obtain ⟨π, C', hd, h1, h2, h3⟩ := ih (D ∪ {c})
    obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (D ∪ insert c C ∪ C')
    simp only [Finset.mem_union, Finset.mem_insert, not_or] at hb
    obtain ⟨⟨hbD, hbc, hbC⟩, hbC'⟩ := hb
    have hcC' : c ∉ C' := fun h => Finset.disjoint_left.1 hd h (by simp)
    have hπc : π c = c := h3 c hc hcC'
    have hπb : π b = b := h3 b hbC hbC'
    refine ⟨FinPerm.swap c b * π, insert b C', ?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro a ha haD
      rw [Finset.mem_insert] at ha
      rcases ha with rfl | ha
      · simp only [Finset.mem_union, Finset.mem_insert] at haD
        tauto
      · have := Finset.disjoint_left.1 hd ha
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at haD this
        tauto
    · intro a ha
      rw [Finset.mem_insert] at ha
      rw [FinPerm.mul_apply]
      rcases ha with rfl | ha
      · rw [hπc, FinPerm.swap_apply_left]
        exact Finset.mem_insert_self _ _
      · have hm := h1 a ha
        rw [FinPerm.swap_apply_of_ne_of_ne (fun h => hcC' (by rw [← h]; exact hm))
          (fun h => hbC' (by rw [← h]; exact hm))]
        exact Finset.mem_insert_of_mem hm
    · intro a ha
      rw [Finset.mem_insert] at ha
      rw [FinPerm.mul_apply]
      rcases ha with rfl | ha
      · rw [hπb, FinPerm.swap_apply_right]
        exact Finset.mem_insert_self _ _
      · have hm := h2 a ha
        rw [FinPerm.swap_apply_of_ne_of_ne (fun h => hc (by rw [← h]; exact hm))
          (fun h => hbC (by rw [← h]; exact hm))]
        exact Finset.mem_insert_of_mem hm
    · intro a ha ha'
      rw [Finset.mem_insert, not_or] at ha ha'
      rw [FinPerm.mul_apply, h3 a ha.2 ha'.2, FinPerm.swap_apply_of_ne_of_ne ha.1 ha'.1]

end Exchange

section Inhale

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {A W : Type*} [Nominal 𝔸 A] [NomSepAlg 𝔸 W]

theorem proof_inhaleSet_nonempty (hW2 : NomSepAlg.W2 𝔸 W) (𝓟 : Fam 𝔸 A W) {w p : W} {a : A}
    (hp : p ∈ 𝓟.sat a) (hc : ∃ wp, Join w p wp) : (inhaleSet 𝓟 w).Nonempty := by
  obtain ⟨π, C', hd, h1, h2, h3⟩ := proof_exists_exchange
    ((supp (𝔸 := 𝔸) (a, p) \ supp 𝓟) ∩ supp w) (supp (𝔸 := 𝔸) (a, p) ∪ supp w ∪ supp 𝓟)
  have hC' : ∀ b ∈ C', b ∉ supp (𝔸 := 𝔸) (a, p) ∧ b ∉ supp w ∧ b ∉ supp 𝓟 := fun b hb => by
    have := Finset.disjoint_left.1 hd hb
    simp only [Finset.mem_union, not_or] at this
    tauto
  have hfix : ∀ b ∈ supp (𝔸 := 𝔸) 𝓟, π b = b := fun b hb =>
    h3 b (fun h => (Finset.mem_sdiff.1 (Finset.mem_inter.1 h).1).2 hb) fun h => (hC' b h).2.2 hb
  obtain ⟨wp, hj⟩ := hW2 p w π _ C' hc
    (by
      rw [Finset.disjoint_left]
      intro b hb hmem
      have := hC' b hb
      rw [supp_prod] at this
      simp only [Finset.mem_union, not_or] at this hmem
      tauto) h1 h2 h3
  refine ⟨_, π • a, π • p, wp, Fam.smul_mem hfix hp, hj, ?_, rfl⟩
  rw [Finset.disjoint_left]
  intro b hb hbw
  rw [Finset.mem_sdiff] at hb
  have hb1 : π⁻¹ b ∈ supp (𝔸 := 𝔸) (a, p) := by
    have h : b ∈ supp (𝔸 := 𝔸) (π • ((a, p) : A × W)) := hb.1
    exact mem_supp_smul.1 h
  have hπ : π (π⁻¹ b) = b := FinPerm.apply_inv_self π b
  by_cases hC : π⁻¹ b ∈ (supp (𝔸 := 𝔸) (a, p) \ supp 𝓟) ∩ supp w
  · have := h1 _ hC
    rw [hπ] at this
    exact (hC' b this).2.1 hbw
  · by_cases hC2 : π⁻¹ b ∈ C'
    · exact (hC' _ hC2).1 hb1
    · have he := h3 _ hC hC2
      rw [hπ] at he
      have he' : π⁻¹ b = b := he.symm
      rw [he'] at hC hb1
      exact hC (Finset.mem_inter.2 ⟨Finset.mem_sdiff.2 ⟨hb1, hb.2⟩, hbw⟩)

end Inhale

section Ghost

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}

theorem proof_not_blocked_inhale (hW2 : NomSepAlg.W2 𝔸 W) {s : Srt} (𝓟 : Fam 𝔸 (El s) W) {w p : W}
    {a : El s} (hp : p ∈ 𝓟.sat a) (hc : ∃ wp, Join w p wp) :
    ¬ (M₀.withGhost El).Blocked (inhaleT S₀ s 𝓟) w := by
  intro hb
  have h := Machine.blocked_op_iff.1 hb
  have h' : some (inhaleSet (A := El s) 𝓟 w) = some ∅ := h
  exact (proof_inhaleSet_nonempty hW2 𝓟 hp hc).ne_empty (Option.some.inj h')

theorem proof_exits_exhale (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {𝓟 : Fam 𝔸 (El s) W}
    (hd : 𝓟.Determinate) {w w₀ p : W} {e : El s} (hj : Join w₀ p w) (hp : p ∈ 𝓟.sat e)
    {B : Finset 𝔸} {z : El s} {w' : W}
    (hex : (M₀.withGhost El).Exits (exhaleT S₀ s 𝓟) w B z w') : z = e ∧ w' = w₀ := by
  obtain ⟨O, hstep, hmem, -⟩ := Machine.exits_op_iff.1 hex
  have hset := exhaleSet_eq hd hj hp hW1
  have h' : orFault (exhaleSet (A := El s) 𝓟 w) = some O := hstep
  rw [hset, orFault_singleton] at h'
  obtain rfl := Option.some.inj h'
  obtain ⟨heq, -⟩ := Res.eq_of_mk_eq_mk_empty (Set.mem_singleton_iff.1 hmem)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  exact ⟨rfl, rfl⟩

theorem proof_exits_new {w w' : W} {B : Finset 𝔸} {l : 𝔸}
    (hex : (M₀.withGhost El).Exits (newT 𝔸 S₀ El W) w B l w') :
    w' = w ∧ l ∈ B ∧ Disjoint B (supp w) := by
  obtain ⟨O, hstep, hmem, -, -, hBw⟩ := Machine.exits_op_iff.1 hex
  have h' : some (newSet (𝔸 := 𝔸) w) = some O := hstep
  obtain rfl := Option.some.inj h'
  obtain ⟨l₀, hl₀, heq⟩ := hmem
  obtain ⟨π, hπ, hfix, -, hiff⟩ := Res.exists_perm_of_mk_eq heq (supp w) hBw
    (Finset.disjoint_singleton_left.2 hl₀)
  have e1 : π • l = l₀ := congrArg Prod.fst hπ
  have e2 : π • w' = w := congrArg Prod.snd hπ
  have hw : π • w = w := smul_eq_of_fixes_supp hfix
  have hww : w' = w := by
    have : π • w' = π • w := by rw [e2, hw]
    exact MulAction.injective π this
  refine ⟨hww, ?_, hBw⟩
  have hl : l ∈ supp (𝔸 := 𝔸) ((l, w') : 𝔸 × W) := by
    rw [supp_prod, supp_name]
    simp
  refine (hiff l hl).2 ?_
  rw [Finset.mem_singleton]
  exact e1

end Ghost

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

theorem proof_total_bind_at (hE : M.Equivariant) {c : Tree S.R X}
    {d : X → Tree S.R Y} {P : Set W} {Q : Set (X × W)} {s sQ : Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) c) (hQ : Supports (↑sQ : Set 𝔸) Q) (hc : M.Triple c P Q)
    {h g w : W} (hh : h ∈ P) (hj : SepAlg.Join h g w)
    (hct : ¬ M.Diverges c w ∧ ¬ M.Blocked c w) (D : Finset 𝔸)
    (hd : ∀ B x w' h₁, M.Exits c w B x w' → Disjoint B D → SepAlg.Join h₁ g w' → (x, h₁) ∈ Q →
      ¬ M.Diverges (d x) w' ∧ ¬ M.Blocked (d x) w') :
    ¬ M.Diverges (Tree.bind c d) w ∧ ¬ M.Blocked (Tree.bind c d) w := by
  constructor
  · intro hdiv
    rcases Diverges.of_bind hE hs hdiv (supp g ∪ sQ ∪ D) with h1 | ⟨B₁, x, w', hex, hdis, hd'⟩
    · exact hct.1 h1
    · obtain ⟨h₁, hj₁, hm⟩ :=
        hc.exits hQ hh hj hex (hdis.mono_right Finset.subset_union_left)
      exact (hd B₁ x w' h₁ hex (hdis.mono_right Finset.subset_union_right) hj₁ hm).1 hd'
  · intro hb
    rcases Halts.of_bind hE hE.block hs hb (supp g ∪ sQ ∪ D) with
      h1 | ⟨B₁, x, w', hex, hdis, hb'⟩
    · exact hct.2 h1
    · obtain ⟨h₁, hj₁, hm⟩ :=
        hc.exits hQ hh hj hex (hdis.mono_right Finset.subset_union_left)
      exact (hd B₁ x w' h₁ hex (hdis.mono_right Finset.subset_union_right) hj₁ hm).2 hb'

end Machine

end SSA
