module

public import Silmaril.SSA.Krishnaswami.Run.ComposeEnd.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Triple.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

theorem Triple.proof_exits {c : Tree S.R X} {P : Set W} {Q : Set (X × W)} (hT : M.Triple c P Q)
    {sQ : Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) Q) {h g w w' : W} (hh : h ∈ P)
    (hj : SepAlg.Join h g w) {B : Finset 𝔸} {x : X} (hex : M.Exits c w B x w')
    (hB : Disjoint B (supp g ∪ sQ)) : ∃ h₁, SepAlg.Join h₁ g w' ∧ (x, h₁) ∈ Q := by
  obtain ⟨B', x', h', w₁, heq, hB'g, ⟨s', hs', hB's'⟩, hj', hmem⟩ := (hT h hh g w hj).2 B x w' hex
  have hsup : Supports (↑(sQ ∩ s') : Set 𝔸) Q := Supports.inter hQ hs'
  obtain ⟨π, hπ, hfix, -, -⟩ := Res.exists_perm_of_mk_eq heq.symm (supp g ∪ (sQ ∩ s'))
    (Finset.disjoint_union_right.2 ⟨hB'g, hB's'.mono_right Finset.inter_subset_right⟩)
    (hB.mono_right (Finset.union_subset_union_right Finset.inter_subset_left))
  have hπg : π • g = g := smul_eq_of_fixes_supp fun a ha => hfix a (Finset.mem_union_left _ ha)
  have hπQ : π • Q = Q := hsup π fun a ha =>
    hfix a (Finset.mem_union_right _ (Finset.mem_coe.1 ha))
  have e1 : π • x' = x := congrArg Prod.fst hπ
  have e2 : π • w₁ = w' := congrArg Prod.snd hπ
  refine ⟨π • h', ?_, ?_⟩
  · have := NomSepAlg.join_smul π hj'
    rwa [hπg, e2] at this
  · have := Set.smul_mem_smul_set (a := π) hmem
    rw [hπQ] at this
    rwa [Prod.smul_mk, e1] at this

theorem Triple.proof_ret {x : X} {P : Set W} {Q : Set (X × W)} {sQ : Finset 𝔸}
    (hQ : Supports (↑sQ : Set 𝔸) Q) (hP : ∀ h ∈ P, (x, h) ∈ Q) :
    M.Triple (Tree.ret x) P Q := fun h hh g w hj =>
  ⟨M.not_faults_ret, fun B y w' hex => by
    obtain ⟨rfl, rfl, rfl⟩ := M.exits_ret_iff.1 hex
    exact ⟨∅, y, h, w', rfl, Finset.disjoint_empty_left _,
      ⟨sQ, hQ, Finset.disjoint_empty_left _⟩, hj, hP h hh⟩⟩

theorem Triple.proof_bind (hE : M.Equivariant) {c : Tree S.R X}
    {d : X → Tree S.R Y} {P : Set W} {Q : Set (X × W)} {Q' : Set (Y × W)} {s sQ sQ' : Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) c) (hQ : Supports (↑sQ : Set 𝔸) Q)
    (hQ' : Supports (↑sQ' : Set 𝔸) Q') (hc : M.Triple c P Q)
    (hd : ∀ x, M.Triple (d x) {h | (x, h) ∈ Q} Q') : M.Triple (Tree.bind c d) P Q' := by
  intro h hh g w hj
  constructor
  · intro hf
    rcases Halts.of_bind hE hE.fault hs hf (supp g ∪ sQ) with h1 | ⟨B₁, x, w', hex, hdis, hf'⟩
    · exact (hc h hh g w hj).1 h1
    · obtain ⟨h₁, hj₁, hm⟩ := hc.proof_exits hQ hh hj hex hdis
      exact (hd x h₁ hm g w' hj₁).1 hf'
  · intro B y w'' hex
    obtain ⟨B₁, x, w', B₂, y₁, w₁, h1, h2, hdis, heq⟩ :=
      hex.of_bind hE hs (supp g ∪ sQ ∪ sQ')
    have hB₁ : Disjoint B₁ (supp g ∪ sQ ∪ sQ') := hdis.mono_left Finset.subset_union_left
    obtain ⟨h₁, hj₁, hm⟩ := hc.proof_exits hQ hh hj h1 (hB₁.mono_right Finset.subset_union_left)
    obtain ⟨B₂', y₂, h₂, w₂, heq₂, hB₂g, ⟨s₂, hs₂, hB₂s⟩, hj₂, hm₂⟩ :=
      (hd x h₁ hm g w' hj₁).2 B₂ y₁ w₁ h2
    refine ⟨B₁ ∪ B₂', y₂, h₂, w₂, ?_, ?_, ⟨sQ' ∩ s₂, Supports.inter hQ' hs₂, ?_⟩, hj₂, hm₂⟩
    · rw [heq, ← Res.nu_mk, heq₂, Res.nu_mk]
    · exact Finset.disjoint_union_left.2
        ⟨hB₁.mono_right (Finset.subset_union_left.trans Finset.subset_union_left), hB₂g⟩
    · exact Finset.disjoint_union_left.2
        ⟨hB₁.mono_right (Finset.inter_subset_left.trans Finset.subset_union_right),
          hB₂s.mono_right Finset.inter_subset_right⟩

theorem TripleTotal.proof_bind (hE : M.Equivariant) {c : Tree S.R X}
    {d : X → Tree S.R Y} {P : Set W} {Q : Set (X × W)} {Q' : Set (Y × W)} {s sQ sQ' : Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) c) (hQ : Supports (↑sQ : Set 𝔸) Q)
    (hQ' : Supports (↑sQ' : Set 𝔸) Q') (hc : M.TripleTotal c P Q)
    (hd : ∀ x, M.TripleTotal (d x) {h | (x, h) ∈ Q} Q') :
    M.TripleTotal (Tree.bind c d) P Q' := by
  refine ⟨Triple.proof_bind hE hs hQ hQ' hc.1 fun x => (hd x).1, fun h hh g w hj => ⟨?_, ?_⟩⟩
  · intro hdiv
    rcases Diverges.of_bind hE hs hdiv (supp g ∪ sQ) with h1 | ⟨B₁, x, w', hex, hdis, hd'⟩
    · exact (hc.2 h hh g w hj).1 h1
    · obtain ⟨h₁, hj₁, hm⟩ := hc.1.proof_exits hQ hh hj hex hdis
      exact ((hd x).2 h₁ hm g w' hj₁).1 hd'
  · intro hb
    rcases Halts.of_bind hE hE.block hs hb (supp g ∪ sQ) with h1 | ⟨B₁, x, w', hex, hdis, hb'⟩
    · exact (hc.2 h hh g w hj).2 h1
    · obtain ⟨h₁, hj₁, hm⟩ := hc.1.proof_exits hQ hh hj hex hdis
      exact ((hd x).2 h₁ hm g w' hj₁).2 hb'

end Machine

end SSA
