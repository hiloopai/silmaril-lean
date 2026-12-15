module

public import Silmaril.SSA.Krishnaswami.Run.Triple.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Transport.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom

theorem FunSupports.proof_apply {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {X Y : Type*} [Nominal 𝔸 X]
    [MulAction (FinPerm 𝔸) Y] {s : Finset 𝔸} {d : X → Y} (hd : FunSupports (↑s : Set 𝔸) d)
    (x : X) : Supports (↑(s ∪ supp x) : Set 𝔸) (d x) := by
  intro π hπ
  rw [hd π (fun a ha => hπ a (by simp [Finset.mem_coe.1 ha])),
    smul_eq_of_fixes_supp fun a ha => hπ a (by simp [ha])]

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

theorem Halts.proof_smul (hM : M.Equivariant) {P : S.Act → W → Prop}
    (hP : ∀ (π : FinPerm 𝔸) a w, P a w → P (π • a) (π • w)) {c : Tree S.R X} {w : W}
    (h : M.Halts P c w) (π : FinPerm 𝔸) : M.Halts P (π • c) (π • w) := by
  obtain ⟨c', w', a, κ, hr, rfl, hPa⟩ := h
  exact ⟨_, _, π • a, _, hr.smul hM π, Tree.smul_node π a κ, hP π a w' hPa⟩

theorem Halts.proof_transport (hE : M.Equivariant) {P : S.Act → W → Prop}
    (hP : ∀ (π : FinPerm 𝔸) a w, P a w → P (π • a) (π • w)) {sd : Finset 𝔸}
    {d : X → Tree S.R Y} (hd : FunSupports (↑sd : Set 𝔸) d) {B B' : Finset 𝔸} {x x' : X}
    {w w' : W} (heq : Res.mk B (x, w) = Res.mk B' (x', w')) (hB : Disjoint B sd)
    (hB' : Disjoint B' sd) (h : M.Halts P (d x) w) : M.Halts P (d x') w' := by
  obtain ⟨π, hπ, hfix, -, -⟩ := Res.exists_perm_of_mk_eq heq sd hB hB'
  have e1 : π • x = x' := congrArg Prod.fst hπ
  have e2 : π • w = w' := congrArg Prod.snd hπ
  have := h.proof_smul hE hP π
  rwa [hd π (fun a ha => hfix a (Finset.mem_coe.1 ha)), e1, e2] at this

theorem Diverges.proof_transport (hE : M.Equivariant) {sd : Finset 𝔸}
    {d : X → Tree S.R Y} (hd : FunSupports (↑sd : Set 𝔸) d) {B B' : Finset 𝔸} {x x' : X}
    {w w' : W} (heq : Res.mk B (x, w) = Res.mk B' (x', w')) (hB : Disjoint B sd)
    (hB' : Disjoint B' sd) (h : M.Diverges (d x) w) : M.Diverges (d x') w' := by
  obtain ⟨π, hπ, hfix, -, -⟩ := Res.exists_perm_of_mk_eq heq sd hB hB'
  have e1 : π • x = x' := congrArg Prod.fst hπ
  have e2 : π • w = w' := congrArg Prod.snd hπ
  have := h.smul hE π
  rwa [hd π (fun a ha => hfix a (Finset.mem_coe.1 ha)), e1, e2] at this

theorem Exits.proof_transport (hE : M.Equivariant) (hI : M.NoInvent) {sd : Finset 𝔸}
    {d : X → Tree S.R Y} (hd : FunSupports (↑sd : Set 𝔸) d) {B Bs : Finset 𝔸} {x xs : X}
    {w ws : W} (heq : Res.mk B (x, w) = Res.mk Bs (xs, ws)) (hB : Disjoint B sd)
    (hBs : Disjoint Bs sd) {B' : Finset 𝔸} {y : Y} {w'' : W} (h : M.Exits (d x) w B' y w'') :
    ∃ B'' y' w''', M.Exits (d xs) ws B'' y' w''' ∧
      Res.mk (B ∪ B') (y, w'') = Res.mk (Bs ∪ B'') (y', w''') := by
  obtain ⟨π, hπ, hfix, hout, hiff⟩ := Res.exists_perm_of_mk_eq heq sd hB hBs
  have e1 : π • x = xs := congrArg Prod.fst hπ
  have e2 : π • w = ws := congrArg Prod.snd hπ
  have h' := h.smul hE π
  rw [hd π (fun a ha => hfix a (Finset.mem_coe.1 ha)), e1, e2] at h'
  refine ⟨_, _, _, h', ?_⟩
  -- the names of the exit of the first run
  have hsub := h.supp_subset_union hI (hd.proof_apply x)
  have hsub' := h'.supp_subset_union hI (hd.proof_apply xs)
  -- `π` fixes the composite outcome
  have hfixo : π • Res.mk (B ∪ B') (y, w'') = Res.mk (B ∪ B') (y, w'') :=
    smul_eq_of_fixes_supp fun a ha => by
      rw [Res.supp_mk, Finset.mem_sdiff, Finset.mem_union, not_or] at ha
      obtain ⟨ha1, haB, haB'⟩ := ha
      have := hsub ha1
      simp only [Finset.mem_union] at this
      rcases this with ((h1 | h1) | h1) | h1
      · exact hfix a h1
      · exact hout a (by rw [supp_prod]; exact Finset.mem_union_left _ h1) haB
      · exact hout a (by rw [supp_prod]; exact Finset.mem_union_right _ h1) haB
      · exact (haB' h1).elim
  rw [← hfixo, Res.smul_mk, Finset.map_union]
  apply Res.mk_congr
  intro a ha
  simp only [Finset.mem_union]
  by_cases haB' : a ∈ B'.map π.toEmbedding
  · simp [haB']
  · have := hsub' ha
    simp only [Finset.mem_union] at this
    have key : a ∈ B.map π.toEmbedding ↔ a ∈ Bs := by
      rcases this with ((h1 | h1) | h1) | h1
      · have hπa : π⁻¹ a = a := by
          have := hfix a h1
          conv_lhs => rw [← this]
          exact FinPerm.inv_apply_self π a
        constructor
        · intro hm
          rw [FinPerm.mem_map, hπa] at hm
          exact (Finset.disjoint_left.1 hB hm h1).elim
        · intro hm
          exact (Finset.disjoint_left.1 hBs hm h1).elim
      · have hmem : π⁻¹ a ∈ supp (x, w) := by
          rw [← mem_supp_smul, hπ, supp_prod]
          exact Finset.mem_union_left _ h1
        rw [FinPerm.mem_map, hiff _ hmem, FinPerm.apply_inv_self]
      · have hmem : π⁻¹ a ∈ supp (x, w) := by
          rw [← mem_supp_smul, hπ, supp_prod]
          exact Finset.mem_union_right _ h1
        rw [FinPerm.mem_map, hiff _ hmem, FinPerm.apply_inv_self]
      · exact (haB' h1).elim
    simp [key, haB']

end Machine

end SSA
