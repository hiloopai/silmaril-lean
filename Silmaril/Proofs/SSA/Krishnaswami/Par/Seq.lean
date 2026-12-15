module

public import Silmaril.SSA.Krishnaswami.Par.Interleave.Thms
public import Silmaril.SSA.Krishnaswami.Par.Agree.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Seq.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

theorem ExitsD.proof_bind {d : X → Tree S.R Y} {D : Finset 𝔸} {c : Tree S.R X} {w w' : W}
    {B : Finset 𝔸} {x : X} (h : M.ExitsD D c w B x w') :
    FunSupports (↑D : Set 𝔸) d → ∀ {B' : Finset 𝔸} {y : Y} {w'' : W},
      M.ExitsD (D ∪ B) (d x) w' B' y w'' → M.ExitsD D (Tree.bind c d) w (B ∪ B') y w'' := by
  induction h with
  | ret D x w =>
    intro _ B' y w'' h'
    rw [Tree.ret_bind, Finset.empty_union]
    rwa [Finset.union_empty] at h'
  | step hs hdis _ ih =>
    intro hd B' y w'' h'
    rw [Finset.union_assoc]
    refine ExitsD.step (hs.bind hd hdis) hdis (ih (fun π hπ => hd π fun a ha =>
      hπ a (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 ha)))) ?_)
    rwa [Finset.union_assoc]

theorem ExitsD.proof_of_bind (hI : M.NoInvent) {d : X → Tree S.R Y} {D : Finset 𝔸} {e : Tree S.R Y}
    {w w'' : W} {B : Finset 𝔸} {y : Y} (h : M.ExitsD D e w B y w'') :
    ∀ c : Tree S.R X, e = Tree.bind c d → Supports (↑D : Set 𝔸) c → supp w ⊆ D →
      ∃ B₁ x w' B₂, M.ExitsD D c w B₁ x w' ∧ M.ExitsD (D ∪ B₁) (d x) w' B₂ y w'' ∧
        B = B₁ ∪ B₂ := by
  induction h with
  | ret D y w =>
    intro c he hs hw
    rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [Tree.bot_bind] at he
      exact (Tree.bot_ne_ret y he.symm).elim
    · rw [Tree.ret_bind] at he
      exact ⟨∅, x, w, ∅, ExitsD.ret D x w, he ▸ ExitsD.ret _ y w, by simp⟩
    · rw [Tree.bind_node] at he
      exact (Tree.ret_ne_node y a _ he).elim
  | @step D e e' w w₁ w'' B₀ B' y hstep hdis hrest ih =>
    intro c he hs hw
    subst he
    rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [Tree.bot_bind] at hstep
      exact (M.not_step_bot hstep).elim
    · rw [Tree.ret_bind] at hstep
      exact ⟨∅, x, w, B₀ ∪ B', ExitsD.ret D x w,
        by rw [Finset.union_empty]; exact ExitsD.step hstep hdis hrest, by simp⟩
    · obtain ⟨b, rfl, hstep'⟩ := hstep.of_bind_node hs hdis
      have hsup := hstep'.supports hI hs
      have e : D ∪ supp w ∪ B₀ = D ∪ B₀ := by rw [Finset.union_eq_left.2 hw]
      rw [e] at hsup
      obtain ⟨B₁, x, w', B₂, h1, h2, rfl⟩ := ih (κ b) rfl hsup.1 hsup.2
      exact ⟨B₀ ∪ B₁, x, w', B₂, ExitsD.step hstep' hdis h1, by rwa [← Finset.union_assoc],
        (Finset.union_assoc _ _ _).symm⟩

theorem DivD.proof_bind_left {sd : Finset 𝔸} {d : X → Tree S.R Y} (hd : FunSupports (↑sd : Set 𝔸) d)
    {D : Finset 𝔸} {c : Tree S.R X} {w : W} (h : M.DivD D c w) (hD : sd ⊆ D) :
    M.DivD D (Tree.bind c d) w := by
  refine ⟨fun D e v => sd ⊆ D ∧ ∃ c, e = Tree.bind c d ∧ M.DivD D c v, ⟨hD, c, rfl, h⟩, ?_⟩
  rintro D e v ⟨hD, c, rfl, hc⟩
  rcases hc.unfold with rfl | ⟨B, c', w', hs, hdis, hc'⟩
  · exact Or.inl (Tree.bot_bind d)
  · exact Or.inr ⟨B, _, w', hs.bind hd (hdis.mono_right hD), hdis,
      hD.trans Finset.subset_union_left, c', rfl, hc'⟩

theorem DivD.proof_bind_right {sd : Finset 𝔸} {d : X → Tree S.R Y} (hd : FunSupports (↑sd : Set 𝔸) d)
    {D : Finset 𝔸} {c : Tree S.R X} {w w' : W} {B : Finset 𝔸} {x : X}
    (h : M.ExitsD D c w B x w') :
    sd ⊆ D → M.DivD (D ∪ B) (d x) w' → M.DivD D (Tree.bind c d) w := by
  induction h with
  | ret D x w =>
    intro _ h'
    rw [Tree.ret_bind]
    rwa [Finset.union_empty] at h'
  | step hs hdis _ ih =>
    intro hD h'
    refine DivD.step (hs.bind hd (hdis.mono_right hD)) hdis
      (ih (hD.trans Finset.subset_union_left) ?_)
    rwa [Finset.union_assoc]

theorem DivD.proof_of_bind (hI : M.NoInvent) {d : X → Tree S.R Y} {D : Finset 𝔸} {c : Tree S.R X}
    {w : W} (h : M.DivD D (Tree.bind c d) w) (hs : Supports (↑D : Set 𝔸) c) (hw : supp w ⊆ D) :
    M.DivD D c w ∨ ∃ B₁ x w', M.ExitsD D c w B₁ x w' ∧ M.DivD (D ∪ B₁) (d x) w' := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hnd, hne⟩ := hcon
  apply hnd
  refine ⟨fun D c w => Supports (↑D : Set 𝔸) c ∧ supp w ⊆ D ∧ M.DivD D (Tree.bind c d) w ∧
    ¬ ∃ B₁ x w', M.ExitsD D c w B₁ x w' ∧ M.DivD (D ∪ B₁) (d x) w', ⟨hs, hw, h, hne⟩, ?_⟩
  rintro D c w ⟨hs, hw, hdiv, hne⟩
  rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · exact Or.inl rfl
  · rw [Tree.ret_bind] at hdiv
    exact (hne ⟨∅, x, w, ExitsD.ret D x w, by rwa [Finset.union_empty]⟩).elim
  · rcases hdiv.unfold with h0 | ⟨B, e₁, w₁, hstep, hdis, hdiv₁⟩
    · rw [Tree.bind_node] at h0
      exact (Tree.bot_ne_node a _ h0.symm).elim
    · obtain ⟨b, rfl, hstep'⟩ := hstep.of_bind_node hs hdis
      have hsup := hstep'.supports hI hs
      have e : D ∪ supp w ∪ B = D ∪ B := by rw [Finset.union_eq_left.2 hw]
      rw [e] at hsup
      refine Or.inr ⟨B, κ b, w₁, hstep', hdis, hsup.1, hsup.2, hdiv₁, ?_⟩
      rintro ⟨B₁, x, w', h1, h2⟩
      exact hne ⟨B ∪ B₁, x, w', ExitsD.step hstep' hdis h1, by rwa [← Finset.union_assoc]⟩

namespace Sched

variable (𝒮 : M.Sched)

theorem proof_exitsD_inter_seq (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {J : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J)
    (hL : M.LocalInv L) {D : Finset 𝔸} {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {w w' : W}
    {B : Finset 𝔸} {x : X} {y : Y} {h₁ h₂ u r₁ : W} (hc₁ : J c₁ h₁) (hc₂ : L c₂ h₂)
    (hu : Join h₂ u r₁) (hw : Join h₁ r₁ w) (g : Known D c₁ c₂ w) :
    M.ExitsD D (𝒮.inter c₁ c₂) w B (x, y) w' ↔
      M.ExitsD D (c₂.bind fun y => c₁.bind fun x => Tree.ret (x, y)) w B (x, y) w' := by
  have hD : D ∪ D ∪ supp w ⊆ D := by
    rw [Finset.union_self]
    exact Finset.union_subset subset_rfl g.sw
  rw [𝒮.exitsD_inter_iff hI g, pExits_iff_seq hI hW hJ hL hc₁ hc₂ hu hw g.s₁ g.s₂ hD]
  have hd : FunSupports (↑D : Set 𝔸) fun y : Y => c₁.bind fun x => Tree.ret (x, y) := by
    intro π hπ y
    rw [Tree.smul_bind, g.s₁ π hπ]
    congr 1
    funext x
    rw [Tree.smul_ret]
    show Tree.ret (π • π⁻¹ • x, π • y) = _
    rw [smul_inv_smul]
  constructor
  · rintro ⟨B₂, B₁, w₂, e₂, e₁, rfl⟩
    refine e₂.proof_bind hd ?_
    have hy : supp (𝔸 := 𝔸) y ⊆ D ∪ B₂ := by
      intro a ha
      have := e₂.exits.supp_subset_union hI g.s₂
        (by rw [supp_prod]; exact Finset.mem_union_left _ ha)
      simp only [Finset.mem_union] at this ⊢
      rcases this with (h | h) | h
      · exact Or.inl h
      · exact Or.inl (g.sw h)
      · exact Or.inr h
    have hr : FunSupports (↑(D ∪ B₂) : Set 𝔸) fun x : X => (Tree.ret (x, y) : Tree S.R (X × Y)) := by
      intro π hπ x
      rw [Tree.smul_ret]
      show Tree.ret (π • x, π • y) = _
      rw [smul_eq_of_fixes_supp fun a ha => hπ a (Finset.mem_coe.2 (hy ha))]
    have := e₁.proof_bind hr (ExitsD.ret _ (x, y) w')
    rwa [Finset.union_empty] at this
  · intro h
    obtain ⟨B₂, y', w₂, B₁', e₂, hin, rfl⟩ := h.proof_of_bind hI c₂ rfl g.s₂ g.sw
    have hw₂ : supp w₂ ⊆ D ∪ B₂ := by
      intro a ha
      have := e₂.exits.supp_subset_union hI g.s₂
        (by rw [supp_prod]; exact Finset.mem_union_right _ ha)
      simp only [Finset.mem_union] at this ⊢
      rcases this with (h | h) | h
      · exact Or.inl h
      · exact Or.inl (g.sw h)
      · exact Or.inr h
    obtain ⟨B₁, x', w₃, B₃, e₁, hret, rfl⟩ := hin.proof_of_bind hI c₁ rfl
      (Known.sup_mono g.s₁ Finset.subset_union_left) hw₂
    obtain ⟨rfl, hxy, rfl⟩ := (M.exits_ret_iff).1 hret.exits
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
    exact ⟨B₂, B₁, w₂, e₂, e₁, by rw [Finset.union_empty]⟩

theorem proof_exitsTo_inter_seq (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {J : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J)
    (hL : M.LocalInv L) {D : Finset 𝔸} {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {w : W}
    {h₁ h₂ u r₁ : W} (hc₁ : J c₁ h₁) (hc₂ : L c₂ h₂) (hu : Join h₂ u r₁) (hw : Join h₁ r₁ w)
    (g : Known D c₁ c₂ w) (o : Res 𝔸 ((X × Y) × W)) :
    M.ExitsTo (𝒮.inter c₁ c₂) w o ↔
      M.ExitsTo (c₂.bind fun y => c₁.bind fun x => Tree.ret (x, y)) w o := by
  constructor
  · rintro ⟨B, z, w', hex, rfl⟩
    obtain ⟨B₁, ⟨x, y⟩, w₁, hD, heq⟩ := hex.exitsD hE D
    exact ⟨B₁, (x, y), w₁, ((𝒮.proof_exitsD_inter_seq hI hW hJ hL hc₁ hc₂ hu hw g).1 hD).exits, heq⟩
  · rintro ⟨B, z, w', hex, rfl⟩
    obtain ⟨B₁, ⟨x, y⟩, w₁, hD, heq⟩ := hex.exitsD hE D
    exact ⟨B₁, (x, y), w₁, ((𝒮.proof_exitsD_inter_seq hI hW hJ hL hc₁ hc₂ hu hw g).2 hD).exits, heq⟩

end Sched

end Machine

end SSA
