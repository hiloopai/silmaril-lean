module

public import Silmaril.SSA.Krishnaswami.Run.Behave.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/BehaveSeq.lean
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

section Uniq

variable {c : Tree S.R X} {d : X → Tree S.R Y} {s sd : Finset 𝔸} {w w₁ : W} {B₁ : Finset 𝔸}
  {x : X}

theorem proof_halts_bind_uniq (hE : M.Equivariant) {P : S.Act → W → Prop}
    (hP : ∀ (π : FinPerm 𝔸) a w, P a w → P (π • a) (π • w))
    (hs : Supports (↑s : Set 𝔸) c) (hd : FunSupports (↑sd : Set 𝔸) d)
    (huniq : ∀ o', M.ExitsTo c w o' → o' = Res.mk B₁ (x, w₁)) (hB₁ : Disjoint B₁ sd)
    (h : M.Halts P (Tree.bind c d) w) (hn : ¬ M.Halts P c w) : M.Halts P (d x) w₁ := by
  rcases Halts.of_bind hE hP hs h sd with h1 | ⟨B', x', w', hex, hdis, hh⟩
  · exact (hn h1).elim
  · exact Halts.transport hE hP hd (huniq _ ⟨B', x', w', hex, rfl⟩) hdis hB₁ hh

theorem proof_diverges_bind_uniq (hE : M.Equivariant)
    (hs : Supports (↑s : Set 𝔸) c) (hd : FunSupports (↑sd : Set 𝔸) d)
    (huniq : ∀ o', M.ExitsTo c w o' → o' = Res.mk B₁ (x, w₁)) (hB₁ : Disjoint B₁ sd)
    (h : M.Diverges (Tree.bind c d) w) (hn : ¬ M.Diverges c w) : M.Diverges (d x) w₁ := by
  rcases Diverges.of_bind hE hs h sd with h1 | ⟨B', x', w', hex, hdis, hh⟩
  · exact (hn h1).elim
  · exact Diverges.transport hE hd (huniq _ ⟨B', x', w', hex, rfl⟩) hdis hB₁ hh

theorem proof_exits_bind_uniq (hE : M.Equivariant) (hI : M.NoInvent)
    (hs : Supports (↑s : Set 𝔸) c) (hd : FunSupports (↑sd : Set 𝔸) d)
    (huniq : ∀ o', M.ExitsTo c w o' → o' = Res.mk B₁ (x, w₁)) (hB₁ : Disjoint B₁ sd)
    {B : Finset 𝔸} {y : Y} {w'' : W} (h : M.Exits (Tree.bind c d) w B y w'') :
    ∃ B'' y'' w''', M.Exits (d x) w₁ B'' y'' w''' ∧
      Res.mk B (y, w'') = Res.mk (B₁ ∪ B'') (y'', w''') := by
  obtain ⟨B₁', x', w', B₂, y₁, w₁', h1, h2, hdis, heq⟩ := h.of_bind hE hs sd
  obtain ⟨B'', y'', w''', h3, heq3⟩ := h2.transport hE hI hd (huniq _ ⟨B₁', x', w', h1, rfl⟩)
    (hdis.mono_left Finset.subset_union_left) hB₁
  exact ⟨B'', y'', w''', h3, heq.trans heq3⟩

end Uniq

theorem OneOut.proof_bind (hE : M.Equivariant) (hI : M.NoInvent) {c : Tree S.R X}
    {d : X → Tree S.R Y} {s sd D : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) c)
    (hd : FunSupports (↑sd : Set 𝔸) d) (hD : sd ⊆ D) {w : W} (hc : M.OneOut c w)
    (hdd : ∀ B₁ x w₁, M.Exits c w B₁ x w₁ → Disjoint B₁ D → M.OneOut (d x) w₁) :
    ¬ M.Faults (Tree.bind c d) w ∧
      ((M.Diverges (Tree.bind c d) w ∧ ∀ o, ¬ M.ExitsTo (Tree.bind c d) w o) ∨
        ∃ B₁ x w₁ B₂ y w₂, M.Exits c w B₁ x w₁ ∧ Disjoint B₁ D ∧ M.Exits (d x) w₁ B₂ y w₂ ∧
          M.ExitsTo (Tree.bind c d) w (Res.mk (B₁ ∪ B₂) (y, w₂)) ∧
          ¬ M.Diverges (Tree.bind c d) w ∧
          ∀ o', M.ExitsTo (Tree.bind c d) w o' → o' = Res.mk (B₁ ∪ B₂) (y, w₂)) := by
  obtain ⟨hnf, hc⟩ := hc
  rcases hc with ⟨hdiv, hno⟩ | ⟨o, ⟨B₀, x₀, w₀, hx₀, rfl⟩, hnd, huniq⟩
  · refine ⟨?_, Or.inl ⟨Diverges.bind_left hE hd hdiv, ?_⟩⟩
    · intro hf
      rcases Halts.of_bind hE hE.fault hs hf sd with h1 | ⟨B', x', w', hex, -, -⟩
      · exact hnf h1
      · exact hno _ ⟨B', x', w', hex, rfl⟩
    · rintro o ⟨B, y, w'', hex, rfl⟩
      obtain ⟨B₁', x', w', -, -, -, h1, -⟩ := hex.of_bind hE hs sd
      exact hno _ ⟨_, _, _, h1, rfl⟩
  · obtain ⟨B₁, x, w₁, hx₁, heq₁, hdis₁⟩ := hx₀.exists_rep_disjoint hE D
    have huniq' : ∀ o', M.ExitsTo c w o' → o' = Res.mk B₁ (x, w₁) :=
      fun o' ho' => (huniq o' ho').trans heq₁
    have hB₁ : Disjoint B₁ sd := hdis₁.mono_right hD
    obtain ⟨hnf₂, hd₂⟩ := hdd B₁ x w₁ hx₁ hdis₁
    have hnfb : ¬ M.Faults (Tree.bind c d) w := fun hf =>
      hnf₂ (proof_halts_bind_uniq hE hE.fault hs hd huniq' hB₁ hf hnf)
    rcases hd₂ with ⟨hdiv₂, hno₂⟩ | ⟨o₂, ⟨B₂, y, w₂, hx₂, rfl⟩, hnd₂, huniq₂⟩
    · refine ⟨hnfb, Or.inl ⟨Diverges.bind_right hd hx₁ hB₁ hdiv₂, ?_⟩⟩
      rintro o ⟨B, y, w'', hex, rfl⟩
      obtain ⟨B'', y'', w''', h3, -⟩ := proof_exits_bind_uniq hE hI hs hd huniq' hB₁ hex
      exact hno₂ _ ⟨_, _, _, h3, rfl⟩
    · refine ⟨hnfb, Or.inr ⟨B₁, x, w₁, B₂, y, w₂, hx₁, hdis₁, hx₂,
        ⟨_, _, _, hx₁.bind hd hB₁ hx₂, rfl⟩,
        ?_, ?_⟩⟩
      · intro hdv
        exact hnd₂ (proof_diverges_bind_uniq hE hs hd huniq' hB₁ hdv hnd)
      · rintro o' ⟨B, y', w'', hex, rfl⟩
        obtain ⟨B'', y'', w''', h3, heq3⟩ := proof_exits_bind_uniq hE hI hs hd huniq' hB₁ hex
        rw [heq3, ← Res.nu_mk, huniq₂ _ ⟨_, _, _, h3, rfl⟩, Res.nu_mk]

variable {c : Tree S.R X} {d : X → Tree S.R Y} {P : Set W} {Q : Set (X × W)}
  {s sd sQ : Finset 𝔸}

theorem Det.proof_bind (hE : M.Equivariant) (hI : M.NoInvent) (hs : Supports (↑s : Set 𝔸) c)
    (hd : FunSupports (↑sd : Set 𝔸) d) (hQ : Supports (↑sQ : Set 𝔸) Q) (hT : M.Triple c P Q)
    (hc : M.Det c P) (hdd : ∀ x, M.Det (d x) {h | (x, h) ∈ Q}) : M.Det (Tree.bind c d) P := by
  intro h hh g w hj
  obtain ⟨hnf, hr⟩ := OneOut.proof_bind hE hI hs hd (D := supp g ∪ sQ ∪ sd)
    Finset.subset_union_right (hc h hh g w hj) (fun B₁ x w₁ hex hdis => by
      obtain ⟨h₁, hj₁, hm⟩ := hT.exits hQ hh hj hex (hdis.mono_right Finset.subset_union_left)
      exact hdd x h₁ hm g w₁ hj₁)
  refine ⟨hnf, ?_⟩
  rcases hr with h1 | ⟨B₁, x, w₁, B₂, y, w₂, -, -, -, h5, h6, h7⟩
  · exact Or.inl h1
  · exact Or.inr ⟨_, h5, h6, h7⟩

theorem Ro.proof_bind (hE : M.Equivariant) (hI : M.NoInvent) (hs : Supports (↑s : Set 𝔸) c)
    (hd : FunSupports (↑sd : Set 𝔸) d) (hQ : Supports (↑sQ : Set 𝔸) Q) (hT : M.Triple c P Q)
    (hc : M.Ro c P) (hdd : ∀ x, M.Ro (d x) {h | (x, h) ∈ Q}) : M.Ro (Tree.bind c d) P := by
  intro h hh g w hj
  have hdx : ∀ B₁ x w₁, M.Exits c w B₁ x w₁ → Disjoint B₁ (supp g ∪ sQ ∪ sd) →
      M.RoOut (d x) w₁ := fun B₁ x w₁ hex hdis => by
    obtain ⟨h₁, hj₁, hm⟩ := hT.exits hQ hh hj hex (hdis.mono_right Finset.subset_union_left)
    exact hdd x h₁ hm g w₁ hj₁
  obtain ⟨hnf, hr⟩ := OneOut.proof_bind hE hI hs hd (D := supp g ∪ sQ ∪ sd)
    Finset.subset_union_right (hc h hh g w hj).oneOut
    (fun B₁ x w₁ hex hdis => (hdx B₁ x w₁ hex hdis).oneOut)
  refine ⟨hnf, ?_⟩
  rcases hr with h1 | ⟨B₁, x, w₁, B₂, y, w₂, hx₁, hdis₁, hx₂, h5, h6, h7⟩
  · exact Or.inl h1
  · -- the exit of `c` is `ν∅. (x, w)`
    obtain ⟨-, hc'⟩ := hc h hh g w hj
    rcases hc' with ⟨-, hno⟩ | ⟨x₀, -, -, huniq⟩
    · exact (hno _ ⟨_, _, _, hx₁, rfl⟩).elim
    obtain ⟨e₁, hB₁⟩ := Res.eq_of_mk_eq_mk_empty (huniq _ ⟨_, _, _, hx₁, rfl⟩)
    obtain rfl : w₁ = w := congrArg Prod.snd e₁
    -- the exit of `d x` is `ν∅. (y, w)`
    obtain ⟨-, hd'⟩ := hdx B₁ x w₁ hx₁ hdis₁
    rcases hd' with ⟨-, hno⟩ | ⟨y₀, -, -, huniq₂⟩
    · exact (hno _ ⟨_, _, _, hx₂, rfl⟩).elim
    obtain ⟨e₂, hB₂⟩ := Res.eq_of_mk_eq_mk_empty (huniq₂ _ ⟨_, _, _, hx₂, rfl⟩)
    obtain rfl : w₂ = w₁ := congrArg Prod.snd e₂
    have hsub := hx₂.supp_subset_union hI (hd.apply x)
    have hout : Res.mk (B₁ ∪ B₂) (y, w₂) = Res.mk ∅ (y, w₂) := by
      apply Res.mk_congr
      intro a ha
      have ha₂ : a ∉ B₂ := fun hb => Finset.disjoint_left.1 hB₂ hb ha
      have ha₁ : a ∉ B₁ := fun hb => by
        have := hsub ha
        simp only [Finset.mem_union] at this
        rcases this with ((h1 | h1) | h1) | h1
        · exact Finset.disjoint_left.1 hdis₁ hb (Finset.mem_union_right _ h1)
        · exact Finset.disjoint_left.1 hB₁ hb (by rw [supp_prod]; exact Finset.mem_union_left _ h1)
        · exact Finset.disjoint_left.1 hB₁ hb (by rw [supp_prod]; exact Finset.mem_union_right _ h1)
        · exact ha₂ h1
      simp [ha₁, ha₂]
    rw [hout] at h5 h7
    exact Or.inr ⟨y, h5, h6, h7⟩

theorem Nb.proof_bind (hE : M.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    {D₀ : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) c) (hd : FunSupports (↑sd : Set 𝔸) d)
    (hQ : Supports (↑sQ : Set 𝔸) Q) (hT : M.Triple c P Q) (hc : M.Nb D₀ c P)
    (hdd : ∀ x, M.Nb (D₀ ∪ supp x) (d x) {h | (x, h) ∈ Q}) : M.Nb D₀ (Tree.bind c d) P := by
  intro h hh g w hj
  obtain ⟨hnf, hne, hcl⟩ := hc h hh g w hj
  have hgood : ∀ B₁ x w₁, M.Exits c w B₁ x w₁ →
      Disjoint B₁ (D₀ ∪ supp h ∪ supp g ∪ sQ ∪ sd) →
      ∃ h₁, SepAlg.Join h₁ g w₁ ∧ (x, h₁) ∈ Q ∧ supp (x, h₁) ⊆ D₀ ∪ supp h ∪ B₁ := by
    intro B₁ x w₁ hex hdis
    obtain ⟨h₁, hj₁, hm⟩ := hT.exits hQ hh hj hex (hdis.mono_right (by
      intro a; simp only [Finset.mem_union]; tauto))
    obtain ⟨h', hj', hs'⟩ := hcl B₁ x w₁ hex (hdis.mono_right (by
      intro a; simp only [Finset.mem_union]; tauto))
    obtain rfl := SepAlg.join_cancel hj₁ hj'
    exact ⟨h₁, hj₁, hm, hs'⟩
  have hDd : sd ⊆ D₀ ∪ supp h ∪ supp g ∪ sQ ∪ sd := Finset.subset_union_right
  refine ⟨?_, ?_, ?_⟩
  · intro hf
    rcases Halts.of_bind hE hE.fault hs hf (D₀ ∪ supp h ∪ supp g ∪ sQ ∪ sd) with
      h1 | ⟨B₁, x, w₁, hex, hdis, hf'⟩
    · exact hnf h1
    · obtain ⟨h₁, hj₁, hm, -⟩ := hgood B₁ x w₁ hex hdis
      exact (hdd x h₁ hm g w₁ hj₁).1 hf'
  · rcases hne with h1 | ⟨o, B₀, x₀, w₀, hx₀, rfl⟩
    · exact Or.inl (Diverges.bind_left hE hd h1)
    · obtain ⟨B₁, x, w₁, hx₁, -, hdis⟩ :=
        hx₀.exists_rep_disjoint hE (D₀ ∪ supp h ∪ supp g ∪ sQ ∪ sd)
      obtain ⟨h₁, hj₁, hm, -⟩ := hgood B₁ x w₁ hx₁ hdis
      rcases (hdd x h₁ hm g w₁ hj₁).2.1 with h2 | ⟨o₂, B₂, y, w₂, hx₂, rfl⟩
      · exact Or.inl (Diverges.bind_right hd hx₁ (hdis.mono_right hDd) h2)
      · exact Or.inr ⟨_, _, _, _, hx₁.bind hd (hdis.mono_right hDd) hx₂, rfl⟩
  · intro B y w'' hex hB
    obtain ⟨B₁, x, w₁, B₂, y₁, w₂, h1, h2, hdis, heq⟩ :=
      hex.of_bind hE hs (D₀ ∪ supp h ∪ supp g ∪ sQ ∪ sd)
    have hdis₁ := hdis.mono_left (Finset.subset_union_left (s₂ := B₂))
    obtain ⟨h₁, hj₁, hm, hs₁⟩ := hgood B₁ x w₁ h1 hdis₁
    obtain ⟨B₂', y₂, w₂', hx₂, heq₂, hdis₂⟩ := h2.exists_rep_disjoint hE
      (D₀ ∪ supp h ∪ supp g ∪ supp x ∪ supp h₁)
    obtain ⟨h'', hj'', hs''⟩ := (hdd x h₁ hm g w₁ hj₁).2.2 B₂' y₂ w₂' hx₂ (hdis₂.mono_right (by
      intro a; simp only [Finset.mem_union]; tauto))
    have heq' : Res.mk B (y, w'') = Res.mk (B₁ ∪ B₂') (y₂, w₂') := by
      rw [heq, ← Res.nu_mk, heq₂, Res.nu_mk]
    refine nb_rep hW1 heq' hB ?_ hj'' ?_
    · exact Finset.disjoint_union_left.2 ⟨hdis₁.mono_right (by
        intro a; simp only [Finset.mem_union]; tauto), hdis₂.mono_right (by
        intro a; simp only [Finset.mem_union]; tauto)⟩
    · intro a ha
      have h3 := hs'' ha
      rw [supp_prod] at hs₁
      simp only [Finset.mem_union] at h3 ⊢
      rcases h3 with ((h3 | h3) | h3) | h3
      · tauto
      · have := hs₁ (Finset.mem_union_left _ h3)
        simp only [Finset.mem_union] at this
        tauto
      · have := hs₁ (Finset.mem_union_right _ h3)
        simp only [Finset.mem_union] at this
        tauto
      · tauto

end Machine

end SSA
