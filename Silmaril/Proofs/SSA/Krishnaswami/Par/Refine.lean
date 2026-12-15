module

public import Silmaril.SSA.Krishnaswami.Par.Refine.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Refine.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

variable {M}

theorem RefAt.proof_trans {c c' c'' : Tree S.R X} {w : W} (h₁ : M.RefAt c c' w)
    (h₂ : M.RefAt c' c'' w) : M.RefAt c c'' w := by
  rcases h₂ with h₂ | ⟨hf', ho', hd'⟩
  · exact Or.inl h₂
  · rcases h₁ with h₁ | ⟨hf, ho, hd⟩
    · exact (hf' h₁).elim
    · exact Or.inr ⟨hf, fun o h => ho' o (ho o h), fun h => hd' (hd h)⟩

theorem proof_out_eq_iff_refAt {c c' : Tree S.R X} {w : W} :
    M.out c w = M.out c' w ↔ M.RefAt c c' w ∧ M.RefAt c' c w := by
  rw [out_eq_iff]
  constructor
  · rintro ⟨hF, hrest⟩
    by_cases hf : M.Faults c w
    · exact ⟨Or.inl (hF.1 hf), Or.inl hf⟩
    · have hf' : ¬ M.Faults c' w := fun h => hf (hF.2 h)
      obtain ⟨ho, hd⟩ := hrest hf
      exact ⟨Or.inr ⟨hf, fun o h => (ho o).1 h, hd.1⟩, Or.inr ⟨hf', fun o h => (ho o).2 h, hd.2⟩⟩
  · rintro ⟨h₁, h₂⟩
    rcases h₁ with h₁ | ⟨hf, ho, hd⟩
    · rcases h₂ with h₂ | ⟨hf', -, -⟩
      · exact ⟨⟨fun _ => h₁, fun _ => h₂⟩, fun hn => (hn h₂).elim⟩
      · exact (hf' h₁).elim
    · rcases h₂ with h₂ | ⟨hf', ho', hd'⟩
      · exact (hf h₂).elim
      · exact ⟨⟨fun h => (hf h).elim, fun h => (hf' h).elim⟩,
          fun _ => ⟨fun o => ⟨ho o, ho' o⟩, hd, hd'⟩⟩

theorem RefAt.proof_bind_left (hE : M.Equivariant) (hI : M.NoInvent) {c c' : Tree S.R X}
    {d : X → Tree S.R Y} {s sd : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) c)
    (hd : FunSupports (↑sd : Set 𝔸) d) {w : W} (h : M.RefAt c c' w) :
    M.RefAt (Tree.bind c d) (Tree.bind c' d) w := by
  rcases h with hf' | ⟨hnf, ho, hdv⟩
  · exact Or.inl (Halts.bind_left hE hE.fault hd hf')
  by_cases hfb' : M.Faults (Tree.bind c' d) w
  · exact Or.inl hfb'
  have key : ∀ {B₁ : Finset 𝔸} {x : X} {w' : W}, M.Exits c w B₁ x w' →
      ∃ B₁' x' w₁', M.Exits c' w B₁' x' w₁' ∧ Res.mk B₁ (x, w') = Res.mk B₁' (x', w₁') ∧
        Disjoint B₁' sd := by
    intro B₁ x w' hex
    obtain ⟨B₀, x₀, w₀, hx₀, heq⟩ := ho _ ⟨B₁, x, w', hex, rfl⟩
    obtain ⟨B₁', x', w₁', hx', heq', hdis'⟩ := hx₀.exists_rep_disjoint hE sd
    exact ⟨B₁', x', w₁', hx', heq.trans heq', hdis'⟩
  refine Or.inr ⟨fun hf => ?_, ?_, fun hdiv => ?_⟩
  · rcases Halts.of_bind hE hE.fault hs hf sd with h1 | ⟨B₁, x, w', hex, hdis, hf'⟩
    · exact hnf h1
    · obtain ⟨B₁', x', w₁', hx', heq, hdis'⟩ := key hex
      exact hfb' (Halts.bind_right hd hx' hdis'
        (Halts.transport hE hE.fault hd heq hdis hdis' hf'))
  · rintro o ⟨B, y, w'', hex, rfl⟩
    obtain ⟨B₁, x, w', B₂, y₁, w₁, h1, h2, hdis, heq⟩ := hex.of_bind hE hs sd
    have hdis₁ : Disjoint B₁ sd := hdis.mono_left Finset.subset_union_left
    obtain ⟨B₁', x', w₁', hx', heq', hdis'⟩ := key h1
    obtain ⟨B'', y', w''', h3, heq₃⟩ := h2.transport hE hI hd heq' hdis₁ hdis'
    exact ⟨_, _, _, hx'.bind hd hdis' h3, by rw [heq, heq₃]⟩
  · rcases Diverges.of_bind hE hs hdiv sd with h1 | ⟨B₁, x, w', hex, hdis, hd1⟩
    · exact Diverges.bind_left hE hd (hdv h1)
    · obtain ⟨B₁', x', w₁', hx', heq, hdis'⟩ := key hex
      exact Diverges.bind_right hd hx' hdis' (Diverges.transport hE hd heq hdis hdis' hd1)

theorem RefAt.proof_bind_right' (hE : M.Equivariant) {c : Tree S.R X} {d d' : X → Tree S.R Y}
    {s sd' : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) c) (hd' : FunSupports (↑sd' : Set 𝔸) d')
    {w : W} (D : Finset 𝔸)
    (h : ∀ B₁ x w', M.Exits c w B₁ x w' → Disjoint B₁ D → M.RefAt (d x) (d' x) w') :
    M.RefAt (Tree.bind c d) (Tree.bind c d') w := by
  by_cases hfb' : M.Faults (Tree.bind c d') w
  · exact Or.inl hfb'
  refine Or.inr ⟨fun hf => ?_, ?_, fun hdiv => ?_⟩
  · rcases Halts.of_bind hE hE.fault hs hf (sd' ∪ D) with h1 | ⟨B₁, x, w', hex, hdis, hf'⟩
    · exact hfb' (Halts.bind_left hE hE.fault hd' h1)
    · rw [Finset.disjoint_union_right] at hdis
      rcases h B₁ x w' hex hdis.2 with hf'' | ⟨hnf, -, -⟩
      · exact hfb' (Halts.bind_right hd' hex hdis.1 hf'')
      · exact hnf hf'
  · rintro o ⟨B, y, w'', hex, rfl⟩
    obtain ⟨B₁, x, w', B₂, y₁, w₁, h1, h2, hdis, heq⟩ := hex.of_bind hE hs (sd' ∪ D)
    have hdis₁ : Disjoint B₁ (sd' ∪ D) := hdis.mono_left Finset.subset_union_left
    rw [Finset.disjoint_union_right] at hdis₁
    rcases h B₁ x w' h1 hdis₁.2 with hf'' | ⟨-, ho, -⟩
    · exact (hfb' (Halts.bind_right hd' h1 hdis₁.1 hf'')).elim
    · obtain ⟨B₂', y', w₂', h2', heq'⟩ := ho _ ⟨B₂, y₁, w₁, h2, rfl⟩
      refine ⟨B₁ ∪ B₂', y', w₂', h1.bind hd' hdis₁.1 h2', ?_⟩
      rw [heq]
      exact congrArg (Res.nu B₁) heq'
  · rcases Diverges.of_bind hE hs hdiv (sd' ∪ D) with h1 | ⟨B₁, x, w', hex, hdis, hd1⟩
    · exact Diverges.bind_left hE hd' h1
    · rw [Finset.disjoint_union_right] at hdis
      rcases h B₁ x w' hex hdis.2 with hf'' | ⟨-, -, hdv⟩
      · exact (hfb' (Halts.bind_right hd' hex hdis.1 hf'')).elim
      · exact Diverges.bind_right hd' hex hdis.1 (hdv hd1)

theorem Refines.proof_triple {c c' : Tree S.R X} {P : Set W} {Q : Set (X × W)}
    (h : M.Refines c c' P) (hT : M.Triple c' P Q) : M.Triple c P Q := by
  intro h₀ hh g w hj
  obtain ⟨hnf, hex⟩ := hT h₀ hh g w hj
  rcases h h₀ hh g w hj with hf | ⟨hf, ho, -⟩
  · exact (hnf hf).elim
  · refine ⟨hf, fun B x w' hx => ?_⟩
    obtain ⟨B', x', w'', hx', heq⟩ := ho _ ⟨B, x, w', hx, rfl⟩
    rw [heq]
    exact hex B' x' w'' hx'

theorem proof_par_mono (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {J J' : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J)
    (hJ' : M.PersInv J') (hL : M.LocalInv L) {c₁ c₁' : Tree S.R X} {h₁ u : W}
    (href : M.Refines c₁ c₁' {h₁}) {D : Finset 𝔸} {c₂ : Tree S.R Y} {w h₂ r₁ : W}
    {s₁ s₁' s₂ : Finset 𝔸} (hc₁ : J c₁ h₁) (hc₁' : J' c₁' h₁) (hc₂ : L c₂ h₂)
    (hu : Join h₂ u r₁) (hw : Join h₁ r₁ w) (hs₁ : Supports (↑s₁ : Set 𝔸) c₁)
    (hs₁' : Supports (↑s₁' : Set 𝔸) c₁') (hs₂ : Supports (↑s₂ : Set 𝔸) c₂)
    (hD : s₁ ∪ s₂ ∪ supp w ⊆ D) :
    (∀ o, M.PExitsTo D c₁ c₂ w o → M.PExitsTo D c₁' c₂ w o) ∧
      (M.PDiv D c₁ c₂ w → M.PDiv D c₁' c₂ w) := by
  have key : ∀ g w, Join h₁ g w → (∀ o, M.ExitsTo c₁ w o → M.ExitsTo c₁' w o) ∧
      (M.Diverges c₁ w → M.Diverges c₁' w) := fun g w hj => by
    rcases href h₁ rfl g w hj with hf | ⟨-, ho, hd⟩
    · exact (hJ'.not_faults hc₁' hj hf).elim
    · exact ⟨ho, hd⟩
  exact ⟨fun o => PExitsTo.congr hE hI hW hJ hL (fun g w o hj => (key g w hj).1 o) hc₁ hc₂ hu hw
      hs₁ hs₂ hD,
    PDiv.congr hE hI hW hJ hL hs₁' (fun g w hj => (key g w hj).2) hc₁ hc₂ hu hw hs₁ hs₂ hD⟩

theorem RefAlong.proof_trans {c c' c'' : Tree S.R X} {h : W} (h₁ : M.RefAlong c c' h)
    (h₂ : M.RefAlong c' c'' h) : M.RefAlong c c'' h :=
  ⟨fun E D q hf N q'' o ho => h₂.exits E D q hf N q'' o (h₁.exits E D q hf N q'' o ho),
    fun E D q hf q' hc => h₂.covers E D q hf q' (h₁.covers E D q hf q' hc),
    fun E D q hf q' hd => h₂.divAt E D q hf q' (h₁.divAt E D q hf q' hd),
    fun E D q hf hi => h₂.infs E D q hf (h₁.infs E D q hf hi)⟩

theorem proof_agreeAlong_iff {c c' : Tree S.R X} {h : W} :
    M.AgreeAlong c c' h ↔ M.RefAlong c c' h ∧ M.RefAlong c' c h :=
  ⟨fun hag => ⟨⟨fun E D q hf N q'' o => (hag.exits E D q hf N q'' o).1,
        fun E D q hf q' => (hag.covers E D q hf q').1,
        fun E D q hf q' => (hag.divAt E D q hf q').1, fun E D q hf => (hag.infs E D q hf).1⟩,
      ⟨fun E D q hf N q'' o => (hag.exits E D q hf N q'' o).2,
        fun E D q hf q' => (hag.covers E D q hf q').2,
        fun E D q hf q' => (hag.divAt E D q hf q').2, fun E D q hf => (hag.infs E D q hf).2⟩⟩,
    fun h => ⟨fun E D q hf N q'' o => ⟨h.1.exits E D q hf N q'' o, h.2.exits E D q hf N q'' o⟩,
      fun E D q hf q' => ⟨h.1.covers E D q hf q', h.2.covers E D q hf q'⟩,
      fun E D q hf q' => ⟨h.1.divAt E D q hf q', h.2.divAt E D q hf q'⟩,
      fun E D q hf => ⟨h.1.infs E D q hf, h.2.infs E D q hf⟩⟩⟩

theorem proof_par_mono_along (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {J : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J)
    (hL : M.PersInv L) {c₁ c₁' : Tree S.R X} {h₁ : W} (href : M.RefAlong c₁ c₁' h₁)
    {D : Finset 𝔸} {c₂ : Tree S.R Y} {w h₂ u r₁ : W} {s₂ : Finset 𝔸} (hc₁ : J c₁ h₁)
    (hc₂ : L c₂ h₂) (hu : Join h₂ u r₁) (hw : Join h₁ r₁ w) (hs₂ : Supports (↑s₂ : Set 𝔸) c₂)
    (hD : s₂ ∪ supp w ⊆ D) :
    (∀ o, M.PExitsTo D c₁ c₂ w o → M.PExitsTo D c₁' c₂ w o) ∧
      (M.PDiv D c₁ c₂ w → M.PDiv D c₁' c₂ w) :=
  ⟨fun _ => PExitsTo.congr_along hI hW hJ hL href.exits hc₁ hc₂ hu hw hs₂ hD,
    PDiv.congr_along hW hJ hL (href.covers _ D _ ⟨w, hw⟩) (href.divAt _ D _ ⟨w, hw⟩)
      (href.infs _ D _ ⟨w, hw⟩) hc₁ hc₂ hu hw⟩

theorem Sched.proof_inter_mono (𝒮 : M.Sched) (hE : M.Equivariant) (hI : M.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) {J J' : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop}
    (hJ : M.PersInv J) (hJ' : M.PersInv J') (hL : M.LocalInv L) {c₁ c₁' : Tree S.R X}
    {h₁ u : W} (href : M.Refines c₁ c₁' {h₁}) {D : Finset 𝔸} {c₂ : Tree S.R Y} {w h₂ r₁ : W}
    (hc₁ : J c₁ h₁) (hc₁' : J' c₁' h₁) (hc₂ : L c₂ h₂) (hu : Join h₂ u r₁) (hw : Join h₁ r₁ w)
    (g : Known D c₁ c₂ w) (g' : Known D c₁' c₂ w) :
    M.RefAt (𝒮.inter c₁ c₂) (𝒮.inter c₁' c₂) w := by
  have hD : D ∪ D ∪ supp w ⊆ D := by
    rw [Finset.union_self]
    exact Finset.union_subset subset_rfl g.sw
  obtain ⟨hex, hdiv⟩ := proof_par_mono hE hI hW hJ hJ' hL href hc₁ hc₁' hc₂ hu hw g.s₁ g'.s₁ g.s₂ hD
  refine Or.inr ⟨𝒮.not_faults_inter hE hI g fun e₁ e₂ w' hp =>
    hp.safe hJ hL.persInv hc₁ hc₂ hu hw, fun o ho => ?_, fun hd => ?_⟩
  · exact (𝒮.exitsTo_inter_iff hE hI g' o).2 (hex o ((𝒮.exitsTo_inter_iff hE hI g o).1 ho))
  · exact ((𝒮.divD_inter_iff hI g').2
      (hdiv ((𝒮.divD_inter_iff hI g).1 (hd.divD hE hI (g.inter 𝒮) D)))).diverges

theorem Sched.proof_inter_mono_along (𝒮 : M.Sched) (hE : M.Equivariant) (hI : M.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) {J : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop}
    (hJ : M.PersInv J) (hL : M.PersInv L) {c₁ c₁' : Tree S.R X} {h₁ : W}
    (href : M.RefAlong c₁ c₁' h₁) {D : Finset 𝔸} {c₂ : Tree S.R Y} {w h₂ u r₁ : W}
    (hc₁ : J c₁ h₁) (hc₂ : L c₂ h₂) (hu : Join h₂ u r₁) (hw : Join h₁ r₁ w)
    (g : Known D c₁ c₂ w) (g' : Known D c₁' c₂ w) :
    M.RefAt (𝒮.inter c₁ c₂) (𝒮.inter c₁' c₂) w := by
  obtain ⟨hex, hdiv⟩ := proof_par_mono_along hI hW hJ hL href hc₁ hc₂ hu hw g.s₂
    (Finset.union_subset subset_rfl g.sw)
  refine Or.inr ⟨𝒮.not_faults_inter hE hI g fun e₁ e₂ w' hp =>
    hp.safe hJ hL hc₁ hc₂ hu hw, fun o ho => ?_, fun hd => ?_⟩
  · exact (𝒮.exitsTo_inter_iff hE hI g' o).2 (hex o ((𝒮.exitsTo_inter_iff hE hI g o).1 ho))
  · exact ((𝒮.divD_inter_iff hI g').2
      (hdiv ((𝒮.divD_inter_iff hI g).1 (hd.divD hE hI (g.inter 𝒮) D)))).diverges

end Machine

end SSA
