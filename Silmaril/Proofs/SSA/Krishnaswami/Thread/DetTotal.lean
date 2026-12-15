module

public import Silmaril.SSA.Krishnaswami.Thread.DetTotal.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/DetTotal.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]

section Trees

variable {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X]

theorem ADiv.proof_diverges_alone (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a) {E : Env 𝔸 W}
    {D : Finset 𝔸} {c : Tree S.R X} {h : W} {q : E.Q} (hnf : ¬ M.Faults c h)
    (hd : M.ADiv E D c h q) : M.Diverges c h := by
  refine ⟨fun c h => ¬ M.Faults c h ∧ ∃ D q, M.ADiv E D c h q, ⟨hnf, D, q, hd⟩, ?_⟩
  rintro c h ⟨hnf, D, q, hd⟩
  rcases hd.unfold with h0 | ⟨w, B, c', w', h', hj, hs, hj', -, hd'⟩
  · exact Or.inl h0
  · have halone : M.Step c h B c' h' :=
      (persInv_acts hW (𝒜 := fun _ : S.Act => True) (X := X) fun a _ => hP a).step_alone
        ⟨acts_true _, hnf⟩ hj hs hj'
    exact Or.inr ⟨B, c', h', halone, fun hf => hnf (Halts.step halone hf), D ∪ B, q, hd'⟩

theorem ARuns.proof_div_alone (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a) {E E' : Env 𝔸 W}
    {D D' : Finset 𝔸} {c c₁ : Tree S.R X} {h h₁ : W} {q q₁ : E.Q} {q' : E'.Q}
    {B N : Finset 𝔸} (r : M.ARuns E D c h q B N c₁ h₁ q₁) :
    ¬ M.Faults c h → M.ADiv E' D' c₁ h₁ q' → M.Diverges c h := by
  induction r with
  | refl D c h q => exact fun hnf hd => hd.proof_diverges_alone hW hP hnf
  | @step D c c' c'' h h' w w' h'' q q'' B B' N hj hs hj' _ _ ih =>
    intro hnf hd
    have halone : M.Step c h B c' h' :=
      (persInv_acts hW (𝒜 := fun _ : S.Act => True) (X := X) fun a _ => hP a).step_alone
        ⟨acts_true _, hnf⟩ hj hs hj'
    exact Diverges.step halone (ih (fun hf => hnf (Halts.step halone hf)) hd)
  | move _ _ _ _ _ ih => exact ih

theorem ADivAt.proof_diverges_alone (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a) {E : Env 𝔸 W}
    {D : Finset 𝔸} {c : Tree S.R X} {h : W} {q q' : E.Q} (hnf : ¬ M.Faults c h)
    (hd : M.ADivAt E D c h q q') : M.Diverges c h := by
  obtain ⟨B, N, c₁, h₁, r, hd'⟩ := aDivAt_iff.1 hd
  exact r.proof_div_alone hW hP hnf hd'

theorem ARuns.proof_ret_along {E : Env 𝔸 W} {x : X} {h₁ : W} {D : Finset 𝔸} {c c₁ : Tree S.R X}
    {h h' : W} {q q₁ : E.Q} {B N : Finset 𝔸} (r : M.ARuns E D c h q B N c₁ h' q₁) :
    ∀ {Dx : Finset 𝔸}, Dx ⊆ D → supp h₁ ⊆ Dx →
      (∀ {B₂ N₂ : Finset 𝔸} {c₂ : Tree S.R X} {h₂ : W} {q₂ : E.Q},
        M.ARuns E D c h q B₂ N₂ c₂ h₂ q₂ → E.Fits h₁ q₂) →
      M.ARuns E Dx (Tree.ret x : Tree S.R X) h₁ q ∅ N (Tree.ret x) h₁ q₁ := by
  induction r with
  | refl D c h q => exact fun _ _ _ => ARuns.refl _ _ _ _
  | @step D c c' c'' h h' w w' h'' q q'' B B' N hj hs hj' hd _ ih =>
    intro Dx hDx hh hfit
    exact ih (hDx.trans Finset.subset_union_left) hh fun r₂ => hfit (ARuns.step hj hs hj' hd r₂)
  | @move D c c'' h w h'' q q' q'' B N N' acc hm hj hd hdh _ ih =>
    intro Dx hDx hh hfit
    obtain ⟨w₁, hj₁⟩ := hfit (ARuns.move hm hj hd hdh (ARuns.refl _ _ _ _))
    exact ARuns.move hm hj₁ (hd.mono_right hDx) (hd.mono_right (hh.trans hDx))
      (ih (Finset.union_subset_union_left hDx) (hh.trans Finset.subset_union_left) fun r₂ =>
        hfit (ARuns.move hm hj hd hdh r₂))

theorem AInfs.proof_ret_along {E : Env 𝔸 W} {x : X} {h₁ : W} {D Dx : Finset 𝔸} {c : Tree S.R X}
    {h : W} {q : E.Q} (hDx : Dx ⊆ D) (hh : supp h₁ ⊆ Dx)
    (hfit : ∀ {B₂ N₂ : Finset 𝔸} {c₂ : Tree S.R X} {h₂ : W} {q₂ : E.Q},
      M.ARuns E D c h q B₂ N₂ c₂ h₂ q₂ → E.Fits h₁ q₂)
    (hi : M.AInfs E D c h q) : M.AInfs E Dx (Tree.ret x : Tree S.R X) h₁ q := by
  refine AInfs.coind (fun Dx t p q => t = Tree.ret x ∧ p = h₁ ∧ supp h₁ ⊆ Dx ∧
    ∃ (D : Finset 𝔸) (c : Tree S.R X) (h : W), Dx ⊆ D ∧ M.AInfs E D c h q ∧
      ∀ {B₂ N₂ : Finset 𝔸} {c₂ : Tree S.R X} {h₂ : W} {q₂ : E.Q},
        M.ARuns E D c h q B₂ N₂ c₂ h₂ q₂ → E.Fits h₁ q₂)
    ⟨rfl, rfl, hh, D, c, h, hDx, hi, hfit⟩ ?_
  rintro Dx t p q ⟨rfl, rfl, hh, D, c, h, hDx, hi, hfit⟩
  obtain ⟨B, N, c₁, h', q₁, N₀, q₂, w, r, hmv, hj, hd, hdh, hi'⟩ := hi.unfold
  have r₁ := r.proof_ret_along (x := x) hDx hh hfit
  have rmv : M.ARuns E (D ∪ B ∪ N) c₁ h' q₁ ∅ (N₀ ∪ ∅) c₁ h' q₂ :=
    ARuns.move hmv hj hd hdh (ARuns.refl _ _ _ _)
  obtain ⟨w₂, hj₂⟩ := hfit (r.trans rmv)
  have hsub : Dx ∪ ∅ ∪ N ⊆ D ∪ B ∪ N := by
    intro a ha
    simp only [Finset.mem_union, Finset.notMem_empty, or_false] at ha ⊢
    rcases ha with ha | ha
    · exact Or.inl (Or.inl (hDx ha))
    · exact Or.inr ha
  refine ⟨∅, N, Tree.ret x, p, q₁, N₀, q₂, w₂, r₁, hmv, hj₂, hd.mono_right hsub,
    hd.mono_right ((hh.trans hDx).trans
      (Finset.subset_union_left.trans Finset.subset_union_left)), rfl, rfl,
    hh.trans (Finset.subset_union_left.trans
      (Finset.subset_union_left.trans Finset.subset_union_left)),
    D ∪ B ∪ N ∪ N₀, c₁, h', Finset.union_subset_union_left hsub, hi', fun r₂ => ?_⟩
  exact hfit (r.trans (ARuns.move hmv hj hd hdh r₂))

section Det

variable {s : Finset 𝔸} {c c' : Tree S.R X} {h : W}

theorem proof_fits_of_exit (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
    {D₀ : Finset 𝔸} (hdet : psiDet M X D₀ c' h) (hnb' : M.NbAt D₀ c' h)
    (htot : ¬ M.Diverges c' h) {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸}
    {q : E.Q} (k : AKnown E D c' h q) (hD₀ : D₀ ⊆ D) (hf : E.Fits h q) {B : Finset 𝔸} {x : X}
    {h₁ : W} (ho : M.AExitsTo E D c' h q ∅ q (Res.mk B (x, h₁))) (hB : Disjoint B D)
    {B' N : Finset 𝔸} {c₁ : Tree S.R X} {h' : W} {q₁ : E.Q}
    (r : M.ARuns E (D ∪ B) c' h q B' N c₁ h' q₁) : E.Fits h₁ q₁ := by
  have hsub : D₀ ∪ supp h ⊆ D ∪ B :=
    (Finset.union_subset hD₀ k.part).trans Finset.subset_union_left
  rcases hnb' E (D ∪ B) q q₁ hsub (k.env.mono Finset.subset_union_left)
      (k.state.mono (Finset.coe_subset.2 Finset.subset_union_left)) hf B' N c₁ h' r with
    ⟨B₂, N₂, x₂, h₂, e⟩ | ⟨B₂, N₂, c₂, h₂, r₂, hd⟩
  · have h1 := e.disjoint
    have h2 := e.names_disjoint
    have e₀ : M.AExits E D c' h q B₂ N₂ x₂ h₂ q₁ := e.change (by
      simp only [Finset.disjoint_left, Finset.mem_union] at *
      grind)
    have heq : Res.mk B₂ (x₂, h₂) = Res.mk B (x, h₁) :=
      psiDet_along_unique hW hP hdet ⟨B₂, x₂, h₂, e₀, rfl⟩ ho
    have hBN : Disjoint B (D ∪ N₂) := by
      simp only [Finset.disjoint_left, Finset.mem_union] at *
      grind
    obtain ⟨B'', e'', -, -⟩ := AExitsTo.exact hE k hBN ∅ ⟨B₂, x₂, h₂, e₀, heq.symm⟩
    exact e''.fits hf
  · exact (htot (r₂.proof_div_alone hW hP (psiDet_safe hdet) hd)).elim

variable (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
  (hP : ∀ a, M.PersAct a) {D₀ : Finset 𝔸} (hc : Supports (↑s : Set 𝔸) c)
  (hc' : Supports (↑s : Set 𝔸) c') (hh : supp h ⊆ s) (hD₀ : D₀ ⊆ s)
  (href : M.RefNom s c c' h) (hnb : psiNb M X D₀ c h) (hdet : psiDet M X D₀ c' h)
  (hnb' : psiNb M X D₀ c' h) (htot : ¬ M.Diverges c' h)

include hE hI hW hP hc hc' hh hD₀ href hnb hdet hnb' htot

theorem proof_exit_first (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q)
    (hs : s ⊆ D) (hN : E.Named D) (hq : Supports (↑D : Set 𝔸) q) (hf : E.Fits h q)
    (F : Finset 𝔸) :
    ∃ (B : Finset 𝔸) (x : X) (h₁ : W), M.AExits E D c h q B ∅ x h₁ q ∧ Disjoint B (D ∪ F) ∧
      supp h₁ ⊆ D ∪ B ∧
      (∀ {B₂ N₂ : Finset 𝔸} {c₂ : Tree S.R X} {h₂ : W} {q₂ : E.Q},
        M.ARuns E (D ∪ B) c' h q B₂ N₂ c₂ h₂ q₂ → E.Fits h₁ q₂) ∧
      ∀ {N : Finset 𝔸} {q'' : E.Q} {o : Res 𝔸 (X × W)},
        M.AExitsTo E D c' h q N q'' o → o = Res.mk B (x, h₁) := by
  have k : AKnown E D c h q := ⟨hN, hc.mono (Finset.coe_subset.2 hs), hh.trans hs, hq⟩
  have k' : AKnown E D c' h q := ⟨hN, hc'.mono (Finset.coe_subset.2 hs), hh.trans hs, hq⟩
  have hsub : D₀ ∪ supp h ⊆ D := Finset.union_subset (hD₀.trans hs) (hh.trans hs)
  rcases (hnb emp h (join_emp h)).2 E.still D q q hsub hN.still hq hf ∅ ∅ c h
      (ARuns.refl (E := E.still) D c h q) with ⟨B₀, N₀, x₀, h₀, e₀⟩ | ⟨B₀, N₀, c₂, h₂, r₂, hd⟩
  · obtain ⟨-, rfl⟩ := e₀.runs.still_state
    obtain ⟨π, hπ, e₁⟩ := AExits.rename hE k.still subset_rfl e₀ (D ∪ F)
    have hπq : π • q = q := hq π fun a ha => hπ a (Finset.mem_coe.1 ha)
    rw [Finset.map_empty] at e₁
    obtain ⟨q', hq', e₁⟩ : ∃ q' : E.Q, q = q' ∧
        M.AExits E.still (D ∪ F) c h q (B₀.map π.toEmbedding) ∅ (π • x₀) (π • h₀) q' :=
      ⟨_, hπq.symm, e₁⟩
    subst hq'
    have e₂ := e₁.of_still
    have hdis := e₂.disjoint
    rw [Finset.union_empty] at hdis
    have e₃ : M.AExits E D c h q (B₀.map π.toEmbedding) ∅ (π • x₀) (π • h₀) q := e₂.change (by
      rw [Finset.union_empty]
      exact hdis.mono_right Finset.subset_union_left)
    have ho' : M.AExitsTo E D c' h q ∅ q (Res.mk (B₀.map π.toEmbedding) (π • x₀, π • h₀)) :=
      href.exits E D q hs hN hq hf ∅ q _ ⟨_, _, _, e₃, rfl⟩
    have hsup : supp (π • h₀) ⊆ D ∪ B₀.map π.toEmbedding := by
      have := (e₃.known hI hW k).part
      rwa [Finset.union_empty] at this
    exact ⟨_, _, _, e₃, hdis, hsup,
      fun r => proof_fits_of_exit hE hW hP hdet (hnb' emp h (join_emp h)).2 htot k' (hD₀.trans hs)
        hf ho' (hdis.mono_right Finset.subset_union_left) r,
      fun ho => psiDet_along_unique hW hP hdet ho ho'⟩
  · have hdv : M.ADivAt E.still D c h q q := r₂.divAt hd
    exact (htot ((href.divAt E.still D q hs hN.still hq hf q hdv).proof_diverges_alone hW hP
      (psiDet_safe hdet))).elim

theorem RefNom.proof_agreeNom_of_det_total : M.AgreeNom s c c' h := by
  refine agreeNom_iff.2 ⟨href, ⟨?_, ?_, ?_, ?_⟩⟩
  · -- the exits
    rintro E _ D q hs hN hq hf N q'' o ⟨B', x', h'', e', rfl⟩
    obtain ⟨B, x, h₁, e, hB, hsup, hfit, huniq⟩ :=
      proof_exit_first hE hI hW hP hc hc' hh hD₀ href hnb hdet hnb' htot E D q hs hN hq hf (B' ∪ N)
    have h1 := e'.disjoint
    have h2 := e'.names_disjoint
    have e'₁ : M.AExits E (D ∪ B) c' h q B' N x' h'' q'' := e'.change (by
      simp only [Finset.disjoint_left, Finset.mem_union] at *
      grind)
    have r₁ := e'₁.runs.proof_ret_along (x := x) subset_rfl hsup hfit
    have r := e.runs.trans (by rwa [Finset.union_empty])
    rw [Finset.union_empty, Finset.empty_union] at r
    exact ⟨B, x, h₁, r.exits rfl, huniq ⟨B', x', h'', e', rfl⟩⟩
  · -- the states covered
    intro E _ D q hs hN hq hf q' hcov
    obtain ⟨B', N, c₁, h'', r'⟩ := aCovers_iff.1 hcov
    obtain ⟨B, x, h₁, e, hB, hsup, hfit, -⟩ :=
      proof_exit_first hE hI hW hP hc hc' hh hD₀ href hnb hdet hnb' htot E D q hs hN hq hf (B' ∪ N)
    have h1 := r'.disjoint
    have h2 := r'.names_disjoint
    have r'₁ : M.ARuns E (D ∪ B) c' h q B' N c₁ h'' q' := r'.change (by
      simp only [Finset.disjoint_left, Finset.mem_union] at *
      grind)
    have r₁ := r'₁.proof_ret_along (x := x) subset_rfl hsup hfit
    exact (e.runs.trans (by rwa [Finset.union_empty])).covers
  · -- the right side does not diverge
    intro E _ D q hs hN hq hf q' hd
    exact (htot (hd.proof_diverges_alone hW hP (psiDet_safe hdet))).elim
  · -- the infinite runs
    intro E _ D q hs hN hq hf hi
    obtain ⟨B, x, h₁, e, hB, hsup, hfit, -⟩ :=
      proof_exit_first hE hI hW hP hc hc' hh hD₀ href hnb hdet hnb' htot E D q hs hN hq hf ∅
    have k' : AKnown E D c' h q := ⟨hN, hc'.mono (Finset.coe_subset.2 hs), hh.trans hs, hq⟩
    have hi₁ : M.AInfs E (D ∪ B) c' h q :=
      hi.change hE hI hW k' subset_rfl Finset.subset_union_left
    have hi₂ := AInfs.proof_ret_along (x := x) subset_rfl hsup hfit hi₁
    exact e.runs.infs (by rwa [Finset.union_empty])

end Det

end Trees

namespace DetCounter

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_smul_freeRet (π : FinPerm 𝔸) : π • freeRet.{u} = freeRet := by
  rw [freeRet, Tree.smul_node]
  exact congrArg (Tree.node aFree) (funext fun _ => Tree.smul_ret π _)

theorem proof_freeRet_step : (mach 𝔸).Step freeRet Tok.held ∅ (Tree.ret PUnit.unit) Tok.absent :=
  ⟨aFree, fun _ => Tree.ret PUnit.unit, _, PUnit.unit, rfl, rfl, rfl, Finset.empty_subset _,
    ⟨∅, fun π _ => proof_smul_freeRet π, Finset.disjoint_empty_left _⟩,
    Finset.disjoint_empty_left _, rfl⟩

theorem proof_step_freeRet {w w₁ : Tok.{u}} {B : Finset 𝔸} {c₁ : Tree sig.{u}.R PUnit.{u + 1}}
    (hs : (mach 𝔸).Step freeRet w B c₁ w₁) :
    w = Tok.held ∧ c₁ = Tree.ret PUnit.unit ∧ w₁ = Tok.absent := by
  obtain ⟨O, b, hst, hmem, rfl⟩ :=
    step_node (a := aFree) (κ := fun _ => Tree.ret PUnit.unit) hs
  obtain ⟨rfl, ho⟩ := step_free hst hmem
  exact ⟨rfl, rfl, mk_snd ho⟩

theorem proof_not_diverges_freeRet : ¬ (mach 𝔸).Diverges freeRet Tok.held := by
  intro hd
  rcases hd.unfold with h0 | ⟨B, c', w', hs, hd⟩
  · exact Tree.bot_ne_node _ _ h0.symm
  obtain ⟨-, rfl, rfl⟩ := proof_step_freeRet hs
  exact (mach 𝔸).not_diverges_ret hd

theorem proof_oneOut_freeRet : (mach 𝔸).OneOut freeRet Tok.held := by
  refine ⟨?_, Or.inr ⟨Res.mk (∅ ∪ ∅) (PUnit.unit, Tok.absent),
    ⟨_, _, _, Exits.step proof_freeRet_step (Exits.ret _ _), rfl⟩, proof_not_diverges_freeRet, ?_⟩⟩
  · rintro ⟨c₁, w₁, a, κ, hr, rfl, hst⟩
    rcases reaches_cases hr with ⟨h1, rfl⟩ | ⟨B, c', w', hs, hr⟩
    · obtain rfl := Tree.node_act_inj
        (h1 : Tree.node a κ = Tree.node aFree fun _ => Tree.ret PUnit.unit)
      cases hst
    · obtain ⟨-, rfl, rfl⟩ := proof_step_freeRet hs
      rcases reaches_cases hr with ⟨h1, rfl⟩ | ⟨B, c', w', hs, hr⟩
      · exact Tree.ret_ne_node _ _ _ h1.symm
      · exact (mach 𝔸).not_step_ret hs
  · rintro o ⟨B, x, w', he, rfl⟩
    rcases exits_cases he with ⟨h1, -⟩ | ⟨B₁, B₂, c₁, w₁, hs, he⟩
    · exact absurd h1.symm (Tree.ret_ne_node _ _ _)
    obtain ⟨-, rfl, rfl⟩ := proof_step_freeRet hs
    rcases exits_cases he with ⟨-, rfl⟩ | ⟨B₁, B₂, c₁, w₁, hs, he⟩
    · exact Res.mk_congr (x := (PUnit.unit, Tok.absent)) fun a ha => by
        rw [supp_out] at ha; simp at ha
    · exact absurd hs (mach 𝔸).not_step_ret

theorem proof_runs_freeRet_inv {E : Env 𝔸 Tok.{u}} {D B N : Finset 𝔸}
    {c c₁ : Tree sig.{u}.R PUnit.{u + 1}} {h h₁ : Tok.{u}} {q q₁ : E.Q}
    (r : (mach 𝔸).ARuns E D c h q B N c₁ h₁ q₁) :
    (c = freeRet ∧ h = Tok.held ∧ E.Fits Tok.held q) ∨ c = Tree.ret PUnit.unit →
      (c₁ = freeRet ∧ h₁ = Tok.held ∧ E.Fits Tok.held q₁) ∨ c₁ = Tree.ret PUnit.unit := by
  induction r with
  | refl D c h q => exact id
  | step hj hs hj' _ _ ih =>
    rintro (⟨rfl, -, -⟩ | rfl)
    · exact ih (Or.inr (proof_step_freeRet hs).2.1)
    · exact ((mach 𝔸).not_step_ret hs).elim
  | move hm hj _ _ _ ih =>
    rintro (⟨rfl, rfl, -⟩ | rfl)
    · exact ih (Or.inl ⟨rfl, rfl, _, hj⟩)
    · exact ih (Or.inr rfl)

theorem proof_psiNb_freeRet (D : Finset 𝔸) : (mach 𝔸).psiNb PUnit D freeRet Tok.held := by
  intro g w hj
  obtain ⟨-, rfl⟩ := join_held hj
  refine ⟨proof_oneOut_freeRet.1, fun E _ D₁ q q' _ _ _ hf B N c₁ h' r => ?_⟩
  rcases proof_runs_freeRet_inv r (Or.inl ⟨rfl, rfl, hf⟩) with ⟨rfl, rfl, w, hw⟩ | rfl
  · obtain ⟨hg, rfl⟩ := join_held hw
    exact Or.inl ⟨_, _, PUnit.unit, Tok.absent,
      (r.trans (ARuns.step (Or.inr ⟨hg, rfl⟩) proof_freeRet_step (Or.inr ⟨hg, rfl⟩)
        (Finset.disjoint_empty_left _) (ARuns.refl _ _ _ _))).exits rfl⟩
  · exact Or.inl ⟨B, N, PUnit.unit, h', r.exits rfl⟩

end DetCounter

end Machine

end SSA
