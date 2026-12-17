module

public import Silmaril.SSA.KrishnaswamiPoolScript.Thread.PoolScript.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolScript.lean
   Revision e305ed935aa76ad0d3cbd30c7c9f76ce48d1cd1f. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.SC.Pool.Proofs

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

open _root_.SSA.SC.Pool.SHist _root_.SSA.SC.Pool.Script

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
  [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

namespace SHist

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem smul_snoc (π : FinPerm 𝔸) (h : SHist 𝔸 W Fml X) (r : SRec 𝔸 W Fml X) :
    π • h.snoc r = (π • h).snoc (π • r) := by
  simp [smul_def, snoc]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem part_smul (π : FinPerm 𝔸) (h : SHist 𝔸 W Fml X) : (π • h).part = π • h.part := by
  rw [smul_def]
  unfold part
  rw [List.getLast?_map]
  cases h.recs.getLast? <;> rfl

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
theorem snoc_inj {h h' : SHist 𝔸 W Fml X} {r r' : SRec 𝔸 W Fml X} (e : h.snoc r = h'.snoc r') :
    h = h' ∧ r = r' := by
  cases h
  cases h'
  simp only [snoc, SHist.mk.injEq] at e
  obtain ⟨e1, e2⟩ := e
  obtain ⟨e3, e4⟩ := List.append_inj' e2 rfl
  exact ⟨by rw [e1, e3], by simpa using e4⟩

omit [Infinite 𝔸] in
theorem supports_snoc {s : Set 𝔸} {h : SHist 𝔸 W Fml X} {r : SRec 𝔸 W Fml X}
    (hh : Supports s h) (hr : Supports s r) : Supports s (h.snoc r) := fun π hπ => by
  rw [smul_snoc, hh π hπ, hr π hπ]

end SHist

namespace Script

variable {G : Finset 𝔸} {H : Set (SHist 𝔸 W Fml X)}

omit [Infinite 𝔸] in
theorem Mv.smul {q q' : SHist 𝔸 W Fml X} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X} {acc : Bool}
    (h : Mv G H q B N l acc q') (π : FinPerm 𝔸) (hπ : ∀ a ∈ G, π a = a) :
    Mv G H (π • q) (B.map π.toEmbedding) (N.map π.toEmbedding) (π • l) acc (π • q') := by
  obtain ⟨r, rfl, rfl, hBN, rfl, rfl, π₀, hπ₀, h, hh, e⟩ := h
  refine ⟨π • r, SHist.smul_snoc π q r, rfl, Finset.map_subset_map.2 hBN, rfl, rfl, π * π₀,
    fun a ha => ?_, h, hh, ?_⟩
  · rw [FinPerm.mul_apply, hπ₀ a ha, hπ a ha]
  · rw [e, mul_smul]

omit [Infinite 𝔸] in
theorem Mv.back {q q' : SHist 𝔸 W Fml X} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X} {acc : Bool}
    (h : Mv G H q B N l acc q') :
    ∃ (r : SRec 𝔸 W Fml X) (π₀ : FinPerm 𝔸), q' = q.snoc r ∧ r.made = B ∧ B ⊆ N ∧
      r.lbl = l ∧ r.acc = acc ∧ (∀ a ∈ G, π₀ a = a) ∧ (π₀⁻¹ • q).snoc (π₀⁻¹ • r) ∈ H := by
  obtain ⟨r, rfl, rfl, hBN, rfl, rfl, π₀, hπ₀, h, hh, e⟩ := h
  refine ⟨r, π₀, rfl, rfl, hBN, rfl, rfl, hπ₀, ?_⟩
  rw [← SHist.smul_snoc, e, inv_smul_smul]
  exact hh

omit [Infinite 𝔸] in
theorem Mv.known {q q' : SHist 𝔸 W Fml X} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    {acc : Bool} (h : Mv G H q B N l acc q') : B ⊆ N := by
  obtain ⟨r, π₀, -, -, hBN, -⟩ := Mv.back h
  exact hBN

theorem Mv.fresh (hH : Ok G H) {q q' : SHist 𝔸 W Fml X} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    {acc : Bool} (h : Mv G H q B N l acc q') : l.made ⊆ B := by
  obtain ⟨r, π₀, -, rfl, -, rfl, -, -, hh⟩ := Mv.back h
  have h2 : (π₀⁻¹ • r.lbl).made ⊆ r.made.map π₀⁻¹.toEmbedding := hH.fresh _ _ hh
  rw [MvLbl.made_smul] at h2
  exact Finset.map_subset_map.1 h2

theorem Mv.made (hH : Ok G H) {q q' : SHist 𝔸 W Fml X} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    {acc : Bool} (h : Mv G H q B N l acc q') {s : Finset 𝔸} (hG : G ⊆ s)
    (hq : Supports (↑s : Set 𝔸) q) :
    Supports (↑(s ∪ B ∪ l.given) : Set 𝔸) q' ∧ Supports (↑(s ∪ B ∪ l.given) : Set 𝔸) l := by
  obtain ⟨r, π₀, rfl, rfl, -, rfl, -, hπ₀, hh⟩ := Mv.back h

  have hq' : Supports (↑(s.map π₀⁻¹.toEmbedding) : Set 𝔸) (π₀⁻¹ • q) := by
    rw [Finset.coe_map]
    exact hq.smul π₀⁻¹
  have hG' : G ⊆ s.map π₀⁻¹.toEmbedding := fun a ha => by
    rw [FinPerm.mem_map, inv_inv, hπ₀ a ha]
    exact hG ha
  have h1 := (hH.made _ _ hh _ hG' hq').smul π₀
  have e1 : (π₀⁻¹ • r).made = r.made.map π₀⁻¹.toEmbedding := rfl
  have e2 : (π₀⁻¹ • r).lbl = π₀⁻¹ • r.lbl := rfl
  have e3 : (⇑π₀ '' ↑((s ∪ r.made ∪ r.lbl.given).map π₀⁻¹.toEmbedding) : Set 𝔸)
      = ↑(s ∪ r.made ∪ r.lbl.given) := by
    have := Finset.coe_map π₀.toEmbedding ((s ∪ r.made ∪ r.lbl.given).map π₀⁻¹.toEmbedding)
    rw [FinPerm.map_inv_map] at this
    exact this.symm
  rw [smul_inv_smul, e1, e2, MvLbl.given_smul, ← Finset.map_union, ← Finset.map_union,
    e3] at h1
  exact ⟨SHist.supports_snoc (hq.mono (Finset.coe_subset.2
    (Finset.subset_union_left.trans Finset.subset_union_left))) h1,
    fun π hπ => congrArg SRec.lbl (h1 π hπ)⟩

end Script

theorem Env.script_named {G : Finset 𝔸} {H : Set (SHist 𝔸 W Fml X)} (hH : Script.Ok G H) :
    (Env.script G H).Named G where
  part π _ q := SHist.part_smul π q
  move π hπ _ _ _ _ _ _ h := Script.Mv.smul h π hπ
  known _ _ _ _ _ _ := Script.Mv.known
  fresh _ _ _ _ _ _ := Script.Mv.fresh hH
  made _ _ _ _ _ _ _ hG hq h := Script.Mv.made hH h hG hq

omit [DecidableEq 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
theorem subset_of_map_fixed {s B : Finset 𝔸}
    (h : ∀ π : FinPerm 𝔸, (∀ a ∈ s, π a = a) → B.map π.toEmbedding = B) : B ⊆ s := by
  classical
  intro b hb
  by_contra hbs
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (s ∪ B)
  have hcs : c ∉ s := fun h1 => hc (Finset.mem_union_left _ h1)
  have hcB : c ∉ B := fun h1 => hc (Finset.mem_union_right _ h1)
  have e := h (FinPerm.swap b c) fun a ha =>
    FinPerm.swap_apply_of_ne_of_ne (fun e => hbs (e ▸ ha)) (fun e => hcs (e ▸ ha))
  have : c ∈ B.map (FinPerm.swap b c).toEmbedding := by
    rw [FinPerm.mem_map, FinPerm.swap_inv, FinPerm.swap_apply_right]
    exact hb
  rw [e] at this
  exact hcB this

namespace SHist

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
theorem Pre.refl (h : SHist 𝔸 W Fml X) : Pre h h := ⟨rfl, List.prefix_refl _⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
theorem Pre.trans {h₁ h₂ h₃ : SHist 𝔸 W Fml X} (h : Pre h₁ h₂) (h' : Pre h₂ h₃) : Pre h₁ h₃ :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
theorem pre_snoc (h : SHist 𝔸 W Fml X) (r : SRec 𝔸 W Fml X) : Pre h (h.snoc r) :=
  ⟨rfl, List.prefix_append _ _⟩

omit [Infinite 𝔸] in
theorem supports_of_snoc {s : Set 𝔸} {h : SHist 𝔸 W Fml X} {r : SRec 𝔸 W Fml X}
    (hs : Supports s (h.snoc r)) : Supports s h ∧ Supports s r :=
  ⟨fun π hπ => (snoc_inj ((smul_snoc π h r).symm.trans (hs π hπ))).1,
    fun π hπ => (snoc_inj ((smul_snoc π h r).symm.trans (hs π hπ))).2⟩

end SHist

namespace Script

variable {E : _root_.SSA.Pool.Env 𝔸 W Fml X}

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
theorem Gen.part {q₀ q : E.Q} {h : SHist 𝔸 W Fml X} (hg : Gen E q₀ h q) : h.part = E.part q := by
  cases hg with
  | nil => rfl
  | snoc hg hm => simp [SHist.part, SHist.snoc]

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
theorem Gen.of_snoc {q₀ q' : E.Q} {h : SHist 𝔸 W Fml X} {r : SRec 𝔸 W Fml X}
    (hg : Gen E q₀ (h.snoc r) q') :
    ∃ q N, Gen E q₀ h q ∧ E.move q r.made N r.lbl r.acc q' ∧ r.part = E.part q' := by
  generalize e : h.snoc r = h' at hg
  cases hg with
  | nil =>
    have := congrArg SHist.recs e
    simp [SHist.snoc] at this
  | @snoc h₁ q q' B N l acc hg hm =>
    obtain ⟨rfl, rfl⟩ := SHist.snoc_inj e
    exact ⟨q, N, hg, hm, rfl⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
theorem Gen.pre {q₀ q : E.Q} {h h₁ : SHist 𝔸 W Fml X} (hg : Gen E q₀ h q) (hp : h₁.Pre h) :
    h₁ ∈ hists E q₀ := by
  induction hg with
  | nil =>
    obtain ⟨i, r⟩ := h₁
    obtain ⟨e1, e2⟩ := hp
    simp only [List.prefix_nil] at e2
    simp only at e1
    subst e1 e2
    exact ⟨q₀, .nil⟩
  | @snoc h q q' B N l acc hg hm ih =>
    obtain ⟨i, rs⟩ := h₁
    obtain ⟨e1, e2⟩ := hp
    simp only [SHist.snoc] at e1 e2
    rcases List.prefix_concat_iff.1 (by simpa using e2) with e3 | e3
    · subst e1 e3
      exact ⟨q', .snoc hg hm⟩
    · exact ih ⟨e1, e3⟩

variable [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

theorem Gen.supports (hN : E.Named G) {q₀ q : E.Q} (hq₀ : Supports (↑G : Set 𝔸) q₀)
    {h : SHist 𝔸 W Fml X} (hg : Gen E q₀ h q) {s : Finset 𝔸} (hG : G ⊆ s)
    (hs : Supports (↑s : Set 𝔸) h) : Supports (↑s : Set 𝔸) q := by
  induction hg with
  | nil => exact hq₀.mono (Finset.coe_subset.2 hG)
  | @snoc h q q' B N l acc hg hm ih =>
    obtain ⟨hs1, hs2⟩ := SHist.supports_of_snoc hs
    have hB : B ⊆ s := subset_of_map_fixed fun π hπ =>
      congrArg SRec.made (hs2 π fun a ha => hπ a (Finset.mem_coe.1 ha))
    have hl : l.given ⊆ s := (MvLbl.given_subset_names l).trans
      (MvLbl.supports_iff.1 fun π hπ => congrArg SRec.lbl (hs2 π hπ))
    refine ((hN.made s q B N l acc q' hG (ih hs1) hm).1).mono (Finset.coe_subset.2 ?_)
    exact Finset.union_subset (Finset.union_subset (Finset.Subset.refl _) hB) hl

theorem hists_ok (hN : E.Named G) {q₀ : E.Q} (hq₀ : Supports (↑G : Set 𝔸) q₀) :
    Ok G (hists E q₀) where
  fresh h r := by
    rintro ⟨q', hg⟩
    obtain ⟨q, N, -, hm, -⟩ := Gen.of_snoc hg
    exact hN.fresh _ _ _ _ _ _ hm
  made h r := by
    rintro ⟨q', hg⟩ s hG hs
    obtain ⟨q, N, hg₁, hm, hp⟩ := Gen.of_snoc hg
    obtain ⟨h1, h2⟩ := hN.made s q _ N _ _ q' hG (Gen.supports hN hq₀ hg₁ hG hs) hm
    intro π hπ
    have e1 : r.made.map π.toEmbedding = r.made := FinPerm.map_eq_of_fixes fun a ha =>
      hπ a (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_right _ ha)))
    have e2 : π • r.part = r.part := by
      rw [hp, ← hN.part π (fun a ha => hπ a (Finset.mem_coe.2 (Finset.mem_union_left _
        (Finset.mem_union_left _ (hG ha))))), h1 π hπ]
    rw [SRec.smul_def, e1, h2 π hπ, e2]

theorem Ok.anti {H H' : Set (SHist 𝔸 W Fml X)} (h : Ok G H) (hH : H' ⊆ H) : Ok G H' :=
  ⟨fun h₁ r hr => h.fresh h₁ r (hH hr), fun h₁ r hr => h.made h₁ r (hH hr)⟩

end Script

section Replay

variable {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {E : _root_.SSA.Pool.Env 𝔸 W Fml X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
theorem Script.replay
    (hkn : ∀ q B N l acc q', E.move q B N l acc q' → B ⊆ N) {q₀ q : E.Q}
    {h : SHist 𝔸 W Fml X} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}
    (hg : Script.Gen E q₀ h q) {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hr : (sys M sem E).Reach (D, σ, q) u') :
    ∃ h', Script.Gen E q₀ h' u'.2.2 ∧ h.Pre h' ∧ ∀ (G : Finset 𝔸) (H : Set (SHist 𝔸 W Fml X)),
      (∀ h₁ : SHist 𝔸 W Fml X, h₁.Pre h' → h₁ ∈ H) →
        (sys M sem (Env.script G H)).Reach (D, σ, h) (u'.1, u'.2.1, h') := by
  induction hr with
  | refl => exact ⟨h, hg, SHist.Pre.refl h, fun _ _ _ => Sys.Reach.refl _⟩
  | @tail u₁ u₂ hr₁ ht ih =>
    obtain ⟨h₁, hg₁, hp₁, ih₁⟩ := ih
    have e : SHist.part h₁ = E.part u₁.2.2 := Script.Gen.part hg₁
    rcases ht with hs | ⟨acc, hm⟩
    · have hs' : EStep M sem E.part u₁ u₂ := hs
      cases hs' with
      | @mk D₁ σ₁ σ₂ q₁ t B N z hFit hstep hd =>
        refine ⟨h₁, hg₁, hp₁, fun G H hH => (ih₁ G H hH).tail (Or.inl ?_)⟩
        show EStep M sem SHist.part (D₁, σ₁, h₁) (_, σ₂, h₁)
        refine EStep.mk (z := z) (t := t) (B := B) (N := N) ?_ ?_ hd
        · rw [e]; exact hFit
        · show Step M sem σ₁ (SHist.part h₁) t B N σ₂
          rw [e]; exact hstep
    · have hm' : EMove sem E.part (fun q B N l q' => E.move q B N l acc q') u₁ u₂ := hm
      cases hm' with
      | @mk D₁ σ₁ σ₂ q₁ q₂ B N l z hFit hmv hmove hfit hd =>
        have hg₂ := Script.Gen.snoc hg₁ hmv
        have e' : SHist.part (h₁.snoc ⟨B, l, acc, E.part q₂⟩) = E.part q₂ := Script.Gen.part hg₂
        refine ⟨_, hg₂, SHist.Pre.trans hp₁ (SHist.pre_snoc _ _), fun G H hH =>
          (ih₁ G H fun h₂ hh₂ => hH h₂ (SHist.Pre.trans hh₂ (SHist.pre_snoc _ _))).tail
            (Or.inr ⟨acc, ?_⟩)⟩
        show EMove sem SHist.part (fun q B N l q' => Script.Mv G H q B N l acc q')
          (D₁, σ₁, h₁) (_, σ₂, h₁.snoc ⟨B, l, acc, E.part q₂⟩)
        refine EMove.mk (z := z) (B := B) (N := N) (l := l) ?_ ?_ ?_ ?_ hd
        · rw [e]; exact hFit
        · exact ⟨_, rfl, rfl, hkn _ _ _ _ _ _ hmv, rfl, rfl, 1, fun _ _ => rfl, _,
            hH _ (SHist.Pre.refl _), (one_smul _ _).symm⟩
        · rw [e, e']; exact hmove
        · rw [e']; exact hfit

end Replay

end SSA.SC.Pool.Proofs
