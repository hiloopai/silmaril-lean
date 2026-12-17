module

public import Silmaril.SSA.KrishnaswamiUnifForward.Thread.PoolSidesPE.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridge.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSidesPEFalse.lean
   Revision eacde6ef2bf24484bb990e54ee63f9546111c73c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Veacde6ef.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.Vc314fd3e.SC.Pool
open _root_.SSA.V710257e1.SC.Pool (SafeActs)
open _root_.SSA.SC.Pool.Script (Mv)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

theorem Script.proof_reach_recs
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
    {G : Finset 𝔸} {H : Set (SHist 𝔸 W Fml X)}
    {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × SHist 𝔸 W Fml X}
    (h : (sys M sem (Env.script G H)).Reach s s') :
    s.1 ⊆ s'.1 ∧ ∃ L : List (SRec 𝔸 W Fml X), s'.2.2.recs = s.2.2.recs ++ L ∧
      ∀ r ∈ L, Disjoint r.made s.1 := by
  induction h with
  | refl => exact ⟨Finset.Subset.refl _, [], by simp, by simp⟩
  | @tail v₁ v₂ _ ht ih =>
    obtain ⟨hD, L, hL, hLd⟩ := ih
    obtain ⟨D₁, σ₁, q₁⟩ := v₁
    obtain ⟨D₂, σ₂, q₂⟩ := v₂
    rcases ht with hs | ⟨acc, hm⟩
    · have hs' : EStep M sem SHist.part (D₁, σ₁, q₁) (D₂, σ₂, q₂) := hs
      cases hs' with
      | mk _ _ _ =>
        exact ⟨hD.trans (Finset.subset_union_left.trans Finset.subset_union_left), L, hL, hLd⟩
    · have hm' : EMove sem SHist.part (fun q B N l q' => Script.Mv G H q B N l acc q')
        (D₁, σ₁, q₁) (D₂, σ₂, q₂) := hm
      cases hm' with
      | @mk _ _ _ _ _ B N l z _ hmv _ _ hd =>
        obtain ⟨r, rfl, rfl, -, -, -, -⟩ := hmv
        refine ⟨hD.trans (Finset.subset_union_left.trans Finset.subset_union_left), L ++ [r], ?_,
          fun r' hr' => ?_⟩
        · show (q₁.recs ++ [r]) = _
          rw [hL, List.append_assoc]
        · rcases List.mem_append.1 hr' with h1 | h1
          · exact hLd r' h1
          · rw [List.mem_singleton] at h1
            subst h1
            exact (hd.mono_right Finset.subset_union_left).mono_right hD

theorem proof_sdCut_reach_bot
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
    {L : SSA.Pool.Env 𝔸 W Fml X} {π : FinPerm 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸}
    {p : Part 𝔸 W Fml} {o : Option Fml} {D : Finset 𝔸} {q : L.Q}
    {v : (Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q) × Finset 𝔸 × Finset 𝔸}
    (h : (sdCut M sem L π).Reach ((D, Cfg.one T t ⊥ p o, q), ∅, ∅) v) :
    v.1.2.1.pool = FMap.single t (⊥, p) := by
  induction h with
  | refl => rfl
  | @tail v₁ v₂ _ ht ih =>
    obtain ⟨⟨D₁, σ₁, q₁⟩, PL₁, PT₁⟩ := v₁
    obtain ⟨⟨D₂, σ₂, q₂⟩, PL₂, PT₂⟩ := v₂
    rcases ht with ⟨⟨hs, -⟩, -⟩ | ⟨acc, ⟨⟨hm, -⟩, -⟩⟩
    · exfalso
      have hs' : EStep M sem L.part (D₁, σ₁, q₁) (D₂, σ₂, q₂) := hs
      cases hs' with
      | @mk _ _ _ _ t₁ B N z _ hst _ =>
        have hb : ∀ e : Tree (thrSigF 𝔸 Fml S).R X × Part 𝔸 W Fml,
            σ₁.pool.val t₁ = some e → e.1 = ⊥ := by
          intro e he
          have e1 : σ₁.pool = FMap.single t (⊥, p) := ih
          rw [e1] at he
          by_cases ht : t₁ = t
          · subst ht
            rw [FMap.val_single_self] at he
            rw [← Option.some.inj he]
          · rw [FMap.val_single_of_ne ht] at he
            cases he
        cases hst with
        | base ht => exact Tree.bot_ne_node _ _ (hb _ ht).symm
        | fork ht => exact Tree.bot_ne_node _ _ (hb _ ht).symm
        | stop ht => exact Tree.bot_ne_node _ _ (hb _ ht).symm
        | stopRest ht => exact Tree.bot_ne_node _ _ (hb _ ht).symm
        | ret ht => exact Tree.bot_ne_ret _ (hb _ ht).symm
        | join ht => exact Tree.bot_ne_node _ _ (hb _ ht).symm
        | detach ht => exact Tree.bot_ne_node _ _ (hb _ ht).symm
        | newlock ht => exact Tree.bot_ne_node _ _ (hb _ ht).symm
        | acquire ht => exact Tree.bot_ne_node _ _ (hb _ ht).symm
        | release ht => exact Tree.bot_ne_node _ _ (hb _ ht).symm
        | destroy ht => exact Tree.bot_ne_node _ _ (hb _ ht).symm
    · have hm' : EMove sem L.part (fun q B N l q' => L.move q B N l acc q') (D₁, σ₁, q₁)
          (D₂, σ₂, q₂) := hm
      cases hm' with
      | @mk _ _ _ _ _ B N l z _ _ hmv _ _ =>
        have e1 : σ₁.pool = FMap.single t (⊥, p) := ih
        cases hmv with
        | quiet _ => exact e1
        | node _ _ => exact e1
        | cont _ _ _ => exact e1

theorem proof_peOk_false {own : W → Finset 𝔸} (hP : PEHyp M sem own) : ¬ PEOk (X := X) M sem own := by
  intro hPE
  -- three names
  obtain ⟨t, -⟩ := Infinite.exists_notMem_finset (∅ : Finset 𝔸)
  obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset ({t} : Finset 𝔸)
  obtain ⟨u', hu'⟩ := Infinite.exists_notMem_finset ({t, u} : Finset 𝔸)
  have hut : u ≠ t := fun e => hu (by rw [e]; exact Finset.mem_singleton_self t)
  have hu't : u' ≠ t := fun e => hu' (by rw [e]; simp)
  have hu'u : u' ≠ u := fun e => hu' (by rw [e]; simp)
  set π : FinPerm 𝔸 := FinPerm.swap u u' with hπ
  -- the script: one quiet move that makes `u`
  set r : SRec 𝔸 W Fml X := ⟨{u}, .quiet, false, emp⟩ with hr
  set h₀ : SHist 𝔸 W Fml X := ⟨emp, []⟩ with hh₀
  set H : Set (SHist 𝔸 W Fml X) := {h₀, h₀.snoc r} with hH
  have hok : Script.Ok (∅ : Finset 𝔸) H := by
    refine ⟨fun h r' hm => ?_, fun h r' hm s _ _ => ?_⟩
    · rcases hm with hm | hm
      · exact absurd (congrArg (fun x : SHist 𝔸 W Fml X => x.recs.length) hm) (by simp [hh₀, SHist.snoc])
      · obtain ⟨-, rfl⟩ := SHist.snoc_inj hm
        show MvLbl.made (MvLbl.quiet : MvLbl 𝔸 W Fml X) ⊆ _
        exact Finset.empty_subset _
    · rcases hm with hm | hm
      · exact absurd (congrArg (fun x : SHist 𝔸 W Fml X => x.recs.length) hm) (by simp [hh₀, SHist.snoc])
      · obtain ⟨-, rfl⟩ := SHist.snoc_inj hm
        intro ρ hρ
        have hρu : ρ u = u := hρ u (Finset.mem_coe.2 (Finset.mem_union_left _
          (Finset.mem_union_right _ (by rw [hr]; exact Finset.mem_singleton_self u))))
        rw [SRec.smul_def]
        simp only [hr, NomSepAlg.smul_emp]
        refine _root_.SSA.SC.Pool.SRec.mk.injEq _ _ _ _ _ _ _ _ ▸ ⟨?_, rfl, rfl, rfl⟩
        rw [Finset.map_singleton]
        exact congrArg _ hρu
  set D : Finset 𝔸 := {t} with hD
  set T : Tbl 𝔸 W Fml := Tbl.nil with hT
  set c : Tree (thrSigF 𝔸 Fml S).R X := ⊥ with hc
  set σ : Cfg 𝔸 S W Fml X := Cfg.one T t c emp none with hσ
  have hfit0 : FitsAt sem σ (emp : Part 𝔸 W Fml)
      ((emp, (optTok W t (none : Option Fml)).2) : Part 𝔸 W Fml) :=
    fitsAt_one (sem := sem) (S := S) (X := X) (t := t) (c := c) (o := none) (join_emp emp)
  have hS : Start (Env.script (∅ : Finset 𝔸) H) D T t emp none h₀ := by
    refine ⟨(Env.script_named hok).mono (Finset.empty_subset _), Finset.mem_singleton_self t,
      Tbl.supports_nil, by simp [NomSepAlg.supp_emp], fun Q hQ => absurd hQ (by simp), fun ρ _ => ?_⟩
    show (⟨ρ • emp, ([] : List (SRec 𝔸 W Fml X)).map (ρ • ·)⟩ : SHist 𝔸 W Fml X) = h₀
    simp [hh₀, NomSepAlg.smul_emp]
  -- the run: the quiet move
  have hzsupp : supp (𝔸 := 𝔸) ((emp, (optTok W t (none : Option Fml)).2) : Part 𝔸 W Fml).1 = ∅ :=
    NomSepAlg.supp_emp
  have hmove : (sdCut M sem (Env.script (∅ : Finset 𝔸) H) π).move ((D, σ, h₀), ∅, ∅) false
      ((D ∪ {u} ∪ ∅, σ, h₀.snoc r), ∅, ∅) := by
    refine ⟨⟨?_, fun ℓ => by simp, fun a => by simp⟩, ⟨fun ℓ hℓ => by simp at hℓ,
      fun a ha => by simp at ha, fun t' x p' ho _ => ?_⟩⟩
    · have := EMove.mk (sem := sem) (part := SHist.part)
        (mv := fun q B N l q' => Script.Mv (∅ : Finset 𝔸) H q B N l false q')
        (D := D) (σ := σ) (σ' := σ) (q := h₀) (q' := h₀.snoc r) (B := {u}) (N := {u})
        (l := .quiet) hfit0
        ⟨r, rfl, rfl, Finset.Subset.refl _, rfl, rfl, 1, fun _ _ => rfl, _, Or.inr rfl,
          (one_smul _ _).symm⟩
        (Move.quiet rfl) ⟨_, hfit0⟩ ?_
      · rw [hzsupp] at this
        exact this
      · rw [hzsupp, Finset.union_empty, hD]
        exact Finset.disjoint_singleton.2 hut
    · exfalso
      have : σ.out.val t' = none := rfl
      rw [this] at ho
      cases ho
  have hreach : (sdCut M sem (Env.script (∅ : Finset 𝔸) H) π).Reach ((D, σ, h₀), ∅, ∅)
      ((D ∪ {u} ∪ ∅, σ, h₀.snoc r), ∅, ∅) :=
    Relation.ReflTransGen.single (Or.inr ⟨false, hmove⟩)
  have hsafe : ∀ v, (sdCut M sem (Env.script (∅ : Finset 𝔸) H) π).Reach ((D, σ, h₀), ∅, ∅) v →
      SafeActs M v.1.2.1 := by
    intro v hv t₁ k v₀ κ p₁ ht
    have e1 := proof_sdCut_reach_bot hv
    rw [e1] at ht
    by_cases h1 : t₁ = t
    · subst h1
      rw [FMap.val_single_self] at ht
      exact (Tree.bot_ne_node _ _ (congrArg Prod.fst (Option.some.inj ht))).elim
    · rw [FMap.val_single_of_ne h1] at ht
      cases ht
  have hfitS : Fits sem (Cfg.one T t c emp none) h₀.part := ⟨_, hfit0⟩
  have hu'D₁ : u' ∉ D ∪ {u} ∪ ∅ := by
    rw [Finset.union_empty, hD]
    intro h1
    rcases Finset.mem_union.1 h1 with h2 | h2
    · exact hu't (Finset.mem_singleton.1 h2)
    · exact hu'u (Finset.mem_singleton.1 h2)
  have hπt : π t = t := FinPerm.swap_apply_of_ne_of_ne hut.symm hu't.symm
  obtain ⟨D₁', σ₁', hR, -, -⟩ := hPE hP (∅ : Finset 𝔸) H u u' D T t c emp none h₀ (D ∪ {u} ∪ ∅) σ
    (h₀.snoc r) ∅ ∅ hok hS hfitS hu'D₁ (NomSepAlg.smul_emp π) hπt rfl hsafe hreach
  -- the renamed run has to make `u'`, which it knows
  obtain ⟨-, L, hL, hLd⟩ := Script.proof_reach_recs hR
  have e1 : (π • h₀.snoc r).recs = [π • r] := by simp [SHist.smul_def, SHist.snoc, hh₀]
  have e0 : (π • h₀).recs = [] := by simp [SHist.smul_def, hh₀]
  have e2 : L = [π • r] := by
    have := hL
    simp only at this
    rw [e1, e0, List.nil_append] at this
    exact this.symm
  have hd := hLd (π • r) (by rw [e2]; exact List.mem_singleton_self _)
  have : u' ∈ (π • r).made := by
    show u' ∈ ({u} : Finset 𝔸).map π.toEmbedding
    rw [Finset.map_singleton]
    show u' ∈ ({π u} : Finset 𝔸)
    rw [hπ, FinPerm.swap_apply_left]
    exact Finset.mem_singleton_self _
  exact Finset.disjoint_left.1 hd this (Finset.mem_union_right _ (Finset.mem_singleton_self _))

end SSA.Veacde6ef.SC.Pool
