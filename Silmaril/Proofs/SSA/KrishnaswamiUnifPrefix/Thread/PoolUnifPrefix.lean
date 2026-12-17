module

public import Silmaril.SSA.KrishnaswamiPoolScript.Thread.PoolUnifSecret.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolUnifPrefix.lean
   Revision dc3d317947fdbd82d63c40be66322a379f4c297c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA
open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

theorem Script.proof_recs_apart {G U : Finset 𝔸} {H : Set (SHist 𝔸 W Fml X)} (hU : U ⊆ G)
    (hH : ∀ h ∈ H, ∀ r ∈ h.recs, ∀ a ∈ r.lbl.names, a ∈ U → a ∈ r.lbl.given) :
    ∀ q B N l acc q', (Env.script G H).move q B N l acc q' →
      ∀ a ∈ l.names, a ∈ U → a ∈ l.given := by
  intro q B N l acc q' hm a ha haU
  have hm' : Script.Mv G H q B N l acc q' := hm
  obtain ⟨r, π₀, -, -, -, rfl, -, hπ₀, hh⟩ := hm'.back
  have hmem : π₀⁻¹ • r ∈ ((π₀⁻¹ • q).snoc (π₀⁻¹ • r)).recs := by
    simp [SHist.snoc]
  have e1 : (π₀⁻¹ • r).lbl = π₀⁻¹ • r.lbl := rfl
  have h1 : a ∈ (π₀⁻¹ • r).lbl.names := by
    rw [e1, MvLbl.names_smul, FinPerm.mem_map, inv_inv, hπ₀ a (hU haU)]
    exact ha
  have h2 := hH _ hh _ hmem a h1 haU
  rw [e1, MvLbl.given_smul, FinPerm.mem_map, inv_inv, hπ₀ a (hU haU)] at h2
  exact h2

variable {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D₀ D : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem LeR.proof_given_apart_script (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent) (hM : ∀ a, M.PersAct a)
    (hle : LeR M sem Sp D₀ c c' p) {H : Set (SHist 𝔸 W Fml X)} {g₀ : Part 𝔸 W Fml}
    {t : 𝔸} {T : Tbl 𝔸 W Fml} {o : Option Fml} (hD : D₀ ⊆ D)
    (hS : Start (Env.script D H) D T t p o (⟨g₀, []⟩ : SHist 𝔸 W Fml X))
    (hSp : StopOk sem Sp o) (hfit : Fits sem (Cfg.one T t c p o) g₀)
    {U s : Finset 𝔸} (hU : U ⊆ D) (hs : Supports (↑s : Set 𝔸) (Cfg.one T t c' p o))
    (hsU : Disjoint s U)
    (hH : ∀ h ∈ H, ∀ r ∈ h.recs, ∀ a ∈ r.lbl.names, a ∈ U → a ∈ r.lbl.given)
    {D₁ : Finset 𝔸} {σ₁ : Cfg 𝔸 S W Fml X} {h₁ : SHist 𝔸 W Fml X} {r : SRec 𝔸 W Fml X}
    (hr : (sys M sem (Env.script D H)).Reach
      (D, Cfg.one T t c p o, (⟨g₀, []⟩ : SHist 𝔸 W Fml X)) (D₁, σ₁, h₁.snoc r)) :
    Disjoint r.lbl.given U := by
  have hfit' : Fits sem (Cfg.one T t c p o)
      ((Env.script D H).part (⟨g₀, []⟩ : SHist 𝔸 W Fml X)) := hfit
  obtain ⟨D₃, σ₃, hr₃⟩ := hle.shows.covers (Env.script D H) D
    (⟨g₀, []⟩ : SHist 𝔸 W Fml X) t T o hD hS hSp hfit' _ ⟨_, _, hr⟩
  -- the pool of `c'` made the move
  obtain ⟨D₄, σ₄, σ₅, g', hr₄, hmove₄⟩ := Script.reach_snoc hr₃ rfl (Nat.zero_le _)
  -- the pool of `c'` is sound beside the script
  have hfitc' : Fits sem (Cfg.one T t c' p o)
      ((Env.script D H).part (⟨g₀, []⟩ : SHist 𝔸 W Fml X)) := by
    obtain ⟨z₀, hz₀⟩ := hfit'
    exact ⟨z₀, fitsAt_one_iff.1 hz₀⟩
  have hSound : Sound M sem (Env.script D H)
      (D, Cfg.one T t c' p o, (⟨g₀, []⟩ : SHist 𝔸 W Fml X)) :=
    Sound.of_known hW (hS.known (hle.valid'.sup.mono (Finset.coe_subset.2 hD))) hfitc'
      fun u' hr' => (hle.valid'.runs (Env.script D H) D _ t T o hD hS hSp hfitc' _ _ _
        hr').nofault
  exact reach_given_apart hW hI hM (Script.proof_recs_apart hU hH) hr₄ hSound hU hs hsU hmove₄

theorem LeR.proof_given_named_script (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent) (hM : ∀ a, M.PersAct a)
    (hle : LeR M sem Sp D₀ c c' p) {H : Set (SHist 𝔸 W Fml X)} {g₀ : Part 𝔸 W Fml}
    {t : 𝔸} {T : Tbl 𝔸 W Fml} {o : Option Fml} (hD : D₀ ⊆ D)
    (hS : Start (Env.script D H) D T t p o (⟨g₀, []⟩ : SHist 𝔸 W Fml X))
    (hSp : StopOk sem Sp o) (hfit : Fits sem (Cfg.one T t c p o) g₀)
    {s : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) (Cfg.one T t c' p o))
    {D₁ : Finset 𝔸} {σ₁ : Cfg 𝔸 S W Fml X} {h₁ : SHist 𝔸 W Fml X} {r : SRec 𝔸 W Fml X}
    (hH : ∀ h ∈ H, h.Pre (h₁.snoc r))
    (hr : (sys M sem (Env.script D H)).Reach
      (D, Cfg.one T t c p o, (⟨g₀, []⟩ : SHist 𝔸 W Fml X)) (D₁, σ₁, h₁.snoc r)) :
    ∀ a ∈ r.lbl.given, a ∈ D →
      a ∈ s ∨ ∃ r' ∈ h₁.recs, a ∈ r'.lbl.names ∧ a ∉ r'.lbl.given := by
  intro a ha haD
  by_contra hcon
  push Not at hcon
  obtain ⟨has, hrec⟩ := hcon
  have hH' : ∀ h ∈ H, ∀ r' ∈ h.recs, ∀ b ∈ r'.lbl.names, b ∈ ({a} : Finset 𝔸) →
      b ∈ r'.lbl.given := by
    intro h hh r' hr' b hb hbU
    rw [Finset.mem_singleton] at hbU
    rw [hbU] at hb ⊢
    have hr'' : r' ∈ h₁.recs ++ [r] := (hH h hh).2.subset hr'
    rcases List.mem_append.1 hr'' with h1 | h1
    · exact hrec r' h1 hb
    · rw [List.mem_singleton] at h1
      rw [h1]
      exact ha
  have hdis := LeR.proof_given_apart_script hW hI hM hle hD hS hSp hfit
    (Finset.singleton_subset_iff.2 haD) hs (Finset.disjoint_singleton_right.2 has) hH' hr
  exact Finset.disjoint_singleton_right.1 hdis ha

theorem LeR.proof_given_named (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent) (hM : ∀ a, M.PersAct a)
    (hle : LeR M sem Sp D₀ c c' p) {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {q : E.Q}
    {t : 𝔸} {T : Tbl 𝔸 W Fml} {o : Option Fml} (hD : D₀ ⊆ D) (hS : Start E D T t p o q)
    (hSp : StopOk sem Sp o) (hfit : Fits sem (Cfg.one T t c p o) (E.part q))
    {s : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) (Cfg.one T t c' p o))
    {D₁ : Finset 𝔸} {σ₁ : Cfg 𝔸 S W Fml X} {q₁ : E.Q}
    (hr : (sys M sem E).Reach (D, Cfg.one T t c p o, q) (D₁, σ₁, q₁)) :
    ∃ h₁ : SHist 𝔸 W Fml X, Script.Gen E q h₁ q₁ ∧
      (∀ (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml X) (acc : Bool) (z : Part 𝔸 W Fml) (q₂ : E.Q)
        (σ₂ : Cfg 𝔸 S W Fml X), FitsAt sem σ₁ (E.part q₁) z → E.move q₁ B N l acc q₂ →
        Move sem σ₁ (E.part q₁) l σ₂ (E.part q₂) → Fits sem σ₂ (E.part q₂) →
        Disjoint B (D₁ ∪ supp z.1) →
        ∀ a ∈ l.given, a ∈ D →
          a ∈ s ∨ ∃ r' ∈ h₁.recs, a ∈ r'.lbl.names ∧ a ∉ r'.lbl.given) ∧
      ∀ (ps : List (SRec 𝔸 W Fml X)) (r : SRec 𝔸 W Fml X) (D₂ : Finset 𝔸)
        (σ₂ : Cfg 𝔸 S W Fml X),
        Script.Ok D {h : SHist 𝔸 W Fml X | h.Pre ⟨h₁.init, h₁.recs ++ ps ++ [r]⟩} →
        (sys M sem (Env.script D
          {h : SHist 𝔸 W Fml X | h.Pre ⟨h₁.init, h₁.recs ++ ps ++ [r]⟩})).Reach
          (D₁, σ₁, h₁) (D₂, σ₂, (⟨h₁.init, h₁.recs ++ ps ++ [r]⟩ : SHist 𝔸 W Fml X)) →
        ∀ a ∈ r.lbl.given, a ∈ D →
          a ∈ s ∨ ∃ r' ∈ h₁.recs ++ ps, a ∈ r'.lbl.names ∧ a ∉ r'.lbl.given := by
  have hkn : ∀ q B N l acc q', E.move q B N l acc q' → B ⊆ N := hS.env.known
  obtain ⟨h₁, hg₁, -, hrun⟩ := Script.replay hkn (Script.Gen.nil (q₀ := q)) hr
  -- the probes
  have hprobe : ∀ (ps : List (SRec 𝔸 W Fml X)) (r : SRec 𝔸 W Fml X) (D₂ : Finset 𝔸)
      (σ₂ : Cfg 𝔸 S W Fml X),
      Script.Ok D {h : SHist 𝔸 W Fml X | h.Pre ⟨h₁.init, h₁.recs ++ ps ++ [r]⟩} →
      (sys M sem (Env.script D {h : SHist 𝔸 W Fml X | h.Pre ⟨h₁.init, h₁.recs ++ ps ++ [r]⟩})).Reach
        (D₁, σ₁, h₁) (D₂, σ₂, (⟨h₁.init, h₁.recs ++ ps ++ [r]⟩ : SHist 𝔸 W Fml X)) →
      ∀ a ∈ r.lbl.given, a ∈ D →
        a ∈ s ∨ ∃ r' ∈ h₁.recs ++ ps, a ∈ r'.lbl.names ∧ a ∉ r'.lbl.given := by
    intro ps r D₂ σ₂ hok hr₂
    obtain ⟨H, hHdef⟩ : ∃ H : Set (SHist 𝔸 W Fml X),
        H = {h | h.Pre ⟨h₁.init, h₁.recs ++ ps ++ [r]⟩} := ⟨_, rfl⟩
    subst hHdef
    have hrun₁ : (sys M sem (Env.script D {h : SHist 𝔸 W Fml X |
        h.Pre ⟨h₁.init, h₁.recs ++ ps ++ [r]⟩})).Reach
        (D, Cfg.one T t c p o, ⟨E.part q, []⟩) (D₁, σ₁, h₁) :=
      hrun D _ fun h₂ hp =>
        hp.trans ⟨rfl, (List.prefix_append _ _).trans (List.prefix_append _ _)⟩
    have hN := Env.script_named hok
    have hS' : Start (Env.script D {h : SHist 𝔸 W Fml X |
        h.Pre ⟨h₁.init, h₁.recs ++ ps ++ [r]⟩}) D T t p o (⟨E.part q, []⟩ : SHist 𝔸 W Fml X) :=
      ⟨hN, hS.id, hS.tbl, hS.part, hS.tok, fun π hπ => by
        show (⟨π • E.part q, []⟩ : SHist 𝔸 W Fml X) = ⟨E.part q, []⟩
        rw [← hS.env.part π (fun a ha => hπ a (Finset.mem_coe.2 ha)), hS.state π hπ]⟩
    exact LeR.proof_given_named_script (h₁ := ⟨h₁.init, h₁.recs ++ ps⟩) hW hI hM hle hD hS' hSp
      hfit hs (fun h hh => hh) (hrun₁.trans hr₂)
  refine ⟨h₁, hg₁, ?_, hprobe⟩
  -- a move of `E`
  intro B N l acc z q₂ σ₂ hFit hmv hmove hfit₂ hd a ha haD
  have hg₂ : Script.Gen E q (h₁.snoc ⟨B, l, acc, E.part q₂⟩) q₂ := Script.Gen.snoc hg₁ hmv
  have key := hprobe [] ⟨B, l, acc, E.part q₂⟩ (D₁ ∪ N ∪ supp z.1) σ₂
  rw [List.append_nil] at key
  have hok : Script.Ok D {h : SHist 𝔸 W Fml X |
      h.Pre ⟨h₁.init, h₁.recs ++ [⟨B, l, acc, E.part q₂⟩]⟩} :=
    (Script.hists_ok hS.env hS.state).anti fun h hp => hg₂.pre hp
  have e₁ : SHist.part h₁ = E.part q₁ := hg₁.part
  have e₂ : SHist.part (h₁.snoc ⟨B, l, acc, E.part q₂⟩) = E.part q₂ := hg₂.part
  refine key hok ((Sys.Reach.refl _).tail (Or.inr ⟨acc, ?_⟩)) a ha haD
  show EMove sem SHist.part (fun q' B' N' l' q'' => Script.Mv D {h : SHist 𝔸 W Fml X |
      h.Pre ⟨h₁.init, h₁.recs ++ [⟨B, l, acc, E.part q₂⟩]⟩} q' B' N' l' acc q'') (D₁, σ₁, h₁)
    (_, σ₂, h₁.snoc ⟨B, l, acc, E.part q₂⟩)
  refine EMove.mk (z := z) (B := B) (N := N) (l := l) ?_ ?_ ?_ ?_ hd
  · rw [e₁]; exact hFit
  · exact ⟨_, rfl, rfl, hkn _ _ _ _ _ _ hmv, rfl, rfl, 1, fun _ _ => rfl, _,
      SHist.Pre.refl _, (one_smul _ _).symm⟩
  · rw [e₁, e₂]; exact hmove
  · rw [e₂]; exact hfit₂

section Round

variable {A A' Y : Type u} [Nominal 𝔸 A'] [Nominal 𝔸 Y] {sd : Finset 𝔸}
  {cr : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {cr' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')}
  {τ : A → A'}

theorem EquivRet.proof_round_given_named (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent)
    (hM : ∀ a, M.PersAct a) (hcs' : FunSupports (↑sd : Set 𝔸) cr') {a : A}
    (heq : EquivRet M sem D₀ (Tree.bind (cr a) (Tree.rmap τ)) (cr' (τ a)) p)
    {E : SSA.Pool.Env 𝔸 W Fml (Y ⊕ A')} [MulAction (FinPerm 𝔸) E.Q] {q : E.Q}
    {t : 𝔸} {T : Tbl 𝔸 W Fml} {o : Option Fml} (hD : D₀ ⊆ D) (hS : Start E D T t p o q)
    (hSp : StopOk sem (fun _ => ∅) o)
    (hfit : Fits sem (Cfg.one T t (Tree.bind (cr a) (Tree.rmap τ)) p o) (E.part q))
    {s₀ : Finset 𝔸} (ht : t ∈ s₀) (hT : Supports (↑s₀ : Set 𝔸) T)
    (ho : ∀ Q, o = some Q → supp Q ⊆ s₀)
    {D₁ : Finset 𝔸} {σ₁ : Cfg 𝔸 S W Fml (Y ⊕ A')} {q₁ : E.Q}
    (hr : (sys M sem E).Reach (D, Cfg.one T t (Tree.bind (cr a) (Tree.rmap τ)) p o, q)
      (D₁, σ₁, q₁)) :
    ∃ h₁ : SHist 𝔸 W Fml (Y ⊕ A'), Script.Gen E q h₁ q₁ ∧
      (∀ (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml (Y ⊕ A')) (acc : Bool) (z : Part 𝔸 W Fml)
        (q₂ : E.Q) (σ₂ : Cfg 𝔸 S W Fml (Y ⊕ A')), FitsAt sem σ₁ (E.part q₁) z →
        E.move q₁ B N l acc q₂ → Move sem σ₁ (E.part q₁) l σ₂ (E.part q₂) →
        Fits sem σ₂ (E.part q₂) → Disjoint B (D₁ ∪ supp z.1) →
        ∀ b ∈ l.given, b ∈ D →
          b ∈ sd ∪ supp (τ a) ∪ supp p ∪ s₀ ∨
            ∃ r' ∈ h₁.recs, b ∈ r'.lbl.names ∧ b ∉ r'.lbl.given) ∧
      ∀ (ps : List (SRec 𝔸 W Fml (Y ⊕ A'))) (r : SRec 𝔸 W Fml (Y ⊕ A')) (D₂ : Finset 𝔸)
        (σ₂ : Cfg 𝔸 S W Fml (Y ⊕ A')),
        Script.Ok D {h : SHist 𝔸 W Fml (Y ⊕ A') | h.Pre ⟨h₁.init, h₁.recs ++ ps ++ [r]⟩} →
        (sys M sem (Env.script D
          {h : SHist 𝔸 W Fml (Y ⊕ A') | h.Pre ⟨h₁.init, h₁.recs ++ ps ++ [r]⟩})).Reach
          (D₁, σ₁, h₁) (D₂, σ₂, (⟨h₁.init, h₁.recs ++ ps ++ [r]⟩ : SHist 𝔸 W Fml (Y ⊕ A'))) →
        ∀ b ∈ r.lbl.given, b ∈ D →
          b ∈ sd ∪ supp (τ a) ∪ supp p ∪ s₀ ∨
            ∃ r' ∈ h₁.recs ++ ps, b ∈ r'.lbl.names ∧ b ∉ r'.lbl.given := by
  have hsub : ∀ {x : Finset 𝔸}, x ⊆ sd ∪ supp (τ a) ∪ supp p ∪ s₀ →
      (↑x : Set 𝔸) ⊆ ↑(sd ∪ supp (τ a) ∪ supp p ∪ s₀) := fun h => Finset.coe_subset.2 h
  have hc : Supports (↑(sd ∪ supp (τ a) ∪ supp p ∪ s₀) : Set 𝔸) (cr' (τ a)) := fun π hπ => by
    rw [hcs' π (fun b hb => hπ b (Finset.mem_coe.2 (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_coe.1 hb)))))) (τ a)]
    congr 1
    exact smul_eq_of_fixes_supp fun b hb => hπ b (Finset.mem_coe.2 (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _ hb))))
  have hs : Supports (↑(sd ∪ supp (τ a) ∪ supp p ∪ s₀) : Set 𝔸)
      (Cfg.one T t (cr' (τ a)) p o) :=
    Cfg.supports_iff.2 ⟨hT.mono (hsub Finset.subset_union_right),
      FMap.supports_single (Finset.mem_coe.2 (Finset.mem_union_right _ ht))
        (supports_pair hc (supports_iff_supp.2
          (Finset.subset_union_right.trans Finset.subset_union_left))),
      FMap.supports_empty, fun π _ => NomSepAlg.smul_emp π,
      supports_tokOne (Finset.mem_coe.2 (Finset.mem_union_right _ ht)) fun Q hQ =>
        supports_iff_supp.2 ((ho Q hQ).trans Finset.subset_union_right)⟩
  exact LeR.proof_given_named hW hI hM heq.1 hD hS hSp hfit hs hr

end Round

end SC.Pool

end SSA
