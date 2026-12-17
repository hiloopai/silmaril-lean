module

public import Silmaril.SSA.KrishnaswamiPoolScript.Thread.PoolScript.Thms
public import Silmaril.SSA.KrishnaswamiPoolScript.Thread.PoolNamesMade.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeR.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolUnifSecret.lean
   Revision e305ed935aa76ad0d3cbd30c7c9f76ce48d1cd1f. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.SC.Pool.Proofs

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

theorem MvLbl.names_smul (π : FinPerm 𝔸) (l : MvLbl 𝔸 W Fml X) :
    (π • l).names = l.names.map π.toEmbedding := by
  have key : ∀ (π : FinPerm 𝔸) (l : MvLbl 𝔸 W Fml X),
      (π • l).names ⊆ l.names.map π.toEmbedding := fun π l => by
    refine MvLbl.supports_iff.1 ?_
    rw [Finset.coe_map]
    exact (MvLbl.supports_iff.2 (Finset.Subset.refl _)).smul π
  refine Finset.Subset.antisymm (key π l) ?_
  have h := key π⁻¹ (π • l)
  rw [inv_smul_smul] at h
  have h' := Finset.map_subset_map (f := π.toEmbedding) |>.2 h
  rwa [FinPerm.map_inv_map] at h'

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
theorem Script.reach_snoc {G : Finset 𝔸} {H : Set (SHist 𝔸 W Fml X)}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × SHist 𝔸 W Fml X}
    (hr : (sys M sem (Env.script G H)).Reach u u') {h₁ : SHist 𝔸 W Fml X} {r : SRec 𝔸 W Fml X}
    (e : u'.2.2 = h₁.snoc r) (hlen : u.2.2.recs.length ≤ h₁.recs.length) :
    ∃ D₁ σ₁ σ₂ g', (sys M sem (Env.script G H)).Reach u (D₁, σ₁, h₁) ∧
      Move sem σ₁ (SHist.part h₁) r.lbl σ₂ g' := by
  induction hr with
  | refl =>
    rw [e] at hlen
    simp [SHist.snoc] at hlen
  | @tail u₁ u₂ hr₁ ht ih =>
    rcases ht with hs | ⟨acc, hm⟩
    · have hs' : EStep M sem SHist.part u₁ u₂ := hs
      cases hs' with
      | mk hFit hstep hd => exact ih e
    · have hm' : EMove sem SHist.part (fun q B N l q' => Script.Mv G H q B N l acc q') u₁ u₂ := hm
      cases hm' with
      | @mk D₁ σ₁ σ₂ q₁ q₂ B N l z hFit hmv hmove hfit hd =>
        obtain ⟨r', e', -, -, rfl, -⟩ := hmv
        obtain ⟨rfl, rfl⟩ := SHist.snoc_inj (e'.symm.trans e)
        exact ⟨D₁, σ₁, σ₂, _, hr₁, hmove⟩

theorem Script.hists_apart {E : _root_.SSA.Pool.Env 𝔸 W Fml X} {G U : Finset 𝔸} {q₀ : E.Q}
    {H : Set (SHist 𝔸 W Fml X)} (hH : H ⊆ Script.hists E q₀) (hU : U ⊆ G)
    (hE : ∀ q B N l acc q', E.move q B N l acc q' → ∀ a ∈ l.names, a ∈ U → a ∈ l.given) :
    ∀ q B N l acc q', (Env.script G H).move q B N l acc q' →
      ∀ a ∈ l.names, a ∈ U → a ∈ l.given := by
  intro q B N l acc q' hm a ha haU
  have hm' : Script.Mv G H q B N l acc q' := hm
  obtain ⟨r, π₀, -, -, -, rfl, -, hπ₀, hh⟩ := hm'.back
  obtain ⟨q₂, hg⟩ := hH hh
  obtain ⟨q₁, N₁, -, hmv, -⟩ := hg.of_snoc
  have e1 : (π₀⁻¹ • r).lbl = π₀⁻¹ • r.lbl := rfl
  rw [e1] at hmv
  have haf : π₀⁻¹ a = a := FinPerm.inv_apply_of_fixes (hπ₀ a (hU haU))
  have h1 : a ∈ (π₀⁻¹ • r.lbl).names := by
    rw [MvLbl.names_smul, FinPerm.mem_map, inv_inv, hπ₀ a (hU haU)]
    exact ha
  have h2 := hE _ _ _ _ _ _ hmv a h1 haU
  rw [MvLbl.given_smul, FinPerm.mem_map, inv_inv, hπ₀ a (hU haU)] at h2
  exact h2

variable {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D₀ D : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem LeR.given_apart (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent) (hM : ∀ a, M.PersAct a)
    (hle : LeR M sem Sp D₀ c c' p) {E : _root_.SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {q : E.Q}
    {t : 𝔸} {T : Tbl 𝔸 W Fml} {o : Option Fml} (hD : D₀ ⊆ D) (hS : Start E D T t p o q)
    (hSp : StopOk sem Sp o) (hfit : Fits sem (Cfg.one T t c p o) (E.part q))
    {U s : Finset 𝔸} (hU : U ⊆ D) (hs : Supports (↑s : Set 𝔸) (Cfg.one T t c' p o))
    (hsU : Disjoint s U)
    (hE : ∀ q B N l acc q', E.move q B N l acc q' → ∀ a ∈ l.names, a ∈ U → a ∈ l.given)
    {D₁ : Finset 𝔸} {σ₁ σ₂ : Cfg 𝔸 S W Fml X} {q₁ q₂ : E.Q}
    (hr : (sys M sem E).Reach (D, Cfg.one T t c p o, q) (D₁, σ₁, q₁))
    {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X} {acc : Bool} {z : Part 𝔸 W Fml}
    (hFit : FitsAt sem σ₁ (E.part q₁) z) (hmv : E.move q₁ B N l acc q₂)
    (hmove : Move sem σ₁ (E.part q₁) l σ₂ (E.part q₂)) (hfit₂ : Fits sem σ₂ (E.part q₂))
    (hd : Disjoint B (D₁ ∪ supp z.1)) : Disjoint l.given U := by
  have hkn : ∀ q B N l acc q', E.move q B N l acc q' → B ⊆ N := hS.env.known

  obtain ⟨h₁, hg₁, -, hrun⟩ := Script.replay hkn (Script.Gen.nil (q₀ := q)) hr
  have hg₂ : Script.Gen E q (h₁.snoc ⟨B, l, acc, E.part q₂⟩) q₂ := Script.Gen.snoc hg₁ hmv
  obtain ⟨H, hHdef⟩ : ∃ H : Set (SHist 𝔸 W Fml X),
      H = {h | h.Pre (h₁.snoc ⟨B, l, acc, E.part q₂⟩)} := ⟨_, rfl⟩
  have hmem : ∀ h, h ∈ H ↔ h.Pre (h₁.snoc ⟨B, l, acc, E.part q₂⟩) := fun h => by
    rw [hHdef]; rfl
  have hH : H ⊆ Script.hists E q := fun h hp => hg₂.pre ((hmem h).1 hp)
  have hN : (Env.script D H).Named D :=
    Env.script_named ((Script.hists_ok hS.env hS.state).anti hH)

  have hrun₁ : (sys M sem (Env.script D H)).Reach (D, Cfg.one T t c p o, ⟨E.part q, []⟩)
      (D₁, σ₁, h₁) :=
    hrun D H fun h₂ hp => (hmem h₂).2 (hp.trans (SHist.pre_snoc _ _))
  have e₁ : SHist.part h₁ = E.part q₁ := hg₁.part
  have e₂ : SHist.part (h₁.snoc ⟨B, l, acc, E.part q₂⟩) = E.part q₂ := hg₂.part
  have hrun₂ : (sys M sem (Env.script D H)).Reach (D, Cfg.one T t c p o, ⟨E.part q, []⟩)
      (D₁ ∪ N ∪ supp z.1, σ₂, h₁.snoc ⟨B, l, acc, E.part q₂⟩) := by
    refine hrun₁.tail (Or.inr ⟨acc, ?_⟩)
    show EMove sem SHist.part (fun q B N l q' => Script.Mv D H q B N l acc q') (D₁, σ₁, h₁)
      (_, σ₂, h₁.snoc ⟨B, l, acc, E.part q₂⟩)
    refine EMove.mk (z := z) (B := B) (N := N) (l := l) ?_ ?_ ?_ ?_ hd
    · rw [e₁]; exact hFit
    · exact ⟨_, rfl, rfl, hkn _ _ _ _ _ _ hmv, rfl, rfl, 1, fun _ _ => rfl, _,
        (hmem _).2 (SHist.Pre.refl _), (one_smul _ _).symm⟩
    · rw [e₁, e₂]; exact hmove
    · rw [e₂]; exact hfit₂

  have hS' : Start (Env.script D H) D T t p o (⟨E.part q, []⟩ : SHist 𝔸 W Fml X) :=
    ⟨hN, hS.id, hS.tbl, hS.part, hS.tok, fun π hπ => by
      show (⟨π • E.part q, []⟩ : SHist 𝔸 W Fml X) = ⟨E.part q, []⟩
      rw [← hS.env.part π (fun a ha => hπ a (Finset.mem_coe.2 ha)), hS.state π hπ]⟩
  have hfit' : Fits sem (Cfg.one T t c p o)
      ((Env.script D H).part (⟨E.part q, []⟩ : SHist 𝔸 W Fml X)) := hfit
  obtain ⟨D₃, σ₃, hr₃⟩ := hle.shows.covers (Env.script D H) D
    (⟨E.part q, []⟩ : SHist 𝔸 W Fml X) t T o hD hS' hSp hfit' _ ⟨_, _, hrun₂⟩

  obtain ⟨D₄, σ₄, σ₅, g', hr₄, hmove₄⟩ := Script.reach_snoc hr₃ rfl (Nat.zero_le _)

  have hfitc' : Fits sem (Cfg.one T t c' p o)
      ((Env.script D H).part (⟨E.part q, []⟩ : SHist 𝔸 W Fml X)) := by
    obtain ⟨z₀, hz₀⟩ := hfit'
    exact ⟨z₀, fitsAt_one_iff.1 hz₀⟩
  have hSound : Sound M sem (Env.script D H)
      (D, Cfg.one T t c' p o, (⟨E.part q, []⟩ : SHist 𝔸 W Fml X)) :=
    Sound.of_known hW (hS'.known (hle.valid'.sup.mono (Finset.coe_subset.2 hD))) hfitc'
      fun u' hr' => (hle.valid'.runs (Env.script D H) D _ t T o hD hS' hSp hfitc' _ _ _
        hr').nofault
  exact reach_given_apart hW hI hM (Script.hists_apart hH hU hE) hr₄ hSound hU hs hsU hmove₄

section Round

variable {A A' Y : Type u} [Nominal 𝔸 A'] [Nominal 𝔸 Y] {sd : Finset 𝔸}
  {cr : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {cr' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')}
  {τ : A → A'}

theorem EquivRet.round_given_apart (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent)
    (hM : ∀ a, M.PersAct a) (hcs' : FunSupports (↑sd : Set 𝔸) cr') {a : A}
    (heq : EquivRet M sem D₀ (Tree.bind (cr a) (Tree.rmap τ)) (cr' (τ a)) p)
    {E : _root_.SSA.Pool.Env 𝔸 W Fml (Y ⊕ A')} [MulAction (FinPerm 𝔸) E.Q] {q : E.Q}
    {t : 𝔸} {T : Tbl 𝔸 W Fml} {o : Option Fml} (hD : D₀ ⊆ D) (hS : Start E D T t p o q)
    (hSp : StopOk sem (fun _ => ∅) o)
    (hfit : Fits sem (Cfg.one T t (Tree.bind (cr a) (Tree.rmap τ)) p o) (E.part q))
    {U s₀ : Finset 𝔸} (hU : U ⊆ D) (hUa : Disjoint (sd ∪ supp (τ a) ∪ supp p) U)
    (ht : t ∈ s₀) (hT : Supports (↑s₀ : Set 𝔸) T) (ho : ∀ Q, o = some Q → supp Q ⊆ s₀)
    (hs₀ : Disjoint s₀ U)
    (hE : ∀ q B N l acc q', E.move q B N l acc q' → ∀ a ∈ l.names, a ∈ U → a ∈ l.given)
    {D₁ : Finset 𝔸} {σ₁ σ₂ : Cfg 𝔸 S W Fml (Y ⊕ A')} {q₁ q₂ : E.Q}
    (hr : (sys M sem E).Reach (D, Cfg.one T t (Tree.bind (cr a) (Tree.rmap τ)) p o, q)
      (D₁, σ₁, q₁))
    {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml (Y ⊕ A')} {acc : Bool} {z : Part 𝔸 W Fml}
    (hFit : FitsAt sem σ₁ (E.part q₁) z) (hmv : E.move q₁ B N l acc q₂)
    (hmove : Move sem σ₁ (E.part q₁) l σ₂ (E.part q₂)) (hfit₂ : Fits sem σ₂ (E.part q₂))
    (hd : Disjoint B (D₁ ∪ supp z.1)) : Disjoint l.given U := by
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
  exact LeR.given_apart hW hI hM heq.1 hD hS hSp hfit hU hs
    (Finset.disjoint_union_left.2 ⟨hUa, hs₀⟩) hE hr hFit hmv hmove hfit₂ hd

end Round

end SSA.SC.Pool.Proofs
