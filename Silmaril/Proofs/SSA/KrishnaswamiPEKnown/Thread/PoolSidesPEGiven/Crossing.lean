module

public import Silmaril.SSA.KrishnaswamiPEKnown.Thread.PoolSidesPEKnown.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPEKnown.Thread.PoolSidesPEGiven.Runs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSidesPEGiven.lean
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

theorem proof_cross_move {L : SSA.Pool.Env 𝔸 W Fml X} {u u' : 𝔸}
    {v v' : (Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q) × Finset 𝔸 × Finset 𝔸} {acc : Bool}
    (hm : (sdSys M sem L).move v acc v') (hnot : ¬ MoveFix (FinPerm.swap u u') v v')
    (hK : Supports (↑v.1.1 : Set 𝔸) v.1.2.1) (hu' : u' ∉ v.1.1) :
    ∃ (z : Part 𝔸 W Fml) (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml X) (q' : L.Q)
      (σ' : Cfg 𝔸 S W Fml X),
      FitsAt sem v.1.2.1 (L.part v.1.2.2) z ∧ L.move v.1.2.2 B N l acc q' ∧
      Move sem v.1.2.1 (L.part v.1.2.2) l σ' (L.part q') ∧ Fits sem σ' (L.part q') ∧
      Disjoint B (v.1.1 ∪ supp z.1) ∧ TakesPool v.2.1 v.2.2 l ∧ u ∈ l.given := by
  obtain ⟨⟨D, σ, q⟩, PL, PT⟩ := v
  obtain ⟨⟨D', σ', q'⟩, PL', PT'⟩ := v'
  obtain ⟨hsys, -, -⟩ := hm
  have hsys' : EMove sem L.part (fun q B N l q' => L.move q B N l acc q') (D, σ, q) (D', σ', q') :=
    hsys
  cases hsys' with
  | @mk _ _ _ _ _ B N l z hFit hmv hMove hfit hd =>
  refine ⟨z, B, N, l, q', σ', hFit, hmv, hMove, hfit, hd, ?_⟩
  simp only at hK hu' ⊢
  set π := FinPerm.swap u u' with hπ
  unfold MoveFix at hnot
  simp only at hnot
  -- the three ways not to be in `sdCut`
  by_cases hA : ∀ ℓ ∈ PL, σ'.lk.val ℓ ≠ σ.lk.val ℓ →
      ∀ e, σ.lk.val ℓ = some e → π • e.2.part = e.2.part
  · by_cases hB : ∀ a ∈ PT, σ'.th.val a ≠ σ.th.val a →
        ∀ e, σ.th.val a = some e → π • e.2.part = e.2.part
    · -- a result leaves the outbox
      have hC : ¬ ∀ (t : 𝔸) (x : X) (p : Part 𝔸 W Fml), σ.out.val t = some (x, p) →
          σ'.out.val t = none →
          π t = t ∧ π • x = x ∧ π • p = p ∧ π • σ.tok.val t = σ.tok.val t :=
        fun hC => hnot ⟨hA, hB, hC⟩
      push Not at hC
      obtain ⟨t, x, p, hout, hout', hnf⟩ := hC
      cases hMove with
      | quiet _ => rw [hout] at hout'; cases hout'
      | node _ _ =>
        change σ.out.val t = none at hout'
        rw [hout] at hout'
        cases hout'
      | @cont _ t₀ x₀ p₀ p' hout₀ hj hj' =>
        by_cases ht : t = t₀
        · subst ht
          rw [hout₀] at hout
          obtain ⟨hx, hp⟩ := Prod.mk.inj (Option.some.inj hout)
          subst x₀ p₀
          refine ⟨trivial, ?_⟩
          obtain ⟨htD, hxD, hpD⟩ := Cfg.supports_out hK hout₀
          show u ∈ {t} ∪ (supp x ∪ (supp p ∪ supp (σ.tok.val t)))
          simp only [Finset.mem_union, Finset.mem_singleton]
          by_cases h1 : π t = t
          · by_cases h2 : π • x = x
            · by_cases h3 : π • p = p
              · have h4 := hnf h1 h2 h3
                right; right; right
                cases htk : σ.tok.val t with
                | none => rw [htk] at h4; exact absurd rfl h4
                | some Q =>
                  rw [htk] at h4
                  rw [supp_some]
                  have hQ := (Cfg.supports_tok hK htk).2
                  exact proof_mem_supp_of_swap_ne (fun e => h4 (by rw [Option.smul_some, e]))
                    fun hx => hu' (hQ hx)
              · exact Or.inr (Or.inr (Or.inl (proof_mem_supp_of_swap_ne h3 fun hx => hu' (hpD hx))))
            · exact Or.inr (Or.inl (proof_mem_supp_of_swap_ne h2 fun hx => hu' (hxD hx)))
          · left
            by_contra hne
            exact h1 (FinPerm.swap_apply_of_ne_of_ne (fun e => hne e.symm) fun e => hu' (e ▸ htD))
        · exfalso
          have : ((σ.dropOut t₀).dropTok t₀).out.val t = σ.out.val t :=
            FMap.val_erase_of_ne _ ht
          rw [this, hout] at hout'
          cases hout'
    · -- an entry of a thread of the side of the pool
      push Not at hB
      obtain ⟨a, ha, hne, e, he, hπe⟩ := hB
      have hsupp := proof_supp_th_part hK he
      cases hMove with
      | quiet _ => exact absurd rfl hne
      | cont _ _ _ => exact absurd rfl hne
      | @node _ l₀ T' hE _ =>
        cases hE with
        | fork a₀ Q hact _ =>
          cases hact with
          | fork _ _ hn _ =>
            by_cases h1 : a = a₀
            · subst h1; rw [hn] at he; cases he
            · exact absurd (FMap.val_insert_of_ne _ h1 _) hne
        | stop a₀ Q pq _ _ hact =>
          cases hact with
          | stop _ Q' _ ht' _ _ =>
            by_cases h1 : a = a₀
            · subst h1
              rw [ht'] at he
              cases he
              exact absurd (NomSepAlg.smul_emp π) hπe
            · exact absurd (FMap.val_insert_of_ne _ h1 _) hne
        | gone _ _ _ _ _ _ => exact absurd rfl hne
        | node _ hact =>
          cases hact with
          | fork a₀ Q hn _ =>
            by_cases h1 : a = a₀
            · subst h1; rw [hn] at he; cases he
            · exact absurd (FMap.val_insert_of_ne _ h1 _) hne
          | stop a₀ Q pq ht' _ _ =>
            by_cases h1 : a = a₀
            · subst h1
              rw [ht'] at he
              cases he
              exact absurd (NomSepAlg.smul_emp π) hπe
            · exact absurd (FMap.val_insert_of_ne _ h1 _) hne
          | join a₀ Q pq _ ht' _ =>
            by_cases h1 : a = a₀
            · subst h1
              rw [ht'] at he
              cases he
              exact ⟨ha, proof_mem_supp_of_swap_ne hπe fun hx => hu' (hsupp hx)⟩
            · exact absurd (FMap.val_erase_of_ne _ h1) hne
          | detach a₀ Q e₀ _ _ ht' he₀ =>
            by_cases h1 : a = a₀
            · subst h1
              rw [ht'] at he
              cases he
              exact absurd (by rw [show (Q, e₀).2.part = e₀.part from rfl, he₀]; exact
                NomSepAlg.smul_emp π) hπe
            · exact absurd (FMap.val_erase_of_ne _ h1) hne
          | newlock _ _ _ _ _ _ _ _ => exact absurd rfl hne
          | acquire _ _ _ _ _ _ _ _ => exact absurd rfl hne
          | release _ _ _ _ _ _ _ _ _ => exact absurd rfl hne
          | destroy _ _ _ _ _ _ => exact absurd rfl hne
  · -- a lock of the side of the pool
    push Not at hA
    obtain ⟨ℓ, hℓ, hne, e, he, hπe⟩ := hA
    have hsupp := proof_supp_lk_part hK he
    cases hMove with
    | quiet _ => exact absurd rfl hne
    | cont _ _ _ => exact absurd rfl hne
    | @node _ l₀ T' hE _ =>
      cases hE with
      | fork a₀ Q hact _ => cases hact with | fork _ _ _ _ => exact absurd rfl hne
      | stop a₀ Q pq _ _ hact => cases hact with | stop _ _ _ _ _ _ => exact absurd rfl hne
      | gone _ _ _ _ _ _ => exact absurd rfl hne
      | node _ hact =>
        cases hact with
        | fork _ _ _ _ => exact absurd rfl hne
        | stop _ _ _ _ _ _ => exact absurd rfl hne
        | join _ _ _ _ _ _ => exact absurd rfl hne
        | detach _ _ _ _ _ _ _ => exact absurd rfl hne
        | newlock ℓ₀ R pR _ hn _ _ _ =>
          by_cases h1 : ℓ = ℓ₀
          · subst h1; rw [hn] at he; cases he
          · exact absurd (FMap.val_insert_of_ne _ h1 _) hne
        | acquire ℓ₀ cl r _ _ ht' _ _ =>
          by_cases h1 : ℓ = ℓ₀
          · subst h1
            rw [ht'] at he
            cases he
            exact ⟨hℓ, proof_mem_supp_of_swap_ne hπe fun hx => hu' (hsupp hx)⟩
          · exact absurd (FMap.val_insert_of_ne _ h1 _) hne
        | release ℓ₀ cl pR _ _ ht' _ _ _ =>
          by_cases h1 : ℓ = ℓ₀
          · subst h1
            rw [ht'] at he
            cases he
            exact absurd (NomSepAlg.smul_emp π) hπe
          · exact absurd (FMap.val_insert_of_ne _ h1 _) hne
        | destroy ℓ₀ R r _ ht' _ =>
          by_cases h1 : ℓ = ℓ₀
          · subst h1
            rw [ht'] at he
            cases he
            exact ⟨hℓ, proof_mem_supp_of_swap_ne hπe fun hx => hu' (hsupp hx)⟩
          · exact absurd (FMap.val_erase_of_ne _ h1) hne

theorem Move.proof_probe_names
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    (hW : NomSepAlg.W1 𝔸 W) {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X} {PL PT : Finset 𝔸} (h : Move sem σ g l σ' g')
    (hT : TakesPool PL PT l) :
    l.made = ∅ ∧ l.names ⊆ supp (𝔸 := 𝔸) g ∪ l.given ∧ supp (𝔸 := 𝔸) g' ⊆ supp g ∪ l.given := by
  have hW' := part_W1 (Fml := Fml) hW
  cases h with
  | quiet _ => exact absurd hT (by simp [TakesPool])
  | @node _ l₀ T' hE _ =>
    have key : ∀ (T₀ T₁ : Tbl 𝔸 W Fml) (p₀ : Part 𝔸 W Fml), TAct sem T₀ g l₀ T₁ p₀ → p₀ = g' →
        l₀.made = ∅ → l₀.names ⊆ supp (𝔸 := 𝔸) g ∪ l₀.given →
        (MvLbl.node l₀ : MvLbl 𝔸 W Fml X).made = ∅ ∧
          (MvLbl.node l₀ : MvLbl 𝔸 W Fml X).names ⊆ supp (𝔸 := 𝔸) g ∪
            (MvLbl.node l₀ : MvLbl 𝔸 W Fml X).given ∧
          supp (𝔸 := 𝔸) g' ⊆ supp g ∪ (MvLbl.node l₀ : MvLbl 𝔸 W Fml X).given := by
      intro T₀ T₁ p₀ hact hp hm hn
      subst hp
      refine ⟨hm, hn, fun x hx => ?_⟩
      rcases Finset.mem_union.1 (hact.supp_part hW hx) with h1 | h1
      · exact Finset.mem_union_left _ h1
      · exact hn h1
    cases hE with
    | fork _ _ _ _ => exact absurd hT (by simp [TakesPool])
    | stop _ _ _ _ _ _ => exact absurd hT (by simp [TakesPool])
    | gone _ _ _ _ _ _ => exact absurd hT (by simp [TakesPool])
    | node _ hact =>
      refine key _ _ _ hact rfl ?_ ?_
      · cases hact <;> first | rfl | exact absurd hT (by simp [TakesPool])
      · cases hact with
        | join a Q pq hj _ _ =>
          have ha : a ∈ supp (𝔸 := 𝔸) g := by
            rw [hW' _ _ _ hj, supp_hdl]
            exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
          intro x hx
          rcases Finset.mem_union.1 hx with h1 | h1
          · rw [Finset.mem_singleton.1 h1]; exact Finset.mem_union_left _ ha
          · exact Finset.mem_union_right _ h1
        | acquire ℓ cl r _ hj _ _ _ =>
          have ha : ℓ ∈ supp (𝔸 := 𝔸) g := by
            rw [hW' _ _ _ hj, supp_cell]
            exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
          intro x hx
          rcases Finset.mem_union.1 hx with h1 | h1
          · rw [Finset.mem_singleton.1 h1]; exact Finset.mem_union_left _ ha
          · exact Finset.mem_union_right _ h1
        | destroy ℓ R r hj _ _ =>
          have ha : ℓ ∈ supp (𝔸 := 𝔸) g := by
            rw [hW' _ _ _ hj, supp_cell]
            exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
          intro x hx
          rcases Finset.mem_union.1 hx with h1 | h1
          · rw [Finset.mem_singleton.1 h1]; exact Finset.mem_union_left _ ha
          · exact Finset.mem_union_right _ h1
        | _ => exact absurd hT (by simp [TakesPool])
  | @cont _ t x p p' hout hj hj' =>
    refine ⟨rfl, Finset.subset_union_right, fun y hy => ?_⟩
    rw [hW' _ _ _ hj', Finset.mem_union] at hy
    rcases hy with hy | hy
    · exact Finset.mem_union_left _ hy
    · refine Finset.mem_union_right _ ?_
      show y ∈ {t} ∪ (supp x ∪ (supp p ∪ supp (σ.tok.val t)))
      rw [hW' _ _ _ hj, Finset.mem_union] at hy
      simp only [Finset.mem_union, Finset.mem_singleton]
      rcases hy with hy | hy
      · exact Or.inr (Or.inr (Or.inl hy))
      · cases htk : σ.tok.val t with
        | none =>
          rw [Cfg.tokPart_none htk, supp_emp] at hy
          exact absurd hy (Finset.notMem_empty _)
        | some Q =>
          rw [Cfg.tokPart_of htk, supp_runTok, Finset.mem_insert] at hy
          rw [supp_some]
          rcases hy with hy | hy
          · exact Or.inl hy
          · exact Or.inr (Or.inr (Or.inr hy))

theorem Script.Gen.proof_lbl_of
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]
    {G : Finset 𝔸} {H : Set (SHist 𝔸 W Fml X)}
    {q₀ q : (Env.script G H).Q} {x : SHist 𝔸 W Fml X}
    (hg : Script.Gen (Env.script G H) q₀ x q) :
    ∀ r ∈ x.recs, ∃ r₀ ∈ q.recs, r.lbl = r₀.lbl := by
  induction hg with
  | nil => intro r hr; simp at hr
  | @snoc x q q' B N l acc hg hm ih =>
    intro r hr
    have hm' : Script.Mv G H q B N l acc q' := hm
    obtain ⟨r₁, rfl, -, -, hl, -, -⟩ := hm'
    simp only [SHist.snoc, List.mem_append, List.mem_singleton] at hr ⊢
    rcases hr with hr | rfl
    · obtain ⟨r₀, h0, e⟩ := ih r hr
      exact ⟨r₀, Or.inl h0, e⟩
    · exact ⟨r₁, Or.inr rfl, hl.symm⟩

omit [Infinite 𝔸] in
theorem SHist.proof_supports_rec {s : Set 𝔸} {x : SHist 𝔸 W Fml X} (hs : Supports s x) {r : SRec 𝔸 W Fml X}
    (hr : r ∈ x.recs) : Supports s r := fun ρ hρ => by
  have e : x.recs.map (ρ • ·) = x.recs := congrArg SHist.recs (hs ρ hρ)
  have key : ∀ l : List (SRec 𝔸 W Fml X), l.map (ρ • ·) = l → ∀ r ∈ l, ρ • r = r := by
    intro l
    induction l with
    | nil => intro _ r hr; simp at hr
    | cons a l ih =>
      intro e r hr
      simp only [List.map_cons, List.cons.injEq] at e
      rcases List.mem_cons.1 hr with rfl | hr
      · exact e.1
      · exact ih e.2 r hr
  exact key _ e r hr

theorem SHist.proof_pre_snoc_cases
    {𝔸 : Type u} [DecidableEq 𝔸] {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]
    {x h : SHist 𝔸 W Fml X} {r' r : SRec 𝔸 W Fml X}
    (hp : (x.snoc r').Pre (h.snoc r)) : (x = h ∧ r' = r) ∨ (x.snoc r').Pre h := by
  obtain ⟨e1, e2⟩ := hp
  simp only [SHist.snoc] at e1 e2
  rcases List.prefix_concat_iff.1 e2 with e3 | e3
  · obtain ⟨e4, e5⟩ := List.append_inj' e3 rfl
    left
    refine ⟨?_, by simpa using e5⟩
    cases x; cases h
    simp only at e1 e4
    rw [e1, e4]
  · exact Or.inr ⟨e1, e3⟩

end SSA.Veacde6ef.SC.Pool
