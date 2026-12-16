module

public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValidSafe.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolValidSafe.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

local macro "not_at " ht:ident hs:ident : tactic =>
  `(tactic| first
    | exact (Tree.ret_ne_node _ _ _
        (Prod.mk.inj (Option.some.inj (($ht).symm.trans $hs))).1).elim
    | cases Tree.node_act_inj (Prod.mk.inj (Option.some.inj (($ht).symm.trans $hs))).1)

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_gone_of_stop {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (h : Step M sem σ g t B N σ')
    (hs : σ.pool.val t = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p)) :
    σ'.pool.val t = none := by
  cases h with
  | stop ht _ _ _ => simp [Cfg.dropThr, Cfg.dropTok, Cfg.withTbl]
  | stopRest ht _ _ _ _ => simp [Cfg.dropThr, Cfg.dropTok, Cfg.setRest]
  | ret ht => not_at ht hs
  | base ht _ _ _ _ => not_at ht hs
  | fork ht _ _ _ _ _ _ _ _ => not_at ht hs
  | join ht _ => not_at ht hs
  | detach ht _ => not_at ht hs
  | newlock ht _ => not_at ht hs
  | acquire ht _ => not_at ht hs
  | release ht _ => not_at ht hs
  | destroy ht _ => not_at ht hs

namespace KeptS

variable {t : 𝔸} {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D D' : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X}
  {g g' : Part 𝔸 W Fml}

theorem proof_sys_step (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂)
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂) {E : Env 𝔸 W Fml X}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : KeptS M sem t Q Sp u.1 u.2.1 (E.part u.2.2))
    (hs : (sys M sem E).step u u') : KeptS M sem t Q Sp u'.1 u'.2.1 (E.part u'.2.2) := by
  refine ⟨h.kept.sys_step hQ hs, ?_, ?_⟩
  · have hs' : EStep M sem E.part u u' := hs
    cases hs' with
    | mk hF hst hd => exact Finset.mem_union_left _ (Finset.mem_union_left _ h.id)
  · have hs' : EStep M sem E.part u u' := hs
    cases hs' with
    | @mk D σ σ' q s B N z hF hst hd =>
      intro c' r' ht'
      have hdD : Disjoint B D := hd.mono_right Finset.subset_union_left
      by_cases hst' : s = t
      · subst hst'
        obtain ⟨⟨c, r⟩, ht⟩ := FMap.mem_dom_iff.1 hst.mem_pool
        by_cases hret : ∃ x, c = Tree.ret x
        · obtain ⟨x, rfl⟩ := hret
          obtain ⟨-, -, rfl⟩ := hst.ret_inv ht
          simp [Cfg.putOut, Cfg.dropThr] at ht'
        · by_cases hstop : ∃ κ, c = Tree.node ⟨.inr .stop, PUnit.unit⟩ κ
          · obtain ⟨κ, rfl⟩ := hstop
            rw [hst.proof_gone_of_stop ht] at ht'
            cases ht'
          · exact (hst.safe_selfRev ht hF (h.thr c r ht) hdD (fun x e => hret ⟨x, e⟩)
              (fun κ e => hstop ⟨κ, e⟩) ht').weaken Finset.subset_union_left hQ hSp
      · have htB : t ∉ B := fun hb =>
          Finset.disjoint_left.1 hdD hb h.id
        have ht : σ.pool.val t = some (c', r') :=
          (hst.pool_val_other (fun e => hst' e.symm) htB).symm.trans ht'
        exact (h.thr c' r' ht).weaken
          (Finset.subset_union_left.trans Finset.subset_union_left) hQ hSp

theorem proof_sys_move (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂)
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂) {E : Env 𝔸 W Fml X} {acc : Bool}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : KeptS M sem t Q Sp u.1 u.2.1 (E.part u.2.2))
    (hm : (sys M sem E).move u acc u') : KeptS M sem t Q Sp u'.1 u'.2.1 (E.part u'.2.2) := by
  have hm' : EMove sem E.part (fun q B N l q' => E.move q B N l acc q') u u' := hm
  refine ⟨h.kept.sys_move hQ hm, ?_, ?_⟩
  · cases hm' with
    | mk hF hmE hmv hfit hd =>
      exact Finset.mem_union_left _ (Finset.mem_union_left _ h.id)
  · cases hm' with
    | @mk D σ σ' q q' B N l z hF hmE hmv hfit hd =>
      intro c r ht
      have hp : σ'.pool = σ.pool := by cases hmv <;> rfl
      rw [hp] at ht
      exact (h.thr c r ht).weaken
        (Finset.subset_union_left.trans Finset.subset_union_left) hQ hSp

theorem proof_reach (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂)
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂) {E : Env 𝔸 W Fml X}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hr : (sys M sem E).Reach u u')
    (h : KeptS M sem t Q Sp u.1 u.2.1 (E.part u.2.2)) :
    KeptS M sem t Q Sp u'.1 u'.2.1 (E.part u'.2.2) := by
  induction hr with
  | refl => exact h
  | tail _ ht ih =>
    rcases ht with hs | ⟨acc, hm⟩
    · exact ih.proof_sys_step hQ hSp hs
    · exact ih.proof_sys_move hQ hSp hm

end KeptS

theorem proof_keptS_one {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂)
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂) {D D₁ : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p g : Part 𝔸 W Fml} (hs : M.SafeDRev sem Q Sp D c p)
    (hD : D ⊆ D₁) {T : Tbl 𝔸 W Fml} {t : 𝔸} (ht : t ∈ D₁) {o : Option Fml}
    (hSo : StopOk sem Sp o) (hF : Fits sem (Cfg.one T t c p o) g) :
    KeptS M sem t Q Sp D₁ (Cfg.one T t c p o) g := by
  have hval : (Cfg.one T t c p o : Cfg 𝔸 S W Fml X).pool.val t = some (c, p) :=
    FMap.val_single_self _ _
  refine ⟨⟨⟨hF, fun s c₁ p₁ hs₁ => ?_⟩, fun s z p' ho => ?_⟩, ht, fun c₁ r₁ h₁ => ?_⟩
  · by_cases hst : s = t
    · subst hst
      rw [hval] at hs₁
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs₁)
      refine hs.weaken hD (fun D₁ D₂ h12 e he => ⟨rfl, hQ D₁ D₂ h12 he⟩)
        (fun D₁ D₂ _ x hq => ?_)
      cases o with
      | none => rw [hSo D₁] at hq; exact hq.elim
      | some Qf => exact ⟨Qf, FMap.val_single_self _ _, hSo D₁ hq⟩
    · rw [show (Cfg.one T t c p o : Cfg 𝔸 S W Fml X).pool.val s = none from
        FMap.val_single_of_ne hst _] at hs₁
      cases hs₁
  · have hs' : s ∈ (Cfg.one T t c p o).out.dom := FMap.mem_dom_of_eq_some ho
    rw [Cfg.one_outD16] at hs'
    exact absurd hs' (Finset.notMem_empty _)
  · rw [hval] at h₁
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h₁)
    exact hs.weaken hD hQ hSp

end Pool

end SSA
