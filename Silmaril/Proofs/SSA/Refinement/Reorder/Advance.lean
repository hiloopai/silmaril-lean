module

public import Silmaril.SSA.Refinement.NoFault.Bridge.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLocalFirst.Thms
import Silmaril.Proofs.SSA.Refinement.Reorder.Front
import Silmaril.Proofs.SSA.Refinement.Reorder.Idle

/-! Adapted from Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Thread/PoolAdvanceRun.lean`.
See `NOTICES/KrishnaswamiSSA`. The run invariant uses local fault freedom. -/

public section

namespace SSA.Refinement.Reorder.Proofs

universe u

open Nom SepAlg Pool NoFault
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

variable {E : Pool.Env 𝔸 W Fml X}

variable [MulAction (FinPerm 𝔸) E.Q]

section Shows

variable {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {s : 𝔸} {k₀ : S.Kind}
  {v₀ : S.Arg k₀} {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k₀, v₀⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

theorem advance_fin (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hL : M.LocalAct ⟨k₀, v₀⟩) (hK : Known E D σ q) (hG : Fits sem σ (E.part q) ∧ Free M sem E (D, σ, q))
    (hs : σ.pool.val s = some (Tree.node ⟨.inl k₀, v₀⟩ κ, p))
    (htot : ∀ g w, Join p.1 g w → M.step ⟨k₀, v₀⟩ w ≠ some ∅)
    {Φ : Cfg 𝔸 S W Fml X × E.Q → Prop} {d : Bool}
    (hΦ : ∀ σ' q', Φ (σ', q') → σ'.pool.dom = ∅ ∨ ∀ σ'', Φ (σ'', q'))
    (hd : d = true → ∀ σ' σ'' q', Φ (σ', q') → Φ (σ'', q'))
    (h : (sys M sem E).Fin (fun w => Φ w.2) d (D, σ, q)) :
    ∃ u', SStep M sem E s (D, σ, q) u' ∧
      (sys M sem E).Fin (fun w => ∃ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) ∧ Φ (π • w.2)) d u' := by
  obtain ⟨σ₁, σ₂, g₁, hsp, hs₂, hs₁, hk₁, hout₂, hdom₂, hside, hK₁, hG₁, hids, hg₁⟩ :=
    adv_start hW hP hsem hK hG hs
  let Φ₃ : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q) → Prop :=
    fun v => ∃ σ', (d = false → Split σ' v.2.1 v.2.2.1) ∧ Φ (σ', v.2.2.2.2)
  have hJ : JRel sem E (D, σ, q) (D, σ₁, (σ₂, g₁, q)) :=
    JRel.mk hsp hside hG.1 (Finset.Subset.refl _) hids
  have h₃ : (W3 M sem E).joined.Fin Φ₃ d (D, σ₁, (σ₂, g₁, q)) :=
    (NoFault.split_sim hW).fin (fun u v hR hu => ⟨u.2.1, fun _ => hR.1.split.1, by
      rw [hR.1.split.2]; exact hu⟩) ⟨hJ, rfl, hK, hG.2⟩ h
  -- a step of the pool keeps the state of the environment
  have hkeep : d = true → ∀ x y, (W3 M sem E).a x y ∨ (W3 M sem E).b x y → Φ₃ x → Φ₃ y := by
    rintro hd' x y hxy ⟨σ', -, hσ'⟩
    have e : y.2.2.2.2 = x.2.2.2.2 := by
      rcases hxy with ha | hb
      · have ha' : EStep M sem (fun x : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q => x.2.1) x y :=
          ha
        cases ha' with
        | mk _ _ _ => rfl
      · have hb' : EMove sem (fun x : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q => x.2.1)
            (BsThr M sem E) x y := hb
        cases hb' with
        | mk _ hbs _ _ _ =>
          cases hbs with
          | mk _ _ => rfl
    refine ⟨σ', fun e' => ?_, ?_⟩
    · rw [hd'] at e'
      cases e'
    · rw [e]
      exact hσ'
  have hbot : d = true → ∀ s₁, (W3 M sem E).alone.Reach (D, σ₁, (σ₂, g₁, q)) s₁ →
      ¬ (W3 M sem E).bot₂ s₁ := by
    rintro - s₁ hr ⟨t, p₁, ht⟩
    rw [(alone_reach_keeps hout₂ hr).1] at ht
    have ht' : σ₂.pool.val t = some (⊥, p₁) := ht
    obtain rfl := hdom₂ t (FMap.mem_dom_of_eq_some ht')
    exact Tree.bot_ne_node _ _ (Prod.mk.inj (Option.some.inj (ht'.symm.trans hs₂))).1
  rcases Sys3.fin_first hbot hkeep h₃ with hal | ⟨s₁, s₂, hr, hb, hrest⟩
  · -- the thread takes no step
    obtain ⟨B₀, b₀, h', D', ga, hstep, hJ', hadvF⟩ := advance_none hW hI hsem hL hK hG hs hsp
      hs₂ hs₁ hk₁ hout₂ hside hg₁ hids hK₁ hG₁ htot
    let Φ₄ : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q) → Prop :=
      fun v => ∃ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) ∧ ∀ σ'', Φ (σ'', π • v.2.2.2.2)
    have h₄ : (W3 M sem E).alone.Fin Φ₄ d
        (D', σ₁, (σ₂.setThr s (κ b₀) (h', p.2), ga, q)) := by
      refine (adv_sim hW hE hP hsem hK.env hL hout₂).fin ?_ hadvF hal
      rintro u v hF ⟨σ', hσs, hσ'⟩
      obtain ⟨π, hπ, eq⟩ := ahead_state hF
      have hall : ∀ σ'', Φ (σ'', u.2.2.2.2) := by
        cases d with
        | true => exact fun σ'' => hd rfl σ' σ'' _ hσ'
        | false =>
          have hsp' := hσs rfl
          rw [hF.1] at hsp'
          have hne : σ'.pool.dom ≠ ∅ := Finset.ne_empty_of_mem
            (FMap.mem_dom_of_eq_some (hsp'.pool.right hs₂))
          exact (hΦ σ' _ hσ').resolve_left hne
      refine ⟨π⁻¹, fun a ha => FinPerm.inv_apply_of_fixes (hπ a ha), fun σ'' => ?_⟩
      rw [eq, inv_smul_smul]
      exact hall σ''
    have h₅ : (W3 M sem E).joined.Fin Φ₄ d (D', σ₁, (σ₂.setThr s (κ b₀) (h', p.2), ga, q)) :=
      Sys3.alone_sim.fin (fun u v e hu => e ▸ hu) rfl h₄
    refine ⟨_, hstep, (merge_sim hW hP).fin ?_ hJ' h₅⟩
    rintro v u hR ⟨π, hπ, hall⟩
    refine ⟨π, hπ, ?_⟩
    have := hall (π • u.2.1)
    rw [hR.split.2] at this
    exact this
  · -- the thread takes a step
    obtain ⟨u', u₂, hstep, hu, hJ₂⟩ := advance_first hW hI hP hsem hL hK hG hs hsp hs₂ hs₁ hk₁
      hout₂ hdom₂ hside hg₁ hids hK₁ hG₁ hr hb
    refine ⟨u', hstep, Sys.Fin.of_reach hu ((merge_sim hW hP).fin ?_ hJ₂ hrest)⟩
    rintro v u hR ⟨σ', hσs, hσ'⟩
    refine ⟨1, fun _ _ => rfl, ?_⟩
    rw [one_smul]
    rw [hR.split.2] at hσ'
    cases d with
    | true => exact hd rfl σ' _ _ hσ'
    | false =>
      obtain rfl := (hσs rfl).func hR.split.1
      exact hσ'

theorem advance_inf (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hL : M.LocalAct ⟨k₀, v₀⟩) (hK : Known E D σ q) (hG : Fits sem σ (E.part q) ∧ Free M sem E (D, σ, q))
    (hs : σ.pool.val s = some (Tree.node ⟨.inl k₀, v₀⟩ κ, p))
    (htot : ∀ g w, Join p.1 g w → M.step ⟨k₀, v₀⟩ w ≠ some ∅)
    (h : (sys M sem E).Inf (D, σ, q)) :
    ∃ u', SStep M sem E s (D, σ, q) u' ∧ (sys M sem E).Inf u' := by
  obtain ⟨σ₁, σ₂, g₁, hsp, hs₂, hs₁, hk₁, hout₂, hdom₂, hside, hK₁, hG₁, hids, hg₁⟩ :=
    adv_start hW hP hsem hK hG hs
  have hJ : JRel sem E (D, σ, q) (D, σ₁, (σ₂, g₁, q)) :=
    JRel.mk hsp hside hG.1 (Finset.Subset.refl _) hids
  have h₃ : (W3 M sem E).joined.Inf (D, σ₁, (σ₂, g₁, q)) :=
    (NoFault.split_sim hW).inf ⟨hJ, rfl, hK, hG.2⟩ h
  rcases Sys3.inf_first h₃ with hal | ⟨s₁, s₂, hr, hb, hrest⟩
  · obtain ⟨B₀, b₀, h', D', ga, hstep, hJ', hadvF⟩ := advance_none hW hI hsem hL hK hG hs hsp
      hs₂ hs₁ hk₁ hout₂ hside hg₁ hids hK₁ hG₁ htot
    exact ⟨_, hstep, (merge_sim hW hP).inf hJ' (Sys3.alone_sim.inf rfl
      ((adv_sim hW hE hP hsem hK.env hL hout₂).inf hadvF hal))⟩
  · obtain ⟨u', u₂, hstep, hu, hJ₂⟩ := advance_first hW hI hP hsem hL hK hG hs hsp hs₂ hs₁ hk₁
      hout₂ hdom₂ hside hg₁ hids hK₁ hG₁ hr hb
    exact ⟨u', hstep, Sys.Inf.of_reach hu ((merge_sim hW hP).inf hJ₂ hrest)⟩

end Shows

end SSA.Refinement.Reorder.Proofs
