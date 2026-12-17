module

public import Silmaril.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEMove.Defs
public import Silmaril.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEInv.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEMove.Tables
import Silmaril.Proofs.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEMove.Tokens

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSidesPEMove.lean
   Revision 2d0080c609ab86c94ceec0991a2a93b69b488fdf. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V2d0080c6.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.Vc314fd3e.SC.Pool
open _root_.SSA.Veacde6ef.SC.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {own : W → Finset 𝔸}

namespace PEMove

theorem proof_node_case
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {π : FinPerm 𝔸} {u u' : 𝔸} {D D₁ PL PT PL₁ PT₁ : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}
    {g g₁ z : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml} {T₁ : Tbl 𝔸 W Fml}
    (hN : PENames π u u' D σ g) (hI : PEInv π u u' PL PT σ g) (hf : FitsAt sem σ g z)
    (hE : EAct sem σ.toTbl g l T₁ g₁) (hnew : Disjoint l.new (σ.pool.dom ∪ σ.out.dom))
    (hmade : Disjoint l.made D) (hl : l.names ⊆ D₁) (hu'₁ : u' ∉ D₁)
    (hPL : ∀ ℓ, ℓ ∈ PL₁ ↔ ℓ ∈ PL ∧ T₁.lk.val ℓ = σ.lk.val ℓ)
    (hPT : ∀ a, a ∈ PT₁ ↔ a ∈ PT ∧ T₁.th.val a = σ.th.val a)
    (hfL : ∀ ℓ ∈ PL, T₁.lk.val ℓ ≠ σ.lk.val ℓ →
      ∀ e, σ.lk.val ℓ = some e → π • e.2.part = e.2.part)
    (hfT : ∀ a ∈ PT, T₁.th.val a ≠ σ.th.val a →
      ∀ e, σ.th.val a = some e → π • e.2.part = e.2.part) :
    PEInv π u u' PL₁ PT₁ (σ.withTbl T₁) g₁ ∧
      Move sem (mixCfg π PL PT σ) (π • g) (.node (π • l)) (mixCfg π PL₁ PT₁ (σ.withTbl T₁))
        (π • g₁) := by
  have hπ := hN.perm
  have fixL : ∀ a ∈ PL, π a = a := fun a ha => by
    rw [hπ]
    exact FinPerm.swap_apply_of_ne_of_ne (fun e => hI.uL (e ▸ ha)) (fun e => hI.u'L (e ▸ ha))
  have fixT : ∀ a ∈ PT, π a = a := fun a ha => by
    rw [hπ]
    exact FinPerm.swap_apply_of_ne_of_ne (fun e => hI.uT (e ▸ ha)) (fun e => hI.u'T (e ▸ ha))
  have hgE : ETokOk π PL PT g := hI.env .env Cfg.env_mem_slots (fun h => h)
  obtain ⟨tL, tT⟩ := proof_eact_touch hE
  -- the formula of a changed entry of the side of the pool is fixed
  have fmlL : ∀ a ∈ PL, σ.lk.val a ≠ T₁.lk.val a → ∀ e, σ.lk.val a = some e → π • e.1 = e.1 := by
    intro a ha hc e he
    rcases tL a hc with ⟨hn, -⟩ | ⟨-, c, hc'⟩
    · rw [he] at hn
      cases hn
    · rw [← proof_fml_cell (s := .env) hf Cfg.env_mem_slots hc' he]
      exact hgE.cell a c hc' ha
  have fmlT : ∀ a ∈ PT, σ.th.val a ≠ T₁.th.val a → ∀ e, σ.th.val a = some e → π • e.1 = e.1 := by
    intro a ha hc e he
    rcases tT a hc with ⟨hn, -⟩ | ⟨-, ⟨Q, hQ⟩ | ⟨Q, hQ⟩⟩
    · rw [he] at hn
      cases hn
    · rw [← proof_fml_hdl (s := .env) hf Cfg.env_mem_slots hQ he]
      exact hgE.hdl a Q hQ ha
    · rw [← proof_fml_run (s := .env) hf Cfg.env_mem_slots hQ he]
      exact hgE.run a Q hQ ha
  have entL : ∀ a ∈ PL, T₁.lk.val a ≠ σ.lk.val a →
      (σ.lk.val a).map (fun b => π • b) = σ.lk.val a := by
    intro a ha hc
    cases he : σ.lk.val a with
    | none => rfl
    | some e =>
      obtain ⟨φ, st⟩ := e
      have h1 := fmlL a ha (Ne.symm hc) _ he
      have h2 := proof_lockE_fix (hfL a ha hc _ he)
      simp only at h1 h2
      show some (π • (φ, st)) = some (φ, st)
      rw [Prod.smul_mk, h1, h2]
  have entT : ∀ a ∈ PT, T₁.th.val a ≠ σ.th.val a →
      (σ.th.val a).map (fun b => π • b) = σ.th.val a := by
    intro a ha hc
    cases he : σ.th.val a with
    | none => rfl
    | some e =>
      obtain ⟨φ, st⟩ := e
      have h1 := fmlT a ha (Ne.symm hc) _ he
      have h2 := proof_thrE_fix (hfT a ha hc _ he)
      simp only at h1 h2
      show some (π • (φ, st)) = some (φ, st)
      rw [Prod.smul_mk, h1, h2]
  -- the move of the renamed run
  have relL := proof_rel_mix (π := π) (m := σ.lk) (m₁ := T₁.lk) hPL fixL entL
  have relT := proof_rel_mix (π := π) (m := σ.th) (m₁ := T₁.th) hPT fixT entT
  have hE₂ : EAct sem (mixTbl π PL PT σ.toTbl) (π • g) (π • l) (mixTbl π PL₁ PT₁ T₁) (π • g₁) :=
    proof_eact_tr (EAct.smul hsem π hE) relL relT (fun a ha => proof_mix_none fixT a ha)
  have fixNew : ∀ a ∈ l.new, π a = a := fun a ha => by
    have hm := proof_lbl_new_made l ha
    have haD : a ∉ D := Finset.disjoint_left.1 hmade hm
    have haD₁ : a ∈ D₁ := hl (proof_lbl_made_names l hm)
    rw [hπ]
    exact FinPerm.swap_apply_of_ne_of_ne (fun e => haD (e ▸ hN.uD))
      (fun e => hu'₁ (e ▸ haD₁))
  have hnew' : Disjoint (π • l).new
      ((mixCfg π PL PT σ).pool.dom ∪ (mixCfg π PL PT σ).out.dom) := by
    rw [Lbl.new_smul, Finset.disjoint_left]
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 ha
    have hb' : π.toEmbedding b = b := fixNew b hb
    rw [hb']
    exact Finset.disjoint_left.1 hnew hb
  have hmove : Move sem (mixCfg π PL PT σ) (π • g) (.node (π • l))
      ((mixCfg π PL PT σ).withTbl (mixTbl π PL₁ PT₁ T₁)) (π • g₁) := Move.node hE₂ hnew'
  refine ⟨?_, hmove⟩
  -- the invariant
  have hPL₁ : PL₁ ⊆ PL := fun a h => ((hPL a).1 h).1
  have hPT₁ : PT₁ ⊆ PT := fun a h => ((hPT a).1 h).1
  have fixL₁ : ∀ a ∈ PL₁, π a = a := fun a h => fixL a (hPL₁ h)
  have fixT₁ : ∀ a ∈ PT₁, π a = a := fun a h => fixT a (hPT₁ h)
  obtain ⟨hg₁, newL, newT⟩ := proof_eact_etok hE (hgE.mono hPL₁ hPT₁)
    (fun y hy => ⟨fun h => hy ((hPL y).1 h).2.symm, fun e he => by
      by_cases hyP : y ∈ PL
      · exact proof_etok_fixed (hfL y hyP (Ne.symm hy) e he) fixL₁ fixT₁
      · have := hI.env (.lock y) (Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some he)) hyP
        rw [Cfg.part_lock_of he] at this
        exact this.mono hPL₁ hPT₁⟩)
    (fun y hy => ⟨fun h => hy ((hPT y).1 h).2.symm, fun e he => by
      by_cases hyP : y ∈ PT
      · exact proof_etok_fixed (hfT y hyP (Ne.symm hy) e he) fixL₁ fixT₁
      · have := hI.env (.ent y) (Cfg.ent_mem_slots.2 (FMap.mem_dom_of_eq_some he)) hyP
        rw [Cfg.part_ent_of he] at this
        exact this.mono hPL₁ hPT₁⟩)
  have up : ∀ s ∈ σ.slots, s ≠ .env → PTokOk π u PL PT (σ.part g s) →
      PTokOk π u PL₁ PT₁ (σ.part g s) := by
    intro s hs hne hp
    have hsD := proof_supp_slot (g := g) hN.sup hs hne
    refine ⟨fun a Q e ha₁ => ?_, fun ℓ c e hℓ₁ => ?_, fun a Q e ha₁ => ?_⟩
    · by_cases ha : a ∈ PT
      · have hc : σ.th.val a ≠ T₁.th.val a := fun h => ha₁ ((hPT a).2 ⟨ha, h.symm⟩)
        refine ⟨fun h => hI.uT (h ▸ ha), ?_⟩
        cases hth : σ.th.val a with
        | none =>
          rcases tT a hc with ⟨-, hm⟩ | ⟨hn, -⟩
          · exact absurd (hsD (proof_mem_supp_hdl e)) (Finset.disjoint_left.1 hmade hm)
          · exact absurd hth hn
        | some e' =>
          rw [proof_fml_hdl hf hs e hth]
          exact fmlT a ha hc _ hth
      · exact hp.hdl a Q e ha
    · by_cases hℓ : ℓ ∈ PL
      · have hc : σ.lk.val ℓ ≠ T₁.lk.val ℓ := fun h => hℓ₁ ((hPL ℓ).2 ⟨hℓ, h.symm⟩)
        refine ⟨fun h => hI.uL (h ▸ hℓ), ?_⟩
        cases hlk : σ.lk.val ℓ with
        | none =>
          rcases tL ℓ hc with ⟨-, hm⟩ | ⟨hn, -⟩
          · exact absurd (hsD (proof_mem_supp_cell e)) (Finset.disjoint_left.1 hmade hm)
          · exact absurd hlk hn
        | some e' =>
          rw [proof_fml_cell hf hs e hlk]
          exact fmlL ℓ hℓ hc _ hlk
      · exact hp.cell ℓ c e hℓ
    · by_cases ha : a ∈ PT
      · have hc : σ.th.val a ≠ T₁.th.val a := fun h => ha₁ ((hPT a).2 ⟨ha, h.symm⟩)
        refine ⟨fun h => hI.uT (h ▸ ha), ?_⟩
        cases hth : σ.th.val a with
        | none =>
          rcases tT a hc with ⟨-, hm⟩ | ⟨hn, -⟩
          · exact absurd (hsD (proof_mem_supp_run e)) (Finset.disjoint_left.1 hmade hm)
          · exact absurd hth hn
        | some e' =>
          rw [proof_fml_run hf hs e hth]
          exact fmlT a ha hc _ hth
      · exact hp.run a Q e ha
  refine ⟨fun h => hI.uL (hPL₁ h), fun h => hI.uT (hPT₁ h), fun h => hI.u'L (hPL₁ h),
    fun h => hI.u'T (hPT₁ h), fun s hs hps => ?_, fun s hs hps => ?_⟩
  · cases s with
    | thr t =>
      have hm : Slot.thr t ∈ σ.slots :=
        Cfg.thr_mem_slots.2 ((Cfg.thr_mem_slots (σ := σ.withTbl T₁)).1 hs)
      rw [proof_part_withTbl (g := g) (by simp) (by simp) (by simp)]
      exact up _ hm (by simp) (hI.pool _ hm trivial)
    | tok t =>
      have hm : Slot.tok t ∈ σ.slots :=
        Cfg.tok_mem_slots.2 ((Cfg.tok_mem_slots (σ := σ.withTbl T₁)).1 hs)
      rw [proof_part_withTbl (g := g) (by simp) (by simp) (by simp)]
      exact up _ hm (by simp) (hI.pool _ hm trivial)
    | out t =>
      have hm : Slot.out t ∈ σ.slots :=
        Cfg.out_mem_slots.2 ((Cfg.out_mem_slots (σ := σ.withTbl T₁)).1 hs)
      rw [proof_part_withTbl (g := g) (by simp) (by simp) (by simp)]
      exact up _ hm (by simp) (hI.pool _ hm trivial)
    | rest =>
      rw [proof_part_withTbl (g := g) (by simp) (by simp) (by simp)]
      exact up _ Cfg.rest_mem_slots (by simp) (hI.pool _ Cfg.rest_mem_slots trivial)
    | lock ℓ =>
      obtain ⟨hℓ, heq⟩ := (hPL ℓ).1 hps
      have hm : Slot.lock ℓ ∈ σ.slots := Cfg.lock_mem_slots.2 ((σ.lk.hdom ℓ).2
        (heq ▸ (T₁.lk.hdom ℓ).1 ((Cfg.lock_mem_slots (σ := σ.withTbl T₁)).1 hs)))
      have hpe : (σ.withTbl T₁).part g₁ (.lock ℓ) = σ.part g (.lock ℓ) := by
        show ((T₁.lk.val ℓ).map _).getD emp = ((σ.lk.val ℓ).map _).getD emp
        rw [heq]
      rw [hpe]
      exact up _ hm (by simp) (hI.pool _ hm hℓ)
    | ent a =>
      obtain ⟨ha, heq⟩ := (hPT a).1 hps
      have hm : Slot.ent a ∈ σ.slots := Cfg.ent_mem_slots.2 ((σ.th.hdom a).2
        (heq ▸ (T₁.th.hdom a).1 ((Cfg.ent_mem_slots (σ := σ.withTbl T₁)).1 hs)))
      have hpe : (σ.withTbl T₁).part g₁ (.ent a) = σ.part g (.ent a) := by
        show ((T₁.th.val a).map _).getD emp = ((σ.th.val a).map _).getD emp
        rw [heq]
      rw [hpe]
      exact up _ hm (by simp) (hI.pool _ hm ha)
    | env => exact hps.elim
  · cases s with
    | thr t => exact absurd trivial hps
    | tok t => exact absurd trivial hps
    | out t => exact absurd trivial hps
    | rest => exact absurd trivial hps
    | lock ℓ =>
      by_cases heq : T₁.lk.val ℓ = σ.lk.val ℓ
      · have hℓ : ℓ ∉ PL := fun h => hps ((hPL ℓ).2 ⟨h, heq⟩)
        have hm : Slot.lock ℓ ∈ σ.slots := Cfg.lock_mem_slots.2 ((σ.lk.hdom ℓ).2
          (heq ▸ (T₁.lk.hdom ℓ).1 ((Cfg.lock_mem_slots (σ := σ.withTbl T₁)).1 hs)))
        have hpe : (σ.withTbl T₁).part g₁ (.lock ℓ) = σ.part g (.lock ℓ) := by
          show ((T₁.lk.val ℓ).map _).getD emp = ((σ.lk.val ℓ).map _).getD emp
          rw [heq]
        rw [hpe]
        exact (hI.env _ hm hℓ).mono hPL₁ hPT₁
      · obtain ⟨e, he⟩ := FMap.mem_dom_iff.1 ((Cfg.lock_mem_slots (σ := σ.withTbl T₁)).1 hs)
        rw [Cfg.part_lock_of (σ := σ.withTbl T₁) he]
        exact newL ℓ e (Ne.symm heq) he
    | ent a =>
      by_cases heq : T₁.th.val a = σ.th.val a
      · have ha : a ∉ PT := fun h => hps ((hPT a).2 ⟨h, heq⟩)
        have hm : Slot.ent a ∈ σ.slots := Cfg.ent_mem_slots.2 ((σ.th.hdom a).2
          (heq ▸ (T₁.th.hdom a).1 ((Cfg.ent_mem_slots (σ := σ.withTbl T₁)).1 hs)))
        have hpe : (σ.withTbl T₁).part g₁ (.ent a) = σ.part g (.ent a) := by
          show ((T₁.th.val a).map _).getD emp = ((σ.th.val a).map _).getD emp
          rw [heq]
        rw [hpe]
        exact (hI.env _ hm ha).mono hPL₁ hPT₁
      · obtain ⟨e, he⟩ := FMap.mem_dom_iff.1 ((Cfg.ent_mem_slots (σ := σ.withTbl T₁)).1 hs)
        rw [Cfg.part_ent_of (σ := σ.withTbl T₁) he]
        exact newT a e (Ne.symm heq) he
    | env => exact hg₁

end PEMove

end SSA.V2d0080c6.SC.Pool
