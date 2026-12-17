module

public import Silmaril.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEMove.Defs
public import Silmaril.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEInv.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEMove.Tables
import Silmaril.Proofs.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEMove.Tokens
import Silmaril.Proofs.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEMove.Node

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

theorem proof_quiet_case
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {π : FinPerm 𝔸} {u u' : 𝔸} {PL PT : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}
    {g g₁ : Part 𝔸 W Fml} (hI : PEInv π u u' PL PT σ g) (hq : g₁.2 = g.2) :
    PEInv π u u' PL PT σ g₁ ∧
      Move sem (mixCfg π PL PT σ) (π • g) (π • (MvLbl.quiet : MvLbl 𝔸 W Fml X))
        (mixCfg π PL PT σ) (π • g₁) := by
  have hpart : ∀ s : Slot 𝔸, s ≠ .env → σ.part g₁ s = σ.part g s := by
    intro s hs
    cases s with
    | env => exact absurd rfl hs
    | _ => rfl
  refine ⟨⟨hI.uL, hI.uT, hI.u'L, hI.u'T, fun s hs hps => ?_, fun s hs hps => ?_⟩, ?_⟩
  · have hne : s ≠ .env := by
      rintro rfl
      exact hps
    rw [hpart s hne]
    exact hI.pool s hs hps
  · by_cases hne : s = .env
    · subst hne
      exact proof_etok_of_snd hq (hI.env .env hs hps)
    · rw [hpart s hne]
      exact hI.env s hs hps
  · exact Move.quiet (congrArg (fun w => π • w) hq)

theorem proof_cont_case {π : FinPerm 𝔸} {u u' : 𝔸} {D PL PT : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}
    {g g₁ p p' : Part 𝔸 W Fml} {t : 𝔸} {x : X}
    (hN : PENames π u u' D σ g) (hI : PEInv π u u' PL PT σ g)
    (ho : σ.out.val t = some (x, p)) (hj : Join p (σ.tokPart t) p') (hj' : Join g p' g₁)
    (ht : π t = t) (hx : π • x = x) (hp : π • p = p) (hQ : π • σ.tok.val t = σ.tok.val t) :
    PEInv π u u' PL PT ((σ.dropOut t).dropTok t) g₁ ∧
      Move sem (mixCfg π PL PT σ) (π • g) (π • MvLbl.cont t x p (σ.tok.val t))
        (mixCfg π PL PT ((σ.dropOut t).dropTok t)) (π • g₁) := by
  have hπ := hN.perm
  have fixL : ∀ a ∈ PL, π a = a := fun a ha => by
    rw [hπ]
    exact FinPerm.swap_apply_of_ne_of_ne (fun e => hI.uL (e ▸ ha)) (fun e => hI.u'L (e ▸ ha))
  have fixT : ∀ a ∈ PT, π a = a := fun a ha => by
    rw [hπ]
    exact FinPerm.swap_apply_of_ne_of_ne (fun e => hI.uT (e ▸ ha)) (fun e => hI.u'T (e ▸ ha))
  have htp : π • σ.tokPart t = σ.tokPart t := by
    unfold Cfg.tokPart
    rw [smul_optTok, ht, hQ]
  have hp' : π • p' = p' := by
    have k := NomSepAlg.join_smul π hj
    rw [hp, htp] at k
    exact join_func k hj
  have hg₁ : Join (π • g) p' (π • g₁) := by
    have k := NomSepAlg.join_smul π hj'
    rwa [hp'] at k
  refine ⟨?_, ?_⟩
  · have hpart : ∀ s : Slot 𝔸, s ≠ .env → s ≠ .out t → s ≠ .tok t →
        ((σ.dropOut t).dropTok t).part g₁ s = σ.part g s := by
      intro s h1 h2 h3
      cases s with
      | env => exact absurd rfl h1
      | tok a =>
        have ha : a ≠ t := fun e => h3 (e ▸ rfl)
        show optTok W a ((σ.tok.erase t).val a) = optTok W a (σ.tok.val a)
        rw [FMap.val_erase_of_ne _ ha]
      | out a =>
        have ha : a ≠ t := fun e => h2 (e ▸ rfl)
        show (((σ.out.erase t).val a).map Prod.snd).getD emp = ((σ.out.val a).map Prod.snd).getD emp
        rw [FMap.val_erase_of_ne _ ha]
      | _ => rfl
    have hout : ((σ.dropOut t).dropTok t).part g₁ (.out t) = emp := by
      show (((σ.out.erase t).val t).map Prod.snd).getD emp = emp
      rw [FMap.val_erase_self]
      rfl
    have htok : ((σ.dropOut t).dropTok t).part g₁ (.tok t) = emp := by
      show optTok W t ((σ.tok.erase t).val t) = emp
      rw [FMap.val_erase_self]
      rfl
    have hmem : ∀ s, s ∈ ((σ.dropOut t).dropTok t).slots → s ∈ σ.slots := by
      intro s hs
      rw [Cfg.slots_dropTok, Cfg.slots_dropOut] at hs
      exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs)
    refine ⟨hI.uL, hI.uT, hI.u'L, hI.u'T, fun s hs hps => ?_, fun s hs hps => ?_⟩
    · by_cases h2 : s = .out t
      · rw [h2, hout]
        exact PTokOk.emp
      by_cases h3 : s = .tok t
      · rw [h3, htok]
        exact PTokOk.emp
      have h1 : s ≠ .env := by
        rintro rfl
        exact hps
      rw [hpart s h1 h2 h3]
      exact hI.pool s (hmem s hs) hps
    · by_cases h1 : s = .env
      · subst h1
        exact ETokOk.join (hI.env .env Cfg.env_mem_slots (fun h => h))
          (proof_etok_fixed hp' fixL fixT) hj'
      by_cases h2 : s = .out t
      · rw [h2, hout]
        exact ETokOk.emp
      by_cases h3 : s = .tok t
      · rw [h3, htok]
        exact ETokOk.emp
      rw [hpart s h1 h2 h3]
      exact hI.env s (hmem s hs) hps
  · rw [MvLbl.smul_cont, ht, hx, hp, hQ]
    exact Move.cont (σ := mixCfg π PL PT σ) ho hj hg₁

end PEMove

open PEMove in
theorem PEInv.proof_move (hP : PEHyp M sem own) {π : FinPerm 𝔸} {u u' : 𝔸}
    {D D₁ PL PT PL₁ PT₁ : Finset 𝔸} {σ σ₁ : Cfg 𝔸 S W Fml X} {g g₁ z z' : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X}
    (hN : PENames π u u' D σ g) (hI : PEInv π u u' PL PT σ g) (hf : FitsAt sem σ g z)
    (hm : Move sem σ g l σ₁ g₁) (hf₁ : Fits sem σ₁ g₁) (hmade : Disjoint l.made D)
    (hσ₁ : Supports (↑D₁ : Set 𝔸) σ₁) (_hg₁ : supp (𝔸 := 𝔸) g₁ ⊆ D₁)
    (hl : l.names ⊆ D₁) (hu'₁ : u' ∉ D₁)
    (hPL : ∀ ℓ, ℓ ∈ PL₁ ↔ ℓ ∈ PL ∧ σ₁.lk.val ℓ = σ.lk.val ℓ)
    (hPT : ∀ a, a ∈ PT₁ ↔ a ∈ PT ∧ σ₁.th.val a = σ.th.val a)
    (hfL : ∀ ℓ ∈ PL, σ₁.lk.val ℓ ≠ σ.lk.val ℓ →
      ∀ e, σ.lk.val ℓ = some e → π • e.2.part = e.2.part)
    (hfT : ∀ a ∈ PT, σ₁.th.val a ≠ σ.th.val a →
      ∀ e, σ.th.val a = some e → π • e.2.part = e.2.part)
    (hfO : ∀ (t : 𝔸) (x : X) (p : Part 𝔸 W Fml), σ.out.val t = some (x, p) →
      σ₁.out.val t = none → π t = t ∧ π • x = x ∧ π • p = p ∧ π • σ.tok.val t = σ.tok.val t)
    (hf' : FitsAt sem (mixCfg π PL PT σ) (π • g) z') :
    PEInv π u u' PL₁ PT₁ σ₁ g₁ ∧
      Move sem (mixCfg π PL PT σ) (π • g) (π • l) (mixCfg π PL₁ PT₁ σ₁) (π • g₁) := by
  cases hm with
  | quiet hq =>
    have e1 : PL₁ = PL := Finset.ext fun ℓ => by rw [hPL]; exact and_iff_left rfl
    have e2 : PT₁ = PT := Finset.ext fun a => by rw [hPT]; exact and_iff_left rfl
    subst e1 e2
    exact proof_quiet_case hI hq
  | node hE hnew =>
    exact proof_node_case hP.semEq hN hI hf hE hnew hmade hl hu'₁ hPL hPT hfL hfT
  | @cont _ t x p p' ho hj hj' =>
    obtain ⟨ht, hx, hp, hQ⟩ := hfO t x p ho (by
      show (σ.out.erase t).val t = none
      exact FMap.val_erase_self _ _)
    have e1 : PL₁ = PL := Finset.ext fun ℓ => by rw [hPL]; exact and_iff_left rfl
    have e2 : PT₁ = PT := Finset.ext fun a => by rw [hPT]; exact and_iff_left rfl
    subst e1 e2
    exact proof_cont_case hN hI ho hj hj' ht hx hp hQ

end SSA.V2d0080c6.SC.Pool
