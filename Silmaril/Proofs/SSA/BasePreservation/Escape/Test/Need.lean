module

public import Silmaril.SSA.BasePreservation.Escape.Test.Defs
import Silmaril.Proofs.SSA.BasePreservation.Escape.Test.Issue

/-! Both read-only invariance and equality-based effect transfer are indispensable. -/

public section

namespace SSA.BasePreservation.Escape.Test.Proofs

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard SepAlg
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig}
  {l : sig.LTy} {X : sig.CTy} {m : Mode} {ε : (HeapTypicality.effects N).E Γ}

private theorem sound {j : Site.J N} (h : Proven j) : j.Valid :=
  Der.sound Std.equivariant Std.noInvent Heap.w1 Std.w2 Std.specs_valid
    (fun _ _ _ _ e => e.elim) h

private def Drained (L : LTyR (model N) Γ l) :=
  ∀ γ x w, w ∈ L.at γ x → w = emp

/-- Generating a name keeps the entire heap. No intermediate assertion can
accept a nonempty heap and still guarantee an empty final heap. -/
private theorem only_empty {M : LTyR (model N) Γ (.arr .unit)} {L : LTyR (model N) Γ (.arr Addr)}
    (h : Proven (.lab m L (generate N) M)) (hf : Drained L) : SubD (Invariant.emptyExit N) M := by
  cases M with
  | arr _ Q φ =>
    refine .arr ?_ (Fx.one_le _)
    rintro ⟨γ, a⟩ w hw
    have H := sound (generate_total (N := N) (Γ := Γ)) γ a
    have hj := join_comm (join_emp w)
    have hb := (H.2 .nb trivial).1 emp rfl w w hj
    rcases hb.2.1 with hdiv | ⟨_, _, _, _, hx, _⟩
    · exact ((H.1.2 emp rfl w w hj).1 hdiv).elim
    obtain ⟨B, x, u, hr, _, hd⟩ := hx.exists_rep_disjoint (Machine.withGhost_equivariant Std.equivariant)
      (supp w ∪ supp γ)
    obtain ⟨p, hpu, hp⟩ := H.triple.exits ((exit N).supports_post γ) rfl hj hr hd
    rw [((exit_at γ x p).mp hp).2] at hpu
    have hu := join_func hpu hj
    obtain ⟨q, hqu, hq⟩ := (sound h γ a).triple.exits (L.supports_post γ) hw (join_emp w) hr
      (by rw [NomSepAlg.supp_emp, Finset.empty_union]; exact hd.mono_right Finset.subset_union_right)
    exact hu.symm.trans ((join_func hqu (join_emp q)).trans (hf γ x q hq))

private inductive Prefix : {l : sig.LTy} → RTm (model N) Γ l .reg →
    RTm (model N) Γ Invariant.finish .reg → Prop
  | bind (r) : Prefix (.slet (generate N) r) r

private theorem prefix_wk {t : RTm (model N) Γ l .reg} {r : RTm (model N) Γ Invariant.finish .reg}
    (ht : Prefix t r) (A : sig.Ty) : Prefix (t.wk (A := A)) r.wk := by
  cases ht
  exact .bind _

local macro "ok" : term => `(by unfold Regular; decide)

private theorem remove {t : RTm (model N) Γ l .reg} {r : RTm (model N) Γ Invariant.finish .reg}
    {P : Assn (model N) Γ} {L : LTyR (model N) Γ l}
    (d : GenReg (specs N) Regular (On (specs N) (HeapTypicality.effects N) Regular) m L t P ε)
    (ht : Prefix t r) (hf : Drained L) :
    On (specs N) (HeapTypicality.effects N) Regular (.reg m (Invariant.emptyExit N) r P ε) := by
  induction d with
  | rule _ _ hc hs hm hl hp he =>
    cases ht
    obtain ⟨M, h, k⟩ := sletReg_inv hc hs
    have sub := only_empty (toDer h) (fun γ x w hw => hf γ x w (hl.sound.1 γ x hw))
    exact block_reg regular_rules k hm sub hp he
  | or _ _ hp ih₁ ih₂ => exact .conseq ok (.or ok (ih₁ ht hf) (ih₂ ht hf)) hp
  | ex _ hp ih =>
    refine .conseq ok (.exReg ok (ih (prefix_wk ht _) ?_)) hp
    intro γ x w hw
    rw [LTyR.at_wk] at hw
    exact hf γ.1 x w hw
  | bot hp => exact of_bot (heap_order N) regular_rules hp

theorem needs_invariance (γ : (model N).env (Addr :: Γ)) (m : Mode) (ε : Fx) :
    ¬ On (specs N) (HeapTypicality.effects N) NoInv
      (.reg m (exit N) (issue N (Γ := Γ)) (Invariant.cell N) ε) := by
  intro d
  obtain ⟨s⟩ := heap_structural N
  have hg := regular_gen s (erase_reg d)
  have hd : Drained ((exit N (Γ := Addr :: Γ)).seq Fx.none) := by
    intro γ x w hw
    rw [LTyR.at_seq] at hw
    exact ((exit_at γ x w).mp hw).2
  have h := remove hg (.bind _) hd
  exact Invariant.needs_invariance γ m Fx.none (mono h (fun _ h => h.1))

private def reachesInhale : {Γ : Ctx sig} → {l : sig.LTy} → {X : sig.CTy} →
    RTm (model N) Γ l X → Prop
  | _, _, _, .inhale .. => True
  | _, _, _, .slet _ r | _, _, _, .exhale _ _ r => reachesInhale r
  | _, _, _, _ => False

private theorem reaches_ren (t : RTm (model N) Γ l X) (ρ : Ren Γ Δ) :
    reachesInhale (t.ren ρ) ↔ reachesInhale t := by
  induction t generalizing Δ <;> try rfl
  case slet ih => exact ih ρ
  case exhale ih => exact ih ρ.lift

private def Bound {E : EffAlg (model N)} : Judg (model N) E → Prop
  | .reg _ _ r P ε => ∀ γ w, w ∈ P.sat γ → reachesInhale r → ¬ E.pred .nb ε
  | _ => True

/-- This necessity argument applies even with arbitrary specifications and effects. -/
private theorem bound {Sg : Specs (model N)} {E : EffAlg (model N)} {j : Judg (model N) E}
    (h : On Sg E (· ≠ .eqEffectReg) j) : Bound j := by
  induction h
  all_goals try exact trivial
  all_goals try assumption
  case eqEffectReg => exact ((show Rule.eqEffectReg ≠ .eqEffectReg by assumption) rfl).elim
  all_goals intro γ w hw g hb
  all_goals try exact g
  case bot => exact hw
  case conseq hp h => exact h γ w (hp γ hw) g hb
  case or h k => exact hw.elim (fun a => h γ w a g hb) (fun b => k γ w b g hb)
  case exReg h =>
    obtain ⟨x, hx⟩ := hw
    exact h (γ, x) w hx ((reaches_ren _ Ren.wk).mpr g) (E.pred_wk _ _ hb)
  case frameReg h =>
    obtain ⟨p, _, hp, _⟩ := hw
    exact h γ p hp g hb
  case roInv h =>
    obtain ⟨p, _, hp, _⟩ := hw
    exact h γ p hp.1 g (E.pred_seq _ _ _ hb).1
  case subEffectReg le h => exact h γ w hw g (E.pred_le _ _ _ _ le hb)
  case thenReg h => exact h γ w hw g (E.pred_seq _ _ _ hb).1
  case exhale e _ _ h =>
    obtain ⟨_, q, _, hq, _⟩ := hw
    exact h (γ, (model N).val e γ) q ⟨hq, rfl⟩ g (E.pred_wk _ _ (E.pred_seq _ _ _ hb).2)
  case inhale | inhaleTotal => exact E.not_inhale _ (E.pred_seq _ _ _ hb).1
  case refillTotal => exact E.not_inhale _ (E.pred_seq _ _ _ (E.pred_seq _ _ _ hb).2).1

theorem needs_transfer {Sg : Specs (model N)} {E : EffAlg (model N)} (γ : (model N).env (Addr :: Γ))
    {L : LTyR (model N) (Addr :: Γ) (.arr Addr)} (m : Mode) (ε : E.E (Addr :: Γ)) (hb : E.pred .nb ε) :
    ¬ On Sg E (· ≠ .eqEffectReg) (.reg m L (issue N (Γ := Γ)) (Invariant.cell N) ε) := by
  intro d
  exact bound d γ _ rfl trivial hb

end SSA.BasePreservation.Escape.Test.Proofs
