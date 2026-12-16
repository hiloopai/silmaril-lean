module

public import Silmaril.Proofs.SSA.RestrictiveExits.Terminating.Stages

/-! # Construct total typings from inductive admission, including nested loops -/

@[expose] public section
noncomputable section

namespace Silmaril.SSA.RestrictiveExits.Terminating.Arguments

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom _root_.SSA.Conservativity
open scoped ProdAlg

open _root_.SSA.Std
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m n : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸

open RestrictiveExits.Proofs (empty sub represent_set wk_at)

variable {B : sig.Ty} {L : LTyR (thr 𝔸).parts Γ l}

private theorem lab_set (s : Lbl sig Γ l k) :
    (lab (specs 𝔸) B L s).set .none = lab (specs 𝔸) B L s := represent_set _ _

private def reg (B : sig.Ty) (L : LTyR (T).parts Γ l) (r : Reg sig Γ l) : CAssn T Γ :=
  ⟨fun γ => twp (specs 𝔸) B (r.emb T) γ (L.at γ) (),
    fun π γ => perm (Sg := specs 𝔸) (B := B) π (r.emb T) γ (LTyR.at_smul_mem π L γ) ()⟩

private theorem op_in {P : CAssn T Γ} {f : sig.EOp} {v : Tm sig .pure Γ (sig.esrc f)}
    {r : Reg sig (sig.etrg f :: Γ) l}
    (h : Admitted (specs 𝔸) B L (.op f v r) P) (γ : (I).env Γ) :
    P.sat γ ⊆ action (specs 𝔸) B f ((I).val v γ) (fun x => (reg B L.wk r).sat (γ, x)) := by
  simp only [reg, wk_at L γ]
  exact h γ ()

private def Checked (B : sig.Ty) (L : LTyR (T).parts Γ l) :
    {p : sig.CTy} → LTm sig Γ l p → Prop
  | .reg, r => ∀ P, Admitted (specs 𝔸) B L r P →
      CDer (specs 𝔸) (eff 𝔸) (empty T) (.reg .tot L (r.emb T) P Fx.none)
  | .lab _, t => CDer (specs 𝔸) (eff 𝔸) (empty T)
      (.lab .tot L (t.emb T) (lab (specs 𝔸) B L t))

private theorem check_loop (s : Lbl sig Γ l k) (t : Lbl sig Γ (.prod k m) m)
    (hs : Checked B L s)
    (body : ∀ N : LTyR (T).parts (rankTy :: Γ) (.prod k m), Checked B N t.wk) :
    Checked B L (.fix s t) := by
  let K := lab (specs 𝔸) B L s
  let M := stagesAt B t K
  have ht := CDer.subLab .tot (body _) (lab_sub (decrease B t K))
  rw [show (stagesAt B t K).set .none = M from represent_set _ _, LTm.wk, LTm.emb_ren] at ht
  have d := CDer.fixTotal (t := t.emb T) smaller invariant wellFounded hs ht
  apply CDer.subLab .tot d
  rw [← lab_set]
  refine sub _ _ fun γ => ?_
  rw [lab_at, stages_ex, show K = lab (specs 𝔸) B L s from rfl, lab_at]
  exact le_rfl

-- Quantifying over renamings lets the body induction hypothesis see
-- a new variant variable at each nested loop.
private theorem checked_ren (u : LTm sig Γ l p) {Δ : Ctx sig}
    (ρ : Ren Γ Δ) (N : LTyR (T).parts Δ l) : Checked B N (u.ren ρ) := by
  induction u generalizing Δ with
  | stoup =>
    apply CDer.subLab .tot (.stoup _)
    rw [← lab_set]
    exact sub _ _ (lab_self (specs 𝔸) B N .stoup)
  | top => exact .top _
  | fst _ ih => exact .fst _ (ih ρ N)
  | snd _ ih => exact .snd _ (ih ρ N)
  | pair _ _ ih ik => exact .pair _ (ih ρ N) (ik ρ N)
  | fix s t ih ik =>
    refine check_loop (s.ren ρ) (t.ren ρ) (ih ρ N) fun K => ?_
    rw [LTm.wk, LTm.ren_ren]
    exact ik _ K
  | lam r ih =>
    have h := ih ρ.lift N.wk _ (lam_in (lab_self (specs 𝔸) B N (.lam (r.ren ρ.lift))))
    exact .subLab _ (.lam _ h) (.arr (fun _ _ hx => hx) (Fx.le_none _))
  | app t v ih =>
    exact fun _ h => .conseq _ (.app _ (ih ρ N) (v.ren ρ) (Fx.le_none _))
      (app_in (t.ren ρ) _ h)
  | abort v => exact fun _ _ => .subEffectReg _ (.abort _ (v.ren ρ)) (Fx.le_none _)
  | let_ _ _ ih => exact fun _ h => .let_ _ (ih ρ.lift _ _ (let_in h))
  | letpair _ _ ih => exact fun _ h => .letpair _ (ih ρ.lift.lift _ _ (pair_in h))
  | case _ _ _ ih ik =>
    intro P h
    exact .subEffectReg _ (.case _ (ih ρ.lift _ _ (case_in h).1) (ik ρ.lift _ _ (case_in h).2))
      (Fx.le_none _)
  | op f v r ih =>
    intro P h
    have hr := ih ρ.lift N.wk (reg B N.wk (r.ren ρ.lift)) (fun _ _ => le_rfl)
    exact .subEffectReg _ (Proofs.type_op (ε := Fx.none) hr (op_in h)) (Fx.le_none _)
  | @slet Γ l k p s u ih ik =>
    cases p with
    | lab m =>
      have h := slet_in (lab_self (specs 𝔸) B N (.slet (s.ren ρ) (u.ren ρ)))
      have ht := CDer.subLab .tot (ik ρ _) (lab_sub h)
      rw [lab_set] at ht
      exact .sletLab _ (ih ρ N) ht
    | reg => exact fun _ h => .sletReg _ (ih ρ N) (ik ρ _ _ (slet_in h))

private theorem checked (u : LTm sig Γ l p) : Checked B L u := by
  rw [← LTm.ren_id u]
  exact checked_ren u _ L

theorem total_reg {r : Reg sig Γ l} {P : CAssn T Γ} (d : Admitted (specs 𝔸) B L r P) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot L (r.emb T) P Fx.none) :=
  Proofs.extend (checked r P d)

theorem total_lab {s : Lbl sig Γ l k} {K : LTyR (T).parts Γ k} (d : Admitted (specs 𝔸) B L s K) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.lab .tot L (s.emb T) (K.set .none)) :=
  Proofs.extend (.subLab .tot (checked s) (lab_sub d))

end Silmaril.SSA.RestrictiveExits.Terminating.Arguments
