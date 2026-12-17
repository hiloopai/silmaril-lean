module

public import Silmaril.Proofs.SSA.RestrictiveExits.Cycles.Laws

/-! The cycle test through created locks. Adapts Cycles/Evaluation and Structural. -/

@[expose] public section
noncomputable section
namespace SSA.HeapTest.Locks
open Ref SSA.Std Nom SepAlg
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸

noncomputable def test : {Γ : Ctx sig} → {l : sig.LTy} → {p : sig.CTy} → CTm T Γ l p →
    (I).env Γ → Input 𝔸 p → Cmd 𝔸 ((I).lab l)
  | _, _, _, .stoup, _ => pureC
  | _, _, _, .fst t, γ => fun e => test t γ (.inl e)
  | _, _, _, .snd t, γ => fun e => test t γ (.inr e)
  | _, _, _, .pair t u, γ => Sum.elim (test t γ) (test u γ)
  | _, _, _, .top, _ => PEmpty.elim
  | _, _, _, .lam r, γ => fun a => test r (γ, a) ()
  | _, _, _, .fix s t, γ => fixed (test s γ) (test t γ)
  | _, _, _, .app t v, γ => fun _ => test t γ ((I).val v γ)
  | _, _, _, .let_ v r, γ => test r (γ, (I).val v γ)
  | _, _, _, .op f v r, γ => fun _ => seq (run (tick f) (act f ((I).val v γ))) fun x => test r (γ, x) ()
  | _, _, _, .letpair v r, γ => test r ((γ, ((I).val v γ).1), ((I).val v γ).2)
  | _, _, _, .case v r s, γ => Sum.elim (fun a => test r (γ, a)) (fun b => test s (γ, b)) ((I).val v γ)
  | _, _, _, .abort v, γ => ((I).val v γ).elim
  | _, _, _, .slet t u, γ => fun a => seq (test u γ a) (test t γ)
  | _, _, _, .inhale _ P r, γ => fun _ => seq (run false (takeIn (P.fam γ))) fun x => test r (γ, x) ()
  | _, _, _, .exhale _ P r, γ => fun _ => seq (run false (giveOut (P.fam γ))) fun x => test r (γ, x) ()
  | _, _, _, .observe _ P r, γ => fun _ => seq (run false (see (P.fam γ))) fun x => test r (γ, x) ()
  | _, _, _, .new r, γ => fun _ => seq (run false fresh) fun x => test r (γ, x) ()
  | _, _, _, .newlock _ r, γ => fun _ => seq (run false fresh) fun x => test r (γ, x) ()
  | _, _, _, .destroy _ r, γ => test r γ
  | _, _, _, .fork .., _ | _, _, _, .join .., _ | _, _, _, .detach .., _
  | _, _, _, .acquire .., _ | _, _, _, .release .., _ => fun _ => signal

theorem test_subst {Δ : Ctx sig} (t : CTm T Γ l p) (σ : Subst Γ Δ) (δ : (I).env Δ) :
    test (t.subst σ) δ = test t ((I).substEnv σ δ) := by
  induction t generalizing Δ <;>
    simp only [CTm.subst, test, *, Model.val_subst, (I).substEnv_lift, RTm.fam_substS]

theorem test_ren {Δ : Ctx sig} (t : CTm T Γ l p) (ρ : Ren Γ Δ) (δ : (I).env Δ) :
    test (t.ren ρ) δ = test t ((I).renEnv ρ δ) := by
  rw [← CTm.subst_ofRen, test_subst, Model.substEnv_ofRen]

theorem test_wk {A : sig.Ty} (t : CTm T Γ l p) (γ : (I).env Γ) (a : (I).ty A) :
    test t.wk (γ, a) = test t γ := by rw [CTm.wk, test_ren, Model.renEnv_wk]

theorem test_wait (t : CTm T Γ l p) (γ : (I).env Γ) (x : Input 𝔸 p) :
    wait (test t γ x) = test t γ x := by
  induction t <;> simp only [test, wait_seq, wait_run, wait_signal, *]
  case stoup => exact wait_run ..
  case fix => rw [unroll, wait_seq]; congr 1; apply_assumption
  case case v _ _ _ _ => cases (I).val v γ <;> apply_assumption
  case abort v => exact ((I).val v γ).elim
  case top => exact x.elim
  case pair => cases x <;> apply_assumption

theorem test_end (t : CTm T Γ l p) (γ : (I).env Γ) (x : Input 𝔸 p) :
    seq (test t γ x) pureC = test t γ x := by
  induction t <;> simp only [test, fixed, seq_assoc, signal_seq, *]
  case stoup => exact run_pure ..
  case case v _ _ _ _ => cases (I).val v γ <;> apply_assumption
  case abort v => exact ((I).val v γ).elim
  case top => exact x.elim
  case pair => cases x <;> apply_assumption

theorem test_ssubst (t : CTm T Γ l p) (s : CTm T Γ k (.lab l)) (γ : (I).env Γ) :
    test (t.ssubst s) γ = fun x => seq (test t γ x) (test s γ) := by
  induction t generalizing k <;>
    simp only [CTm.ssubst, test, *, test_wk (𝔸 := 𝔸), seq_assoc, signal_seq, pure_seq, test_wait]
  case case v _ _ _ _ => cases (I).val v γ <;> rfl
  case abort v => exact ((I).val v γ).elim
  case fix => funext a; exact (seq_assoc ..).symm
  all_goals funext a; cases a <;> rfl

variable {A B : sig.Ty} {γ : (model 𝔸).env Γ}

theorem test_one (u : CTm T (A :: Γ) l p) (v : Tm sig .pure Γ A) (γ : (I).env Γ) :
    test (u.subst₁ v) γ = test u (γ, (I).val v γ) := by
  rw [CTm.subst₁, test_subst, (I).substEnv_cons, (I).substEnv_id]

theorem test_swap (u : CTm T (B :: A :: Γ) l p) (δ : (I).env (A :: B :: Γ)) :
    test (u.ren Ren.swap) δ = test u ((δ.1.1, δ.2), δ.1.2) := by
  rw [test_ren, (I).renEnv_swap]

theorem test_havoc (Q : Assn I Γ) (r : CTm T Γ l .reg) (γ : (I).env Γ) :
    test (CTm.havoc Q r) γ () = havoc ((Q.wk (A := .unit)).fam γ) (test r γ ()) := by
  simp only [CTm.havoc, test, test_wk (𝔸 := 𝔸), havoc]
  rfl

theorem test_nat {n} (u : CTm T Γ m (.lab k)) (r : CTm T Γ l (.lab m))
    (t : CTm T Γ (.prod k n) (.lab n)) (x : (I).lab n) :
    test (.fix (u.ssubst r) t) γ x =
      test (.fix r (t.ssubst (.pair (u.ssubst (.fst .stoup)) (.snd .stoup)))) γ x := by
  simp only [test, test_ssubst, fixed]
  rw [← seq_assoc, ← loop_nat]
  congr 2
  funext a
  rw [← shift _ _ (test_end t γ a)]
  congr 1
  funext b
  cases b with
  | inl y =>
    simp only [Sum.elim_inl, wait_seq, test_wait]
    exact (map_now _ _ (test_end u γ y)).symm
  | inr => exact wait_now _

theorem test_diag (r : CTm T Γ l (.lab k)) (t : CTm T Γ (.prod (.prod k m) m) (.lab m)) (x : (I).lab m) :
    test (.fix r (.fix .stoup t)) γ x =
      test (.fix r (t.ssubst (.pair .stoup (.snd .stoup)))) γ x := by
  have e : fixed pureC (test t γ) = loop (test t γ) := funext (loop_end _ (test_end t γ))
  simp only [test, test_ssubst, e]
  unfold fixed
  rw [loop_diag]
  congr 2
  funext a
  rw [← map_now _ _ (test_end t γ a)]
  congr 1
  funext b
  cases b <;> rfl

end SSA.HeapTest.Locks
