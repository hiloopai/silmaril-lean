module

public import Silmaril.Proofs.SSA.RestrictiveExits.Cycles.Feedback

/-! A syntactic test on the pinned standard threaded terms. The marker is not an outcome. -/

@[expose] public section
namespace SSA.HeapTest

open Ref SSA.Std Nom SepAlg
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸

abbrev Input (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] : sig.CTy → Type
  | .lab l => (model 𝔸).lab l
  | .reg => Unit

def tick : SEOp → Bool
  | .ch => true
  | _ => false

def act : (f : SEOp) → (I).ty (sig.esrc f) → Step 𝔸 ((I).ty (sig.etrg f))
  | .read, l => fun B w x h => B = ∅ ∧ w.val l = some x ∧ h = w
  | .write, (l, v) => fun B w _ h => B = ∅ ∧ l ∈ w.dom ∧ h = w.set l v
  | .free, l => fun B w _ h => B = ∅ ∧ l ∈ w.dom ∧ h = w.erase l
  | .alloc, v => fun B w l h => B = {l} ∧ h = w.set l v
  | .ch, _ => keep (.inl ())

def fresh : Step 𝔸 𝔸 := fun B w x h => B = {x} ∧ h = w

/-- Use support of the family itself so changing a redundant parameter cannot
change which names the prefix binds. -/
def takeIn {X : Type} [Nominal 𝔸 X] (P : Fam 𝔸 X (Heap 𝔸)) : Step 𝔸 X :=
  fun B w x h => ∃ u ∈ P.sat x, Join u w h ∧ B = supp (𝔸 := 𝔸) (x, u) \ supp P

def giveOut {X : Type} [Nominal 𝔸 X] (P : Fam 𝔸 X (Heap 𝔸)) : Step 𝔸 X :=
  fun B w x h => B = ∅ ∧ ∃ u ∈ P.sat x, Join u h w

def see {X : Type} [Nominal 𝔸 X] (P : Fam 𝔸 X (Heap 𝔸)) : Step 𝔸 X :=
  fun B w x h => B = ∅ ∧ h = w ∧ ∃ v, giveOut P ∅ w x v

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
  | _, _, _, .fork .., _ | _, _, _, .join .., _ | _, _, _, .detach .., _
  | _, _, _, .newlock .., _ | _, _, _, .acquire .., _ | _, _, _, .release .., _
  | _, _, _, .destroy .., _ => fun _ => signal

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

end SSA.HeapTest
