module

public import Silmaril.Proofs.SSA.RestrictiveExits.HavocDepth.Meter
public import Silmaril.Proofs.SSA.RestrictiveExits.Partial.Unmarked

/-! Lift the framed test in `Cycles.Evaluation` to exits carrying a meter.
Substitution and feedback adapt the proofs in `Cycles.Structural`. -/

@[expose] public section

namespace SSA.HeapTest.Depth

open Ref SSA.Std Nom SepAlg
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸

/-- The inner test signals at every thread node. Two other tests interpret
locks and completed handles. They differ only at a fork. -/
inductive Schedule
  | stopped
  | live (eager : Bool)

variable {σ : Schedule}

def Schedule.thread {X : Type} : Schedule → Cmd 𝔸 X → Cmd 𝔸 X
  | .stopped, _ => signal
  | .live _, k => k

def Schedule.spawn {X : Type} : Schedule → Cmd 𝔸 X → Cmd 𝔸 X
  | .live true, k => k
  | _, _ => signal

abbrev Input (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] : sig.CTy → Type
  | .lab l => Exit 𝔸 l
  | .reg => Meter 𝔸

/-- Retain the witness of the original step so the test can use its domain,
independently of the predicate used to specify the transfer. -/
def addPart {X : Type} [Nominal 𝔸 X] (P : Fam 𝔸 X (Heap 𝔸)) : Step 𝔸 (X × Heap 𝔸) :=
  fun B w y h => y.2 ∈ P.sat y.1 ∧ Join y.2 w h ∧ B = supp (𝔸 := 𝔸) y \ supp P

def removePart {X : Type} [Nominal 𝔸 X] (P : Fam 𝔸 X (Heap 𝔸)) : Step 𝔸 (X × Heap 𝔸) :=
  fun B w y h => B = ∅ ∧ y.2 ∈ P.sat y.1 ∧ Join y.2 h w

noncomputable def test (σ : Schedule) : {Γ : Ctx sig} → {l : sig.LTy} → {p : sig.CTy} → CTm T Γ l p →
    (I).env Γ → Input 𝔸 p → Cmd 𝔸 (Exit 𝔸 l)
  | _, _, _, .stoup, _ => pureC
  | _, _, _, .fst t, γ => fun e => test σ t γ (.inl e)
  | _, _, _, .snd t, γ => fun e => test σ t γ (.inr e)
  | _, _, _, .pair t u, γ => Sum.elim (test σ t γ) (test σ u γ)
  | _, _, _, .top, _ => PEmpty.elim
  | _, _, _, .lam r, γ => fun a => test σ r (γ, a.1) a.2
  | _, _, _, .fix s t, γ => fixed (test σ s γ) (test σ t γ)
  | _, _, _, .app t v, γ => fun n => test σ t γ ((I).val v γ, n)
  | _, _, _, .let_ v r, γ => test σ r (γ, (I).val v γ)
  | _, _, _, .op f v r, γ => fun n =>
      seq (run (tick f) (act f ((I).val v γ))) fun x => test σ r (γ, x) (update f ((I).val v γ) x n)
  | _, _, _, .letpair v r, γ => test σ r ((γ, ((I).val v γ).1), ((I).val v γ).2)
  | _, _, _, .case v r s, γ => Sum.elim (fun a => test σ r (γ, a)) (fun b => test σ s (γ, b)) ((I).val v γ)
  | _, _, _, .abort v, γ => ((I).val v γ).elim
  | _, _, _, .slet t u, γ => fun a => seq (test σ u γ a) (test σ t γ)
  | _, _, _, .inhale _ P r, γ => fun n =>
      seq (run false (addPart (P.fam γ))) fun y => test σ r (γ, y.1) (push y.2.dom n)
  | _, _, _, .exhale _ P r, γ => fun n =>
      seq (run false (removePart (P.fam γ))) fun y => test σ r (γ, y.1) (pop y.2.dom n)
  | _, _, _, .observe _ P r, γ => fun n => seq (run false (see (P.fam γ))) fun x => test σ r (γ, x) n
  | _, _, _, .new r, γ => fun n => seq (run false fresh) fun x => test σ r (γ, x) n
  | _, _, _, .fork _ _ c r, γ => fun n => σ.spawn
      (seq (test σ c γ n) fun y => seq (run false fresh) fun x => test σ r (γ, x) y.2)
  | _, _, _, .join _ r, γ | _, _, _, .detach _ r, γ => fun n => σ.thread (test σ r γ n)
  | _, _, _, .newlock _ r, γ => fun n => σ.thread
      (seq (run false (al (Locks.flag false))) fun x => test σ r (γ, x) n)
  | _, _, _, .destroy v r, γ => fun n => σ.thread
      (seq (run false (fr ((I).val v γ))) fun _ => test σ r γ n)
  | _, _, _, .acquire v r, γ => fun n => σ.thread
      (seq (Locks.toggle ((I).val v γ) true) fun _ => test σ r γ n)
  | _, _, _, .release v r, γ => fun n => σ.thread
      (seq (Locks.toggle ((I).val v γ) false) fun _ => test σ r γ n)

theorem test_subst {Δ : Ctx sig} (t : CTm T Γ l p) (ρ : Subst Γ Δ) (δ : (I).env Δ) :
    test σ (t.subst ρ) δ = test σ t ((I).substEnv ρ δ) := by
  induction t generalizing Δ <;>
    simp only [CTm.subst, test, *, Model.val_subst, (I).substEnv_lift, RTm.fam_substS]

theorem test_ren {Δ : Ctx sig} (t : CTm T Γ l p) (ρ : Ren Γ Δ) (δ : (I).env Δ) :
    test σ (t.ren ρ) δ = test σ t ((I).renEnv ρ δ) := by
  rw [← CTm.subst_ofRen, test_subst, Model.substEnv_ofRen]

theorem test_wk {A : sig.Ty} (t : CTm T Γ l p) (γ : (I).env Γ) (a : (I).ty A) :
    test σ t.wk (γ, a) = test σ t γ := by rw [CTm.wk, test_ren, Model.renEnv_wk]

omit [Infinite 𝔸] in
private theorem wait_thread {X} (k : Cmd 𝔸 X) : wait (σ.thread k) = σ.thread (wait k) := by
  cases σ <;> simp [Schedule.thread, wait_signal]

omit [Infinite 𝔸] in
private theorem wait_spawn {X} (k : Cmd 𝔸 X) : wait (σ.spawn k) = σ.spawn (wait k) := by
  rcases σ with _ | (_|_) <;> simp [Schedule.spawn, wait_signal]

omit [Infinite 𝔸] in
private theorem thread_seq {X Y} (k : Cmd 𝔸 X) (j : X → Cmd 𝔸 Y) :
    seq (σ.thread k) j = σ.thread (seq k j) := by
  cases σ <;> simp [Schedule.thread, signal_seq]

omit [Infinite 𝔸] in
private theorem spawn_seq {X Y} (k : Cmd 𝔸 X) (j : X → Cmd 𝔸 Y) :
    seq (σ.spawn k) j = σ.spawn (seq k j) := by
  rcases σ with _ | (_|_) <;> simp [Schedule.spawn, signal_seq]

theorem test_wait (t : CTm T Γ l p) (γ : (I).env Γ) (x : Input 𝔸 p) :
    wait (test σ t γ x) = test σ t γ x := by
  induction t <;> simp only [test, wait_thread, wait_spawn, wait_seq, wait_run, Locks.wait_toggle, *]
  case stoup => exact wait_run ..
  case fix => rw [unroll, wait_seq]; congr 1; apply_assumption
  case case v _ _ _ _ => cases (I).val v γ <;> apply_assumption
  case abort v => exact ((I).val v γ).elim
  case top => exact x.elim
  case pair => cases x <;> apply_assumption

theorem test_end (t : CTm T Γ l p) (γ : (I).env Γ) (x : Input 𝔸 p) :
    seq (test σ t γ x) pureC = test σ t γ x := by
  induction t <;> simp only [test, fixed, seq_assoc, thread_seq, spawn_seq, *]
  case stoup => exact run_pure ..
  case case v _ _ _ _ => cases (I).val v γ <;> apply_assumption
  case abort v => exact ((I).val v γ).elim
  case top => exact x.elim
  case pair => cases x <;> apply_assumption

theorem test_ssubst (t : CTm T Γ l p) (s : CTm T Γ k (.lab l)) (γ : (I).env Γ) :
    test σ (t.ssubst s) γ = fun x => seq (test σ t γ x) (test σ s γ) := by
  induction t generalizing k <;>
    simp only [CTm.ssubst, test, *, test_wk (𝔸 := 𝔸), seq_assoc, thread_seq, spawn_seq, pure_seq, test_wait]
  case case v _ _ _ _ => cases (I).val v γ <;> rfl
  case abort v => exact ((I).val v γ).elim
  case fix => funext a; exact (seq_assoc ..).symm
  all_goals funext a; cases a <;> rfl

variable {A B : sig.Ty}

theorem test_one (u : CTm T (A :: Γ) l p) (v : Tm sig .pure Γ A) (γ : (I).env Γ) :
    test σ (u.subst₁ v) γ = test σ u (γ, (I).val v γ) := by
  rw [CTm.subst₁, test_subst, (I).substEnv_cons, (I).substEnv_id]

theorem test_swap (u : CTm T (B :: A :: Γ) l p) (δ : (I).env (A :: B :: Γ)) :
    test σ (u.ren Ren.swap) δ = test σ u ((δ.1.1, δ.2), δ.1.2) := by
  rw [test_ren, (I).renEnv_swap]

variable {γ : (model 𝔸).env Γ}

theorem test_nat {n} (u : CTm T Γ m (.lab k)) (r : CTm T Γ l (.lab m))
    (t : CTm T Γ (.prod k n) (.lab n)) (x : Exit 𝔸 n) :
    test σ (.fix (u.ssubst r) t) γ x =
      test σ (.fix r (t.ssubst (.pair (u.ssubst (.fst .stoup)) (.snd .stoup)))) γ x := by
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

theorem test_diag (r : CTm T Γ l (.lab k)) (t : CTm T Γ (.prod (.prod k m) m) (.lab m)) (x : Exit 𝔸 m) :
    test σ (.fix r (.fix .stoup t)) γ x =
      test σ (.fix r (t.ssubst (.pair .stoup (.snd .stoup)))) γ x := by
  have e : fixed pureC (test σ t γ) = loop (test σ t γ) := funext (loop_end _ (test_end t γ))
  simp only [test, test_ssubst, e]
  unfold fixed
  rw [loop_diag]
  congr 2
  funext a
  rw [← map_now _ _ (test_end t γ a)]
  congr 1
  funext b
  cases b <;> rfl

/-- Any computation quiet in the stopped test has the same entire
answer in each live test. In particular this applies to read-only code. -/
theorem preserved (t : CTm T Γ l p) (γ : (I).env Γ) (x : Input 𝔸 p) :
    Locks.Preserved (test .stopped t γ x) (test σ t γ x) := by
  induction t <;> simp only [test]
  case fix s t hs ht => exact (Locks.Preserved.loop (ht γ) x).seq (hs γ)
  case slet t u ht hu => exact (hu γ x).seq (ht γ)
  case case v _ _ _ _ => cases (I).val v γ <;> apply_assumption
  case abort v => exact ((I).val v γ).elim
  case top => exact x.elim
  case pair => cases x <;> apply_assumption
  all_goals first
    | apply Locks.Preserved.refl
    | apply Locks.Preserved.stop
    | apply_assumption
    | apply Locks.Preserved.seq (.refl _); intro; apply_assumption

end SSA.HeapTest.Depth
