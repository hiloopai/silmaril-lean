module

public import Silmaril.Proofs.Logic.Isabelle.Logics.CTT.Evaluation

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.CTT

open Silmaril.Logic.Isabelle.Logics.CTT Sets
open Silmaril.Logic.TypeTheory.ExtensionalMLTT SetSem
open Silmaril.Logic.SetTheory

universe u
noncomputable section

private theorem under {Γ A} {P : Env.{u} → Prop} (h : valid (A :: Γ) P)
    (ρ : Env.{u}) (g : allowed Γ ρ) : ∀ x ∈ eval ρ A, P (push ρ x) :=
  fun x hx => h (push ρ x) ⟨g, hx⟩

private theorem underTwo {Γ A B} {P : Env.{u} → Prop} (h : valid (B :: A :: Γ) P)
    (ρ : Env.{u}) (g : allowed Γ ρ) :
    ∀ x ∈ eval ρ A, ∀ y ∈ eval (push ρ x) B, P (push (push ρ x) y) :=
  fun x hx y hy => h (push (push ρ x) y) ⟨⟨g, hx⟩, hy⟩

private theorem mem_left {A B x : ZFSet.{u}} (h : x ∈ A) : left x ∈ sum A B :=
  ZFSet.mem_range.mpr ⟨.inl ⟨x, h⟩, rfl⟩

private theorem mem_right {A B x : ZFSet.{u}} (h : x ∈ B) : right x ∈ sum A B :=
  ZFSet.mem_range.mpr ⟨.inr ⟨x, h⟩, rfl⟩

private theorem branch_left (x : ZFSet.{u}) (f g : ZFSet.{u} → ZFSet.{u}) :
    branch (left x) f g = f x := by simp [branch, left]

private theorem branch_right (x : ZFSet.{u}) (f g : ZFSet.{u} → ZFSet.{u}) :
    branch (right x) f g = g x := by
  have h : (tt : ZFSet.{u}) ≠ ∅ := fun e => ZFSet.notMem_empty _ (e ▸ mem_tt.mpr rfl)
  simp [branch, right, h]

private theorem sum_cases {A B x : ZFSet.{u}} (h : x ∈ sum A B) :
    (∃ a ∈ A, x = left a) ∨ (∃ b ∈ B, x = right b) := by
  obtain ⟨y, rfl⟩ := ZFSet.mem_range.mp h
  cases y with
  | inl a => exact .inl ⟨a, a.2, rfl⟩
  | inr b => exact .inr ⟨b, b.2, rfl⟩

set_option maxHeartbeats 2000000 in
theorem sets_sound (red : Bool) : (system true red).LocallySound sat.{u} := by
  intro m r ps j hr hs
  cases hr
  case var => intro ρ g; simpa [eval, eval_rename] using g.2
  case weak B j => exact weaken_sat B (hs j (by simp))
  all_goals simp [sat] at hs ⊢
  all_goals intro ρ h
  -- Specialize each premise in its own telescope.
  all_goals try first | have a := hs.1 ρ h | have a := hs ρ h
  all_goals try first
    | have b := hs.2.1 ρ h
    | have b := hs.2 ρ h
    | have b := under hs.2.1 ρ h
    | have b := under hs.2 ρ h
    | have b := underTwo hs.2 ρ h
  all_goals try first
    | have d := hs.2.2 ρ h
    | have d := under hs.2.2 ρ h
    | have d := underTwo hs.2.2 ρ h
  all_goals clear hs
  all_goals simp only [Expr.fn, eval_one, eval_two, eval_fibre1, eval_fibre2, eval_rename,
    eval, push_tail, push_head, push_succ] at *
  all_goals try trivial
  case redIfEqual => exact a.1
  case transRed => exact ⟨a.1.trans b, a.2⟩
  case symType => exact a.symm
  case symElem => exact ⟨a.1.symm, a.1 ▸ a.2⟩
  case transType => exact a.trans b
  case transElem => exact ⟨a.1.trans b.1, a.2⟩
  case equalTypes | equalTypesL => rwa [← b]
  case substTypeL | substElemL => rw [← a.1]; exact b _ a.2
  case substElem => exact b _ a
  case NI0 => exact numeral_mem_omega 0
  case NISucc => exact succ_mem_omega a
  case NISuccL => exact ⟨by rw [a.1], succ_mem_omega a.2⟩
  case NE => exact natrec_mem b d a
  case NEL =>
    rw [← a.1]
    have g := fun x hx y hy => (d x hx y hy).2
    exact ⟨natrec_congr b.1 b.2 g (fun x hx y hy => (d x hx y hy).1) a.2,
      natrec_mem b.2 g a.2⟩
  case NC0 => rw [natrec_zero]; exact ⟨rfl, a⟩
  case NCSucc => exact ⟨natrec_succ _ _ a, natrec_mem b d (succ_mem_omega a)⟩
  case zeroNeSucc x =>
    have bad : eval ρ x ∈ insert (eval ρ x) (eval ρ x) := by simp
    rw [← b.1] at bad
    exact (ZFSet.notMem_empty _ bad).elim
  case ProdFL => rw [← a]; exact pi_congr b
  case ProdI => exact lam_mem_pi b
  case ProdIL => exact ⟨lam_congr fun x hx => (b x hx).1, lam_mem_pi fun x hx => (b x hx).2⟩
  case ProdE => exact app_mem_of_mem_pi a b
  case ProdEL => exact ⟨by rw [a.1, b.1], app_mem_of_mem_pi a.2 b.2⟩
  case ProdC => rw [app_lam _ a]; exact ⟨rfl, b _ a⟩
  case ProdC2 => rw [lam_app_of_mem_pi a]; exact ⟨rfl, a⟩
  case SumFL => rw [← a]; exact sigma_congr b
  case SumI => exact pair_mem_sigma.mpr ⟨a, b⟩
  case SumIL => exact ⟨by rw [a.1, b.1], pair_mem_sigma.mpr ⟨a.2, b.2⟩⟩
  case SumE =>
    simpa only [pair_fst_snd_of_mem_sigma a] using
      b _ (fst_mem_of_mem_sigma a) _ (snd_mem_of_mem_sigma a)
  case SumEL =>
    rw [← a.1]
    simpa only [pair_fst_snd_of_mem_sigma a.2] using
      b _ (fst_mem_of_mem_sigma a.2) _ (snd_mem_of_mem_sigma a.2)
  case SumC => rw [fst_pair, snd_pair]; exact ⟨rfl, d _ a _ b⟩
  case PlusFL => rw [a, b]
  case PlusIInl => exact mem_left a
  case PlusIInr => exact mem_right b
  case PlusIInlL => exact ⟨by rw [a.1], mem_left a.2⟩
  case PlusIInrL => exact ⟨by rw [b.1], mem_right b.2⟩
  case PlusE =>
    rcases sum_cases a with ⟨x, hx, e⟩ | ⟨x, hx, e⟩
    · rw [e, branch_left]; exact b x hx
    · rw [e, branch_right]; exact d x hx
  case PlusEL =>
    rw [← a.1]
    rcases sum_cases a.2 with ⟨x, hx, e⟩ | ⟨x, hx, e⟩
    · rw [e, branch_left, branch_left]; exact b x hx
    · rw [e, branch_right, branch_right]; exact d x hx
  case PlusCInl => rw [branch_left]; exact ⟨rfl, b _ a⟩
  case PlusCInr => rw [branch_right]; exact ⟨rfl, d _ a⟩
  case EqFL => rw [a, b.1, d.1]
  case EqI => exact mem_truth.mpr ⟨a, rfl⟩
  case EqE => exact (mem_truth.mp a).1
  case EqC => exact ⟨(mem_truth.mp a).2, a⟩
  case FE => exact (ZFSet.notMem_empty _ a).elim
  case FEL => exact (ZFSet.notMem_empty _ a.2).elim
  case TI => exact mem_tt.mpr rfl
  case TE => rwa [mem_tt.mp a]
  case TEL => rwa [mem_tt.mp a.2]
  case TC => exact ⟨mem_tt.mp a, a⟩

end
end Silmaril.Proofs.Logic.Isabelle.Logics.CTT
