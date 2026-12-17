module

public import Silmaril.Proofs.SSA.RestrictiveExits.Partial.Evaluation

/-! Unmarked computations cannot observe a change in the interpretation of lock nodes. -/

@[expose] public section
noncomputable section
namespace SSA.HeapTest.Locks
open Ref SSA.Std Nom SepAlg
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸

variable {X Y : Type}

/-- When the old test does not signal, the new test preserves the entire answer. -/
def Preserved (f g : Cmd 𝔸 X) := ∀ s, ¬ (f s).mark → f s = g s

omit [Infinite 𝔸] in
theorem Preserved.refl (f : Cmd 𝔸 X) : Preserved f f := fun _ _ => rfl

omit [Infinite 𝔸] in
theorem Preserved.stop (f : Cmd 𝔸 X) : Preserved signal f := fun _ h => (h trivial).elim

omit [Infinite 𝔸] in
theorem Preserved.seq {f g : Cmd 𝔸 X} {u v : X → Cmd 𝔸 Y} (i : Preserved f g)
    (j : ∀ x, Preserved (u x) (v x)) : Preserved (seq f u) (seq g v) := by
  intro s h
  unfold HeapTest.seq
  rw [← i s (fun k => h (.inl k))]
  exact Ans.congrBind fun b x a => j _ _ (fun k => h (.inr ⟨b, x, a, k⟩))

omit [Infinite 𝔸] in
theorem Preserved.loop {f g : X → Cmd 𝔸 (Y ⊕ X)} (i : ∀ x, Preserved (f x) (g x)) (x : X) :
    Preserved (loop f x) (loop g x) := by
  let P := fun x s => ¬ (HeapTest.loop f x s).mark
  intro s h
  apply loop_eq (P := P) (U := fun _ _ => True) _ _ h
  · intro a t k b y u p
    unfold P at k
    rw [loop_step] at k
    cases y with
    | inl => trivial
    | inr y => exact fun m => k (.inr ⟨b, (.inr y, u), p, m⟩)
  · intro a t k
    unfold P at k
    rw [loop_step] at k
    exact i _ _ (fun m => k (.inl m))

theorem preserved (t : CTm T Γ l p) (γ : (I).env Γ) (x : Input 𝔸 p) :
    Preserved (HeapTest.test t γ x) (test t γ x) := by
  induction t <;> simp only [test, HeapTest.test]
  case fix s t hs ht => exact (Preserved.loop (ht γ) x).seq (hs γ)
  case slet t u ht hu => exact (hu γ x).seq (ht γ)
  case case v _ _ _ _ => cases (I).val v γ <;> apply_assumption
  case abort v => exact ((I).val v γ).elim
  case top => exact x.elim
  case pair => cases x <;> apply_assumption
  all_goals first
    | apply Preserved.refl
    | apply Preserved.stop
    | apply_assumption
    | apply Preserved.seq (.refl _); intro; apply_assumption

end SSA.HeapTest.Locks
