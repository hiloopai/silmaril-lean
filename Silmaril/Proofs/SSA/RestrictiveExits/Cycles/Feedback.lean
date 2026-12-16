module

public import Silmaril.Proofs.SSA.RestrictiveExits.Cycles.Kernel

/-! Feedback with a heap and a growing world. -/

@[expose] public section
namespace SSA.HeapTest

open Ans
variable {𝔸 X Y Z : Type} [DecidableEq 𝔸]

def now (x : X) : Cmd 𝔸 X := fun s => ret (x, s)

def liftCmd (f : X → Cmd 𝔸 Y) (x : X × State 𝔸) := f x.1 x.2

def scatter : (Y ⊕ X) × State 𝔸 → (Y × State 𝔸) ⊕ (X × State 𝔸)
  | (.inl y, s) => .inl (y, s)
  | (.inr x, s) => .inr (x, s)

def round (f : X → Cmd 𝔸 (Y ⊕ X)) (x : X × State 𝔸) := (liftCmd f x).map scatter

/-- Only a subsingleton feedback carrier generates a mark of its own.
The parameter ignores both the exit carrier and the heap. -/
def loop (f : X → Cmd 𝔸 (Y ⊕ X)) (x : X) : Cmd 𝔸 Y :=
  fun s => iter (Subsingleton X) (round f) (x, s)

@[simp] theorem now_seq (x : X) (k : X → Cmd 𝔸 Y) : seq (now x) k = k x := by
  funext s
  exact ret_bind ..

theorem loop_step (f : X → Cmd 𝔸 (Y ⊕ X)) (x : X) :
    loop f x = seq (f x) (Sum.elim now (loop f)) := by
  funext s
  rw [loop, unfold_iter, round, map_bind]
  apply congrArg
  funext ⟨z, t⟩
  cases z <;> rfl

def fixed (s : Y → Cmd 𝔸 Z) (t : X → Cmd 𝔸 (Y ⊕ X)) (x : X) := seq (loop t x) s

theorem unroll (s : Y → Cmd 𝔸 Z) (t : X → Cmd 𝔸 (Y ⊕ X)) (x : X) :
    fixed s t x = seq (t x) (Sum.elim s (fixed s t)) := by
  rw [fixed, loop_step, seq_assoc]
  congr 1
  funext e
  cases e <;> simp [fixed]

theorem loop_nat (f : X → Cmd 𝔸 (Y ⊕ X)) (g : Y → Cmd 𝔸 Z) (x : X) :
    loop (fun a => seq (f a) (Sum.elim (fun y => seq (g y) (now ∘ Sum.inl)) (now ∘ Sum.inr))) x =
      seq (loop f x) g := by
  funext s
  change iter _ _ _ = (iter _ _ _).bind (liftCmd g)
  rw [← natural]
  congr 1
  funext ⟨a, v⟩
  simp only [round, liftCmd, seq, Ans.map, assoc, Function.comp_apply, ret_bind]
  congr 1
  funext ⟨b, w⟩
  cases b <;> simp [left, scatter, seq, now, Ans.map, assoc, liftCmd, Function.comp_def]

theorem loop_diag (f : X → Cmd 𝔸 ((Y ⊕ X) ⊕ X)) (x : X) :
    loop (loop f) x = loop (fun a => seq (f a) (now ∘ fold)) x := by
  let F := fun y => (round f y).bind (left (ret ∘ scatter))
  have h : round (loop f) = iter (Subsingleton X) F := by
    funext ⟨i, s⟩
    exact (natural _ _ _ _).symm
  funext s
  rw [loop, h, diagonal, loop]
  congr 1
  funext ⟨a, v⟩
  simp only [F, round, liftCmd, seq, Ans.map, assoc, Function.comp_apply, ret_bind]
  congr 1
  funext ⟨b, w⟩
  rcases b with ((y|z)|z) <;> simp [left, scatter, fold, now, Ans.map, Function.comp_def]

theorem shift (f : Cmd 𝔸 X) (g : X → Cmd 𝔸 Y) (i : seq f pureC = f) :
    seq f (fun x => wait (g x)) = seq f g := by
  have e := seq_assoc f pureC g
  simpa only [pure_seq, i] using e.symm

theorem wait_now (x : X) : wait (now (𝔸 := 𝔸) x) = pureC x := by
  ext <;> simp [wait, seq, now, pureC, run, keep, Ans.bind, ret, Prod.exists, -Bool.exists_bool]
  grind

theorem map_now (f : Cmd 𝔸 X) (g : X → Y) (i : seq f pureC = f) :
    seq f (pureC ∘ g) = seq f (now ∘ g) := by
  rw [← shift _ (now ∘ g) i]
  simp only [Function.comp_def, wait_now]

theorem loop_end (f : X → Cmd 𝔸 (Y ⊕ X)) (i : ∀ x, seq (f x) pureC = f x) (x : X) :
    seq (loop f x) pureC = loop f x := by
  rw [← loop_nat]
  congr 1
  funext a
  rw [← shift _ _ (i a)]
  refine Eq.trans ?_ (i a)
  congr 1
  funext y
  cases y <;> simp only [Sum.elim_inl, Sum.elim_inr, pure_seq, Function.comp_apply, wait_now]
  exact wait_run ..

end SSA.HeapTest
