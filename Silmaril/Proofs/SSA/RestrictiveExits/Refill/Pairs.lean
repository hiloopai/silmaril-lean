module

public import Silmaril.Proofs.SSA.RestrictiveExits.Refill.Evaluation

/-! Rearranging recorded steps. Adapted from Cycles/Pairs. -/

@[expose] public section
namespace SSA.HeapTest.Refill

open Ref SSA.Std Nom SepAlg
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸

variable {A B : sig.Ty}

theorem test_one (u : CTm T (A :: Γ) l p) (v : Tm sig .pure Γ A) (γ : (I).env Γ) :
    test (u.subst₁ v) γ = test u (γ, (I).val v γ) := by
  rw [CTm.subst₁, test_subst, (I).substEnv_cons, (I).substEnv_id]

theorem test_swap (u : CTm T (B :: A :: Γ) l p) (δ : (I).env (A :: B :: Γ)) :
    test (u.ren Ren.swap) δ = test u ((δ.1.1, δ.2), δ.1.2) := by
  rw [test_ren, (I).renEnv_swap]

theorem fam_lift (P : Assn I (A :: Γ)) (γ : (I).env Γ) (b : (I).ty B) :
    (P.ren Ren.wk.lift).fam (γ, b) = P.fam γ := by
  rw [RTm.fam_ren, (I).renEnv_wk]

section
omit [Infinite 𝔸]

variable {X Y Z U : Type} {s : State 𝔸} {a b : Bool} {r : Step 𝔸 X} {t : Step 𝔸 Y}

def tagged (r : Step 𝔸 X) (f : X → Y) : Step 𝔸 Y :=
  fun B w y h => ∃ x, r B w x h ∧ y = f x

theorem tag (r : Step 𝔸 X) (f : X → Y) (g : Y → Cmd 𝔸 Z) (a : Bool) :
    seq (run a (tagged r f)) g = seq (run a r) (fun x => g (f x)) := by
  ext <;> simp only [seq, Ans.bind, run, tagged, Prod.exists] <;> grind

def two (r : Step 𝔸 X) (t : X → Step 𝔸 Y) (f : X → Y → Z) :=
  chain r (fun x => tagged (t x) (f x))

theorem combine (r : Step 𝔸 X) (t : X → Step 𝔸 Y) (f : X → Y → Z) (g : Z → Cmd 𝔸 U) (a b : Bool) :
    seq (run a r) (fun x => seq (run b (t x)) (fun y => g (f x y))) =
      seq (run (a || b) (two r t f)) g := by
  rw [two, ← chain_run, seq_assoc]
  simp only [tag]

def Fits (s : State 𝔸) (r : Step 𝔸 X) (E : World 𝔸) (x : X) (g : Tape 𝔸) :=
  ∃ B, s.1.Binds E B ∧ r B s.2 x g

theorem replace {r' : Step 𝔸 X} {k : X → Cmd 𝔸 Z}
    (h : ∀ E, s.1.Grows E → ∀ x g, Fits s r E x g ↔ Fits s r' E x g) :
    seq (run a r) k s = seq (run a r') k s := by
  have e : run a r s = run a r' s := by
    ext
    · exact and_congr_right fun _ => and_congr_right fun i => h _ i _ _
    · rfl
  simp only [seq, e]

def CanSwap (s : State 𝔸) (r : Step 𝔸 X) (t : Step 𝔸 Y) :=
  ∀ B C x y h g, Disjoint B C → (∀ z ∈ B ∪ C, z ∉ s.1.names) →
    r B s.2 x h → t C h y g → ∃ u, t C s.2 y u ∧ r B u x g

theorem swapSteps (h : CanSwap s r t) (i : CanSwap s t r) (k : X → Y → Cmd 𝔸 Z) :
    seq (run a r) (fun x => seq (run b t) (k x)) s =
      seq (run b t) (fun y => seq (run a r) (fun x => k x y)) s := by
  let g := fun p : X × Y => k p.1 p.2
  rw [show seq (run a r) _ = _ from combine r (fun _ => t) Prod.mk g a b,
    show seq (run b t) _ = _ from combine t (fun _ => r) (fun y x => (x, y)) g b a, Bool.or_comm b a]
  apply replace
  intro E _ p w
  constructor
  · rintro ⟨_, u, B, C, x, v, d, rfl, j, y, l, rfl⟩
    obtain ⟨q, f, m⟩ := h _ _ _ _ _ _ d (fun _ n => (u n).2) j l
    exact ⟨_, u, C, B, y, q, d.symm, Finset.union_comm .., f, x, m, rfl⟩
  · rintro ⟨_, u, B, C, x, v, d, rfl, j, y, l, rfl⟩
    obtain ⟨q, f, m⟩ := i _ _ _ _ _ _ d (fun _ n => (u n).2) j l
    exact ⟨_, u, C, B, y, q, d.symm, Finset.union_comm .., f, x, m, rfl⟩

theorem swapNew (k : 𝔸 → Y → Cmd 𝔸 Z) :
    seq (run false fresh) (fun x => seq (run b t) (k x)) s =
      seq (run b t) (fun y => seq (run false fresh) (fun x => k x y)) s := by
  apply swapSteps
  · rintro _ _ _ _ _ _ _ _ ⟨rfl, rfl⟩ j; exact ⟨_, j, rfl, rfl⟩
  · rintro _ _ _ _ _ _ _ _ j ⟨rfl, rfl⟩; exact ⟨_, ⟨rfl, rfl⟩, j⟩

end

end SSA.HeapTest.Refill
