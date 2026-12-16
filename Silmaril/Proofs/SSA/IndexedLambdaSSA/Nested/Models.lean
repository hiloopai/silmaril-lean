module

public import Silmaril.SSA.IndexedLambdaSSA.Nested.Models
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested.Operational
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested.Expansion

/-! # Relabelling and inclusion of stateful outcomes -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested

open CategoryTheory Silmaril.Isotope Silmaril.SSA.IndexedLambdaSSA
open Silmaril.SSA.IndexedLambdaSSA.Nested Silmaril.SSA.IndexedLambdaSSA.Nested.Typed
open Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite
open Isotope.Institution (InstrSig)
open LambdaSSA.Semantics (Env)

universe v w
variable {τ ε : Type} {P Q : InstrSig τ ε} {α A B : Type v} {σ : Type w} {b : Nat}

private theorem term_map (g : P ⟶ Q) (N : Model α σ Q) (a : LambdaSSA.Tm P.Instr) (env : Env α) :
    term (machine N) env (a.mapInstr g.instr) = term (machine (reduct g N)) env a := by
  induction a generalizing env <;> simp_all only [LambdaSSA.Tm.mapInstr, term] <;> rfl

private theorem code_map (g : P ⟶ Q) (N : Model α σ Q) (a : LambdaSSA.Region P.Instr) (env : Env α) :
    code (machine N) env (a.mapInstr g.instr) = code (machine (reduct g N)) env a := by
  induction a generalizing env <;> simp_all only [LambdaSSA.Region.mapInstr, code, term_map] <;> rfl

private theorem binary_eq (M : Model α σ P) (env : Env α) (a : LambdaSSA.Region P.Instr) :
    code (machine M) env a = binaryRun M env a :=
  code_outcomes _ _ _ env a

theorem binary_reduct (g : P ⟶ Q) (N : Model α σ Q) (env : Env α) (a : LambdaSSA.Region P.Instr) :
    binaryRun N env (a.mapInstr g.instr) = binaryRun (reduct g N) env a := by
  rw [← binary_eq, ← binary_eq, code_map]

private theorem bind_mono {a b : Outcomes σ A} {f g : A → Outcomes σ B}
    (h : a ≤ b) (k : ∀ x, f x ≤ g x) : a.bind f ≤ b.bind g := by
  refine ⟨?_, ?_, ?_⟩
  · rintro s y t ⟨x, m, ha, hf⟩
    exact ⟨x, m, h.1 _ _ _ ha, (k x).1 _ _ _ hf⟩
  · rintro s t (ha | ⟨x, m, ha, hf⟩)
    · exact .inl (h.2.1 _ _ ha)
    · exact .inr ⟨x, m, h.1 _ _ _ ha, (k x).2.1 _ _ hf⟩
  · rintro s (ha | ⟨x, m, ha, hf⟩)
    · exact .inl (h.2.2 _ ha)
    · exact .inr ⟨x, m, h.1 _ _ _ ha, (k x).2.2 _ hf⟩

private theorem graph_mono {a a' : Outcomes σ (Jump α)} {r r' : Fin b → Value α → Outcomes σ (Jump α)}
    (he : a ≤ a') (hr : ∀ i x, r i x ≤ r' i x) : a.graph r ≤ a'.graph r' := by
  have visit {s : σ} {P : Outcomes σ (Jump α) → σ → Prop} {x : Point α σ}
      (inc : ∀ i j, i ≤ j → ∀ m, P i m → P j m) : a.atPoint r s P x → a'.atPoint r' s P x := by
    cases x with
    | entry => exact inc _ _ he _
    | block => exact fun ⟨h, k⟩ => ⟨h, inc _ _ (hr _ _) _ k⟩
  have next {s : σ} {x y : Point α σ} : a.next r s x y → a'.next r' s x y := by
    apply visit
    intro i j h m k
    cases y with
    | entry => exact k
    | block => exact ⟨k.1, h.1 _ _ _ k.2⟩
  have reach {s : σ} {x : Point α σ} (h : Reach (a.next r s) x) : Reach (a'.next r' s) x := by
    induction h with
    | refl => exact .refl
    | tail _ step ih => exact ih.tail (next step)
  refine ⟨?_, ?_, ?_⟩
  · rintro s j t ⟨x, h, k⟩
    exact ⟨x, reach h, visit (fun _ _ le m => le.1 m _ _) k⟩
  · rintro s t ⟨x, h, k⟩
    exact ⟨x, reach h, visit (fun _ _ le m => le.2.1 m _) k⟩
  · rintro s (⟨path, h, steps⟩ | ⟨x, h, k⟩)
    · exact .inl ⟨path, h, fun i => next (steps i)⟩
    · exact .inr ⟨x, reach h, visit (fun _ _ le m => le.2.2 m) k⟩

variable {M N : Model α σ P} (h : M ≤ N)
include h

private theorem term_mono (a : LambdaSSA.Tm P.Instr) (env : Env α) :
    term (machine M) env a ≤ term (machine N) env a := by
  induction a generalizing env with
  | var | unit => exact le_rfl
  | op f _ ih => exact bind_mono (ih _) (h f)
  | inl _ ih | inr _ ih | abort _ ih => exact bind_mono (ih _) (fun _ => le_rfl)
  | pair _ _ l r => exact bind_mono (l _) (fun _ => bind_mono (r _) (fun _ => le_rfl))
  | let₁ _ _ l r => exact bind_mono (l _) (fun _ => r _)
  | let₂ _ _ l r =>
    apply bind_mono (l _)
    intro x; cases x <;> first | exact r _ | exact le_rfl
  | case _ _ _ a l r =>
    apply bind_mono (a _)
    intro x; cases x <;> first | exact l _ | exact r _ | exact le_rfl

private theorem code_mono (a : LambdaSSA.Region P.Instr) (env : Env α) :
    code (machine M) env a ≤ code (machine N) env a := by
  induction a generalizing env with
  | cfg _ _ _ e b => exact graph_mono (e _) (fun i _ => b i _)
  | br _ a => exact bind_mono (term_mono h a _) (fun _ => le_rfl)
  | let₁ a _ ih => exact bind_mono (term_mono h a _) (fun _ => ih _)
  | let₂ a _ ih =>
    apply bind_mono (term_mono h a _)
    intro x; cases x <;> first | exact ih _ | exact le_rfl
  | case a _ _ l r =>
    apply bind_mono (term_mono h a _)
    intro x; cases x <;> first | exact l _ | exact r _ | exact le_rfl

theorem binary_mono (env : Env α) (a : LambdaSSA.Region P.Instr) :
    binaryRun M env a ≤ binaryRun N env a := by
  rw [← binary_eq, ← binary_eq]
  exact code_mono h a env

end Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested
