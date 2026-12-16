module

public import Silmaril.SSA.SSAParameters.Evaluation.Defs

/-! Agreement at all the needed names implies literal equality of saved closures. -/

public section

namespace SSA.Parameters.Higher.Proofs

open Program

variable {B C : Type} (P : Program B C) {D : B → Option B} {d k : Nat}

theorem check_iff [Fintype B] [DecidableEq B] (hr : ∀ b, P.flow.Reach (some b)) :
    P.check = true ↔ ∃ D, P.Layout D := by
  unfold check
  rw [Ord.Flow.checkNesting_iff_derives hr]
  exact exists_congr fun _ => P.layout_iff_derives.symm

theorem available (h : P.Layout D) {n : Option B} {e : Expr B C 0} (he : P.body n = some e)
    {x : Option B} (hx : x ∈ P.support e) : x = n ∨ Ord.Flow.SAnc D x n := by
  by_cases eq : x = n
  · exact .inl eq
  have hl := (P.body_live he).mpr ⟨hx, eq⟩
  rcases Ord.Flow.live_scope (P.layout_iff.mp h) n hl with hf | ⟨y, hy, heq⟩
  · exact hf.elim
  · exact .inr ((show x = y from heq).symm ▸ hy)

private theorem mono {s : Expr B C d} {t : Expr B C k} (h : s.names ⊆ t.names) :
    P.support s ⊆ P.support t := by
  rintro x (hx | ⟨b, hb, hx⟩)
  · exact .inl (h hx)
  · exact .inr ⟨b, h hb, hx⟩

variable [∀ n x, Decidable (x ∈ P.flow.live n)]

theorem eval_congr (m : Nat) (ρ σ : P.Env) (locals : Fin d → Value P) (e : Expr B C d)
    (h : Set.EqOn ρ σ (P.support e)) : P.eval m ρ locals e = P.eval m σ locals e := by
  induction m generalizing d with
  | zero => rfl
  | succ m ih =>
    cases e with
    | const _ | localVar _ => rfl
    | param x => exact congrArg some (h (.inl rfl))
    | label b =>
      have hs : (fun x : {x // x ∈ P.flow.live (some b)} => ρ x.1) = fun x => σ x.1 :=
        funext fun x => h (.inr ⟨b, rfl, x.2⟩)
      simp only [eval, hs]
    | app f a =>
      have hf := ih locals f (h.mono (mono P Set.subset_union_left))
      have ha := ih locals a (h.mono (mono P Set.subset_union_right))
      simp only [eval, hf, ha]
    | get t i => simp only [eval, ih locals t h]
    | tuple k t =>
      have ht (i : Fin k) := ih locals (t i) (h.mono (mono P (t := .tuple k t) (fun _ hx => ⟨i, hx⟩)))
      simp only [eval, ht]
    | let_ a t =>
      have ha := ih locals a (h.mono (mono P Set.subset_union_left))
      have ht (v : Value P) := ih (Fin.cases v locals) t (h.mono (mono P Set.subset_union_right))
      simp only [eval, ha, ht]

theorem eval_body (m : Nat) {b : B} {t : Expr B C 0} (he : P.body (some b) = some t)
    (saved : {x // x ∈ P.flow.live (some b)} → Value P) (arg : Value P) (ρ : P.Env)
    (hp : ρ (some b) = arg) (hs : ∀ x, ρ x.val = saved x) :
    P.eval m (P.resume saved arg) Fin.elim0 t = P.eval m ρ Fin.elim0 t := by
  refine eval_congr P m _ _ _ _ fun x hx => ?_
  by_cases hv : x ∈ P.flow.live (some b)
  · simpa only [resume, dite_eq_left hv] using (hs ⟨x, hv⟩).symm
  · have eq : x = some b := by
      by_contra hn
      exact hv ((P.body_live he).mpr ⟨hx, hn⟩)
    rw [resume, dite_eq_right hv, eq, hp]

theorem run_eq (h : P.flow.live none = ∅) (m : Nat) {t : Expr B C 0} (he : P.body none = some t)
    (ρ : P.Env) : P.run m (ρ none) = P.eval m ρ Fin.elim0 t := by
  rw [run, he, Option.bind_some]
  refine eval_congr P m _ _ _ _ fun x hx => ?_
  by_cases eq : x = none
  · rw [eq]
  have hf := (P.body_live he).mpr ⟨hx, eq⟩
  rw [h] at hf
  exact hf.elim

end SSA.Parameters.Higher.Proofs
