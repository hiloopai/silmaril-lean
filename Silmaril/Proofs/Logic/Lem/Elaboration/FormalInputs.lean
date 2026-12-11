module

public import Silmaril.Logic.Lem.Elaboration.Code.Formals

/-! # Observable inputs of a tuple-pattern constraint -/

public section
namespace Silmaril.Logic.Lem.Elaboration.Proofs
open Core Inference Annotation
open Inference.Pattern (decode)
variable {n m : Nat} (δ : Fin n → Ty m) (ρ τ : Nat → Ty m)

private abbrev pair (a b : Pattern n) : Pattern n := .con .prod (Fin.cases a fun _ => b)

private theorem nest (x : Pattern n) (xs : List (Pattern n)) :
    decode δ ρ (TupleShape.nest pair x xs) = decode δ τ (TupleShape.nest pair x xs) ↔
    (x :: xs).map (decode δ ρ) = (x :: xs).map (decode δ τ) := by
  induction xs generalizing x with
  | nil => simp [TupleShape.nest]
  | cons y ys ih =>
    change Ty.prod _ _ = Ty.prod _ _ ↔ _ :: _ = _ :: _
    rw [Ty.prod.injEq, List.cons.injEq]
    exact and_congr Iff.rfl (ih y)

private def Block (s e : FormalSlots n) (P : Prop) :=
  s.names.length ≤ e.names.length ∧ (P ↔ ∀ i, s.names.length ≤ i → i < e.names.length → ρ i = τ i)

private theorem appendBlock {s e mid : FormalSlots n} {P Q}
    (p : Block ρ τ s mid P) (q : Block ρ τ mid e Q) : Block ρ τ s e (P ∧ Q) := by
  obtain ⟨l, hl⟩ := p
  obtain ⟨r, hr⟩ := q
  refine ⟨Nat.le_trans l r, ?_⟩
  rw [hl, hr]
  constructor
  · rintro ⟨a, b⟩ i lo hi
    if h : i < mid.names.length then exact a i lo h else exact b i (by omega) hi
  · exact fun h => ⟨fun i lo hi => h i lo (Nat.lt_of_lt_of_le hi r), fun i lo hi => h i (Nat.le_trans l lo) hi⟩

private theorem oneSlot {s e : FormalSlots n} {x t a}
    (run : FormalSlots.bind x t s = some (a, e)) :
    Block ρ τ s e (decode δ ρ a = decode δ τ a) := by
  cases Option.some.inj run
  simp only [Block, List.length_cons, decode]
  refine ⟨by omega, ?_, fun h => h _ (by omega) (by omega)⟩
  intro h i lo hi
  have : i = s.names.length := by omega
  exact this ▸ h

private abbrev Good (f : Surface.Pattern → StateT (FormalSlots n) Option (Pattern n)) :=
  ∀ {p s a e}, f p s = some (a, e) → Block ρ τ s e (decode δ ρ a = decode δ τ a)

private theorem many {f} (hg : Good δ ρ τ f) (ps : List Surface.Pattern) {s e : FormalSlots n}
    {xs : List (Pattern n)} (run : ps.mapM f s = some (xs, e)) :
    Block ρ τ s e (xs.map (decode δ ρ) = xs.map (decode δ τ)) := by
  induction ps generalizing s xs with
  | nil => cases Option.some.inj run; simp [Block]; omega
  | cons p ps ih =>
    rw [List.mapM_cons] at run
    change (f p s).bind (fun (x, t) => (ps.mapM f t).bind (fun (ys, u) => some (x :: ys, u))) = _ at run
    obtain ⟨⟨x, t⟩, h, run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨ys, u⟩, q, eq⟩ := Option.bind_eq_some_iff.mp run
    cases Option.some.inj eq
    simpa only [List.map_cons, List.cons.injEq] using appendBlock ρ τ (hg h) (ih q)

private theorem oneFormal (fuel : Nat) : Good δ ρ τ (formalDomain fuel) := by
  induction fuel with
  | zero => intro p s a e run; cases run
  | succ fuel ih =>
    intro p s a e run
    cases h : simple p with
    | some entry =>
      obtain ⟨x, t⟩ := entry
      simp only [formalDomain, h] at run
      exact oneSlot δ ρ τ run
    | none =>
      cases node : p.val <;> simp only [formalDomain, h, node] at run <;> try contradiction
      case wild => exact oneSlot δ ρ τ run
      case paren => exact ih run
      case typed q t =>
        change (formalDomain fuel q s).bind (fun (a, u) => some (a, {u with written := (a, t) :: u.written})) = _ at run
        obtain ⟨⟨z, u⟩, v, eq⟩ := Option.bind_eq_some_iff.mp run
        cases Option.some.inj eq
        exact ih (e := u) v
      case tuple qs =>
        change (qs.reverse.mapM (formalDomain fuel) s).bind (fun (rev, u) =>
          (match rev.reverse with
          | first :: second :: rest => pure (TupleShape.nest pair first (second :: rest))
          | _ => fun _ => none : StateT _ Option _) u) = _ at run
        obtain ⟨⟨rev, u⟩, v, eq⟩ := Option.bind_eq_some_iff.mp run
        cases he : rev.reverse with
        | nil => simp [he] at eq
        | cons first rest =>
          cases rest with
          | nil => simp [he] at eq
          | cons second rest =>
            simp only [he] at eq
            cases Option.some.inj eq
            rw [nest, ← he]
            simpa only [List.map_reverse, List.reverse_inj] using many δ ρ τ ih _ v

theorem formal_block (fuel : Nat) (ps : List Surface.Pattern) {s e : FormalSlots n}
    {xs : List (Pattern n)} (run : ps.mapM (formalDomain fuel) s = some (xs, e)) :
    s.names.length ≤ e.names.length ∧
      (xs.map (decode δ ρ) = xs.map (decode δ τ) ↔ ∀ i, s.names.length ≤ i → i < e.names.length → ρ i = τ i) :=
  many δ ρ τ (oneFormal δ ρ τ fuel) ps run

end Silmaril.Logic.Lem.Elaboration.Proofs
