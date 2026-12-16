module

public import Silmaril.SSA.SSAClosure.Runtime.Defs

/-! The recursive representation of captures is lossless. -/

public section

namespace SSA.Closure.Proofs

open Datum Schema

variable {M : Schema} {G : M.Ground → Type}

theorem load_store (A : M.T) (x : V G A) : (store A x).load = x := by
  induction A with
  | base t =>
    cases t with
    | inl => rfl
    | inr => cases x; rfl
  | zero => exact x.elim
  | unit => rfl
  | prod _ _ h g => exact Prod.ext (h _) (g _)
  | sum _ _ h g =>
    cases x with
    | inl a => exact congrArg Sum.inl (h a)
    | inr b => exact congrArg Sum.inr (g b)

theorem store_load {A : M.T} (x : Datum M G A) : store A x.load = x := by
  induction x with
  | unit | atom | saved => rfl
  | pair _ _ h g => exact congrArg₂ Datum.pair h g
  | inl _ h => exact congrArg Datum.inl h
  | inr _ h => exact congrArg Datum.inr h

private theorem untag_tag {k : M.Kind} {E : List M.T} (e : V G (frame E)) (a : V G (M.arg k)) :
    ∀ {s : List (M.Kind × List M.T)} (i : At s (k, E))
      (pos : ∀ {l F}, At s (l, F) → M.Site l F),
      untag s pos (tag i (e, a)) = Call.enter (pos i) e a
  | _, .here, _ => rfl
  | _, .there i, pos => untag_tag e a i (fun j => pos (.there j))

theorem decode_encode (c : Call M G) : decode c.encode = c := by
  cases c with | enter i e a => exact untag_tag e a i (fun j => j)

private theorem tag_surj (s : List (M.Kind × List M.T)) (p : V G (M.packet s)) :
    ∃ k E, ∃ i : At s (k, E), ∃ e a, tag (M := M) (G := G) i (e, a) = p := by
  induction s with
  | nil => exact p.elim
  | cons d s ih =>
    cases d
    cases p with
    | inl x => exact ⟨_, _, .here, x.1, x.2, rfl⟩
    | inr t =>
      obtain ⟨k, E, i, e, a, rfl⟩ := ih t
      exact ⟨k, E, .there i, e, a, rfl⟩

theorem encode_decode (p : V G (M.packet M.sites)) : (decode p).encode = p := by
  obtain ⟨k, E, i, e, a, rfl⟩ := tag_surj _ p
  exact congrArg Call.encode (decode_encode (.enter i e a))

end SSA.Closure.Proofs
