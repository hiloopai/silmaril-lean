module

import Silmaril.Logic.Smt.NelsonOppen.Search.Mixed.Thms
meta import Silmaril.Logic.Smt.NelsonOppen.Search.Mixed.Thms

/-! Mixed input containing the right predicate applied to a left function.
For the refutation, equality of the two shared variables contradicts the right
constraints, and disequality contradicts the left identity axiom. -/

namespace Silmaril.Logic.Smt.NelsonOppen.MixedExamples

open Silmaril.Logic.Institution Silmaril.Logic.Institution.Examples

private inductive Op : (n : Nat) → (Fin n → Unit) → Unit → Type
  | f : Op 1 (fun _ => ()) ()

private inductive Rel : (n : Nat) → (Fin n → Unit) → Type
  | p : Rel 1 (fun _ => ())

private abbrev left : Language Unit := ⟨Op, fun _ _ => Empty⟩
private abbrev right : Language Unit := ⟨fun _ _ _ => Empty, Rel⟩
private abbrev scope : Fin 1 → Unit := fun _ => ()
private abbrev x : EQ.Term (left.sum right).toFOL.toSignature scope () := .var 0
private abbrev fx : EQ.Term (left.sum right).toFOL.toSignature scope () :=
  .app (.inl Op.f) (fun _ => x)

private def input : List (Literal (left.sum right) scope) :=
  [⟨false, .rel (.inr Rel.p) (fun _ => fx)⟩, ⟨true, .rel (.inr Rel.p) (fun _ => x)⟩]

private def model : FOL.Structure (left.sum right).toFOL where
  carrier _ := Nat
  op o args := match o with
    | .inl .f => args 0 + 1
    | .inr o => nomatch o
  rel r args := match r with
    | .inl r => nomatch r
    | .inr .p => args 0 = 0

-- With no identity axiom the mixed formula holds at x = 0 and f(x) = 1.
example : (FOL.room (left.sum right).toFOL).Satisfiable (mixedSentences ∅ ∅ input) := by
  apply (satisfiable_mixedSentences_iff input).2
  refine ⟨model, fun _ => (0 : Nat), ?_, ?_⟩
  · rintro _ (⟨_, ⟨⟩, _⟩ | ⟨_, ⟨⟩, _⟩)
  · intro φ hφ
    simp only [input, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl
    · exact Nat.one_ne_zero
    · rfl

private def identity : FOL.Sentence left.toFOL :=
  ⟨fun _ => (), .all (Δ := scope) rfl (.eq (.app Op.f (fun _ => .var 0)) (.var 0))⟩

private abbrev T : Set (FOL.Sentence left.toFOL) := {identity}
private abbrev U : Set (FOL.Sentence right.toFOL) := ∅

private abbrev fresh : Fin (purify input).size := ⟨0, by decide⟩
private abbrev old : Fin (purify input).size := ⟨1, by decide⟩

private theorem unary_args {A : Type} (args : Fin 1 → A) : args = fun _ => args 0 :=
  funext fun j => congrArg args (Subsingleton.elim j 0)

private theorem left_refuted (a : Arrangement (purify input).scope)
    (h : a.equal ⟨fresh, rfl⟩ ⟨old, rfl⟩ = false) :
    ¬ SideSat T _ (a.augment (purify input).left) := by
  rintro ⟨M, ρ, hT, hL⟩
  have hId : identity.Holds M := hT identity rfl
  let v (i : Fin 1) : M.carrier (scope i) := ρ old
  have hop : M.op Op.f (fun _ => ρ old) = ρ old := hId v (fun i => i.elim0)
  have hDef : ρ fresh = M.op Op.f (fun _ => ρ old) := by
    have specialize (args : Fin 1 → M.carrier ()) (h : ρ fresh = M.op Op.f args)
        (hArg : args 0 = ρ old) : ρ fresh = M.op Op.f (fun _ => ρ old) := by
      rwa [unary_args args, hArg] at h
    exact specialize _ (hL _ (List.mem_cons_of_mem _ List.mem_cons_self)) rfl
  let _ : DecidableEq left.toFOL.S := inferInstanceAs (DecidableEq Unit)
  have ha : a.Realizes ρ :=
    (Arrangement.holds_formula_iff (Sg := left.toFOL) a).1 (hL _ List.mem_cons_self)
  exact ((Arrangement.realizes_diseq ha ⟨fresh, rfl⟩ ⟨old, rfl⟩).1 h) (hDef.trans hop)

private theorem right_refuted (a : Arrangement (purify input).scope)
    (h : a.equal ⟨fresh, rfl⟩ ⟨old, rfl⟩ = true) :
    ¬ SideSat U _ (a.augment (purify input).right) := by
  rintro ⟨M, ρ, _, hR⟩
  let _ : DecidableEq right.toFOL.S := inferInstanceAs (DecidableEq Unit)
  have ha : a.Realizes ρ :=
    (Arrangement.holds_formula_iff (Sg := right.toFOL) a).1 (hR _ List.mem_cons_self)
  have he : ρ fresh = ρ old := (ha () ⟨fresh, rfl⟩ ⟨old, rfl⟩).1 h
  have hn : ¬ M.rel Rel.p (fun _ => ρ fresh) := by
    have specialize (args : Fin 1 → M.carrier ()) (h : ¬ M.rel Rel.p args)
        (hArg : args 0 = ρ fresh) : ¬ M.rel Rel.p (fun _ => ρ fresh) := by
      rwa [unary_args args, hArg] at h
    exact specialize _ (hR _ (List.mem_cons_of_mem _ List.mem_cons_self)) rfl
  have hp : M.rel Rel.p (fun _ => ρ old) := by
    have specialize (args : Fin 1 → M.carrier ()) (h : M.rel Rel.p args)
        (hArg : args 0 = ρ old) : M.rel Rel.p (fun _ => ρ old) := by
      rwa [unary_args args, hArg] at h
    exact specialize _ (hR _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) rfl
  exact hn (he.symm ▸ hp)

private def proofChecker {P : Type} {valid : P → Prop} :
    SoundChecker valid (fun p => PLift (valid p)) where
  check _ _ := true
  sound {_ e} _ := e.down

private def evidence : RefutationEvidence (fun Φ => PLift (¬ SideSat T _ Φ))
    (fun Ψ => PLift (¬ SideSat U _ Ψ)) (purifyProblem input).problem := fun a =>
  if h : a.equal ⟨fresh, rfl⟩ ⟨old, rfl⟩ = true then
    some (.inr ⟨right_refuted a h⟩)
  else
    some (.inl ⟨left_refuted a (Bool.eq_false_iff.mpr h)⟩)

-- Adding the identity axiom lets the checker prove room-level UNSAT.
#guard (checkMixedUnsat (fun _ => proofChecker) (fun _ => proofChecker) input evidence).isSome

end Silmaril.Logic.Smt.NelsonOppen.MixedExamples
