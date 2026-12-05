module

public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Named.Defs
import all Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Named.Defs
import all Silmaril.Logic.Halting.ZFC.Certificates.Godel.Defs
import Init.Omega

public section

namespace Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel

open Silmaril.Logic.Halting.ZFC.Certificates.Godel
open Silmaril.Logic.SetTheory.Inductive

private theorem namedChildren_lt (query child : NamedQuery) (member : child ∈ namedChildren query) :
    child.1 < query.1 := by
  obtain ⟨code, images⟩ := query
  by_cases zero : code = 0
  · subst code
    simp [namedChildren] at member
  have payload := Nat.div_lt_self (Nat.pos_of_ne_zero zero) (by decide : 1 < 32)
  have left := (Nat.unpair_left_le (code / 32)).trans_lt payload
  have right := (Nat.unpair_right_le (code / 32)).trans_lt payload
  simp only [namedChildren] at member
  split at member
  · simpa [List.mem_singleton.mp member] using payload
  · split at member
    · rcases List.mem_cons.mp member with same | last
      · simpa [same] using left
      · simpa [List.mem_singleton.mp last] using right
    · split at member
      · simpa [List.mem_singleton.mp member] using right
      · simp at member

private theorem summarizeQuery_step (query : NamedQuery) :
    summarizeQuery query = namedResult query ((namedChildren query).map summarizeQuery) := by
  rw [summarizeQuery]
  congr 1
  apply List.map_congr_left
  intro child member
  simp [namedChildren_lt query child member]

@[local simp] private theorem assignmentLength {k n : Nat} (σ : Fin k → Option (Fin n)) :
    (assignmentImages σ).length = k := by simp [assignmentImages]

@[local simp] private theorem assignment_at {k n : Nat} (σ : Fin k → Option (Fin n))
    (name : Fin k) :
    (assignmentImages σ).getD name.val none = (σ name).map Fin.val := by
  simp [List.getD_eq_getElem?_getD, assignmentImages, name.isLt]

private theorem bindAssignment_eq {k n : Nat} (σ : Fin k → Option (Fin n)) (name : Fin k) :
    bindAssignment (assignmentImages σ) name.val =
      assignmentImages (Named.Formula.bindScope σ name) := by
  apply List.ext_getElem?
  intro i
  by_cases inside : i < k
  · by_cases same : i = name.val
    · subst i
      simp [bindAssignment, assignmentImages, name.isLt, Named.Formula.bindScope]
    · have different : (⟨i, inside⟩ : Fin k) ≠ name := fun e => same (congrArg Fin.val e)
      rw [bindAssignment, List.getElem?_set_ne (Ne.symm same)]
      cases value : σ ⟨i, inside⟩ <;>
        simp [assignmentImages, inside, Named.Formula.bindScope,
          different, value]
  · simp [bindAssignment, assignmentImages, inside]

private def nativeSummary {k n : Nat} (σ : Fin k → Option (Fin n))
    (p : Named.Formula (Fin k)) : NamedSummary :=
  (p.vars.map Fin.val, (p.scope σ).map encodeFormula)

@[local simp] private theorem scopedNode_eq_node (tag payload : Nat) :
    scopedNode tag payload = node tag payload := rfl

private theorem namedAtom_eq {k n : Nat} (σ : Fin k → Option (Fin n)) (x y : Nat) :
    (namedAtom 2 (assignmentImages σ) x y =
      ((decodeName k x).bind fun a => (decodeName k y).map (Named.Formula.eq a)).map
        (nativeSummary σ)) ∧
    (namedAtom 3 (assignmentImages σ) x y =
      ((decodeName k x).bind fun a => (decodeName k y).map (Named.Formula.mem a)).map
        (nativeSummary σ)) := by
  by_cases hx : x < k
  · by_cases hy : y < k
    · cases ax : σ ⟨x, hx⟩ <;> cases ay : σ ⟨y, hy⟩ <;>
        simp [namedAtom, nativeSummary, decodeName, hx, hy, Named.Formula.vars,
          Named.Formula.scope, assignmentImages, List.getD_eq_getElem?_getD, ax, ay,
          encodeFormula, encodeName, Seq.seq]
    · simp [namedAtom, decodeName, hx, hy]
  · simp [namedAtom, decodeName, hx]

private theorem unary_agrees {k n : Nat} (σ : Fin k → Option (Fin n))
    (child : Option (Named.Formula (Fin k))) :
    namedUnary 4 (child.map (nativeSummary σ)) = (child.map Named.Formula.neg).map (nativeSummary σ) := by
  cases child with
  | none => rfl
  | some p =>
    cases hp : p.scope σ <;>
      simp [namedUnary, nativeSummary, Named.Formula.vars, Named.Formula.scope, hp, encodeFormula]

private theorem option_apply {α β γ : Type} (f : α → β → γ) (left : Option α) (right : Option β) :
    f <$> left <*> right = left.bind (fun p => right.map (f p)) := by
  cases left <;> cases right <;> rfl

private theorem binary_agrees {k n tag : Nat} (σ : Fin k → Option (Fin n))
    (left right : Option (Named.Formula (Fin k)))
    (build : Named.Formula (Fin k) → Named.Formula (Fin k) → Named.Formula (Fin k))
    (buildScoped : Formula n → Formula n → Formula n)
    (names : ∀ p q, (build p q).vars = p.vars ++ q.vars)
    (scopes : ∀ p q, (build p q).scope σ =
      (p.scope σ).bind fun p' => (q.scope σ).map (buildScoped p'))
    (code : ∀ p q, encodeFormula (buildScoped p q) = node tag (Nat.pair (encodeFormula p) (encodeFormula q))) :
    namedBinary tag (left.map (nativeSummary σ)) (right.map (nativeSummary σ)) =
      (left.bind fun p => right.map (build p)).map (nativeSummary σ) := by
  cases left with
  | none => rfl
  | some p =>
    cases right with
    | none => rfl
    | some q =>
      cases hp : p.scope σ <;> cases hq : q.scope σ <;>
        simp [namedBinary, nativeSummary, names, scopes, hp, hq, code]

private theorem binder_agrees {k n tag : Nat} (σ : Fin k → Option (Fin n))
    (name : Fin k) (child : Option (Named.Formula (Fin k)))
    (build : Fin k → Named.Formula (Fin k) → Named.Formula (Fin k))
    (buildScoped : Formula (n + 1) → Formula n)
    (names : ∀ p, (build name p).vars = p.vars ++ [name])
    (scopes : ∀ p, (build name p).scope σ =
      (p.scope (Named.Formula.bindScope σ name)).map buildScoped)
    (code : ∀ p, encodeFormula (buildScoped p) = node tag (encodeFormula p)) :
    namedBinder tag (assignmentImages σ) name.val
      (child.map (nativeSummary (Named.Formula.bindScope σ name))) =
      (child.map (build name)).map (nativeSummary σ) := by
  cases child with
  | none => simp [namedBinder, name.isLt]
  | some p =>
    cases hp : p.scope (Named.Formula.bindScope σ name) <;>
      simp [namedBinder, name.isLt, nativeSummary, names, scopes, hp, code]

private theorem summarizeFuel_eq (fuel code : Nat) {k n : Nat}
    (within : code < fuel) (σ : Fin k → Option (Fin n)) :
    summarizeQuery (code, assignmentImages σ) = (decodeNamedFuel fuel k code).map (nativeSummary σ) := by
  induction fuel generalizing code n with
  | zero => omega
  | succ fuel ih =>
    rw [summarizeQuery_step]
    by_cases zero : code = 0
    · subst code
      rfl
    have payload : code / 32 < fuel := by
      have := Nat.div_lt_self (Nat.pos_of_ne_zero zero) (by decide : 1 < 32)
      omega
    cases fields : Nat.unpair (code / 32) with
    | mk left right =>
      have leftWithin : left < fuel := by
        have := (Nat.unpair_left_le (code / 32)).trans_lt payload
        simpa [fields] using this
      have rightWithin : right < fuel := by
        have := (Nat.unpair_right_le (code / 32)).trans_lt payload
        simpa [fields] using this
      have tags : code % 32 = 0 ∨ code % 32 = 1 ∨ code % 32 = 2 ∨ code % 32 = 3 ∨
          code % 32 = 4 ∨ code % 32 = 5 ∨ code % 32 = 6 ∨ code % 32 = 7 ∨
          code % 32 = 8 ∨ code % 32 = 9 ∨ 9 < code % 32 := by omega
      have child := ih _ payload σ
      have firstChild := ih _ leftWithin σ
      have secondChild := ih _ rightWithin σ
      rcases tags with tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag
      all_goals simp [namedResult, namedChildren, decodeNamedFuel, unpack, *]
      · simpa [Option.map_eq_bind, Option.bind_assoc] using (namedAtom_eq σ left right).1
      · simpa [Option.map_eq_bind, Option.bind_assoc] using (namedAtom_eq σ left right).2
      · simpa [Option.map_eq_bind, Option.bind_assoc] using unary_agrees σ (decodeNamedFuel fuel k (code / 32))
      · simpa [Option.map_eq_bind, Option.bind_assoc] using binary_agrees σ (decodeNamedFuel fuel k left)
          (decodeNamedFuel fuel k right) Named.Formula.imp Formula.imp
          (fun _ _ => rfl) (fun p q => option_apply _ (p.scope σ) (q.scope σ)) (fun _ _ => rfl)
      · simpa [Option.map_eq_bind, Option.bind_assoc] using binary_agrees σ (decodeNamedFuel fuel k left)
          (decodeNamedFuel fuel k right) Named.Formula.iff Formula.iff
          (fun _ _ => rfl) (fun p q => option_apply _ (p.scope σ) (q.scope σ)) (fun _ _ => rfl)
      · simpa [Option.map_eq_bind, Option.bind_assoc] using binary_agrees σ (decodeNamedFuel fuel k left)
          (decodeNamedFuel fuel k right) Named.Formula.conj Formula.conj
          (fun _ _ => rfl) (fun p q => option_apply _ (p.scope σ) (q.scope σ)) (fun _ _ => rfl)
      · simpa [Option.map_eq_bind, Option.bind_assoc] using binary_agrees σ (decodeNamedFuel fuel k left)
          (decodeNamedFuel fuel k right) Named.Formula.disj Formula.disj
          (fun _ _ => rfl) (fun p q => option_apply _ (p.scope σ) (q.scope σ)) (fun _ _ => rfl)
      · by_cases valid : left < k
        · let name : Fin k := ⟨left, valid⟩
          rw [show left = name.val from rfl, bindAssignment_eq, ih _ rightWithin]
          simpa [decodeName, valid, Option.map_eq_bind, Option.bind_assoc] using
            binder_agrees σ name (decodeNamedFuel fuel k right) Named.Formula.all Formula.all
              (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        · simp [namedBinder, decodeName, valid]
      · by_cases valid : left < k
        · let name : Fin k := ⟨left, valid⟩
          rw [show left = name.val from rfl, bindAssignment_eq, ih _ rightWithin]
          simpa [decodeName, valid, Option.map_eq_bind, Option.bind_assoc] using
            binder_agrees σ name (decodeNamedFuel fuel k right) Named.Formula.ex Formula.ex
              (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        · simp [namedBinder, decodeName, valid]
      · have invalid : ∀ t ≤ 9, code % 32 ≠ t := by omega
        have notBinary : ¬ code % 32 ≤ 7 := by omega
        simp [invalid _ (by decide : 1 ≤ 9), invalid _ (by decide : 2 ≤ 9),
          invalid _ (by decide : 3 ≤ 9), invalid _ (by decide : 8 ≤ 9),
          invalid _ (by decide : 9 ≤ 9), notBinary]
        split
        all_goals
          first
          | rfl
          | rename_i pairEq
            have tagEq := congrArg Prod.fst pairEq
            omega

theorem summarizeNamed_eq {k n : Nat} (σ : Fin k → Option (Fin n)) (code : Nat) :
    summarizeNamed (assignmentImages σ) code = (decodeNamed k code).map
      (fun p => (p.vars.map Fin.val, (p.scope σ).map encodeFormula)) :=
  summarizeFuel_eq (code + 1) code (Nat.lt_succ_self _) σ

end Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel
