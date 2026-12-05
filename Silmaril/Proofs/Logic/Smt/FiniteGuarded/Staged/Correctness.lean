module

public import Silmaril.Logic.Smt.FiniteGuarded.Staged.Defs
import Silmaril.Logic.Smt.FiniteGuarded.Thms

@[expose] public section

namespace Silmaril.Proofs.Logic.Smt.FiniteGuarded.Staged

open Silmaril.Logic.Smt Silmaril.Logic.Smt.FiniteGuarded Silmaril.Logic.Smt.FiniteGuarded.Staged

variable {Γ Δ : List (String × Ty)} {ρ τ : Model} {n count : Nat} {ks : List (Fin n)} {input : TermMatrix n}

mutual
private theorem append_term (h : Agrees Γ ρ τ) {v : Val} : (t : Term) →
    t.eval Γ ρ = some v → t.eval (Γ ++ Δ) τ = some v
  | .var x, he => by
    unfold Term.eval at he ⊢
    split at he
    next ha =>
      obtain ⟨d, hd, hx⟩ := List.any_eq_true.mp ha
      have hx := beq_iff_eq.mp hx
      simp only [List.any_append, ha, Bool.true_or]
      rw [← hx, h d hd, hx]
      exact he
    next => contradiction
  | .bool _, he => he
  | .int _, he => he
  | .bv _ _, he => he
  | .app op args, he => by
    unfold Term.eval at he ⊢
    cases ha : args.eval Γ ρ with
    | none => simp [ha] at he
    | some vs => rw [append_args h args ha]; simpa only [ha] using he

private theorem append_args (h : Agrees Γ ρ τ) {v : List Val} : (args : Args) →
    args.eval Γ ρ = some v → args.eval (Γ ++ Δ) τ = some v
  | .nil, he => he
  | .cons t ts, he => by
    unfold Args.eval at he ⊢
    cases ht : t.eval Γ ρ with
    | none => simp [ht] at he
    | some z =>
      cases hs : ts.eval Γ ρ with
      | none => simp [ht, hs] at he
      | some zs => rw [append_term h t ht, append_args h ts hs]; simpa only [ht, hs] using he
end

private theorem pair_mem (a b : Fin n) : (a, b) ∈ pairs n := by
  simp [pairs, List.mem_flatMap]

private theorem key_mem {q : Key n} : q ∈ keys n count ↔ q.1 ≤ count := by
  rcases q with ⟨j, a, b⟩
  simp [keys, List.mem_flatMap, List.mem_map, pair_mem, Nat.lt_succ_iff]

private theorem decl_mem (names : Names n) (a b : Fin n) {j : Nat} (hj : j ≤ count) :
    (names (j, a, b), .bool) ∈ declarations names count :=
  List.mem_map_of_mem (key_mem.mpr hj)

private theorem eval_var {x : String} {ty : Ty} (h : (x, ty) ∈ Γ) :
    (Term.var x).eval Γ ρ = some (ρ x) := by
  have ha : Γ.any (·.1 == x) = true := List.any_eq_true.mpr ⟨(x,ty), h, by simp⟩
  simp [Term.eval, ha]

private theorem eval_cell (b : Block Γ ks input) {j : Nat} (hj : j ≤ ks.length) (a c : Fin n) :
    (cells b.names j a c).eval b.decls ρ = some (ρ (b.names (j, a, c))) :=
  eval_var (List.mem_append_right _ (decl_mem b.names a c hj))

private theorem eq_eval {l r : Term} {a b : Bool}
    (hl : l.eval Γ ρ = some (.bool a)) (hr : r.eval Γ ρ = some (.bool b)) :
    (eqTerm l r).eval Γ ρ = some (.bool (a == b)) := by
  simp only [eqTerm, Term.eval, Args.eval, hl, hr, Option.bind_some, Option.map_some]
  cases a <;> cases b <;> rfl

private theorem eq_mem (l r : TermMatrix n) (a b : Fin n) : eqTerm (l a b) (r a b) ∈ equations l r :=
  List.mem_map_of_mem (pair_mem a b)

private theorem eq_base (b : Block Γ ks input) (a c : Fin n) :
    eqTerm (cells b.names 0 a c) (input a c) ∈ b.asserts :=
  List.mem_append_left _ (eq_mem _ _ a c)

private theorem eq_step (b : Block Γ ks input) {k : Fin n} {j : Nat} (h : (k, j) ∈ ks.zipIdx) (a c : Fin n) :
    eqTerm (cells b.names (j+1) a c) (throughTerms (cells b.names j) k a c) ∈ b.asserts :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨(k,j), h, eq_mem _ _ a c⟩)

private theorem bool_append {ks ls : List (Fin n)} {v : BoolMatrix n} :
    boolStages (ks ++ ls) v = boolStages ls (boolStages ks v) := by
  induction ks generalizing v with
  | nil => rfl
  | cons k ks ih => exact ih

private theorem stage_succ (v : BoolMatrix n) {j : Nat} (hj : j < ks.length) (a c : Fin n) :
    stageValue ks v (j+1, a, c) = boolThrough (boolStages (ks.take j) v) ks[j] a c := by
  simp only [stageValue, List.take_succ_eq_append_getElem hj, bool_append]
  rfl

private theorem eval_step (b : Block Γ ks input) (v : BoolMatrix n) {j : Nat} (hj : j < ks.length)
    (he : Evaluates b.decls ρ (cells b.names j) (boolStages (ks.take j) v)) (a c : Fin n) :
    (throughTerms (cells b.names j) ks[j] a c).eval b.decls ρ = some (.bool (stageValue ks v (j+1, a, c))) := by
  rw [stage_succ v hj]
  exact eval_stages [ks[j]] _ _ he a c

private theorem stage_of_eq (b : Block Γ ks input) (h : b.Holds ρ) {j : Nat} (hj : j ≤ ks.length)
    (a c : Fin n) {rhs : Term} {v : Bool} (hm : eqTerm (cells b.names j a c) rhs ∈ b.asserts)
    (he : rhs.eval b.decls ρ = some (.bool v)) :
    (cells b.names j a c).eval b.decls ρ = some (.bool v) := by
  have hs := h.1 (b.names (j,a,c), .bool) (List.mem_append_right _ (decl_mem b.names a c hj))
  have hq : ∃ z, ρ (b.names (j,a,c)) = .bool z := by
    cases hz : ρ (b.names (j,a,c)) <;> simp_all [Val.hasSort]
  obtain ⟨z, hz⟩ := hq
  have hv := (eval_cell b hj a c).trans (congrArg some hz)
  have hc := h.2 _ hm
  rw [eq_eval hv he, Option.some.injEq, Val.bool.injEq, beq_iff_eq] at hc
  exact hc ▸ hv

theorem projects (b : Block Γ ks input) {v : BoolMatrix n} (hi : Evaluates Γ ρ input v) (h : b.Holds ρ) :
    ∀ j ≤ ks.length, Evaluates b.decls ρ (cells b.names j) (boolStages (ks.take j) v) := by
  intro j
  induction j with
  | zero =>
    intro hj a c
    exact stage_of_eq b h hj a c (eq_base b a c) (append_term (fun _ _ => rfl) _ (hi a c))
  | succ j ih =>
    intro hj a c
    have hk : j < ks.length := hj
    have hm : (ks[j], j) ∈ ks.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hk)
    exact stage_of_eq b h hj a c (eq_step b hm a c) (eval_step b v hk (ih (Nat.le_of_lt hk)) a c)

theorem output_eval (b : Block Γ ks input) {v : BoolMatrix n} (hi : Evaluates Γ ρ input v) (h : b.Holds ρ) :
    Evaluates b.decls ρ b.output (boolStages ks v) := by
  simpa [Block.output] using projects b hi h ks.length (Nat.le_refl _)

private theorem lookup_unique {l : List (String × Bool)} (hn : (l.map Prod.fst).Nodup)
    {x : String} {v : Bool} (hm : (x,v) ∈ l) : l.lookup x = some v := by
  induction l with
  | nil => contradiction
  | cons d ds ih =>
    obtain ⟨hd, hs⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hm with rfl | hm
    · simp
    · have hne : x ≠ d.1 := fun he => hd (he ▸ List.mem_map_of_mem (f := Prod.fst) hm)
      have he : (x == d.1) = false := by simp [hne]
      simp [List.lookup, he, ih hs hm]

private theorem valNames {v : BoolMatrix n} (b : Block Γ ks input) :
    (valuation b.names ks v).map Prod.fst = (declarations b.names ks.length).map Prod.fst := by
  simp [valuation, declarations, List.map_map, Function.comp_def]

private theorem fresh_split (b : Block Γ ks input) :
    (Γ.map Prod.fst).Nodup ∧ ((declarations b.names ks.length).map Prod.fst).Nodup ∧
    ∀ x ∈ Γ.map Prod.fst, ∀ y ∈ (declarations b.names ks.length).map Prod.fst, x ≠ y := by
  simpa [Fresh, List.map_append, List.nodup_append] using b.fresh

theorem extend_agrees (b : Block Γ ks input) (ρ : Model) (v : BoolMatrix n) : Agrees Γ ρ (b.extend ρ v) := by
  intro d hd
  have hn : (valuation b.names ks v).lookup d.1 = none := List.lookup_eq_none_iff.mpr fun p hp => by
    have hm := List.mem_map_of_mem (f := Prod.fst) hp
    rw [valNames b] at hm
    exact bne_iff_ne.mpr ((fresh_split b).2.2 _ (List.mem_map_of_mem (f := Prod.fst) hd) _ hm)
  simp [Block.extend, hn]

private theorem extend_cell (b : Block Γ ks input) (ρ : Model) (v : BoolMatrix n) {q : Key n} (hq : q ∈ keys n ks.length) :
    b.extend ρ v (b.names q) = .bool (stageValue ks v q) := by
  have hn : ((valuation b.names ks v).map Prod.fst).Nodup := by
    rw [valNames b]; exact (fresh_split b).2.1
  have hm : (b.names q, stageValue ks v q) ∈ valuation b.names ks v := List.mem_map_of_mem hq
  simp [Block.extend, lookup_unique hn hm]

private theorem extend_evals (b : Block Γ ks input) (ρ : Model) (v : BoolMatrix n) {j : Nat} (hj : j ≤ ks.length) :
    Evaluates b.decls (b.extend ρ v) (cells b.names j) (boolStages (ks.take j) v) :=
  fun a c => (eval_cell b hj a c).trans (congrArg some (extend_cell b ρ v (key_mem.mpr hj)))

theorem extend_holds (b : Block Γ ks input) (hs : Sorted Γ ρ) {v : BoolMatrix n} (hi : Evaluates Γ ρ input v) :
    b.Holds (b.extend ρ v) := by
  have hag := extend_agrees b ρ v
  constructor
  · intro d hd
    rcases List.mem_append.mp hd with hm | hm
    · rw [hag d hm]; exact hs d hm
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
      simp [extend_cell b ρ v hq, Val.hasSort]
  · intro t ht
    rcases List.mem_append.mp ht with h0 | hstep
    · obtain ⟨⟨a,c⟩, _, rfl⟩ := List.mem_map.mp h0
      have hl : (cells b.names 0 a c).eval b.decls (b.extend ρ v) = some (.bool (v a c)) :=
        extend_evals b ρ v (Nat.zero_le _) a c
      rw [eq_eval hl (append_term hag _ (hi a c)), beq_self_eq_true]
    · obtain ⟨⟨k,j⟩, hj, hm⟩ := List.mem_flatMap.mp hstep
      obtain ⟨⟨a,c⟩, _, rfl⟩ := List.mem_map.mp hm
      obtain ⟨hj', he⟩ := List.mem_zipIdx' hj
      have hl : (cells b.names (j+1) a c).eval b.decls (b.extend ρ v) =
          some (.bool (stageValue ks v (j+1, a, c))) := extend_evals b ρ v hj' a c
      rw [he, eq_eval hl (eval_step b v hj' (extend_evals b ρ v (Nat.le_of_lt hj')) a c), beq_self_eq_true]

theorem compile_iff (Γ : List (String × Ty)) (ks : List (Fin n)) (input : TermMatrix n) (names : Names n) :
    (compile Γ ks input names).isSome = true ↔ Fresh Γ names ks.length := by
  unfold compile
  split <;> simp_all

private theorem flatMap_length {α β : Type} (xs : List α) (f : α → List β) (k : Nat)
    (h : ∀ a ∈ xs, (f a).length = k) : (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp [h a (by simp), ih (fun b hb => h b (List.mem_cons_of_mem _ hb)), Nat.add_mul, Nat.add_comm]

private theorem pairs_length : (pairs n).length = n * n := by
  rw [pairs, flatMap_length _ _ n (by simp), List.length_finRange]

theorem sizes (b : Block Γ ks input) :
    b.decls.length = Γ.length + (ks.length + 1) * (n * n) ∧
    b.asserts.length = (ks.length + 1) * (n * n) := by
  constructor
  · simp only [Block.decls, declarations, List.length_append, List.length_map, keys]
    rw [flatMap_length _ _ (n*n) (by simp [pairs_length]), List.length_range]
  · simp only [Block.asserts, assertions, List.length_append]
    rw [flatMap_length _ _ (n*n) (by intro a _; cases a; simp [equations, pairs_length])]
    simp [equations, pairs_length, Nat.add_mul, Nat.add_comm]

theorem projected_eval (b : Block Γ ks input) {v : BoolMatrix n} (hi : Evaluates Γ ρ input v) (h : b.Holds ρ)
    (a c : Fin n) : (b.output a c).eval b.decls ρ = (stages ks input a c).eval Γ ρ :=
  (output_eval b hi h a c).trans (eval_stages ks input v hi a c).symm

theorem eval_extend (b : Block Γ ks input) (v : BoolMatrix n) {t : Term} {x : Val} (h : t.eval Γ ρ = some x) :
    t.eval b.decls (b.extend ρ v) = some x :=
  append_term (extend_agrees b ρ v) t h

theorem eval_append (h : Agrees Γ ρ τ) {t : Term} {v : Val} (he : t.eval Γ ρ = some v) :
    t.eval (Γ ++ Δ) τ = some v := append_term h t he

/-- Sortedness makes variables Boolean, whether or not the equations hold. -/
theorem assertions_boolean (b : Block Γ ks input) (hs : Sorted b.decls ρ) {v : BoolMatrix n}
    (hi : Evaluates Γ ρ input v) (t : Term) (ht : t ∈ b.asserts) :
    ∃ flag : Bool, t.eval b.decls ρ = some (.bool flag) := by
  let values (j : Nat) (a c : Fin n) : Bool :=
    match ρ (b.names (j, a, c)) with | .bool x => x | _ => false
  have hv (j : Nat) (hj : j ≤ ks.length) : Evaluates b.decls ρ (cells b.names j) (values j) := by
    intro a c
    have ht := hs (b.names (j,a,c), .bool) (List.mem_append_right _ (decl_mem b.names a c hj))
    rw [eval_cell b hj]
    cases hq : ρ (b.names (j,a,c)) <;> simp_all [values, Val.hasSort]
  rcases List.mem_append.mp ht with h0 | hstep
  · obtain ⟨⟨a,c⟩, _, rfl⟩ := List.mem_map.mp h0
    exact ⟨_, eq_eval (hv 0 (Nat.zero_le _) a c) (append_term (fun _ _ => rfl) _ (hi a c))⟩
  · obtain ⟨⟨k,j⟩, hj, hm⟩ := List.mem_flatMap.mp hstep
    obtain ⟨⟨a,c⟩, _, rfl⟩ := List.mem_map.mp hm
    have hb := List.snd_lt_of_mem_zipIdx hj
    rw [Nat.add_zero] at hb
    exact ⟨_, eq_eval (hv (j+1) hb a c) (eval_stages [k] _ _ (hv j (Nat.le_of_lt hb)) a c)⟩

end Silmaril.Proofs.Logic.Smt.FiniteGuarded.Staged
