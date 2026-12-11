module

public import Silmaril.Logic.Lem.Pattern.Linker.Constraints.Mixed

public section
namespace Silmaril.Logic.Lem.Pattern.Linker.Constraints.Proofs
open Core Inference
variable {n m : Nat} {st : Shape n}

theorem generalize_instances {w ns rows} {t : Table w ns 0 rows} {extra : Equations 0}
    {u : TypeExpr 0} {sig : Scheme} (ok : t.generalize extra u = some sig) {m : Nat} (a : Ty m) :
    (∃ args, sig.body.subst args = a) ↔
      ∃ μ ρ, Inference.Solves μ (extra ++ t.equations) ∧ Inference.Pattern.decode Fin.elim0 ρ (u.subst μ) = a := by
  obtain ⟨s, _, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp ok
  cases Option.some.inj ok
  rw [Inference.Pattern.scheme_instances]
  constructor
  · rintro ⟨ρ, h⟩
    exact ⟨s.subst, ρ, s.principal.1, h⟩
  · rintro ⟨μ, ρ, h, eq⟩
    rw [← s.principal.2 μ h, Inference.Mono.subst_seq, Inference.Pattern.decode_subst] at eq
    exact ⟨_, eq⟩

private theorem product_cons (x : TypeExpr n) (xs : List (TypeExpr n)) :
    product (x :: xs) = some (TupleShape.nest tuple x xs) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    have step : product (x :: y :: ys) = (product (y :: ys)).map (tuple x) := by
      unfold product
      rw [List.reverse_cons]
      cases h : (y :: ys).reverse with
      | nil => simp at h
      | cons z zs => simp [List.foldl_append]
    rw [step, ih]
    rfl

private theorem decode_tuple (δ : Fin n → Ty m) (ρ : Nat → Ty m) (x y : TypeExpr n) :
    Pattern.decode δ ρ (tuple x y) = .prod (Pattern.decode δ ρ x) (Pattern.decode δ ρ y) := rfl

theorem product_eq_iff (δ : Fin n → Ty m) (ρ : Nat → Ty m)
    (xs ys : List (TypeExpr n)) (arity : xs.length = ys.length) :
    (product xs).map (Pattern.decode δ ρ) = (product ys).map (Pattern.decode δ ρ) ↔
      xs.map (Pattern.decode δ ρ) = ys.map (Pattern.decode δ ρ) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at arity
    | cons y ys =>
      have tail := ih ys (Nat.succ.inj arity)
      cases xs <;> cases ys <;> simp_all [product_cons, TupleShape.nest, decode_tuple]

theorem unique (u : st.Closed) {σ : Subst (@Inference.Head.arity n)}
    (h : Solves σ st.equations) (i : Nat) (hi : i < st.next) : σ i = u.subst i := by
  rw [← congrFun (u.principal.2 σ h) i]
  exact ((u.subst i).subst_congr (by simp [u.closed i hi])).trans (Mono.subst_id _)

private theorem closed (ok : st.Determined) {μ : Subst (@Inference.Head.arity n)}
    (h : Solves μ st.equations) (i : Nat) (hi : i < st.next) : (μ i).vars = [] := by
  let b : Subst (@Inference.Head.arity n) := fun _ => Pattern.encode Pattern.rigid .bool
  let z : Subst (@Inference.Head.arity n) := fun _ => Pattern.encode Pattern.rigid .nat
  have same := ok.2 _ _ (h.seq b) (h.seq z) i hi
  have he := congrArg (Pattern.decode (Ty.param (n := n)) (fun _ => .bool)) same
  simp only [Subst.seq, Pattern.decode_subst, b, z, Pattern.decode_rigid, Ty.subst] at he
  have hv := (Pattern.decode_eq_iff ..).mp he
  exact List.eq_nil_iff_forall_not_mem.mpr (fun j hj => by cases hv j hj)

theorem solveClosed_iff (st : Shape n) : st.solveClosed.isSome ↔ st.Determined := by
  constructor
  · rintro hs
    obtain ⟨u, _⟩ := Option.isSome_iff_exists.mp hs
    exact ⟨⟨u.subst, u.principal.1⟩, fun _ _ h k i hi => (unique u h i hi).trans (unique u k i hi).symm⟩
  · intro ok
    obtain ⟨_, h⟩ := ok.1
    obtain ⟨μ, hm⟩ := solve_complete h
    have all : ∀ i ∈ List.range st.next, (μ i).vars = [] :=
      fun i hi => closed ok (solve_sound hm) i (List.mem_range.mp hi)
    unfold Shape.solveClosed
    split
    · rename_i eq
      rw [hm] at eq
      cases eq
    · rename_i σ eq
      cases Option.some.inj (eq.symm.trans hm)
      rw [dite_eq_left all]
      rfl

open Inference.Pattern (decode)

theorem visible_iff {w ns rows} {t : Table w ns n rows} {extra : Equations n}
    (s : Solution t extra) (a : TypeExpr n) : s.visible a ↔ t.DeterminedBy extra a := by
  simp only [Solution.visible, List.all_eq_true, List.mem_range, List.contains_iff_mem]
  constructor
  · intro vis m δ σ τ l r v u eq i hi
    rw [← s.principal.2 σ l, ← s.principal.2 τ r, Mono.subst_seq, Mono.subst_seq] at eq
    rw [← congrFun (s.principal.2 σ l) i, ← congrFun (s.principal.2 τ r) i]
    rw [Inference.Pattern.decode_subst _ σ, Inference.Pattern.decode_subst _ τ] at eq
    simp only [Subst.seq, Inference.Pattern.decode_subst, Inference.Pattern.decode_eq_iff]
    rw [Inference.Pattern.decode_eq_iff] at eq
    exact fun j hj => eq j (vis i hi j hj)
  · intro unique i hi j hj
    by_contra bad
    let v : Nat → Ty n := fun _ => .bool
    let u : Nat → Ty n := fun x => if x = j then .nat else .bool
    have eq : decode Ty.param v (a.subst s.subst) = decode Ty.param u (a.subst s.subst) :=
      (Inference.Pattern.decode_eq_iff ..).mpr (by
        intro x hx
        have ne : x ≠ j := fun e => bad (e ▸ hx)
        simp [u, v, ne])
    have same := unique n Ty.param _ _ s.principal.1 s.principal.1 v u eq i hi
    have impossible := (Inference.Pattern.decode_eq_iff ..).mp same j hj
    simp [u, v] at impossible

theorem generalize_iff {w ns rows} (t : Table w ns 0 rows) (extra : Equations 0) (a : TypeExpr 0) :
    (t.generalize extra a).isSome ↔ (∃ μ, Inference.Solves μ (extra ++ t.equations)) ∧
      t.DeterminedBy extra a := by
  unfold Table.generalize
  cases found : t.solve extra with
  | none =>
    simp
    intro μ sol
    obtain ⟨_, ok⟩ := solve_complete sol
    unfold Table.solve at found
    split at found
    · rename_i no
      rw [ok] at no
      cases no
    · cases found
  | some s =>
    have sol : ∃ μ, Inference.Solves μ (extra ++ t.equations) := ⟨s.subst, s.principal.1⟩
    cases vis : s.visible a <;> simp [sol, ← visible_iff s a, vis]

end Silmaril.Logic.Lem.Pattern.Linker.Constraints.Proofs
