module

public import Silmaril.Logic.Lem.Indreln.Generation.Finite.Defs
public import Silmaril.Logic.Lem.Indreln.Generation.Thms
public import Silmaril.Logic.Lem.Indreln.Compile.Thms

public section

namespace Silmaril.Logic.Lem.Indreln.Generation.Finite.Proofs

open Core Silmaril.Semantics

private theorem invariant {α : Type} [DecidableEq α] (fuel : Nat)
    (todo : List (SOS.Rule α)) (done : List α) (hfuel : todo.length ≤ fuel)
    (X : α → Prop) (hd : ∀ x ∈ done, X x) (hr : ∀ r ∈ todo, r.Holds X) :
    let result := saturate fuel todo done
    done ⊆ result ∧ (∀ r ∈ todo, r.Holds (· ∈ result)) ∧ ∀ x ∈ result, X x := by
  induction fuel generalizing todo done with
  | zero =>
    have : todo = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hfuel)
    subst todo
    exact ⟨fun _ h => h, fun _ h => (List.not_mem_nil h).elim, hd⟩
  | succ k ih =>
    rw [saturate]
    cases he : todo.find? (fun r => decide (∀ x ∈ r.premises, x ∈ done)) with
    | none =>
      refine ⟨fun _ h => h, ?_, hd⟩
      exact fun r h hp => (List.find?_eq_none.mp he r h (decide_eq_true hp)).elim
    | some r =>
      let rs := todo.filter fun p => p.conclusion != r.conclusion
      have hm := List.mem_of_find?_eq_some he
      have hh := List.find?_some he
      have hp : ∀ x ∈ r.premises, x ∈ done := of_decide_eq_true hh
      have hnew := hr r hm (fun x hx => hd x (hp x hx))
      have shorter : rs.length < todo.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨r, hm, by simp⟩
      obtain ⟨sub, closed, sound⟩ := ih rs (r.conclusion :: done) (by omega)
        (by simpa only [List.forall_mem_cons] using And.intro hnew hd)
        (fun p h => hr p (List.mem_filter.mp h).1)
      refine ⟨fun _ h => sub (List.mem_cons_of_mem _ h), ?_, sound⟩
      intro p h ps
      by_cases eq : p.conclusion = r.conclusion
      · exact eq.symm ▸ sub (List.mem_cons_self ..)
      · exact closed _ (List.mem_filter.mpr ⟨h, bne_iff_ne.mpr eq⟩) ps

variable {F : Fragment} {n m : Nat} {σ : Signature n m} {T : TypeModel} {δ : TyEnv n}
  {B : Block F σ} (M : Model F) (a : Assignments T δ B)
  (hc : ∀ r ∈ B.rules, conjunctive r.premise = true)

include hc in
private theorem closed_iff (X : Relations T σ δ) :
    (∀ g ∈ presentation M a, g.Holds (fun j => j.holds X)) ↔ B.Closed M δ X := by
  constructor
  · intro h r hr ρ p
    obtain ⟨k, rfl⟩ := List.get_of_mem hr
    obtain ⟨enabled, sub⟩ := (rule_iff M δ _ ρ X).mpr ⟨hc _ hr, p⟩
    apply h (groundRule M _ ρ)
    · exact List.mem_flatMap.mpr ⟨k, List.mem_finRange _,
        List.mem_map.mpr ⟨ρ, List.mem_filter.mpr ⟨a.full k ρ, enabled⟩, rfl⟩⟩
    · intro j hj
      obtain ⟨idx, rfl⟩ := List.mem_ofFn.mp hj
      exact sub idx
  · intro h g hg sub
    obtain ⟨k, _, hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hg
    apply h _ (List.get_mem _ k) ρ
    exact ((rule_iff M δ _ ρ X).mp
      ⟨(List.mem_filter.mp hρ).2, fun j => sub _ (List.mem_ofFn.mpr ⟨j, rfl⟩)⟩).2

include hc in
theorem table_iff (eqs : EqualArgs T σ δ) (i : Fin m) (xs : Args T σ δ i) :
    (⟨i, xs⟩ : Fact T σ δ) ∈ table M a eqs ↔ xs ∈ B.denotes M δ i := by
  let _ (j : Fin m) := eqs j
  let rs := presentation M a
  let X : Relations T σ δ := fun j => {ys | ⟨j, ys⟩ ∈ table M a eqs}
  obtain ⟨_, closed, sound⟩ := invariant rs.length rs [] le_rfl (fun j => j.holds (B.denotes M δ))
    (fun _ h => (List.not_mem_nil h).elim) ((closed_iff M a hc _).mpr (B.closed_denotes M δ))
  exact ⟨sound _, fun hx => B.induction M δ ((closed_iff M a hc X).mp closed) i hx⟩

include hc in
theorem model_eq (assign : ∀ ν, Assignments T ν B) (eqs : ∀ ν, EqualArgs T σ ν) :
    model M assign eqs = (Compile.definitions B).model (Compile.model M) := by
  classical
  funext s c δ
  cases c with
  | rel i =>
    change _ = (Compile.declaration B i).value (Compile.model M) δ
    rw [Compile.value_eq]
    simp only [model, characteristic]
    congr 1
    funext xs
    exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans
      ((table_iff M (assign δ) hc (eqs δ) i xs).trans decide_eq_true_iff.symm))

end Silmaril.Logic.Lem.Indreln.Generation.Finite.Proofs
