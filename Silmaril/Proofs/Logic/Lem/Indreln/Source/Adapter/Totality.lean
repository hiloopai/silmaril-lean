module

public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Totality.Defs
public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Result.Thms
public import Silmaril.Logic.Lem.Indreln.Generation.Mode.Thms

public section

namespace Silmaril.Logic.Lem.Indreln.Source.Adapter.Totality.Proofs

open Core Generation

private theorem selected {α : Type} (rows : List α) (one : Prop) [Decidable one] {c : Choice}
    (hc : c = .pure ∨ c = .list ∨ c = .option) (h : c = .pure → rows.length = 1 ∧ one) :
    ∃ v, Mode.select (decide one) rows c = .ok v := by
  rcases hc with rfl | rfl | rfl
  · obtain ⟨hn, ho⟩ := h rfl
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hn
    rw [decide_eq_true ho]
    exact ⟨x, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

private theorem total {T : TypeModel} {n m : Nat} {F : Fragment} {σ : Signature n m}
    {δ : TyEnv n} {i : Fin m} (mode : Mode (σ i).arity) (M : Model F) (eqs : EqualArgs T σ δ)
    {B : Block F σ} {fuel : Nat} (hc : mode.choice = .pure ∨ mode.choice = .list ∨ mode.choice = .option)
    (h : gate mode M eqs B fuel = true) (ys : mode.Tuple T δ true) :
    ∃ v, mode.execute M eqs B fuel ys = .ok v := by
  unfold gate at h
  dsimp only at h
  split at h
  next hgood =>
    have hv := List.all_eq_true.mp h _ (Finite.mem_boolEnvs _ hgood.2 (Positions.pack mode true ys))
    simp only [expand_pack] at hv
    cases he : mode.answers M eqs B fuel ys with
    | error _ => rw [he] at hv; cases hv
    | ok rows =>
      rw [he] at hv
      rw [mode.execute_of_answers M eqs he]
      exact selected rows _ hc (of_decide_eq_true hv)
  next => cases h

variable {E : Environment} {w : Elaboration.World} {s : Elaboration.Scope}
  {rs : List Surface.Relation} {rules : List Surface.Rule} {T : TypeModel}
  (b : Linked E w s rs rules) (M : Model w.frag) (δ : TyEnv b.ps.length) (eqs : EqualArgs T b.sig δ)
  (level : Fin rs.length → Nat) (hm : ModesReady b) (hp : Checked b M level δ eqs)

include hm hp in
theorem mode_total (i : Fin rs.length) (j : Functions rs i) (xs : (b.mode i j).Tuple T δ true) :
    ∃ v, (b.mode i j).execute M eqs b.block (level i + 1) xs = .ok v := by
  have hc := (hm i j).2
  by_cases ho : Static b level i j
  · rcases hc with hc | hc
    · exact total _ M eqs (.inl hc) (hp i j (.inl hc)) xs
    · unfold Static at ho
      split at ho
      · exact (b.mode i j).execute_ordered M eqs level
          (fun _ hr => by obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hr; exact (ho k).1)
          ‹_› (fun _ hr => by obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hr; exact (ho k).2.2)
          hc (Nat.lt_succ_self _) xs
      · exact (b.mode i j).execute_scheduled M eqs ‹_› ho hc xs
  · exact total _ M eqs hc (hp i j (.inr ho)) xs

end Silmaril.Logic.Lem.Indreln.Source.Adapter.Totality.Proofs
