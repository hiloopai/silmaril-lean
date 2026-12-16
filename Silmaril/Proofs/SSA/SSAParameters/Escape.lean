module

public import Silmaril.SSA.SSAParameters.Examples.Higher.Defs

/-! The destination of a computed call can be outside the caller's lexical scope. -/

public section

namespace SSA.Parameters.Higher.Examples.Proofs

open SSA.Ord.Flow

theorem reachable (direct : Bool) (b : Block) : (escape direct).flow.Reach (some b) := by
  have m : (escape direct).flow.Path none (some .maker) [some .maker, none] :=
    .snoc (.nil _) (.inr (.inl rfl))
  cases b with
  | maker => exact ⟨_, m⟩
  | saved => exact ⟨_, m.snoc rfl⟩
  | receiver => exact ⟨_, .snoc (.nil _) (.inl rfl)⟩

theorem layout : (escape false).Layout parent := by
  constructor
  · intro b
    cases b with
    | maker | receiver => exact .step (.refl _)
    | saved => exact .step (.step (.refl _))
  · rintro (_ | (_ | _ | _)) x hx <;> simp [Program.names, escape, Expr.names] at hx
    · exact .inl hx
    · subst x; exact .inr (.refl _)
    · exact .inl hx
  · rintro (_ | (_ | _ | _)) b hb <;> simp [Program.names, escape, Expr.names] at hb
    · rcases hb with rfl | rfl <;> exact .refl _
    · subst b; exact .refl _

theorem no_direct_layout (D : Block → Option Block) : ¬ (escape true).Layout D := by
  intro h
  have hx : some .maker ∈ (escape true).flow.live none :=
    .back (i := .receiver) (.inl rfl) (.back (i := .saved) (.inl rfl)
      (.here ⟨rfl, by decide⟩ (by decide)) (by decide)) (by decide)
  rw [(escape true).layout_closed h] at hx
  exact hx.elim

private theorem run_maker (P : Program Block Nat) [∀ n x, Decidable (x ∈ P.flow.live n)]
    (hm : P.body none = some (.app (.label .receiver) (.app (.label .maker) (.param none))))
    (ha : P.body (some .maker) = some (.label .saved))
    (hr : P.body (some .receiver) = some (.app (.param (some .receiver)) (.const 0)))
    (hs : P.body (some .saved) = some (.param (some .maker)))
    (k : Nat) (v : P.Value) : P.run (k + 4) v = some v := by
  have h1 : some .maker ∈ P.flow.live (some .saved) := (P.body_live hs).mpr ⟨.inl rfl, by decide⟩
  have h2 (b) : some b ∉ P.flow.live (some b) := fun h => (P.live_iff.mp h).2 rfl
  let ρ : P.Env := fun _ => v
  let maker := P.resume (b := .maker) (fun x => ρ x.1) v
  let saved := Program.Value.closure .saved (fun x => maker x.1)
  have make : P.eval (k + 3) ρ Fin.elim0 (.app (.label .maker) (.param none)) = some saved := by
    refine (P.eval_app (m := k + 2) rfl rfl ha).trans ?_
    rfl
  let user := P.resume (b := .receiver) (fun x => ρ x.1) saved
  have lookup : P.eval (k + 2) user Fin.elim0 (.param (some .receiver)) = some saved := by
    change some (user (some .receiver)) = some saved
    simp only [user, Program.resume, h2, dite_false]
  rw [Program.run, hm, Option.bind_some]
  refine (P.eval_app (m := k + 3) rfl make hr).trans ?_
  refine (P.eval_app (m := k + 2) lookup rfl hs).trans ?_
  change some (P.resume (b := .saved) (fun x => maker x.1) (.atom 0) (some .maker)) = some v
  simp only [Program.resume, h1, dite_true, maker, h2, dite_false]

theorem saved_value (k : Nat) (v : (escape false).Value) :
    (escape false).run (k + 4) v = some v :=
  run_maker _ rfl rfl rfl rfl k v

end SSA.Parameters.Higher.Examples.Proofs
