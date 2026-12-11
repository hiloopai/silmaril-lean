module

public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Defs
import Silmaril.Proofs.Logic.Lem.Datatype.Positive.Branching.Changing.Small

/-! # Small carriers for an unbounded family of instances -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing
open Core
variable {H : Header} {G : Group H} {L : Labels G indexed} {E : Contexts G}
  {s : Field H} {a : Code s} {u : Context s}

theorem Tree.ext (x y : Tree L E a u) (eq : ∀ k, x.cut k = y.cut k) : x = y :=
  Proofs.ext x y eq

noncomputable def Tree.equiv : Tree L E a u ≃ Value L E a u :=
  Equiv.ofInjective _ (fun x y h => Tree.ext x y (congrFun h))

variable (L E)

/-- One finite recipe works regardless of how the assignment changes. -/
def inflate : {s : Field H} → G.Seed s → (a : Code s) → (v : Context s) → Tree L E a v
  | _, .atom d _, .atom _, v => .atom d v.point
  | _, .node i c xs, .member _, q => .node i c fun j => inflate (xs j) _ (E i c j q)
  | _, .pair x y, .prod a b, v => .pair (inflate x a v.1) (inflate y b v.2)
  | _, .many n xs, .list a, v => .many n fun j => inflate (xs j) a v
  | _, .pair _ y, .power d a, v => .power d fun _ => inflate y a v.2

def recipe : {s : Field H} → {a : Code s} → {v : Context s} → Tree L E a v → G.Seed s
  | _, _, _, .atom d _ => .atom d ()
  | _, _, _, .node i c xs => .node i c fun j => recipe (xs j)
  | _, _, _, .pair x y => .pair (recipe x) (recipe y)
  | _, _, _, .many n xs => .many n fun j => recipe (xs j)
  | _, _, _, .power d (u := w) xs => .pair (.atom d ()) (recipe (xs w.point))

theorem seed_iff (a : Code s) (v : Context s) :
    Nonempty (G.Seed s) ↔ Nonempty (Value L E a v) :=
  ⟨Nonempty.map (fun t => Tree.equiv (inflate L E t a v)),
    Nonempty.map (fun x => recipe L E (Tree.equiv.symm x))⟩

variable (D : TypeModel) (ok : G.Checked)

theorem check_iff (ν : Sizes H.lengths) (δ : TyEnv H.params) :
    G.check?.isSome ↔ (∀ i j, H.head i = H.head j → i = j) ∧
      (∀ i, H.head i ∉ H.old) ∧ ∀ i, Nonempty (Value L (contexts L D) (.member i) (ν, δ)) := by
  rw [Group.check_iff D ν δ]
  simp only [← Group.seed_iff D ν δ]
  exact and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun i => seed_iff L _ (.member i) (ν, δ)

instance : Labels.Carriers indexed where
  member L D ν δ i := Value L (contexts L D) (.member i) (ν, δ)

def meaning (i : H.Index) : (H.head i).Meaning := fun ν δ =>
  let x := inflate L (contexts L D) (ok.seed i) (.member i) (ν, δ)
  ⟨Value L (contexts L D) (.member i) (ν, δ), ⟨x.levels, x, rfl⟩⟩

@[instance_reducible] def install : TypeModel := bindHeads D H.head (meaning L D ok)

theorem agrees : Agrees H.old (install L D ok) D :=
  fun c hc => bindHeads_other D H.head (meaning L D ok) c fun i e => ok.fresh i (e ▸ hc)

theorem contexts_eq {I J : TypeModel} (h : Agrees H.old I J) : contexts L I = contexts L J :=
  funext fun i => funext fun c => funext fun j => funext fun q => Proofs.context_eq h q _ (L.slot i c j).2

theorem realizes : L.Realizes (install L D ok) := by
  intro ν δ i
  change ((install L D ok).interpret (H.head i) ν δ).carrier = Value L (contexts L (install L D ok)) (.member i) (ν, δ)
  rw [contexts_eq L (agrees L D ok), install, bindHeads_at _ _ _ (fun {_ _} => ok.distinct _ _)]; rfl

end Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing
