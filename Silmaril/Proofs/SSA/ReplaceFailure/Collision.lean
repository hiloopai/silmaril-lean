module

public import Silmaril.Proofs.SSA.ReplaceFailure.Finite

/-! An exposed variable can redirect the weak store/load. A frame
occupying that address then blocks the temporary inhale. -/

@[expose] public noncomputable section
namespace SSA.ReplaceFailure.Proofs
open Nom Ref SepAlg Machine BaseStructure
variable {Γ : Ctx S} {X Y : Type} [Nominal ℕ X] [Nominal ℕ Y]

abbrev single (n : ℕ) := Heap.single n (.num 0)

def Stuck (c : I.T X) (w : W) := ¬ I.M.Diverges c w ∧ ∀ B x v, ¬ I.M.Exits c w B x v

theorem Stuck.noRo {c : I.T X} {w : W} (h : Stuck c w) : ¬ I.M.Ro c {emp} := by
  intro ro
  rcases (ro emp rfl w w (join_comm (join_emp w))).2 with d|⟨_, ⟨_, _, _, ex, _⟩, _⟩
  · exact h.1 d.1
  · exact h.2 _ _ _ ex

theorem Stuck.bind {c : I.T X} {d : X → I.T Y} {w : W} {s : Finset ℕ}
    (hs : Supports (↑s : Set ℕ) c) (hn : ¬ I.M.Diverges c w) (D : Finset ℕ)
    (h : ∀ B x u, I.M.Exits c w B x u → Disjoint B D → Stuck (d x) u) :
    Stuck (c.bind d) w := by
  constructor
  · intro div
    rcases div.of_bind equiv hs D with p|⟨B, x, u, e, g, k⟩
    · exact hn p
    · exact (h B x u e g).1 k
  · intro _ _ _ ex
    obtain ⟨B, x, u, _, _, _, e, k, g, _⟩ := ex.of_bind equiv hs D
    exact (h B x u e (g.mono_left Finset.subset_union_left)).2 _ _ _ k

theorem occupied (γ : I.env Γ) (a : ℕ) :
    Stuck ((arm (Γ := Γ)).den (γ, Val.name a)) (single a) := by
  let P := (cell (Γ := V :: Γ) (.var .z)).wk (A := U)
  let δ : I.env (V :: Γ) := (γ, Val.name a)
  refine Stuck.bind (supports_inhale P δ) not_diverges_op ∅ ?_
  intro B x u hx _
  obtain ⟨O, ho, h, _⟩ := exits_op_iff.mp hx
  change some (inhaleSet (P.fam δ) (single a)) = some O at ho
  obtain rfl := Option.some.inj ho
  obtain ⟨_, _, _, ⟨b, e, rfl⟩, j, _, _⟩ := h
  change I.val (Γ := V :: Γ) (.var .z) δ = Val.name b at e
  simp only [Model.val, Model.var, δ] at e
  cases e
  have k := (Heap.join_iff.mp j).1
  simp only [single, Heap.single_dom, Finset.disjoint_singleton_left, Finset.mem_singleton, not_true_eq_false] at k

private theorem aimed_den (γ : I.env Γ) (x : Var Γ N) :
    (Weakening.redirect x issue).den γ = (Weakening.aimed ℕ).den (.unit, I.var x γ) := by
  change (RTm.new (Weakening.storeLoad (.s x))).den γ =
    (Weakening.forward (RTm.new (Weakening.storeLoad (.s .z)) : Reg [N] V)).den (.unit, I.var x γ)
  simp only [Weakening.forward, Weakening.storeLoad, Weakening.load, Weakening.ptr, RTm.den, Model.val, Model.var]
  rw [Tree.bind_ret]

theorem trip_guard (γ : I.env Γ) (x : Var Γ N) : Guard trip γ := by
  right
  refine ⟨x, ?_⟩
  let a := I.var x γ
  let δ : I.env [N] := (.unit, a)
  let w := single a
  let r := Weakening.aimed ℕ
  have d := (Weakening.exact_left ℕ).choose_spec δ
  change ¬ I.M.Ro (((Weakening.redirect x issue).den γ).bind fun y => (arm (Γ := Γ)).den (γ, y)) {emp}
  rw [aimed_den]
  apply Stuck.noRo (w := w)
  refine Stuck.bind (r.supports_den δ) (d.1.2 emp rfl w w (join_comm (join_emp w))).1
    (supp w ∪ supp δ) ?_
  intro B y u e hd
  let L : LTyR I [N] (.arr V) := .arr V result .one
  obtain ⟨p, j, hp⟩ := d.triple.exits (L.supports_post δ) (h := emp) rfl (join_comm (join_emp w)) e hd
  obtain ⟨rfl, rfl⟩ := (Weakening.result_iff ..).mp hp
  rw [join_func j (join_comm (join_emp _))]
  exact occupied γ a

end SSA.ReplaceFailure.Proofs
