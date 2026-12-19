module

public import Silmaril.SSA.SchedulerRecords.Observable.Defs
import Silmaril.SSA.Krishnaswami.Par.Safe.Thms

/-! Independent proofs for Neel Krishnaswami's base equations in *ssa-v2*.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/scheduler-records.md`. -/

public section
namespace SSA.SchedulerRecords.Proofs
open Ref SSA.Std ReturningRecords.Scheduler Nom
open Silmaril.SSA.AssertionCompleteness (realize)
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
local notation "I" => model N

private noncomputable abbrev coin : (model N).T Reply := (model N).act .ch ()

private def side {α : Type} (x : α) : Reply → α ⊕ α
  | .inl _ => .inl x
  | .inr _ => .inr x

private theorem router (γ : (model N).env Γ) (k : sig.LTy) (x : (model N).lab k) :
    (realize I (route none k)).den γ x = Tree.bind coin (fun b => Tree.ret (side x b)) := by
  induction k with
  | top => cases x
  | arr A =>
    dsimp only [route, jump, realize, RTm.den, Model.val, Model.var]
    congr 1
    funext b
    cases b <;> simp [Model.val, side] <;> rfl
  | prod a b h j =>
    cases x <;> dsimp only [route, realize, RTm.den] <;> simp only [h, j, Tree.bind_assoc, Tree.ret_bind] <;>
      congr 1 <;> funext b <;> cases b <;> rfl

variable (p : Bool → RTm (model N) Γ l (.lab k)) (γ : (model N).env Γ) (x : (model N).lab k) (w : Heap N)

private noncomputable def next : Reply → (model N).T ((model N).lab l)
  | .inl _ => (p false).den γ x
  | .inr _ => (p true).den γ x

private theorem node :
    (choose p).den γ x = Tree.node (model N).sch.ch (next p γ x) := by
  refine Eq.trans ?_ (Tree.node_eq_bind (model N).sch.ch (next p γ x)).symm
  change _ = Tree.bind coin (next p γ x)
  dsimp only [choose, install, RTm.den]
  simp only [router, Tree.bind_assoc, Tree.ret_bind]
  congr 1
  funext b
  cases b <;> rfl

private theorem take (b : Bool) :
    (model N).M.Step ((choose p).den γ x) w ∅ ((p b).den γ x) w := by
  let c : Reply := if b then .inr () else .inl ()
  refine ⟨(model N).sch.ch, next p γ x, _, c, node p γ x, (model N).sch.step_eq w, ?_,
    Finset.empty_subset _, ⟨_, ((choose p).funSupports_den γ).apply x, Finset.disjoint_empty_left _⟩,
    Finset.disjoint_empty_left _, ?_⟩
  · cases b
    · exact .inl rfl
    · exact .inr rfl
  · cases b <;> rfl

private theorem invert {B : Finset N} {t : (model N).T ((model N).lab l)} {w' : Heap N}
    (h : (model N).M.Step ((choose p).den γ x) w B t w') :
    B = ∅ ∧ w' = w ∧ ∃ b, t = (p b).den γ x := by
  obtain ⟨a, κ, O, r, he, hO, hr, hs, _, _, rfl⟩ := h
  rw [node] at he
  have ha := Tree.node_act_inj he
  subst a
  have ek := Tree.node_inj he
  subst κ
  obtain ⟨e, f, g | g⟩ := (model N).sch.mem_inv hO hr hs
  · exact ⟨e, f, false, g ▸ rfl⟩
  · exact ⟨e, f, true, g ▸ rfl⟩

theorem choice_events {o : Option (Res N ((model N).lab l × Heap N))} :
    o ∈ events (choose p) γ x w ↔ ∃ b, o ∈ events (p b) γ x w := by
  cases o with
  | none =>
    constructor
    · intro h
      rcases Machine.Diverges.unfold h with z | ⟨_, _, _, hs, d⟩
      · exact (Tree.bot_ne_node _ _ (z.symm.trans (node p γ x))).elim
      · obtain ⟨_, rfl, b, rfl⟩ := invert p γ x w hs
        exact ⟨b, d⟩
    · rintro ⟨b, d⟩
      exact Machine.Diverges.step (take p γ x w b) d
  | some o =>
    constructor
    · rintro ⟨B, a, w', e, rfl⟩
      rcases e.inv with ⟨h, _⟩ | ⟨_, _, _, _, hs, rest, rfl⟩
      · exact (Tree.ret_ne_node _ _ _ (h.symm.trans (node p γ x))).elim
      · obtain ⟨rfl, rfl, b, rfl⟩ := invert p γ x w hs
        rw [Finset.empty_union]
        exact ⟨b, _, _, _, rest, rfl⟩
    · rintro ⟨b, B, a, w', h, rfl⟩
      exact ⟨_, _, _, .step (take p γ x w b) h, by rw [Finset.empty_union]⟩

end SSA.SchedulerRecords.Proofs
