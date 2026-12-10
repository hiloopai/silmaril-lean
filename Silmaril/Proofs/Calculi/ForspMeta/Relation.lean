module

public import Silmaril.Calculi.ForspMeta.Spec
public import Silmaril.Calculi.Forsp.Thms

/-! # Unfold relational executions at the primitive boundary -/

@[expose] public section
namespace Silmaril.Calculi.ForspMeta.Proofs
open Forsp

variable {S D P W : Type} [DecidableEq S] (g : Rules S W) (rel : PrimSpec S D P W)

def continues (n : Nat) (t r : ListResult S D P W) : Prop :=
  match t with
  | .more d => Within g rel n d r
  | _ => t = r

theorem unfoldWithin (n : Nat) (c : ListConfig S D P W) (r : ListResult S D P W) :
    Within g rel (n + 1) c r ↔
      match dispatch g c with
      | .transition t => continues g rel n t r
      | .request p rest => ∃ a, rel p c.store a ∧ continues g rel n (resume rest c.kont a) r := by
  have next : Within g rel (n + 1) c r ↔ ∃ t, Step g rel c t ∧ continues g rel n t r := by
    rw [within_succ]
    constructor
    · rintro (⟨hr, ht⟩ | ⟨d, hd, hu⟩)
      · exact ⟨r, hr, by cases r <;> first | contradiction | rfl⟩
      · exact ⟨.more d, hd, hu⟩
    · rintro ⟨t, ht, hu⟩
      cases t with
      | more d => exact .inr ⟨d, ht, hu⟩
      | done | error => cases hu; exact .inl ⟨ht, trivial⟩
  rw [next]
  simp only [step_dispatch_iff]
  cases dispatch g c with
  | transition t => simp
  | request => grind

private theorem independent (w : Word) (xs : List (Val S D P W))
    (h f : ListHandler S D P W) (hx : invocation (.word w) xs = none) :
    operate g h w xs = operate g f w xs := by
  unfold operate
  dsimp only
  split <;> first | rfl | contradiction

private theorem requested (w : Word) (xs : List (Val S D P W))
    (h : ListHandler S D P W) {p s tail} (hx : invocation (.word w) xs = some (p, s, tail)) :
    operate g h w xs = some (replyStack (h p s) tail) := by
  unfold invocation at hx
  split at hx
  · cases hx; cases ‹Op.word w = Op.word .invoke›; rfl
  · contradiction

theorem liftGraph (h : ListHandler S D P W) : liftPrim g (graph h) = graph (handler g h) := by
  funext op st out
  cases op with
  | pop | select => rfl
  | word w =>
    cases hx : invocation (.word w) st.stack with
    | none => simp only [liftPrim, hx, graph, handler, independent g w _ _ h hx]
    | some req =>
      obtain ⟨p, s, tail⟩ := req
      simp [liftPrim, hx, graph, handler, requested g w _ h hx]

end Silmaril.Calculi.ForspMeta.Proofs
