module

public import Silmaril.SSA.OfferNI.Defs
import Silmaril.Proofs.SSA.OfferNI.Edit

/-! Check the last-writer interpretation against every native table update. -/

namespace SSA.Pool.OfferNI.Proofs
open _root_.SSA Nom SepAlg Pool RoundNames RoundNames.Receipt RoundNames.PayloadSwap
open PoolTraces.History
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {X : Type} [Nominal A X]
  {S : ActSig} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S (Heap A)} {E : Env A (Heap A) (Std.Fml A) X}

variable {w : A} {K : Set (Slot A)} {i : Slot A} {Q : Std.Fml A} {T U : Table A}
  {r g g' : Payload A} {l : MvLbl A (Heap A) (Std.Fml A) X} {σ τ : Cfg A S (Heap A) (Std.Fml A) X}

omit [Nominal A X] in
private theorem node {m : Lbl A (Heap A) (Std.Fml A)} (act : TAct Std.Fml.sem T g m U g')
    (hit : Holds U i Q r) :
    Holds T i Q r ∨ (¬ ∃ P p, Holds T i P p) ∧ Carries (X := X) (.node m) i r := by
  cases act <;> cases i <;>
    dsimp only [Holds] at hit ⊢ <;>
    simp only [Tbl.thIns, Tbl.lkIns, Tbl.thDel, Tbl.lkDel, FMap.insert, FMap.erase, Carries] at hit ⊢ <;>
    grind

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
private theorem step {t B N} (act : Step M Std.Fml.sem σ g t B N τ) (hit : Holds τ.toTbl i Q r) :
    Holds σ.toTbl i Q r ∨ ¬ ∃ P p, Holds σ.toTbl i P p := by
  cases act with
  | base | ret | stopRest => exact .inl hit
  | stop _ _ run sat =>
    exact (node (X := X) (.stop _ _ _ run sat (join_emp _)) hit).imp_right And.left
  | fork _ _ _ _ _ _ act _ _ | join _ act | detach _ act | newlock _ act | acquire _ act | release _ act
  | destroy _ act => exact (node (X := X) act hit).imp_right And.left

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
private theorem move (act : Move Std.Fml.sem σ g l τ g') (hit : Holds τ.toTbl i Q r) :
    Holds σ.toTbl i Q r ∨ (¬ ∃ P p, Holds σ.toTbl i P p) ∧ Carries l i r := by
  cases act with
  | quiet | cont => exact .inl hit
  | node act _ =>
    generalize e : σ.toTbl = T at act ⊢
    cases act with
    | fork _ _ act _ | stop _ _ _ _ _ act | node _ act => exact node act hit
    | gone => exact .inl hit

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
public theorem origin {x y : PoolScripts.Whole S E} {es : List (Event E)} {vs : List (Visit A S X)}
    (path : Trail M E es vs x y K) (hit : Holds y.2.1.toTbl i Q r) :
    (i ∈ K → ∃ s ∈ vs, (¬ ∃ P p, Holds s.turn.src.toTbl i P p) ∧ Holds s.turn.dst.toTbl i Q r) ∧
    (i ∉ K → Holds x.2.1.toTbl i Q r ∨ ∃ e ∈ es, Carries e.label i r) := by
  induction path with
  | refl => exact ⟨by simp, fun _ => .inl hit⟩
  | step _ _ act _ ih =>
    rcases step act hit with old | new
    · rw [written true old]
      refine ⟨fun own => ?_, (ih old).2⟩
      obtain ⟨s, h, ok⟩ := (ih old).1 own
      exact ⟨s, List.mem_append_left _ h, ok⟩
    · rw [vacant true new]
      exact ⟨fun _ => ⟨_, List.mem_append_right _ (List.mem_singleton_self _), new, hit⟩, by simp⟩
  | move e _ mv ih =>
    cases mv with
    | mk _ info act _ _ =>
      rcases move act hit with old | ⟨new, sent⟩
      · rw [written false old]
        refine ⟨(ih old).1, fun out => ?_⟩
        rcases (ih old).2 out with h | ⟨a, ha, h⟩
        · exact .inl h
        · exact .inr ⟨a, List.mem_append_left _ ha, h⟩
      · rw [vacant false new]
        exact ⟨by simp, fun _ => .inr ⟨e, by simp, by rw [info.2]; exact sent⟩⟩

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
public theorem before_send {vs : List (Visit A S X)} {last : Visit A S X}
    (input : ∃ s ∈ vs ++ [last], s.input w) (send : last.turn.learnt ⊆ last.turn.made) :
    ∃ s ∈ vs, s.input w := by
  obtain ⟨s, hs, got⟩ := input
  rcases List.mem_append.mp hs with h | h
  · exact ⟨s, h, got⟩
  rw [List.mem_singleton.mp h] at got
  obtain ⟨_, _, _, _, _, _, _, _, _, atT, node, act, eq, _, _, _, _, has⟩ := got
  have take : last.turn.took Std.Fml.sem w := ⟨_, _, _, _, _, _, atT, node, act, eq, has⟩
  exact ((Turn.received take).2.1 (send (Turn.received take).1)).elim

end SSA.Pool.OfferNI.Proofs
