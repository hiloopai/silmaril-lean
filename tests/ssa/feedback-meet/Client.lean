module

import Silmaril.SSA.FeedbackMeet.Thms
import Silmaril.SSA.FeedbackMeet.Overlap.Thms
import Silmaril.SSA.FeedbackMeet.Cells.Thms
import Silmaril.SSA.FeedbackMeet.Limits.Thms
import Silmaril.SSA.RecordBasis.Example.Thms
import Silmaril.SSA.RuleCorrespondence.Heap

/-! # Clients of the recursive record rules

Neel Krishnaswami wrote the *ssa-v2* calculus and proposed binary label meet.
Independent Silmaril proofs. See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/feedback-meet.md`.
-/

namespace SSA.FeedbackMeet.Client
open Ref

section
variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : SSA.Ref.Model N S W} {Γ : Ctx S} {l j d z : S.LTy} {Sg : Specs I} {E : EffAlg I}
    {L : LTyR I Γ l} {K : LTyR I Γ j} {s : RTm I Γ l (.lab j)}
    {P Q : LTyR I Γ d} {U T : LTyR I Γ z}
    {f : RTm I Γ (.prod j (.prod d z)) (.lab d)}
    {g t : RTm I Γ (.prod j (.prod d z)) (.lab z)}
    {x y : RTm I Γ l (.lab (.prod d z))}

/-- Do not supply a union typing for either cut x or y. -/
theorem independent_cuts (seed : Der Sg E (.lab .part L s K)) (cover : BaseRecordEquality.Covered U T)
    (a : Der Sg E (.lab .part (K.prod (((P.prod U).meet (Q.prod T)).set .none)) f ((P.meet Q).set .none)))
    (b : Der Sg E (.lab .part (K.prod (((P.prod U).meet (Q.prod T)).set .none)) g ((U.meet T).set .none)))
    (c : Der Sg E (.lab .part (K.prod (((P.prod U).meet (Q.prod T)).set .none)) t ((U.meet T).set .none)))
    (m : Der Sg E (.eqLab L (.fix s (.pair f g)) x (P.prod U)))
    (m' : Der Sg E (.eqLab L x (.fix s (.pair f t)) (P.prod U)))
    (n : Der Sg E (.eqLab L (.fix s (.pair f g)) y (Q.prod T)))
    (n' : Der Sg E (.eqLab L y (.fix s (.pair f t)) (Q.prod T))) :
    Der Sg E (.eqLab L (.fix s (.pair f g)) (.fix s (.pair f t)) ((P.prod U).meet (Q.prod T))) :=
  (Cycles.shared seed cover a b c (m.transLab m') (n.transLab n')).equation

/-- A single step can make separate calls at the two old records. -/
theorem call_sites {v : RTm I Γ (.prod j (.prod d d)) (.lab d)}
    (typed : Der Sg E (.lab .part (K.prod ((P.set .none).prod (Q.set .none))) v ((P.meet Q).set .none))) :
    Reach Sg E K (split v) (P.meet Q) P Q (P.meet Q) :=
  .calls (.left (.left _ _)) (.right (.right _ _)) (fun _ _ _ h => h) rfl typed
end

open SSA.Std RecordBasis.Example RuleCorrespondence
local notation "I" => model ℕ
local notation "D" => Der (specs ℕ) (HeapTypicality.effects ℕ)
local notation "H" => Der (baseSpecs ℕ) (HeapTypicality.effects ℕ)

/-- Exactly the single-arrow premises and meet, without extra entry projections in the record. -/
theorem one_arrow (φ ψ : Fx) :
    let x := RTm.fst (Overlap.loop false)
    let y := RTm.fst (Overlap.loop true)
    let m := LTyR.arr Loc (RecordBasis.Example.cell 0) φ
    let n := LTyR.arr Loc (RecordBasis.Example.cell 1) ψ
    D (.eqLab Overlap.out x y m) ∧ D (.eqLab Overlap.out x y n) ∧ D (.eqLab Overlap.out x y (m.meet n)) ∧
      H (.eqLab Overlap.out x y (m.meet n)) :=
  ⟨(Overlap.side false φ).congFst, (Overlap.side true ψ).congFst, (Overlap.projected φ ψ).congFst,
    Overlap.one_cell φ ψ⟩

/-- At either color there are a returning run and a divergent run. -/
theorem same_input (i j : Bool) :
    let w := Heap.single 9 (.num (if j then 1 else 0))
    w ∈ (Overlap.record j .none).at () (.inl 6) ∧
      (model ℕ).M.ExitsTo ((Overlap.loop i).den () (.inl 6)) w (Nom.Res.mk ∅ (6, w)) ∧
      (model ℕ).M.Diverges ((Overlap.loop i).den () (.inl 6)) w :=
  ⟨Overlap.sample j _ _ _, Overlap.returns i _ _, Overlap.diverges i _ _⟩

theorem neither_method (i : Bool) (φ ψ : Fx) :
    let m := Overlap.record false φ
    let n := Overlap.record true ψ
    ¬ BaseRecordEquality.Covered m n ∧
      ¬ Reach (baseSpecs ℕ) (HeapTypicality.effects ℕ) Overlap.out (Overlap.step i) (m.meet n) m n (m.meet n) :=
  ⟨Overlap.no_cover φ ψ, Overlap.no_finite i φ ψ _ _ (.refl _ _)⟩

theorem cannot_open (φ ψ : Fx) (K : LTyR I [] (.prod Overlap.Key Overlap.State)) :
    ¬ H (.eqLab K (.fst (.snd (Overlap.step false))) (.fst (.snd (Overlap.step true)))
      (.arr Loc ((RecordBasis.Example.cell 0).or (RecordBasis.Example.cell 1)) (φ.both ψ))) := by
  intro d
  have h := Overlap.no_opening ((RecordBasis.Example.cell 0).or (RecordBasis.Example.cell 1))
    (φ.both ψ) (x := 6) ⟨Heap.single 9 (.num 0), .inl ⟨9, rfl⟩⟩
  exact h.2 (base_sound d).2.2

theorem mixed_tests (K : LTyR I [] Cells.Port) (X : LTyR I [] Cells.State) (a b c : Fx) :
    H (.eqLab Cells.exits Cells.loop Cells.shifted (Cells.first.meet Cells.second)) ∧
      ¬ Grades (baseSpecs ℕ) (HeapTypicality.effects ℕ) K Cells.body Cells.body Cells.mediator
        Cells.both X a b c :=
  ⟨Cells.with_heap, Cells.no_joint K X a b c⟩

end SSA.FeedbackMeet.Client
