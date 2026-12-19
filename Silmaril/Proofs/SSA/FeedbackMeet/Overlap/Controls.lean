module

public import Silmaril.SSA.FeedbackMeet.Overlap.Defs
public import Silmaril.SSA.RuleCorrespondence.HeapRules
import Silmaril.Proofs.SSA.FeedbackMeet.Overlap.Types
import Silmaril.Proofs.SSA.FeedbackMeet.Overlap.Exits
import Silmaril.Proofs.SSA.FeedbackMeet.Overlap.Runs
import Silmaril.SSA.FeedbackMeet.Cycles.Thms
import Silmaril.SSA.FeedbackMeet.Limits.Thms
import Silmaril.SSA.FeedbackMeet.Thms
import Silmaril.SSA.HandlerChains.Thms
import Silmaril.SSA.RecordBasis.Example.Thms
import Silmaril.SSA.RuleCorrespondence.Heap

/-! # Why neither open congruence nor finite propagation suffices

Neel Krishnaswami wrote the *ssa-v2* calculus and proposed binary label meet.
Independent Silmaril proofs. See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/feedback-meet.md`.
-/

public section
namespace SSA.FeedbackMeet.Overlap.Proofs

open Ref SSA.Std HeapTypicality RecordBasis.Example Cycles
local notation "I" => model ℕ
local notation "D" => Der (specs ℕ) (effects ℕ)
local notation "A₀" => (RecordBasis.Example.cell 0)
local notation "KeyR" => (fun (A : Assn I [Loc]) => LTyR.arr Loc A Fx.none)
open Nom SepAlg RuleCorrespondence

theorem no_finite (i : Bool) (φ ψ : Fx) (K : LTyR I [] Key) (B : LTyR I [] State)
    {r : RTm I [] (.prod Key State) (.lab State)}
    (e : AgreeLab (step i) r (record false φ)) :
    ¬ Reach (baseSpecs ℕ) (effects ℕ) K r B (record false φ) (record true ψ)
      ((record false φ).meet (record true ψ)) := by
  obtain ⟨p, q, f, g, w, hp, hq, a, b, hp', hq'⟩ :=
    Limits.conflict (cells_reduced Nat.zero_ne_one) (δ := ((), 6))
      ⟨Heap.single 9 (.num 0), .inl ⟨9, rfl⟩⟩
  have eq := e () (.inl 6) p hp f w a
  have typed := ValidLab.typ (base_sound (HandlerChains.extend (baseSpecs ℕ)
    (Cycles.tying (splitType i A₀))))
  have safe := (typed () (.inl 6) p hp f w a).1
  have jumpBack := ((Machine.out_eq_iff.mp eq).2 safe).1 (Res.mk ∅ (.inr (.inl 6), w))
  exact Limits.stationary (M := record false φ) (V := record true ψ) (γ := ()) (x := .inl 6)
    base_sound hp hq a b hp' hq' (jumpBack.mp (back i 6 w))

theorem no_cover (φ ψ : Fx) :
    ¬ BaseRecordEquality.Covered (record false φ) (record true ψ) := by
  intro h
  exact no_finite false φ ψ out _ (.refl _ _)
    (.cover (.left (.left _ _)) (.right (.right _ _)) h)

private theorem different {a b : (model ℕ).lab (.prod Key State)}
    {w : Heap ℕ} (e : (model ℕ).M.out (Tree.ret a) w = (model ℕ).M.out (Tree.ret b) w) : a = b := by
  rw [Machine.out_ret, Machine.out_ret] at e
  have val := Option.some.inj (Set.singleton_injective (Option.some.inj e))
  exact (Prod.mk.inj (Res.eq_of_mk_eq_mk_empty val).1).1

theorem rounds_differ (i : Bool) (φ : Fx) :
    ¬ AgreeLab (step false) (step true) (record i φ) := by
  intro h
  cases i
  · have eq := h () (.inr (.inl 6)) emp trivial emp emp (join_emp emp)
    have a : (step false).den () (.inr (.inl 6)) = Tree.ret (.inl 6) := Tree.ret_bind _ _
    have b : (step true).den () (.inr (.inl 6)) = Tree.ret (.inr (.inr (.inr 6))) := Tree.ret_bind _ _
    rw [a, b] at eq
    cases different eq
  · have eq := h () (.inr (.inr 6)) emp trivial emp emp (join_emp emp)
    have a : (step false).den () (.inr (.inr 6)) = Tree.ret (.inr (.inr (.inl 6))) := Tree.ret_bind _ _
    have b : (step true).den () (.inr (.inr 6)) = Tree.ret (.inl 6) := Tree.ret_bind _ _
    rw [a, b] at eq
    cases different eq

theorem no_opening (P : Assn I [Loc]) (φ : Fx) {x : ℕ} (ok : (P.sat ((), x)).Nonempty) :
    D (.eqLab out (.fst (.snd (loop false))) (.fst (.snd (loop true))) (.arr Loc P φ)) ∧
      ¬ AgreeLab (.fst (.snd (step false))) (.fst (.snd (step true))) (.arr Loc P φ) := by
  have sub : SubD out (KeyR P) := .arr (fun _ _ _ => trivial) (Fx.le_refl _)
  refine ⟨(frontier.congFst.subEq sub).effEqLab rfl rfl, ?_⟩
  intro h
  obtain ⟨w, hw⟩ := ok
  have e := h () x w hw emp w (join_emp w)
  change (model ℕ).M.out ((step false).den () (.inr (.inl x))) w =
    (model ℕ).M.out ((step true).den () (.inr (.inl x))) w at e
  have a : (step false).den () (.inr (.inl x)) = Tree.ret (.inl x) := Tree.ret_bind _ _
  have b : (step true).den () (.inr (.inl x)) = Tree.ret (.inr (.inr (.inr x))) := Tree.ret_bind _ _
  rw [a, b] at e
  cases different e

end SSA.FeedbackMeet.Overlap.Proofs
