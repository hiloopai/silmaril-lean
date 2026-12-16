module

public import Silmaril.SSA.SSAOrdinary.Examples.Defs
meta import Silmaril.SSA.SSAOrdinary.Examples.Defs

/-! Concrete checks of the comparisons with flat and strict SSA. -/

public section

namespace SSA.Ord.OrdinaryExamples.Proofs

open Flow Paper
open Example (sig)

theorem unused_permissions (b : Lab wide.N) :
    wide.flow.Reach (some b) ∧ ¬ exits.exactIface.flow.Reach (some b) := by
  constructor
  · refine ⟨_, Path.snoc (.nil _) ?_⟩
    obtain ⟨A, i⟩ := b
    cases i with
    | z => exact ⟨.z, rfl⟩
    | s i =>
      cases i with
      | z => exact ⟨.s .z, rfl⟩
      | s i => exact nomatch i
  · rintro ⟨_, h⟩
    cases h with
    | snoc _ he =>
      obtain ⟨i, ⟨e, hi⟩, hy⟩ := (exits.exact_jump _ (.blk b.2)).mp he
      cases b
      cases e
      subst i
      cases hy

theorem case_overlap :
    ∃ s t, Collect sig [] testCase empty s ∧ Collect sig [] testCase empty t ∧
      s ≠ t ∧ Rgn.Eqv s t := by
  let arm : Rgn sig [.unit, .sum .unit .unit] [.unit] := .br .z (.var .z)
  obtain ⟨b, h⟩ := compiles_exists arm
  have l : Collect sig [] testCase empty (.wh [] testCase empty) := .term ⟨rfl, rfl, rfl⟩
  have r := Collect.case_ (N := []) (W := empty) (.var (ε := .pure) .z) h h
  refine ⟨_, _, l, r, ?_, l.eqv.trans r.eqv.symm⟩
  intro he
  cases he

theorem computed_idoms :
    Example.iface.checkDominance = true ∧ Example.iface.findIdom Example.loop = some none ∧
      Example.iface.findIdom Example.body = some (some Example.loop) := by
  exact ⟨by decide +kernel, rfl, rfl⟩

theorem no_full_idoms :
    (∃ D, exits.exactIface.Derives (fun _ => True) D) ∧
    ¬ ∃ T : Lab wide.N → wide.Node,
      Rooted T ∧ ∀ b, exits.exactIface.flow.IsIdom (T b) b := by
  constructor
  · have hw : wide.checkDominance = true := by decide +kernel
    obtain ⟨D, hd⟩ := (Iface.checkDominance_iff.mp hw).2
    exact ⟨D, hd.exact exits⟩
  · rintro ⟨T, ht, hi⟩
    let x : Lab wide.N := ⟨.unit, .z⟩
    let y : Lab wide.N := ⟨.unit, .s .z⟩
    have hxy : x ≠ y := by intro e; dsimp [x, y] at e; cases e
    have hp (b : Lab wide.N) : T b ≠ none := by
      obtain ⟨a, ha⟩ : ∃ a : Lab wide.N, a ≠ b := by
        by_cases h : b = x
        · exact ⟨y, h ▸ hxy.symm⟩
        · exact ⟨x, Ne.symm h⟩
      have hs : exits.exactIface.flow.SDom (some a) (some b) :=
        ⟨fun l hl => ((unused_permissions b).2 ⟨l, hl⟩).elim, fun e => ha (Option.some.inj e)⟩
      intro he
      have hd := (hi b).2 _ hs
      rw [he] at hd
      exact Option.some_ne_none _ (List.mem_singleton.mp (hd _ (.nil _)))
    have main_only (n : wide.Node) (h : Anc T none n) : n = none := by
      induction h with
      | refl => rfl
      | step _ ih => exact (hp _ ih).elim
    exact Option.some_ne_none x (main_only _ (ht x))

-- Exercise the compiled public wrapper from a module that cannot see
-- the internal collector. The kernel theorem above covers both outputs.
private def childCount (keepCases : Bool) : Option Nat :=
  let result := collect (N := []) testCase ⟨rfl, rfl, rfl⟩ empty keepCases
  match result.1 with
  | .wh N _ _ => some N.length
  | _ => none

#guard childCount true == some 0
#guard childCount false == some 2
#guard (match Paper.strict unitJump with | .let_ .unit _ => true | _ => false)

end SSA.Ord.OrdinaryExamples.Proofs
