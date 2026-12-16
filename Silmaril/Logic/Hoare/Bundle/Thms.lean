module

public import Silmaril.Logic.Hoare.Bundle.Defs
public import Silmaril.Logic.Hoare.Implementation.Thms

/-! # Selection, resolution and transport of keyed judgments -/

public section

namespace Silmaril.Logic.Hoare.Bundle

open Typed Transport Implementation Fragment CategoryTheory

variable {J K : Type*} {S T : System} {entries : K → Sentence S}

/-- A selector may alias entries or hide some of them. -/
theorem Valid.rekey (h : Valid entries) (pick : J → K) : Valid (entries ∘ pick) :=
  ⟨fun j => h.get (pick j)⟩

theorem Valid.map (h : Valid entries) (f : S ⟶ T) :
    Valid (fun k => (entries k).map f) :=
  ⟨fun k => (h.get k).map f⟩

/-- In particular, selection-defined logic reflects validity via `lowering_exact`. -/
theorem map_iff {f : S ⟶ T} (hf : Exact f) :
    Valid (fun k => (entries k).map f) ↔ Valid entries :=
  ⟨fun h => ⟨fun k => (hf.valid_iff _).mp (h.get k)⟩, fun h => h.map f⟩

variable {A B C D : Type*}

/-- Providers may accept more inputs and promise stronger postconditions
than their callers require. Check both entailments before resolving keys. -/
theorem Valid.conseq {L : HoareLogic (Program.plain C)} [PostMono L] [WP L]
    {code : K → C} {p p' : K → L.Pre ()} {q q' : K → L.Post () ()}
    (h : Valid (calls L code p q)) (inputs : ∀ k, p' k ≤ p k) (outputs : ∀ k, q k ≤ q' k) :
    Valid (calls L code p' q') :=
  ⟨fun k => TotalCorrectness.conseq (h.get k) (inputs k) (outputs k)⟩

theorem function_total_iff (f : A → B) (p : Set A) (q : A → B → Prop) :
    Plain.TotalCorrectness (functions A B).logic p f q ↔ ∀ a ∈ p, q a (f a) :=
  Execution.total_iff.trans (by simp [functions, Execution.plain, Behavior.total])

variable (M : Execution (Program.plain C)) (pick : D → Option C)

/-- Nonempty admission matters. An empty precondition cannot force resolution. -/
theorem lookup_total_iff (d : D) (p : Set (M.Input ())) (hp : p.Nonempty)
    (q : M.Input () → M.Exit () () → Prop) :
    Plain.TotalCorrectness ((Selection.plain pick).logic (optional M).logic) p d q ↔
      ∃ c, pick d = some c ∧ Plain.TotalCorrectness M.logic p c q := by
  change Plain.TotalCorrectness (optional M).logic p (pick d) q ↔ _
  cases pick d <;> simp [Plain.TotalCorrectness, Execution.total_iff, optional,
    Execution.plain, Behavior.total, Set.nonempty_def.mp hp]

/-- Link a requested interface to verified providers. Resolution must identify
the actual body and the required contract must hold at the selected key. -/
theorem Valid.resolve {code : K → C} {pre : K → Set (M.Input ())}
    {post : K → M.Input () → M.Exit () () → Prop}
    (h : Valid (calls M.logic code pre post)) (required : J → D) (provider : J → K)
    (resolves : ∀ j, pick (required j) = some (code (provider j))) :
    Valid (calls ((Selection.plain pick).logic (optional M).logic)
      required (pre ∘ provider) (post ∘ provider)) := by
  refine ⟨fun j => ?_⟩
  change Plain.TotalCorrectness (optional M).logic _ (pick (required j)) _
  rw [resolves]; exact h.get (provider j)

/-- Independently interpreted linked code needs a simulation at every exposed
key and a proof that decoding respects the desired endpoint frame. -/
theorem Valid.framed {N : Execution (Program.plain D)} {src : K → C} {dst : K → D}
    {pre : K → Set (M.Input ())} {post frame : K → M.Input () → M.Exit () () → Prop}
    {saved : K → N.Input () → N.Exit () () → Prop}
    (h : Valid (calls M.logic src pre (fun k a b => post k a b ∧ frame k a b)))
    (R : K → Function.Representation (M.Input ()) (M.Exit () ()) (N.Input ()) (N.Exit () ()))
    (sim : ∀ k, Simulation (R k) (M.run (src k)) (N.run (dst k)))
    (preserves : ∀ k, PreservesFrame (R k) (frame k) (saved k)) :
    Valid (calls N.logic dst (fun k => {x | (R k).lowerPre (· ∈ pre k) x})
      (fun k x y => (R k).lowerPost (· ∈ pre k) (post k) x y ∧ saved k x y)) :=
  ⟨fun k => (sim k).framedTotal (preserves k) (h.get k)⟩

universe u

/-- For an evaluator that literally carries a frame, both normal and
rejecting returns preserve it. No locality claim about other evaluators follows. -/
theorem carry_total_iff {Y F : Type u} (s : A → Behavior Y) (x : A × F) (q : Y → Prop) :
    (carry s x).total (fun y => q y.1 ∧ y.2 = x.2) ↔ (s x.1).total q := by
  simp [carry, Behavior.total, Behavior.all_bind]

end Silmaril.Logic.Hoare.Bundle
