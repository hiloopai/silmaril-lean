module

public import Silmaril.Cerberus.Bmc.InitializedBlocking.Defs
import Silmaril.Cerberus.Bmc.InitializedCandidate.Thms
import Silmaril.Cerberus.Bmc.GenericExtraction.Thms
import Silmaril.Cerberus.Bmc.Cat.Thms
import Silmaril.Cerberus.Bmc.WitnessSmt.Thms

@[expose] public section

namespace Silmaril.Proofs.Cerberus.Bmc.InitializedBlocking

open Silmaril.Cerberus Core Silmaril.Logic.Smt
open Bmc Bmc.Preexec Bmc.PreexecCat Bmc.CoreVariadic Bmc.InitializedPointers Bmc.InitializedThreads Bmc.InitializedBlocking

variable {σ : Type} {M : MemoryModel} {a : Type} {param : ScalarParamInit.Parameter}
  {input : ScalarParamInit.ScalarInputs param} {keys : CoreDirectData.InputKeys} {e : E M a}
  {p : InitializedCandidate.Profile σ param input keys e} {env : Snapshot} {t : TargetInt}

private theorem eval_and {Γ : List (String × Ty)} {ρ : Model} {a b : Term} {x y : Bool}
    (ha : a.eval Γ ρ = some (.bool x)) (hb : b.eval Γ ρ = some (.bool y)) :
    (FiniteGuarded.and a b).eval Γ ρ = some (.bool (x && y)) := by
  simp [FiniteGuarded.and, Term.eval, Args.eval, Op.apply, bools, ha, hb]

private theorem eval_neg {Γ : List (String × Ty)} {ρ : Model} {a : Term} {b : Bool}
    (ha : a.eval Γ ρ = some (.bool b)) : (CatSmt.neg a).eval Γ ρ = some (.bool !b) := by
  simp [CatSmt.neg, Term.eval, Args.eval, Op.apply, ha]

private theorem eval_all {α : Type} {Γ : List (String × Ty)} {ρ : Model} (xs : List α)
    {f : α → Term} {g : α → Bool} (h : ∀ x, (f x).eval Γ ρ = some (.bool (g x))) :
    (CatSmt.allTerms (xs.map f)).eval Γ ρ = some (.bool (xs.all g)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact eval_and (h x) ih

private theorem pairs_iff_subset (pre : Preexecution σ) (hu : idsUnique pre) (v : σ)
    (x : WitnessSmt.Fixed (ids pre).length) (old next : WitnessSmt.Choices (ids pre).length) (display : Bool)
    (r : Cat.BaseRel) :
    (∀ q ∈ pairs pre v x old display r, ((candidate x next).envForRC11 pre v display).baseRel r q.1 q.2 = true) ↔
      GenericExtraction.blockingRelation pre v (candidate x old) display r ⊆
        GenericExtraction.blockingRelation pre v (candidate x next) display r := by
  let η (w : WitnessSmt.Choices (ids pre).length) :=
    GenericExtraction.blockingEnv (candidate x w) display ((candidate x w).envForRC11 pre v display)
  have menus (a b : Vertex pre) (h : (a, b) ∈ pairs pre v x old display r) :=
    (Cat.Env.observe_iff (η old) ((η old).baseRel r) a b).mp h
  constructor
  · intro hp q hq
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hq
    have hh := menus a b hab
    apply (GenericExtraction.mem_projectEdges_iff pre hu _ a b).mpr
    exact (Cat.Env.observe_iff (η next) ((η next).baseRel r) a b).mpr ⟨hh.1, hh.2.1, hp (a,b) hab⟩
  · intro hs ⟨a, b⟩ hab
    have hm := hs ((GenericExtraction.mem_projectEdges_iff pre hu _ a b).mpr hab)
    exact ((Cat.Env.observe_iff (η next) ((η next).baseRel r) a b).mp
      ((GenericExtraction.mem_projectEdges_iff pre hu _ a b).mp hm)).2.2

theorem eval_clause {ρ : Model} (c : Projection p env t) (flags : Flags p) (v : σ)
    (loc : Cat.Matrix (ids p.metadata.preexec).length)
    (old next : WitnessSmt.Choices (ids p.metadata.preexec).length) (display : Bool)
    (h : WitnessSmt.Represents ρ next) :
    let x := p.fixed v (observations c flags) loc
    let pre := p.metadata.preexec
    let retained := Retains (GenericExtraction.footprint pre v (candidate x old) display)
      (GenericExtraction.footprint pre v (candidate x next) display)
    ∃ b, (clause c flags v loc old display).eval (ScalarRfScript.declarations (ids pre).length) ρ = some (.bool b) ∧
      (b = false ↔ retained) := by
  let x := p.fixed v (observations c flags) loc
  let pre := p.metadata.preexec
  let rfs := pairs pre v x old display .rf
  let cos := pairs pre v x old display .co
  let rf := fun q : Vertex pre × Vertex pre => (x.witness next).rf q.1 q.2
  let co := fun q : Vertex pre × Vertex pre => (x.witness next).co q.1 q.2
  let Δ := ScalarRfScript.valueDecls (ids pre).length
  have hf := eval_all rfs (f := fun q => WitnessSmt.rawRf x q.1 q.2) (g := rf)
    (fun q => (WitnessSmt.eval_rawRfCo x h Δ q.1 q.2).1)
  have hc := eval_all cos (f := fun q => WitnessSmt.rawCo x q.1 q.2) (g := co)
    (fun q => (WitnessSmt.eval_rawRfCo x h Δ q.1 q.2).2)
  refine ⟨!(rfs.all rf && cos.all co), eval_neg (eval_and hf hc), ?_⟩
  have hn : ∀ b : Bool, (!b) = false ↔ b = true := by decide
  simp only [hn, Bool.and_eq_true, List.all_eq_true, Retains]
  let f (w : WitnessSmt.Choices (ids pre).length) := GenericExtraction.footprint pre v (candidate x w) display
  have hr : (∀ q ∈ rfs, rf q = true) ↔ (f old).rfTrue ⊆ (f next).rfTrue :=
    pairs_iff_subset pre p.carrier.2.2 v x old next display .rf
  have hco : (∀ q ∈ cos, co q = true) ↔ (f old).coTrue ⊆ (f next).coTrue :=
    pairs_iff_subset pre p.carrier.2.2 v x old next display .co
  exact ⟨fun h => ⟨fun _ hmem => hmem, hr.mp h.1, hco.mp h.2⟩, fun h => ⟨hr.mpr h.2.1, hco.mpr h.2.2⟩⟩

theorem emitted_self (c : Projection p env t) (flags : Flags p) (v : σ) (s : Script)
    (hs : script c v flags = some s) (ρ : Model) (hm : s.Holds ρ) (display : Bool) :
    ∃ (hr : @WitnessSmt.InRange (ids p.metadata.preexec).length ρ) (term : Term),
      decodeClause c flags v ρ hr display = some term ∧
        term.eval (ScalarRfScript.declarations (ids p.metadata.preexec).length) ρ = some (.bool false) := by
  obtain ⟨loc, hl, hr, _, hrep, _, _⟩ := p.extract_decoded v (observations c flags) s hs ρ hm display
  obtain ⟨b, he, hf⟩ := eval_clause c flags v loc _ _ display hrep
  rw [hf.mpr ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩] at he
  exact ⟨hr, _, by simp [decodeClause, hl], he⟩

end Silmaril.Proofs.Cerberus.Bmc.InitializedBlocking
