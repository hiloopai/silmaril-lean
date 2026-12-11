module

public import Silmaril.Logic.Lem.Reconstruction.Language.Sized.History

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Sized.Proofs
open Core Elaboration
open Numeric (Assignment Satisfies)

variable {g : Store} {ns : Namespace} {kind : Surface.ClaimKind} {e : Surface.Expr}
  {w : World} {src : Surface.ExprNode} {m : Shallow.Sized.Matrix ns src}

theorem exact_iff (x : Call g m) (ν : Assignment m.params.sizes.length) :
    Satisfies x.constraints ν ↔ x.Possible ν := by
  rw [Call.constraints, Numeric.satisfies_subst]
  constructor
  · intro h
    exact ⟨_, _, h, x.inst.agrees ν (Shallow.Sized.unrestricted ν) _ (.head _)⟩
  · rintro ⟨μ, τ, h, eq⟩
    rw [← (x.inst.unique ν (Shallow.Sized.unrestricted ν) μ τ eq).1]
    exact h

theorem admits (s : Schema g ns kind e) :
    ∃ calls : List (Call g s.closure), ∀ ν, Satisfies s.ranges ν ↔ ∀ x ∈ calls, x.Possible ν := by
  obtain ⟨xs, eq⟩ := s.justified
  refine ⟨xs, fun ν => ?_⟩
  rw [eq]
  constructor
  · exact fun h x mem => (exact_iff x ν).mp (fun c hc => h c (List.mem_flatMap.mpr ⟨x, mem, hc⟩))
  · intro h c hc
    obtain ⟨x, mem, hd⟩ := List.mem_flatMap.mp hc
    exact (exact_iff x ν).mpr (h x mem) c hd

variable {t : Surface.Target} {ss : Sources} {b : Shallow.Sized.History.Linked t ss}
    {key : Key} {s : Schema g ns kind e} {i : Extension w b.world}
    {ground : s.Index → Sentence w.frag} {q : Shallow.Sized.History.Goal b.world}

theorem sentences (h : Matches b g s key i ground q) :
    q.sentences b = Set.range (fun ν => (ground ν).map i.hom) := by
  cases h with
  | family q _ _ eq =>
    apply Set.ext; intro v
    constructor
    · rintro ⟨ν, rfl⟩
      let a : (Schema.ofFamily g q).Index := ⟨ν, Shallow.Sized.unrestricted ν⟩
      exact ⟨a, congrArg (Sentence.map i.hom) (eq a)⟩
    · rintro ⟨ν, rfl⟩
      exact ⟨ν.val, congrArg (Sentence.map i.hom) (eq ν).symm⟩
  | conditional _ _ _ _ _ eq =>
    exact congrArg Set.range (funext fun ν => congrArg (Sentence.map i.hom) (eq ν).symm)

end Silmaril.Logic.Lem.Reconstruction.Language.Sized.Proofs
