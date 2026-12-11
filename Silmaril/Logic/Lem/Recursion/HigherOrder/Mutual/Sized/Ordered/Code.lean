module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered.Defs

/-! # Place each typed RHS in its matching telescope and reclose the member -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered
open Core
open Pattern.Linker (Telescope Profile)
open Clauses (inputs arrow)
open Elaboration (World Scope)
open Numeric.Class (Note)

variable {k : Nat} {qualified : Bool} {h : Header k qualified} {w : World} {notes : List Note} {s : Scope}
    {P : Profile} {bs : List Source.Binding}

namespace Matrix
variable (m : Matrix (h := h) w notes s P bs) (V : Hom Numeric.Vector.fragment w.frag)
    (v : h.Index) (i : Fin k) (j : Fin (m.layout.rows i).length)

abbrev site := (m.arms v i).sites ((m.layout.result i).erase v.val) j
abbrev locals := (m.rhs i j).binders ++ h.initial i

theorem placement :
    (⟨_, Numeric.Source.ctx (m.locals i j) v.val⟩ : Telescope h.params.types.length) =
      ⟨_, (m.site v i j).ctx⟩ :=
  ((telescope v.val (m.locals i j)).symm.trans
    (congrArg (fun l : Pattern.Locals _ => (⟨_, l.ctx⟩ : Telescope _)) (m.scope v i j).symm)).trans
      (Pattern.Linker.scope _).property.types

theorem names : (m.site v i j).locals = (m.locals i j).map Prod.fst := by
  unfold site Pattern.Source.Arms.sites Pattern.Source.atScope
  rw [m.scope]; simp [specialize, List.map_map, Function.comp_def]

def emitted : (m.site v i j).Code w.frag :=
  Clauses.Body.transport (m.placement v i j) ((m.rhs i j).checked.term.lower w.data V v.val v.property)

/-- Transport changes only the telescope. Recover the precise lowered
term, including which symbols it uses at this assignment. -/
theorem original_code :
    Clauses.Body.transport (m.placement v i j).symm (m.emitted V v i j) =
      (m.rhs i j).checked.term.lower w.data V v.val v.property := by
  simp only [emitted, Clauses.Body.transport, cast_cast, cast_eq]

def compile : Term w.frag (Numeric.Source.ctx (h.initial i) v.val) ((h.plain i).scheme.body.erase v.val) :=
  letI := w.types
  Clauses.Body.compile (telescope v.val (h.initial i)) (arrow (m.layout.args v) i)
    ⟨w.lists, m.lists⟩ (m.arms v i) (m.emitted V v i)

end Matrix

variable (h w notes s P)

abbrev format : Format h w where
  Input := List Source.Binding
  Checked := Matrix (h := h) w notes s P
  emit := Matrix.compile

abbrev Group := Origin h w notes s (format h w notes s P)

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered
