module

public import Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Default

/-! # Staging dictionary insertion across all admitted size assignments -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Adapter.Constrained
open Classes (Requirement Goal Evidence Bindings)
open Elaboration (Check reject)

variable {s : Source.Signature} {F : Core.Fragment} {ls : Source.Locals s}

abbrev Needs (s : Source.Signature) := List (Requirement s.params.types.length)

def slot (p : Requirement s.params.types.length) : String × s.params.Ty :=
  (Classes.Adapter.dictionaryName p, Ty.ofCore .param p.goal.dict)

def locals (ls : Source.Locals s) : Needs s → Source.Locals s
  | [] => ls
  | p :: ps => locals (slot p :: ls) ps

/-- The first declared constraint is the outermost lambda. -/
def abstract (ls : Source.Locals s) (a : s.params.Ty) :
    (ps : Needs s) → Expr F s.scheme.ranges (Source.ctx (locals ls ps)) a →
    Expr F s.scheme.ranges (Source.ctx ls) (arrows ps a)
  | [], t => t
  | p :: ps, t => .lam (abstract (slot p :: ls) a ps t)

/-- A value of each class dictionary, in source order. -/
abbrev Arguments {T : Core.TypeModel} {n} (δ : Core.TyEnv n) (ps : List (Requirement n)) :=
  Core.Env δ (fun i => (ps.get i).goal.dict)

/-- Extend a lexical environment with the dictionaries, outermost first. -/
def supply {T : Core.TypeModel} (ν : Assignment s.params.sizes.length) (δ : Core.TyEnv s.params.types.length)
    (ls : Source.Locals s) (ρ : Core.Env δ (Source.ctx ls ν)) : (ps : Needs s) →
    Arguments (T := T) δ ps → Core.Env δ (Source.ctx (locals ls ps) ν)
  | [], _ => ρ
  | p :: ps, ds =>
    let x := (erase_rigid p.goal.dict ν).symm ▸ (show Core.Val δ p.goal.dict from ds 0)
    supply ν δ (slot p :: ls) (ρ.push x) ps (fun i => ds i.succ)

/-- Non-type predicates occupy positions in the dictionary prefix
but cannot satisfy an ordinary class requirement. -/
structure Slots (s : Source.Signature) where
  order : List (Option (Requirement s.params.types.length))

instance : Coe (Needs s) (Slots s) := ⟨fun ps => ⟨ps.map some⟩⟩

/-- Index from the outside, so user binders cannot replace a dictionary.
The lookup compares complete constraints, including the canonical class. -/
def position (ps : Slots s) (ls : Source.Locals s) (p : Requirement s.params.types.length) :
    Option {i : Fin ls.length // ls.get i = slot p} := do
  let j ← ps.order.finIdxOf? (some p)
  guard (ps.order.length ≤ ls.length)
  let v := ls.length - (j.val + 1)
  if lt : v < ls.length then
    let i : Fin ls.length := ⟨v, lt⟩
    if ok : ls.get i = slot p then some ⟨i, ok⟩ else none
  else none

def bindings (ps : Slots s) (ls : Source.Locals s) (ν : Assignment s.params.sizes.length) :
    Bindings (Source.ctx ls ν) := fun p =>
  (position ps ls p).map fun ⟨i, h⟩ =>
    ⟨i, by rw [Source.ctx_get, h]; exact erase_rigid _ ν⟩

theorem available (ps : Slots s) (ls : Source.Locals s) (ν : Assignment s.params.sizes.length)
    (p : Requirement s.params.types.length) :
    ((bindings ps ls ν).env (F := F) p).isSome = (position ps ls p).isSome := by
  simp [Bindings.env, bindings]

variable {m : Nat}

def prepare (ps : Slots s) (ls : Source.Locals s) (rs : List (Classes.Entry F))
    (sample : Assignment s.params.sizes.length) (span : Surface.Span) (fuel : Nat)
    (p : Requirement m) (τ : Fin m → s.params.Ty) :
    Check (∀ ν, Satisfies s.scheme.ranges ν →
      Dictionary rs (bindings ps ls ν) (p.at fun i => (τ i).erase ν)) :=
  let a := τ p.param
  let g := p.at fun i => (τ i).erase sample
  if stable : Solver.compatible s.scheme.ranges a (Ty.ofCore .param g.arg) then do
    unless Classes.Grouping.clear g.arg do reject span "numeric body needs the source tuple grouping"
    match h : Classes.resolve rs fuel g with
    | .missing => reject span "no instance for numeric body"
    | .exhausted => reject span "class search exhausted in numeric body"
    | .found e =>
      if ready : ∀ r ∈ e.requirements, (position ps ls r).isSome then
        .ok fun ν ok =>
          have same : (p.at fun i => (τ i).erase ν) = g :=
            congrArg (Goal.mk p.cls) ((Solver.compatible_sound stable ν ok).trans (erase_rigid _ ν))
          let u : Dictionary rs (bindings ps ls ν) g :=
            ⟨e, Classes.resolve_selected h, fun r hr => Option.isSome_map.trans (ready r hr)⟩
          same.symm ▸ u
      else reject span "missing dictionary in numeric signature"
  else do
    let build ← varying rs p.cls span a
    return fun ν _ => build ν _ (bindings ps ls ν)

end Silmaril.Logic.Lem.Numeric.Adapter.Constrained
