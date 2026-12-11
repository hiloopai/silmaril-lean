module

public import Silmaril.Logic.Lem.Pattern.Linker.Declaration.Thms
public import Silmaril.Logic.Lem.Pattern.Linker.Keys.Declaration

/-! # Simultaneous destructuring by conservative Core definitions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Linker

open Core Elaboration

abbrev Projections (w : World) (l : Locals 0) :=
  (i : Fin l.length) → Body w.frag (scheme l i)

abbrev BinderGroups (l : Locals 0) := (i : Fin l.length) → Option (TupleShape.Key (l.get i).2)

/-- Preserve the actual key when switching to the de Bruijn context. -/
def binderKey (l : Locals 0) (i : Fin l.length) (g : TupleShape.Key (l.get i).2) :
    Shape.Scheme (scheme l i) :=
  ⟨g.val, g.property.1, g.property.2.trans (l.ctx_get i).symm⟩

structure Exports (s : Scope) {w : World} {l : Locals 0}
    (ts : Projections w l) (groups : BinderGroups l) (indices : List (Fin l.length)) where
  world : World
  extension : Extension w world
  keys : ∀ i ∈ indices, ∀ g ∈ groups i, world.inferred.lookup (key s l i) = some ⟨scheme l i, binderKey l i g⟩
  values : ∀ i ∈ indices, Export world.frame extension.types_eq (key s l i) (ts i) w.runtime

variable {w : World} {l : Locals 0}

/-- All right-hand sides are terms over the original fragment. Relocate them
along the extension as definitions are added, without resolving them again. -/
def installAll (s : Scope) (ts : Projections w l) (groups : BinderGroups l) (span : Surface.Span) :
    (indices : List (Fin l.length)) → Check (Exports s ts groups indices)
  | [] => .ok ⟨w, .id w, by simp, by simp⟩
  | i :: is => do
    let out ← installAll s ts groups span is
    let k := key s l i
    if fresh : out.world.lookup k = none then
      let f := Extension.add out.world k (scheme l i) ((ts i).map out.extension.hom) fresh ((groups i).map (binderKey l i))
      return ⟨_, out.extension.comp f, by
        rw [List.forall_mem_cons]
        exact ⟨fun g hg => by simp [World.extend, k, show groups i = some g from hg],
          fun j hj g hg => (f.inferred_lookup (out.values j hj).choose_spec.1).trans (out.keys j hj g hg)⟩, by
        rw [List.forall_mem_cons]
        exact ⟨export_new out.extension k (ts i), fun j hj => (out.values j hj).map f⟩⟩
    else reject span s!"duplicate pattern definition {repr k}"

variable {obs : @Observations w.types} (R : @Resolver w.types obs _ w.runtime 0)

structure Destructured (s : Scope) (src : Surface.Pattern) (rhs : Surface.Expr) (pub : Publication) where
  world : World
  extension : Extension w world
  premise : Premise w.frag []
  checked : Justified w s.visible premise
  semantics : Destructures R s src rhs pub world.frame premise
  grouped :
    letI := w.types
    letI := obs
    ∃ pat, R.resolve [] src premise.type = .ok pat ∧
    ∀ i : Fin (pat.val.scope []).length,
      ∃ g : Keys.BinderKey w s src rhs premise.type ((pat.val.scope []).get i),
        ∀ k ∈ g.group, world.inferred.lookup (key s (pat.val.scope []) i) =
          some ⟨scheme (pat.val.scope []) i, binderKey _ i k⟩

def pendingType (s : Scope) (x : String) : Option (Ty 0) :=
  match s.pending.lookup x with
  | some ⟨[], t⟩ => some t
  | _ => none

def destructure (s : Scope) (src : Surface.Pattern) (rhs : Surface.Expr) (pub : Publication)
    (go : Recur w s.visible []) : Check (Destructured R s src rhs pub) :=
  letI := w.types
  (checkRowShape src rhs).bind fun _ =>
  (TupleArity.check src.span (TupleArity.ofPattern src)).bind fun arities =>
  match recur go [] rhs (domainWith? R (constructorDomain? R s.visible []) (pendingType s) src) with
  | .error e => .error e
  | .ok ⟨⟨a, u⟩, hu⟩ =>
    match h : R.resolve [] src a with
    | .error e => .error e
    | .ok ⟨p, hp⟩ =>
      if ok : pub = publication p then
        if cov : total? p = true then
          (Keys.checkBindings R s src rhs a (p.scope [])).bind fun grouped => do
            let total := total_sound p cov
            let out ← installAll s (project p u) (fun i => (grouped i).group) src.span (List.finRange (p.scope []).length)
            let bindings := binds_of_projections total (fun i => out.values i (List.mem_finRange i))
            return ⟨out.world, out.extension, _, hu,
              ⟨out.extension.types_eq, a, p, hp, u, h, arities.down, total, ok, rfl, bindings⟩,
              ⟨⟨p, hp⟩, h, fun i => ⟨grouped i, out.keys i (List.mem_finRange i)⟩⟩⟩
        else reject src.span "pattern coverage unproved"
      else reject src.span "publication disagrees with typed pattern binders"

end Silmaril.Logic.Lem.Pattern.Linker
