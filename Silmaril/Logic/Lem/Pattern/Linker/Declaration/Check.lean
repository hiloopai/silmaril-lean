module

public import Silmaril.Logic.Lem.Pattern.Linker.Declaration.Thms
public import Silmaril.Logic.Lem.Pattern.Linker.Keys.Declaration

/-! # Simultaneous destructuring by conservative Core definitions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Linker

open Core Elaboration

abbrev Projections (w : World) (l : Locals 0) :=
  (i : Fin l.length) → Body w.frag (scheme l i)

structure Exports (s : Scope) {w : World} {l : Locals 0}
    (ts : Projections w l) (indices : List (Fin l.length)) where
  world : World
  extension : Extension w world
  values : ∀ i ∈ indices, Export world.frame extension.types_eq (key s l i) (ts i) w.runtime

variable {w : World} {l : Locals 0}

/-- All right-hand sides are terms over the original fragment. Relocate them
along the extension as definitions are added, without resolving them again. -/
def installAll (s : Scope) (ts : Projections w l) (span : Surface.Span) :
    (indices : List (Fin l.length)) → Check (Exports s ts indices)
  | [] => .ok ⟨w, .id w, by simp⟩
  | i :: is => do
    let out ← installAll s ts span is
    let k := key s l i
    if fresh : out.world.lookup k = none then
      let f := Extension.add out.world k (scheme l i) ((ts i).map out.extension.hom) fresh
      return ⟨_, out.extension.comp f, by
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
    ∀ i : Fin (pat.val.scope []).length, Keys.Supported w s src rhs premise.type ((pat.val.scope []).get i)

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
            let out ← installAll s (project p u) src.span (List.finRange (p.scope []).length)
            let bindings := binds_of_projections total (fun i => out.values i (List.mem_finRange i))
            return ⟨out.world, out.extension, _, hu,
              ⟨out.extension.types_eq, a, p, hp, u, h, arities.down, total, ok, rfl, bindings⟩,
              ⟨⟨p, hp⟩, h, grouped.down⟩⟩
        else reject src.span "pattern coverage unproved"
      else reject src.span "publication disagrees with typed pattern binders"

end Silmaril.Logic.Lem.Pattern.Linker
