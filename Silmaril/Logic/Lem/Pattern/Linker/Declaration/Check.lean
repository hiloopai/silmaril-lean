module

public import Silmaril.Logic.Lem.Pattern.Linker.Declaration.Thms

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

variable {I : TypeModel} {O : @Observations I} {F : Fragment} {M : @Model I F}

/-- The only premise is the original annotated RHS, in the preceding scope.
All and only the typed binders are advertised, and each denotes its matched value. -/
def Destructures (R : Resolver M 0) (s : Scope) (src : Surface.Pattern) (rhs : Surface.Expr)
    (pub : Publication) (v : Frame) (prem : Premise F []) : Prop :=
  ∃ hd : v.types = I, ∃ (a : Ty 0) (p : Pat M a) (hp : p.Linear) (u : Closed F a),
    R.resolve [] src a = .ok ⟨p, hp⟩ ∧ Total p ∧ pub = publication p ∧
      prem = child (ps := []) [] rhs u ∧ Binds v hd s p u

variable {obs : @Observations w.types} (R : @Resolver w.types obs _ w.runtime 0)

structure Destructured (s : Scope) (src : Surface.Pattern) (rhs : Surface.Expr) (pub : Publication) where
  world : World
  extension : Extension w world
  premise : Premise w.frag []
  checked : Justified w s.visible premise
  semantics : Destructures R s src rhs pub world.frame premise

def pendingType (s : Scope) (x : String) : Option (Ty 0) :=
  match s.pending.lookup x with
  | some ⟨[], t⟩ => some t
  | _ => none

def destructure (s : Scope) (src : Surface.Pattern) (rhs : Surface.Expr) (pub : Publication)
    (go : Recur w s.visible []) : Check (Destructured R s src rhs pub) :=
  letI := w.types
  match recur go [] rhs (domain? R (pendingType s) src) with
  | .error e => .error e
  | .ok ⟨⟨a, u⟩, hu⟩ =>
    match h : R.resolve [] src a with
    | .error e => .error e
    | .ok ⟨p, hp⟩ =>
      if ok : pub = publication p then
        if cov : total? p = true then do
          let total := total_sound p cov
          let out ← installAll s (project p u) src.span (List.finRange (p.scope []).length)
          let bindings := binds_of_projections total (fun i => out.values i (List.mem_finRange i))
          return ⟨out.world, out.extension, _, hu,
            out.extension.types_eq, a, p, hp, u, h, total, ok, rfl, bindings⟩
        else reject src.span "pattern coverage unproved"
      else reject src.span "publication disagrees with typed pattern binders"

end Silmaril.Logic.Lem.Pattern.Linker
