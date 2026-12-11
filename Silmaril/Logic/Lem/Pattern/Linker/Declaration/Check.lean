module

public import Silmaril.Logic.Lem.Pattern.Linker.Declaration.Thms
public import Silmaril.Logic.Lem.Pattern.Linker.Expression.Guard
public import Silmaril.Logic.Lem.Pattern.Linker.Keys.Declaration

/-! # Simultaneous destructuring by conservative Core definitions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Linker

open Core Elaboration

variable {n : Nat}

abbrev Projections (w : World) (l : Locals n) :=
  (i : Fin l.length) → Body w.frag (scheme l i)

abbrev BinderGroups (l : Locals n) := (i : Fin l.length) → Option (TupleShape.Key (l.get i).2)

/-- Preserve the actual key when switching to the de Bruijn context. -/
def binderKey (l : Locals n) (i : Fin l.length) (g : TupleShape.Key (l.get i).2) :
    Shape.Scheme (scheme l i) :=
  ⟨g.val, g.property.1, g.property.2.trans (l.ctx_get i).symm⟩

structure Exports (s : Scope) {w : World} {l : Locals n}
    (ts : Projections w l) (groups : BinderGroups l) (indices : List (Fin l.length)) where
  world : World
  extension : Extension w world
  keys : ∀ i ∈ indices, ∀ g ∈ groups i, world.inferred.lookup (key s l i) = some ⟨scheme l i, binderKey l i g⟩
  values : ∀ i ∈ indices, Export world.frame extension.types_eq (key s l i) (ts i) w.runtime

variable {w : World} {l : Locals n}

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

variable {obs : @Observations w.types} {ps : List String}
    (R : @Resolver w.types obs _ w.runtime ps.length)

structure DestructuredAt (s : Scope) (src : Surface.Pattern) (rhs : Surface.Expr) (pub : Publication) where
  world : World
  extension : Extension w world
  premise : Premise w.frag ps
  checked : Justified w s.visible premise
  semantics : Destructures R s src rhs pub world.frame premise
  grouped :
    letI := w.types
    letI := obs
    ∃ pat, R.resolve [] src premise.type = .ok pat ∧
    ∀ i : Fin (pat.val.scope []).length,
      ∃ g : Keys.BinderKeyAt ps w s src rhs premise.type ((pat.val.scope []).get i),
        ∀ k ∈ g.group, world.inferred.lookup (key s (pat.val.scope []) i) =
          some ⟨scheme (pat.val.scope []) i, binderKey _ i k⟩

def pendingType (s : Scope) (x : String) : Option (Ty 0) :=
  match s.pending.lookup x with
  | some ⟨[], t⟩ => some t
  | _ => none

/-- Solve the equations of the pattern and its initializer together. The
RHS is traversed in the empty scope, outside every new binder. -/
def patternSignature? (ps : List String) (view : @Resolver w.types obs _ w.runtime ps.length)
    (s : Scope) (src : Surface.Pattern) (rhs : Surface.Expr) : Option Signature := do
  let (_, st) ← Constraints.visit view s.visible [] src Constraints.input {next := 1}
  let (_, st) ← Constraints.constrainMixed view s.visible (4 * rhs.span.stop.offset + 1) [] rhs Constraints.input st
  let table : Constraints.Table w s.visible ps.length [] := ⟨[], rfl, st.next⟩
  let sol ← table.solve st.equations
  guard (sol.visible Constraints.input)
  let a := sol.subst 0
  let xs := a.vars.eraseDups
  guard (!ps.isEmpty || !xs.isEmpty)
  return ⟨ps ++ inferredNames xs.length, Annotation.quantifyFormals ps a xs⟩

/-- A complete type on the pattern takes precedence. Otherwise keep
written variables rigid and quantify visible residuals of the whole
initializer. Only the type crosses this boundary. -/
def inputPlan (view : (ps : List String) → @Resolver w.types obs _ w.runtime ps.length)
    (s : Scope) (src : Surface.Pattern) (rhs : Surface.Expr) (pub : Publication) :
    (ps : List String) × Option (Ty ps.length) := Id.run do
  let _ := w.types
  let mono := domainWith? (view []) (constructorDomain? (view []) s.visible []) (pendingType s) src
  if pub.values.isEmpty then return ⟨[],mono⟩
  let ps := (Annotation.pattern src.val ++ Annotation.node rhs.val).eraseDups
  if ps.isEmpty && mono.isSome then return ⟨[],mono⟩
  let R := view ps
  if let some dom := domainWith? R (constructorDomain? R s.visible []) (fun _ => none) src then
    return ⟨ps,some dom⟩
  if let some sig := patternSignature? ps R s src rhs then
    return ⟨sig.params,some sig.result⟩
  return ⟨ps,none⟩

/-- A client may prove a match of the resolved pattern on the actual
term in the preceding world. Syntax can guide the proof but cannot
substitute a different operand, type assignment or projection. -/
abbrev HitCheck (w : World) :=
  (s : Scope) → (ps : List String) → Surface.Pattern → Surface.Expr →
    {o : @Observations w.types} → {a : Ty ps.length} →
    (p : @Pat w.types o _ _ w.runtime a) → (u : Closed w.frag a) →
    Option (PLift (@Hits w.types o _ _ _ _ p u))

def autoHit (w : World) : HitCheck w := fun _ ps _ rhs {o a} p u =>
  letI := w.types
  letI := o
  if h : total? p then some ⟨(total_sound p h).hits u⟩
  else match a, p, u with
    | .list _, pat, term => do
      let ⟨ok⟩ ← listGuard? (ps := ps) (l := []) rhs term pat
      return ⟨by
        obtain ⟨_, _, length, cube, spine⟩ := ok
        exact fun δ => list_matches (ps := ps) (l := []) pat term length cube spine δ _⟩
    | _, _, _ => none

def destructureAt (s : Scope) (src : Surface.Pattern) (rhs : Surface.Expr) (pub : Publication)
    (go : Recur w s.visible ps) (hint : Option (Ty ps.length))
    (certify : HitCheck w := autoHit w) : Check (DestructuredAt R s src rhs pub) :=
  letI := w.types
  (checkRowShape src rhs).bind fun _ =>
  (TupleArity.check src.span (TupleArity.ofPattern src)).bind fun arities =>
  match recur go [] rhs hint with
  | .error e => .error e
  | .ok ⟨⟨a, u⟩, hu⟩ =>
    match h : R.resolve [] src a with
    | .error e => .error e
    | .ok ⟨p, hp⟩ =>
      if ok : pub = publication p then
        match certify s ps src rhs p u with
        | some ⟨hit⟩ =>
          (Keys.checkBindingsAt ps R s src rhs a (p.scope [])).bind fun grouped => do
            let out ← installAll s (project p u) (fun i => (grouped i).group) src.span (List.finRange (p.scope []).length)
            let bindings := (binds_iff_hits (fun i => out.values i (List.mem_finRange i))).mpr hit
            return ⟨out.world, out.extension, _, hu,
              ⟨out.extension.types_eq, a, p, hp, u, h, arities.down, hit, ok, rfl, bindings⟩,
              ⟨⟨p, hp⟩, h, fun i => ⟨grouped i, out.keys i (List.mem_finRange i)⟩⟩⟩
        | none => reject src.span "pattern coverage unproved"
      else reject src.span "publication disagrees with typed pattern binders"

abbrev Destructured (view : @Resolver w.types obs _ w.runtime 0) := DestructuredAt (ps := []) view

def destructure (view : @Resolver w.types obs _ w.runtime 0) (s : Scope)
    (src : Surface.Pattern) (rhs : Surface.Expr) (pub : Publication) (go : Recur w s.visible []) :
    Check (Destructured view s src rhs pub) :=
  letI := w.types
  destructureAt view s src rhs pub go (domainWith? view (constructorDomain? view s.visible []) (pendingType s) src)

end Silmaril.Logic.Lem.Pattern.Linker
