module

public import Silmaril.Logic.Lem.Directives.Inactive.Replacement.Source

/-! # Unselected type substitutions over both kinds of Lem parameter -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Inactive.TypeRep
open Elaboration CrossTarget
variable {ss : Sources} {t : Surface.Target}

/-- Saturate in *source* order, before partitioning ordinary and
numeric parameters for interpretation. Phantom parameters still count. -/
def argument : Surface.Param → Surface.Ty
  | .ty x => ⟨x.span, .var x.val⟩
  | .length x => ⟨x.span, .length ⟨x.span, .var x.val⟩⟩

def subject (p : Surface.Path) (xs : List Surface.Param) : Surface.TypeNode :=
  .app p (xs.map argument)

/-- A skipped write need not have produced a job. Check the original
block prefix for another write to this spelling or nominal head. -/
def conflict (ns : Namespace) (dst : Surface.Target) (p : Surface.Path) : Surface.Decl → Bool
  | ⟨_, .directive (.typeRep other q ..)⟩ =>
    dst == other && (components p == components q ||
      (ns.typeAt (components p)).any fun c => ns.typeAt (components q) == some c)
  | _ => false

/-- Retain each operand and its independent formation derivation.
In particular, well-formedness implies no equality of carriers. -/
structure Body (d : Spine t ss) (path : Key) (l : Surface.Span) (dst : Surface.Target)
    (p : Surface.Path) (xs : List Surface.Param) (rhs : Surface.Ty) where
  off : (t == dst) = false
  site : Inactive.Site d path l
  free : (Private.prior site.scope).any (conflict site.scope.visible dst p) = false
  unique : (Numeric.Source.partition xs).types.Nodup ∧ (Numeric.Source.partition xs).sizes.Nodup
  a : (Numeric.Source.partition xs).Ty
  b : (Numeric.Source.partition xs).Ty
  left : Numeric.Source.TypeIn site.scope.visible (Numeric.Source.partition xs) (subject p xs) a
  right : Numeric.Source.TypeIn site.scope.visible (Numeric.Source.partition xs) rhs.val b

def check (d : Spine t ss) (path : Key) (l : Surface.Span) (dst : Surface.Target)
    (p : Surface.Path) (xs : List Surface.Param) (rhs : Surface.Ty) (fuel := 512) :
    Check (Body d path l dst p xs rhs) := do
  if off : (t == dst) = false then
    let s ← locate d path l fuel
    let ns := s.scope.visible
    let ps := Numeric.Source.partition xs
    if free : (Private.prior s.scope).any (conflict ns dst p) = false then
      if unique : ps.types.Nodup ∧ ps.sizes.Nodup then
        let ⟨⟨a, ha⟩⟩ ← (Numeric.Source.lowerTypeIn ns ps fuel ⟨p.root.span, subject p xs⟩).map ULift.up
        let ⟨⟨b, hb⟩⟩ ← (Numeric.Source.lowerTypeIn ns ps fuel rhs).map ULift.up
        return ⟨off, s, free, unique, a, b, ha, hb⟩
      else reject l "repeated parameter in excluded type substitution"
    else reject l "duplicate excluded type representation"
  else reject l "type representation already selected"

abbrev Pair (h : Spine .hol ss) (i : Spine .isabelle ss) (k : Key) (l : Surface.Span)
    (dst : Surface.Target) (p : Surface.Path) (xs : List Surface.Param) (rhs : Surface.Ty) :=
  {v : Body h k l dst p xs rhs × Body i k l dst p xs rhs //
    sameScope v.1.site.scope.visible v.2.site.scope.visible ∧ v.1.a = v.2.a ∧ v.1.b = v.2.b}

def checkPair (h : Spine .hol ss) (i : Spine .isabelle ss) (k : Key) (l : Surface.Span)
    (dst : Surface.Target) (p : Surface.Path) (xs : List Surface.Param) (rhs : Surface.Ty) :
    Check (Pair h i k l dst p xs rhs) := do
  let a ← check h k l dst p xs rhs
  let b ← check i k l dst p xs rhs
  if ok : sameScope a.site.scope.visible b.site.scope.visible ∧ a.a = b.a ∧ a.b = b.b then
    return ⟨(a, b), ok⟩
  else reject l "different excluded type substitutions or lexical scopes"

universe u

def Covered (ts : List Surface.Target) (dst : Surface.Target) (rhs : Surface.Ty) (W : Type u) : Prop :=
  ts.contains dst ∨ Replacement.Quotation.ty rhs.val ∨ Nonempty W

def assess (ts : List Surface.Target) (dst : Surface.Target) (rhs : Surface.Ty) {W : Type u}
    (build : Unit → Check W) : Check (PLift (Covered ts dst rhs W)) :=
  if on : ts.contains dst then .ok ⟨.inl on⟩
  else if q : Replacement.Quotation.ty rhs.val then .ok ⟨.inr (.inl q)⟩
  else (build ()).map fun b => ⟨.inr (.inr ⟨b⟩)⟩

def One (d : Spine t ss) (a : Key × Surface.Decl) : Prop :=
  ∀ dst p xs rhs, a.2.val = .directive (.typeRep dst p xs rhs) →
    Covered [t] dst rhs (Body d a.1 a.2.span dst p xs rhs)

def checkOne (d : Spine t ss) (a : Key × Surface.Decl) : Check (PLift (One d a)) :=
  match h : a.2.val with
  | .directive (.typeRep dst p xs rhs) =>
    (assess [t] dst rhs fun _ => check d a.1 a.2.span dst p xs rhs).map fun v =>
      ⟨fun _ _ _ _ eq => by cases h.symm.trans eq; exact v.down⟩
  | .directive (.termRep ..) | .directive (.compileMessage ..) | .directive (.renameModule ..)
  | .directive (.rename ..) | .directive (.asciiRep ..) | .directive (.sorts ..) | .directive (.flag ..)
  | .directive (.termination ..) | .directive (.patternMatch ..) | .value .. | .spec ..
  | .types .. | .modules .. | .moduleAlias .. | .moduleDef .. | .backendModules .. | .claim ..
  | .classDef .. | .instanceDef .. | .relations .. => .ok ⟨fun _ _ _ _ eq => by cases h.symm.trans eq⟩

def checkTypes (d : Spine t ss) := checkAll (checkOne d) (declarations d.source.inputs)

end Silmaril.Logic.Lem.Directives.Inactive.TypeRep
