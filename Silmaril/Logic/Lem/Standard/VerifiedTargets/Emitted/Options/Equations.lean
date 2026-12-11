module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options.Defs
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Operations.Constructors

/-! # Option operations determined by constructor equations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options

open Core
variable {D : TypeModel}
abbrev X (D : TypeModel) := @Val 0 D Fin.elim0 opt

/-- Read the two constructors in the candidate interpretation. -/
def inject (read : Instances D fragment) : Option Bool → X D
  | none => read (ref .absent)
  | some b => read (ref .present) b

variable (e : X D ≃ Option Bool) (read : Instances D fragment)

theorem inject_eq (h : ∀ x ∈ [ref .absent, ref .present], read.agrees (model e) x) :
    inject read = e.symm := by
  funext o; cases o with
  | none => exact h _ (.head _)
  | some b => exact congrFun (h _ (.tail _ (.head _))) b

/-- The argument can be in any position. The remaining arguments
and result are left intact as a higher-order value. -/
def byConstructor (x : Ref fragment 0) {Y : Type}
    (inspect : @Val _ D Fin.elim0 x.type ↪ (X D → Y))
    (rhs : (Option Bool → X D) → Option Bool → Y)
    (src : ∀ o, inspect (x.eval (model e) Fin.elim0) (e.symm o) = rhs e.symm o) :
    Equation (read.agrees (model e)) :=
  Equation.byCases e read (model e) x [ref .absent, ref .present] (inject read) (inject_eq e read) inspect rhs src

def someStep : Equation (read.agrees (model e)) :=
  byConstructor e read (ref .isJust) (Function.Embedding.refl _) (fun _ o => o.isSome)
    (fun o => congrArg Option.isSome (e.apply_symm_apply o))

def noneStep : Equation (read.agrees (model e)) :=
  byConstructor e read (ref .isNothing) (Function.Embedding.refl _) (fun _ o => o.isNone)
    (fun o => congrArg Option.isNone (e.apply_symm_apply o))

def mapStep : Equation (read.agrees (model e)) :=
  byConstructor e read (ref .map) (Equiv.piComm (fun (_ : Bool → Bool) (_ : X D) => X D)).toEmbedding
    (fun j o f => j (o.map f)) (fun o => funext fun f => congrArg (fun a => e.symm (a.map f)) (e.apply_symm_apply o))

def bindStep : Equation (read.agrees (model e)) :=
  byConstructor e read (ref .bind) (Function.Embedding.refl _)
    (fun j o f => o.elim (j none) f) (by
      intro o; funext f; change e.symm ((e (e.symm o)).bind (e ∘ f)) = _
      rw [e.apply_symm_apply]; cases o with | none => rfl | some a => exact e.symm_apply_apply (f a))

def firstStep : Equation (read.agrees (model e)) :=
  byConstructor e read (ref .first) (Function.Embedding.refl _)
    (fun _ o d f => o.elim d f) (fun o => congrArg (fun a d f => a.elim d f) (e.apply_symm_apply o))

def lastStep : Equation (read.agrees (model e)) :=
  byConstructor e read (ref .cases)
    ⟨fun f o d g => f d g o, fun _ _ h => funext fun d => funext fun g => funext fun o => congrFun (congrFun (congrFun h o) d) g⟩
    (fun _ o d f => o.elim d f) (fun o => congrArg (fun a d f => a.elim d f) (e.apply_symm_apply o))

/-- Both targets share these primitive instances. Equality at the
option type is structural by injectivity of the coordinates. -/
def base : List (Ref fragment 0) :=
  [ref .neg, ref .id, ref .equiv, ref .eq, ref .absent, ref .present]

def steps (isa : Bool) : List (Equation (read.agrees (model e))) :=
  [mapStep e read, bindStep e read] ++
    if isa then [lastStep e read] else [firstStep e read, someStep e read, noneStep e read]

theorem covers (isa : Bool) : Equation.check Ground.symbolEq base (steps e read isa) (table isa).instances := by
  cases isa <;> rfl

theorem eq_iff (x y : X D) : (ref .eq).eval (model e) Fin.elim0 x y = true ↔ x = y :=
  beq_iff_eq.trans e.injective.eq_iff

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options
