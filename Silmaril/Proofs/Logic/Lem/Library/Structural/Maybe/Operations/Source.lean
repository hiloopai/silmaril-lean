module

public import Silmaril.Proofs.Logic.Lem.Library.Structural.Maybe.Operations.Application
public import Silmaril.Logic.Lem.Inference.Thms
import all Silmaril.Logic.Lem.Library.Structural.Source.Thms

/-! # The three symbols in the worlds preceding each parsed definition -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Structural.Maybe.Source.Operations.Proofs
open Core Shallow Structural.Source
set_option maxRecDepth 40000
variable {D : TypeModel} (h : (group old).Realizes D)

noncomputable section

/-- The map body sees three preceding declarations. Bind also sees the
map signature and definition. -/
def pre (b : Bool) := monadFiles.val.map fun f => {f with decls := f.decls.take (if b then 5 else 3)}
def prog (b : Bool) := (success (Elaboration.linkFilesWith _ D ((check.plan h).withPatterns .hol).hooks (pre b))
  (by cases b <;> lem_rfl)).val

def c (b : Bool) := (value? (prog h b) ["Maybe", "maybe"] caseScheme).get (by cases b <;> lem_rfl)
def n (b : Bool) := (value? (prog h b) ["Maybe", "Nothing"] nothingScheme).get (by cases b <;> lem_rfl)
def j (b : Bool) := (value? (prog h b) ["Maybe", "Just"] justScheme).get (by cases b <;> lem_rfl)

def code (b : Bool) : Symbols D := ⟨(prog h b).world.frag, (prog h b).world.runtimeAt (prog h b).files.extension.types_eq,
  (c h b).symbol, (n h b).symbol, (j h b).symbol⟩

variable (b : Bool)
def ctor (α : TyEnv 1) (i : Fin 2) :=
  (check.original h).evalOp (G := allocated) (ν := anchor) (i := 0) (c := tag check.eq 0 i) α .ctor
theorem ceq (δ : TyEnv 2) :
    (code h b).M _ (code h b).c δ = rows (R := (δ 1).carrier) h (k := 1) δ := by cases b <;> lem_rfl
theorem neq (α : TyEnv 1) :
    (code h b).M _ (code h b).n α = cast (by lem_rfl) (ctor h α 0) := by cases b <;> lem_rfl
theorem jeq (α : TyEnv 1) :
    (code h b).M _ (code h b).j α = cast (by lem_rfl) (ctor h α 1) := by cases b <;> lem_rfl

set_option maxHeartbeats 2000000
theorem retype {G G' : Datatype.Group (header old)} (r : G.Realizes D) (e : G = G')
    (α : TyEnv 1) (i : G'.Tag 0) :
    HEq (r.evalOp (ν := anchor) (c := tag e 0 i) α .ctor)
      ((e ▸ r).evalOp (G := G') (ν := anchor) (c := i) α .ctor) := by cases e; rfl

def normal (ν : Fin 0 → Nat) (α : TyEnv 1) (i : Fin 2) :=
  h.evalOp (G := group old) (ν := ν) (i := 0) (c := i) α .ctor

theorem orig (α : TyEnv 1) (i : Fin 2) : HEq (ctor h α i) (normal h anchor α i) :=
  retype (G := allocated) (G' := group old) (check.original h) check.eq α i

theorem abs_eq (ν : Fin 0 → Nat) (α : TyEnv 1) : normal h ν α 0 = nothingAt h ν α := by
  rw [show ν = Fin.elim0 from Subsingleton.elim _ _]; rfl

theorem pre_eq (ν : Fin 0 → Nat) (α : TyEnv 1) : normal h ν α 1 = justAt h ν α := by
  rw [show ν = Fin.elim0 from Subsingleton.elim _ _]
  funext x
  apply congrArg (h.make Fin.elim0 α 0 (1 : Fin 2))
  funext i; have := Fin.eq_zero i; subst i; rfl

theorem laws (b : Bool) : Laws h (code h b) where
  cases δ := by
    rw [ceq]
    funext d f x
    obtain ⟨x, rfl⟩ := (rep h (k := 1) δ).surjective x
    erw [rows_rep]; exact congrArg (fun t => t.elim d f) ((rep h (k := 1) δ).symm_apply_apply x).symm
  nothing α := (neq h b α).trans ((eq_of_heq ((cast_heq _ _).trans (orig h α 0))).trans (abs_eq h anchor α))
  just α := (jeq h b α).trans ((eq_of_heq ((cast_heq _ _).trans (orig h α 1))).trans (pre_eq h anchor α))

variable (t : Surface.Target) (ht : t = .hol ∨ t = .isabelle) (δ : TyEnv 2)

theorem parsed_map : (mapRef h t ht).apply δ = runMap (code h false) δ := by
  rcases ht with rfl | rfl <;> lem_rfl
theorem parsed_bind : (bindRef h t ht).apply δ = runBind (code h true) δ := by
  rcases ht with rfl | rfl <;> lem_rfl

end
end Silmaril.Logic.Lem.Library.Structural.Maybe.Source.Operations.Proofs
