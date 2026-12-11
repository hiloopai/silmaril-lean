module

public import Mathlib.Logic.Equiv.List
public import Silmaril.Logic.Lem.Core.Institution.Defs
public import Silmaril.Logic.Lem.Sugar.Operators.Thms

/-! # Simultaneous elaboration of ground clients in two Lem fragments -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client
open Core

abbrev Value (D : TypeModel) (a : Ty 0) := @Val _ D Fin.elim0 a

/-- Coordinates run from the specialized carrier to the original one. -/
structure Types (D J : TypeModel) where
  src : Ty 0
  dst : Ty 0
  back : Value J dst ≃ Value D src

variable {D J : TypeModel} {d : Nat}

namespace Types

abbrev bool : Types D J := ⟨.bool, .bool, Equiv.refl Bool⟩
abbrev prod (a b : Types D J) : Types D J :=
  ⟨.prod a.src b.src, .prod a.dst b.dst, a.back.prodCongr b.back⟩
abbrev list (a : Types D J) : Types D J := ⟨.list a.src, .list a.dst, a.back.listEquivOfEquiv⟩
abbrev arr (a b : Types D J) : Types D J :=
  ⟨.arr a.src b.src, .arr a.dst b.dst, a.back.arrowCongr b.back⟩

end Types

structure Context (D J : TypeModel) (d : Nat) where
  src : Ctx 0 d
  dst : Ctx 0 d
  back : ∀ i, Value J (dst i) ≃ Value D (src i)

namespace Context

def empty : Context D J 0 := ⟨Fin.elim0, Fin.elim0, fun i => i.elim0⟩
abbrev push (Γ : Context D J d) (a : Types D J) : Context D J (d + 1) :=
  ⟨Γ.src.push a.src, Γ.dst.push a.dst, Fin.cases a.back Γ.back⟩
abbrev slot (Γ : Context D J d) (i : Fin d) : Types D J := ⟨Γ.src i, Γ.dst i, Γ.back i⟩
def env (Γ : Context D J d) : @Env _ _ J Fin.elim0 Γ.dst ≃ @Env _ _ D Fin.elim0 Γ.src :=
  Equiv.piCongrRight Γ.back

theorem env_push (Γ : Context D J d) (a : Types D J) (ρ : @Env _ _ J Fin.elim0 Γ.dst) (x : Value J a.dst) :
    (Γ.push a).env (ρ.push x) = @Env.push _ _ D _ _ _ (Γ.env ρ) (a.back x) :=
  funext (Fin.cases rfl fun _ => rfl)

end Context

variable {F G : Fragment} (M : @Model D F) (N : @Model J G)

abbrev run {Γ : Ctx 0 d} {a : Ty 0} (t : Term F Γ a) := @Term.eval _ D _ M Fin.elim0 _ _ _ t

/-- The outputs are ordinary intrinsic Core programs. Each elaborator
constructs both terms and discharges this equation for arbitrary inputs. -/
structure Program (Γ : Context D J d) (a : Types D J) where
  src : Term F Γ.src a.src
  dst : Term G Γ.dst a.dst
  commutes : ∀ ρ, a.back (run N dst ρ) = run M src (Γ.env ρ)

namespace Program

variable {M N} {Γ : Context D J d} {a b : Types D J}

/-- Erasure and rechecking in the two contexts recovers both terms exactly. -/
theorem checked (p : Program M N Γ a) :
    p.src.erase.check Γ.src a.src = some p.src ∧ p.dst.erase.check Γ.dst a.dst = some p.dst :=
  ⟨(Linked.check_eq_some_iff _).mpr rfl, (Linked.check_eq_some_iff _).mpr rfl⟩

def var (i : Fin d) : Program M N Γ (Γ.slot i) := ⟨.var i, .var i, fun _ => rfl⟩
def bool (x : Bool) : Program M N Γ .bool := ⟨.bool x, .bool x, fun _ => rfl⟩

theorem call (f : Program M N Γ (a.arr b)) (ρ : @Env _ _ J Fin.elim0 Γ.dst) (x : Value J a.dst) :
    b.back (run N f.dst ρ x) = run M f.src (Γ.env ρ) (a.back x) := by
  rw [← f.commutes ρ]; change _ = b.back (f.dst.eval N _ _ (a.back.symm (a.back x)))
  rw [Equiv.symm_apply_apply]

def app (f : Program M N Γ (a.arr b)) (x : Program M N Γ a) : Program M N Γ b :=
  ⟨.app f.src x.src, .app f.dst x.dst, fun ρ => (f.call ρ _).trans (congrArg _ (x.commutes ρ))⟩

def lam (p : Program M N (Γ.push a) b) : Program M N Γ (a.arr b) :=
  ⟨.lam p.src, .lam p.dst, fun ρ => funext fun x => by
    change b.back (run N p.dst (ρ.push (a.back.symm x))) = run M p.src (@Env.push _ _ D _ _ _ (Γ.env ρ) x)
    rw [p.commutes, Context.env_push, Equiv.apply_symm_apply]⟩

def source (p : Program M N Γ .bool) : Sentence F := ⟨0, d, Γ.src, p.src⟩
def target (p : Program M N Γ .bool) : Sentence G := ⟨0, d, Γ.dst, p.dst⟩

end Program
end Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client
