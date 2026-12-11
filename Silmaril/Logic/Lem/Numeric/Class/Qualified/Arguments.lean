module

public import Silmaril.Logic.Lem.Numeric.Class.Qualified.Use

/-! # Hidden arguments from lexical binders or literal instances -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Class.Qualified
open Elaboration (World Key Namespace Check reject)
open Core (Term Ref TyEnv Model TypeModel Val Ctx)
variable {w : World} {notes : List Note} {ns : Namespace} {p : Surface.Path} {n k d : Nat}
  {cs : List (Constraint k)} {Γ : Ctx n d}

abbrev Bound (d : Nat) := Key → Nat → Fin d → Prop

inductive Argument (w : World) (notes : List Note) (Γ : Ctx n d) (bound : Bound d)
    (path : Key) (width : Nat) (a : Core.Ty n) where
  | localVar (j : Fin d) : bound path width j → Γ j = a → Argument w notes Γ bound path width a
  | factory (key : Key) (sc : Core.Ty 0) (sym : w.frag.Const ⟨0, sc⟩) :
      (factories notes).lookup (path, width) = some key → w.lookup key = some ⟨⟨0, sc⟩, sym⟩ →
      sc.subst Fin.elim0 = a → Argument w notes Γ bound path width a

namespace Argument
variable {bound : Bound d} {path : Key} {width : Nat} {a : Core.Ty n} {D : TypeModel}

def term : Argument w notes Γ bound path width a → Term w.frag Γ a
  | .localVar j _ h => h ▸ .var j
  | .factory _ sc sym _ _ h => (Ref.mk ⟨0, sc⟩ sym Fin.elim0).term h

def value (M : @Model D w.frag) (δ : TyEnv n) (ρ : Core.Env δ Γ) :
    Argument w notes Γ bound path width a → Val δ a
  | .localVar j _ h => h ▸ ρ j
  | .factory _ sc sym _ _ h => h ▸ (Ref.mk ⟨0, sc⟩ sym Fin.elim0).eval M δ

theorem eval (a' : Argument w notes Γ bound path width a) (M : @Model D w.frag) (δ : TyEnv n) (ρ : Core.Env δ Γ) :
    a'.term.eval M δ ρ = a'.value M δ ρ := by
  cases a' with
  | localVar _ _ h => cases h; rfl
  | factory _ sc sym _ _ h => exact Call.value_cast M δ ρ ⟨⟨0, sc⟩, sym, Fin.elim0⟩ h

end Argument

namespace Use
variable (u : Use w notes ns p n cs) (ν : Assignment k) (ok : Satisfies cs ν)
  {bound : Bound d} {D : TypeModel}

abbrev Args (Γ : Ctx n d) (bound : Bound d) :=
  ∀ i, Argument w notes Γ bound (u.need i).path ((u.width i).eval ν) (u.domains ν i)

def term (xs : u.Args ν Γ bound) := u.apply ν ok fun i => (xs i).term

def meaning (xs : u.Args ν Γ bound) (M : @Model D w.frag) (δ : TyEnv n) (ρ : Core.Env δ Γ) :=
  u.value ν ok M δ fun i => (xs i).value M δ ρ

theorem correct (xs : u.Args ν Γ bound) (M : @Model D w.frag) (δ : TyEnv n) (ρ : Core.Env δ Γ) :
    (u.term ν ok xs).eval M δ ρ = u.meaning ν ok xs M δ ρ :=
  (u.eval ν ok M δ _ ρ).trans (congrArg _ (funext fun i => (xs i).eval M δ ρ))

/-- A constant width may use the newest factory. Prove constancy and
agreement of its whole layout before extending the result to any size. -/
def factory (i : u.Index) (sample : Assignment k) (ctx : Context n k d) (bs : Assignment k → Bound d) :
    Check (∀ ν, Satisfies cs ν →
      Argument w notes (ctx ν) (bs ν) (u.need i).path ((u.width i).eval ν) (u.domains ν i)) :=
  let sp := p.root.span
  let path := (u.need i).path
  let v := (u.width i).eval sample
  if stable : Solver.proves cs (.eq (u.width i) (.lit v)) then
    match h : (factories notes).lookup (path, v) with
    | none => reject sp s!"no numeric class instance at width {v}"
    | some key =>
      match hf : w.lookup key with
      | some ⟨⟨0, sc⟩, sym⟩ =>
        if same : Solver.compatible cs (Ty.ofCore Fin.elim0 sc) (u.domain i) then
          .ok fun ν ok =>
            have hv : (u.width i).eval ν = v := Solver.sound stable ν ok
            have hd := (Ty.erase_ofCore sc Fin.elim0 ν).symm.trans (Solver.compatible_sound same ν ok)
            .factory key sc sym (by rw [hv]; exact h) hf (by
              rw [show (fun j => (Fin.elim0 j : Ty n k).erase ν) = Fin.elim0 from funext fun j => j.elim0] at hd
              exact hd)
        else reject sp "length class factory layout mismatch"
      | _ => reject sp "missing monomorphic length class factory"
  else reject sp "missing dictionary for a varying class index"

end Use

structure Closed (w : World) (notes : List Note) (ns : Namespace) (p : Surface.Path) (Γ : Ctx n d) where
  head : Use w notes ns p n ([] : List (Constraint 0))
  args : head.Args Fin.elim0 Γ (fun _ _ _ => False)

def closed (w : World) (notes : List Note) (ns : Namespace) (p : Surface.Path) (Γ : Ctx n d)
    (ex : Source.Expected (Ty n 0)) : Check (Closed w notes ns p Γ) := do
  let u ← select w notes ns p [] ex
  let ds ← Elaboration.gather fun i => u.factory i Fin.elim0 (fun _ => Γ) (fun _ _ _ _ => False)
  return ⟨u, fun i => ds i Fin.elim0 (by simp [Satisfies])⟩

variable (u : Closed w notes ns p Γ)
def Closed.type := u.head.result.erase Fin.elim0
def Closed.term : Term w.frag Γ u.type := u.head.term Fin.elim0 (by simp [Satisfies]) u.args
def Closed.value {D : TypeModel} (M : @Model D w.frag) (δ : TyEnv n) (ρ : Core.Env δ Γ) : Val δ u.type :=
  u.head.meaning Fin.elim0 (by simp [Satisfies]) u.args M δ ρ

end Silmaril.Logic.Lem.Numeric.Class.Qualified
