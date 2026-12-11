module

public import Silmaril.Logic.Lem.Library.Word.Observations.Defs
import Silmaril.Proofs.Logic.Lem.Library.Word.Observations.Values

/-! # Specialize the installed word operations without computing cardinalities -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Observations
open Core CrossTarget Elaboration
open Numbers.Emitted (Closed)

variable {ss : Sources} {t : Surface.Target} (d : Standard.Linked t ss)

/-- At a single type argument its measured width suffices to interpret
every operation at that instance. -/
theorem uniform (s : Symbol) (p : Profile) (b : Backend) (D : TypeModel)
    (δ : TyEnv s.scheme.arity) (e : s.scheme.arity = 1) (n : Nat) (pos : 0 < n)
    (h : p.width (δ (Fin.cast e.symm 0)) = n) :
    HEq (s.meaning b (fixed n pos) D δ) (s.meaning b p D δ) :=
  Proofs.uniform s p b D δ e n pos h

abbrev env {n : Nat} (σ : Fin n → Ty 0) : TyEnv n := fun j => @Ty.denote _ (D d) Fin.elim0 (σ j)
abbrev interpretation (s : Symbol) (σ : Fin s.scheme.arity → Ty 0) :=
  s.meaning d.prepared.backend (P d) d.prepared.types (env d σ)
abbrev Instance (s : Symbol) (σ : Fin s.scheme.arity → Ty 0) := {x // x = interpretation d s σ}

/-- Distinct widths are essential here. Both endpoints and the backend's
out-of-bounds choice remain arguments of the actual primitive. -/
def multiple? : (s : Symbol) → (σ : Fin s.scheme.arity → Ty 0) → Option (Instance d s σ)
  | .concat, σ => do
    let ⟨a,ha⟩ ← width? d (σ (0 : Fin 3))
    let ⟨b,hb⟩ ← width? d (σ (1 : Fin 3))
    let ⟨c,hc⟩ ← width? d (σ (2 : Fin 3))
    return recover (concat (w := a) (v := b) c) (by subst a; subst b; subst c; rfl)
  | .extract, σ => do
    let ⟨a,ha⟩ ← width? d (σ (0 : Fin 2))
    let ⟨b,hb⟩ ← width? d (σ (1 : Fin 2))
    return recover (d.prepared.backend.extract (w := a) b) (by subst a; subst b; rfl)
  | .update, σ => do
    let ⟨a,ha⟩ ← width? d (σ (0 : Fin 2))
    let ⟨b,hb⟩ ← width? d (σ (1 : Fin 2))
    return recover (d.prepared.backend.update (w := a) (v := b)) (by subst a; subst b; rfl)
  | .sized .zeroExtend, σ => do
    let ⟨a,ha⟩ ← width? d (σ (0 : Fin 2))
    let ⟨b,hb⟩ ← width? d (σ (1 : Fin 2))
    return recover (fun (_ : Nat × Bool) (x : BitVec a) => x.setWidth b) (by subst a; subst b; rfl)
  | .sized .signExtend, σ => do
    let ⟨a,ha⟩ ← width? d (σ (0 : Fin 2))
    let ⟨b,hb⟩ ← width? d (σ (1 : Fin 2))
    return recover (fun (_ : Nat × Bool) (x : BitVec a) => x.signExtend b) (by subst a; subst b; rfl)
  | _, _ => none

def instance? (s : Symbol) (σ : Fin s.scheme.arity → Ty 0) : Option (Instance d s σ) := do
  if e : s.scheme.arity = 1 then
    let ⟨n,h⟩ ← width? d (σ (Fin.cast e.symm 0))
    have pos : 0 < n := h ▸ (P d).positive _
    return recover (s.meaning d.prepared.backend (fixed n pos) d.prepared.types (env d σ))
      (uniform s (P d) _ _ _ e n pos h)
  else multiple? d s σ

theorem word (e : Symbol) {c : (world d).frag.Const e.scheme}
    (job : Agreement.supplied d e) (found : (world d).lookup e.key = some ⟨_,c⟩) :
    M d _ c = e.meaning d.prepared.backend (P d) d.prepared.types := by
  obtain ⟨_,z,hz,law⟩ := Agreement.realized job
  cases eq_of_heq (Sigma.mk.inj (Option.some.inj (found.symm.trans hz))).2
  exact funext law

def machine? (r : Ref (world d).frag 0) : Option (Reading d r) := do
  let .definition key := (world d).observe r.scheme r.sym | none
  let e ← Word.find? t key
  let c ← Shallow.value? d.development e.key e.scheme
  if job : Agreement.supplied d e ∧ c.key = e.key ∧ r.scheme.arity = e.scheme.arity then
    let σ := fun j => r.args (Fin.cast job.2.2.symm j)
    let x : Ref (world d).frag 0 := ⟨e.scheme,c.symbol,σ⟩
    let ⟨ok⟩ ← Directives.Linker.sameRef (world d).symbolEq x r
    let y ← instance? d e σ
    have eq := congrFun (word d e job.1 ((congrArg (world d).lookup job.2.1.symm).trans c.found)) (env d σ)
    let v : Reading d x := recover y.val ((heq_of_eq (y.property.trans eq.symm)).trans (cast_heq _ _).symm)
    return ok ▸ v
  else none

/-- The actual endpoints preserve every input, for every HOL4 choice. -/
theorem reassemble_eq (b : Backend) (x : BitVec 16) : reassemble b x = x := Proofs.reassemble_eq b x

theorem update_eq (b : Backend) : b.update 1234#16 1 8 41#8 = 1106#16 := Proofs.update_eq b

end Silmaril.Logic.Lem.Library.Word.Observations
