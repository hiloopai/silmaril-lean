module

public import Silmaril.Cerberus.Bmc.CoreLet.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.CoreBoolSpine

open Core Preexec

def hasKey (xs : List Sym) (s : Sym) : Bool := xs.any fun t => t.key == s.key

/-- The references in a let-free Boolean guard. Check both arms of a pure conditional. -/
def guardRefs {M : MemoryModel} : Pexpr M BaseType Sym → Option (List Sym)
  | .mk _ .boolean (.val .true) | .mk _ .boolean (.val .false) => some []
  | .mk _ .boolean (.sym s) => some [s]
  | .mk _ .boolean (.not p) => guardRefs p
  | .mk _ .boolean (.if_ c p q) => do
    let cr ← guardRefs c
    let pr ← guardRefs p
    let qr ← guardRefs q
    return cr ++ pr ++ qr
  | _ => none
termination_by e => sizeOf e

/-- Collect free references of a pure let spine. Each RHS sees the old scope,
including when the new binder shadows an existing key. The bound counts lets. -/
def freeRefs {M : MemoryModel} (locals : List Sym) : Nat → Pexpr M BaseType Sym → Option (List Sym)
  | n + 1, .mk _ .boolean (.let_ (.mk _ (.base (some s, .boolean))) rhs body) => do
    let r ← guardRefs rhs
    let b ← freeRefs (s :: locals) n body
    return r.filter (fun t => !hasKey locals t) ++ b
  | _, e => (guardRefs e).map fun refs => refs.filter (fun t => !hasKey locals t)

/-- One coordinate per key, in first occurrence order. Only syntactically
referenced free keys become coordinates; authorization does not add keys. -/
def inputKeys {M : MemoryModel} (allowed : List Sym) (n : Nat)
    (e : Pexpr M BaseType Sym) : Option (List Sym) := do
  let refs ← freeRefs [] n e
  if refs.all (hasKey allowed) then
    return refs.foldl (fun xs s => if hasKey xs s then xs else xs ++ [s]) []
  else none

/-- Read the one coordinate corresponding to the symbol's key. -/
def bindings : (xs : List Sym) → CoreGuard.Bindings Sym (Fin xs.length → Bool)
  | [], _ => none
  | s :: ss, t => if t.key = s.key then some (fun v => v 0) else
    (bindings ss t).map fun g v => g (fun i => v i.succ)

/-- The concrete expression erases annotation types but retains the checked
Boolean operators, lexical binders, and spine order. -/
inductive Lowers {M : MemoryModel} {σ : Type} : CoreGuard.Bindings Sym σ →
    Pexpr M BaseType Sym → Pexpr M Unit Sym → Guard σ → Prop where
  | guard {ρ e e' g} : CoreGuard.Lowers ρ e e' g → Lowers ρ e e' g
  | let_ {ρ} {ann patAnn : List Annot} {s : Sym} {rhs body rhs' body' r g} :
      CoreGuard.Lowers ρ rhs rhs' r → Lowers (CoreLet.extend ρ s r) body body' g →
      Lowers ρ (.mk ann .boolean (.let_ (.mk patAnn (.base (some s, .boolean))) rhs body))
        (.mk ann () (.let_ (.mk patAnn (.base (some s, .boolean))) rhs' body')) g

/-- Compile a bounded pure `let` spine to a valuation-indexed Boolean result. -/
def compile {M : MemoryModel} {σ : Type} (ρ : CoreGuard.Bindings Sym σ) :
    Nat → Pexpr M BaseType Sym → Option (Guard σ)
  | n + 1, .mk _ .boolean (.let_ (.mk _ (.base (some s, .boolean))) rhs body) => do
    let rhsGuard ← CoreGuard.produce ρ rhs
    compile (CoreLet.extend ρ s rhsGuard) n body
  | _, e => CoreGuard.produce ρ e

/-- The executable admission and generated carrier. -/
def admit {M : MemoryModel} (allowed : List Sym) (n : Nat) (e : Pexpr M BaseType Sym) :
    Option (Σ xs : List Sym, Guard (Fin xs.length → Bool)) := do
  let xs ← inputKeys allowed n e
  let g ← compile (bindings xs) n e
  return ⟨xs, g⟩

end Silmaril.Cerberus.Bmc.CoreBoolSpine
