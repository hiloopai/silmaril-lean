module

public import Silmaril.Cerberus.Bmc.CoreAdapter.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.CoreGuard

open Core Preexec

/-- Already evaluated Boolean SSA bindings, indexed by symbol. Absence rejects a
symbol occurrence. In particular this is not a map from predicates to guards. -/
abbrev Bindings (sym σ : Type) := sym → Option (Guard σ)

variable {M : MemoryModel} {sym σ : Type}

/-- Rules for the Boolean slice, including the type annotation on every node.
All three children of a pure conditional must be in the slice. -/
inductive Lowers (ρ : Bindings sym σ) :
    Pexpr M BaseType sym → Pexpr M Unit sym → Guard σ → Prop where
  | true_ (ann : List Annot) :
      Lowers ρ (.mk ann .boolean (.val .true)) (.mk ann () (.val .true)) (fun _ => true)
  | false_ (ann : List Annot) :
      Lowers ρ (.mk ann .boolean (.val .false)) (.mk ann () (.val .false)) (fun _ => false)
  | sym {ann : List Annot} {s : sym} {g : Guard σ} :
      ρ s = some g → Lowers ρ (.mk ann .boolean (.sym s)) (.mk ann () (.sym s)) g
  | not {ann : List Annot} {p : Pexpr M BaseType sym} {p' : Pexpr M Unit sym} {g : Guard σ} :
      Lowers ρ p p' g → Lowers ρ (.mk ann .boolean (.not p)) (.mk ann () (.not p')) (fun v => !(g v))
  | if_ {ann : List Annot} {c p q : Pexpr M BaseType sym} {c' p' q' : Pexpr M Unit sym}
      {g h k : Guard σ} : Lowers ρ c c' g → Lowers ρ p p' h → Lowers ρ q q' k →
      Lowers ρ (.mk ann .boolean (.if_ c p q)) (.mk ann () (.if_ c' p' q'))
        (fun v => if g v then h v else k v)

/-- Check Boolean literals, symbols, negation and pure conditionals. No binder
is interpreted, and unsupported syntax in either arm is rejected. -/
def certify (ρ : Bindings sym σ) : (e : Pexpr M BaseType sym) → Option {g // ∃ e', Lowers ρ e e' g}
  | .mk ann .boolean (.val .true) => some ⟨_, ⟨_, .true_ ann⟩⟩
  | .mk ann .boolean (.val .false) => some ⟨_, ⟨_, .false_ ann⟩⟩
  | .mk _ .boolean (.sym s) =>
    match h : ρ s with
    | some g => some ⟨g, ⟨_, .sym h⟩⟩
    | none => none
  | .mk _ .boolean (.not p) => do
    let g ← certify ρ p
    return ⟨fun v => !(g.val v), by
      obtain ⟨_, hp⟩ := g.property
      exact ⟨_, .not hp⟩⟩
  | .mk _ .boolean (.if_ c p q) => do
    let g ← certify ρ c
    let h ← certify ρ p
    let k ← certify ρ q
    return ⟨fun v => if g.val v then h.val v else k.val v, by
      obtain ⟨_, hc⟩ := g.property
      obtain ⟨_, hp⟩ := h.property
      obtain ⟨_, hq⟩ := k.property
      exact ⟨_, .if_ hc hp hq⟩⟩
  | _ => none
termination_by e => sizeOf e

/-- Produce a guard only for a checked predicate. -/
def produce (ρ : Bindings sym σ) (e : Pexpr M BaseType sym) : Option (Guard σ) :=
  (certify ρ e).map Subtype.val

/-- Build adapter facts with a checked predicate callback. Binding facts are
chosen at the conditional's occurrence, not inside the pure syntax traversal. -/
def facts {a : Type}
    (leaf : CoreAdapter.Path → Core.Action M a BaseType sym → Option CoreAdapter.Leaf)
    (bindings : CoreAdapter.Path → Bindings sym σ) : CoreAdapter.Facts M a BaseType sym σ :=
  ⟨leaf, fun path => produce (bindings path)⟩

end Silmaril.Cerberus.Bmc.CoreGuard
