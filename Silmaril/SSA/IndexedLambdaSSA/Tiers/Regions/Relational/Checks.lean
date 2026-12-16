module

import Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.Relational.Thms

/-! # Nested jumps, a loop without a return and strict enlargement of a model -/

namespace Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.Relational.Checks

open CategoryTheory Silmaril.Isotope Semantics
open Isotope.Institution (InstrSig)
open Isotope.Institution.Acyclic
open Isotope.Institution.Relational (Model)
open Isotope.SSA.FiniteSum (append)

private def sig : InstrSig (Ty Unit) Bool :=
  @InstrSig.mk _ _ Bool ⟨fun _ => .unit, fun _ => .unit⟩ ⟨fun _ => true⟩

private abbrev D := Ty.denote (fun _ : Unit => Bool)

private abbrev L : Fin 1 → Ty Unit := fun _ => .unit
private abbrev R : Fin 2 → Ty Unit := Fin.cases .unit (fun _ => .product .unit .unit)

private def u {n} {β : BoundCtx (Ty Unit) n} : Argument sig β .unit := ⟨⟨.unit, trivial⟩, .unit⟩

/-- The inner graph jumps to its own block, which sends a pair to the *second*
block of the outer graph. That label moves from slot 1 to slot 2 inside. -/
private def first : Binary sig (.snoc .nil (R 0)) (append R L) :=
  Binary.cfg L (Binary.br (0 : Fin 4) u)
    (fun _ => Binary.br (2 : Fin 4) ⟨⟨.pair .unit .unit, trivial, trivial⟩, .pair .unit .unit⟩)

private def blocks : ∀ i, Binary sig (.snoc .nil (R i)) (append R L) :=
  Fin.cases first (fun _ => Binary.br (2 : Fin 3) u)

private def outer : Binary sig .nil L := Binary.cfg R (Binary.br (0 : Fin 3) u) blocks

private def start : BoundEnv D .nil := fun i => i.elim0

variable (M : Model D sig)

private theorem first_returns : returns M first (start.snoc ()) ⟨1, ((), ())⟩ :=
  .inr ⟨⟨0, ()⟩, ⟨(), rfl, rfl⟩, .done ⟨((), ()), ⟨(), rfl, (), rfl, rfl⟩, rfl⟩⟩

example : returns M outer start ⟨0, ()⟩ :=
  .inr ⟨⟨0, ()⟩, ⟨(), rfl, rfl⟩,
    .more (a' := (⟨1, ((), ())⟩ : Output D R)) (first_returns M) (.done ⟨(), rfl, rfl⟩)⟩

private def spin : Binary sig .nil L :=
  Binary.cfg L (Binary.br (0 : Fin 2) u) (fun _ => Binary.br (0 : Fin 2) u)

private theorem cannot_exit {n} {β : BoundCtx (Ty Unit) n} (ρ : BoundEnv D β) (z : Output D L) :
    ¬ returns M (Binary.br (L := append L L) (0 : Fin 2) u) ρ (route D L L (.inl z)) := by
  rintro ⟨y, _, h⟩
  have bad : 1 + z.1.val = 0 := congrArg (fun a => a.1.val) h
  omega

example (z : Output D L) : ¬ returns M spin start z :=
  loop_no_return L _ _ start (cannot_exit M start) (fun _ v => cannot_exit M (start.snoc v)) z

private def off : Model D sig := ⟨fun _ _ _ => False⟩
private def on : Model D sig := ⟨fun f _ _ => f = true⟩
private def enable : off ⟶ on := ⟨fun _ _ _ h => h.elim⟩

private abbrev idx : Native.NativeIndex (Ty Unit) := ⟨0, .nil, 1, L⟩
private def ix {k : Nat} : Spelling .mixed k := .indexed (.inr rfl)

private def call (f : sig.Instr) : Side .mixed sig idx :=
  select ⟨.br 0 (.tuple ix (fun _ : Fin 1 => .op f (.tuple ix Fin.elim0))),
    .br rfl (.tuple (fun _ => Ty.unit) (fun _ => .op (.tuple Fin.elim0 (fun i => i.elim0))))⟩
    (.br (0 : Fin 1) trivial (.op .unit))

private theorem disabled (f : sig.Instr) (ρ : BoundEnv D idx.ctx) (z : Output D L) :
    ¬ returns off (call f).native ρ z := by
  rintro ⟨_, ⟨_, _, h⟩, _⟩
  exact h

private theorem enabled : returns on (call true).native start ⟨0, ()⟩ :=
  ⟨(), ⟨(), rfl, rfl⟩, rfl⟩

private theorem still_disabled : ¬ returns on (call false).native start ⟨0, ()⟩ := by
  rintro ⟨_, ⟨_, _, h⟩, _⟩
  cases h

/-- Inclusion of all successful outcomes can destroy an equation. -/
example : Nonempty (off ⟶ on) ∧
    ((indexed D .mixed).obj sig).Sat off (equate (call true) (call false)) ∧
    ¬ ((indexed D .mixed).obj sig).Sat on (equate (call true) (call false)) :=
  ⟨⟨enable⟩, (sat D .mixed off _ _).mpr (fun ρ z => iff_of_false (disabled true ρ z) (disabled false ρ z)),
    fun h => still_disabled (((sat D .mixed on _ _).mp h start _).mp enabled)⟩

private abbrev pairExit : Native.NativeIndex (Ty Unit) :=
  ⟨1, .snoc .nil (.base ()), 1, fun _ => .product (.base ()) (.base ())⟩

/-- The last of three alternatives returns a binary pair. It reads the input
through both the payload binder and the intermediate right-hand sum. -/
private def last : Side .mixed sig pairExit :=
  select ⟨.matchSum ix (.inj ix (2 : Fin 3) (.tuple ix Fin.elim0))
      (fun _ : Fin 3 => .br 0 (.tuple (.binary (by decide)) (fun _ => .var 1))),
    .matchSum (fun _ => Ty.unit) (.inj (fun _ => Ty.unit) (.tuple Fin.elim0 (fun i => i.elim0)))
      (fun _ => .br rfl (.tuple (fun _ => Ty.base ()) (fun _ => .var rfl)))⟩
    (.case (A := .unit) (B := .coprod .unit .unit) trivial (.inr (.inr .unit))
      (.br (0 : Fin 1) (by decide) (.pair .bv .bv))
      (.case (by decide) .bv (.br (0 : Fin 1) (by decide) (.pair .bv .bv))
        (.br (0 : Fin 1) (by decide) (.pair .bv .bv))))

example (b : Bool) : returns M last.native (start.snoc b) ⟨0, (b, b)⟩ :=
  ⟨Sum.inr (.inr ()), ⟨.inr (), ⟨(), rfl, rfl⟩, rfl⟩,
    .inr (), rfl, (b, b), ⟨b, rfl, b, rfl, rfl⟩, rfl⟩

/-- A primitive with a nullary input and a triple of atoms as output. -/
private def triple (effect : Bool) : Signatures.Sign .mixed Unit Bool :=
  @InstrSig.mk (IndexedProducts.Shape .mixed Unit) Bool Unit
    ⟨fun _ => .prod ix Fin.elim0, fun _ => .prod ix (fun _ : Fin 3 => .atom ())⟩ ⟨fun _ => effect⟩

example : ((Signatures.equivalence .mixed Unit Bool).functor.obj (triple true)).hasTy.trg () =
    .product (.base ()) (.product (.base ()) (.base ())) := rfl

example : IsEmpty (triple true ⟶ triple false) :=
  ⟨fun f => Bool.noConfusion (((Signatures.equivalence .mixed Unit Bool).functor.map f).effect ())⟩

end Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.Relational.Checks
