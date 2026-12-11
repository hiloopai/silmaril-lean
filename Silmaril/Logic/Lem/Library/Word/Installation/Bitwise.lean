module

public import Silmaril.Logic.Lem.Library.Word.Installation.Thms

/-! # Type-only HOL4 specifications in the PPC bitwise compatibility module -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Installation.Bitwise
open Elaboration Core
open Reconstruction.Whole (Contract InstallReaderAt operands)
open Elaboration.Unavailable.Inactive.Whole (Unchanged unchanged?)
open Compatibility.Recovery (allowed)

variable {t : Surface.Target} {w v : World} {f : Extension w v}
  {s : Scope} {d : Surface.Decl} {pub : Publication}

/-- The Isabelle source and its matching printer identify the reserved
operation. Neither is a HOL4 implementation. -/
structure Reservation (s : Scope) (d : Surface.Decl) (pub : Publication) where
  op : BitOp
  origin : Origin .isabelle s (.compat32 op) d.val
  block : s.block.all allowed
  sig : Elaboration.Signature
  scheme : sig.scheme = (Symbol.compat32 op).scheme
  published : pub = Elaboration.Unavailable.specPub (Symbol.compat32 op).name none sig
  effect : Elaboration.Unavailable.Effect .hol s d.val pub

theorem Reservation.typed (a : Reservation s d pub) {x ty} (written : d.val = .spec x none ty) :
    SpecifiesIn s.visible ty a.sig := by
  have h := a.origin; rw [written] at h
  cases h with | intro _ _ _ name _ _ _ _ =>
    exact Elaboration.Unavailable.Inactive.Whole.typed (t := .hol) (n := x) (a := none)
      (by rw [name, ← a.published, ← written]; exact a.effect)

theorem Reservation.noOperands (a : Reservation s d pub) : operands d.val = [] := by
  have h := a.origin
  generalize d.val = node at h ⊢
  cases h; rfl

def contract (t : Surface.Target) : Contract := fun {w _} f s d pub _ =>
  t = .hol ∧ Unchanged f ∧ pub.valid s ∧ ∃ a : Reservation s d pub, w.vacant (Symbol.compat32 a.op).key

def law (t : Surface.Target) : Contract.Law (contract t) := fun {w v f _ _ _} _ =>
  v = w ∧ Development.installs f = false ∧ ∀ N : Interpretation v.frag, HEq (N.reduct f.hom) N

theorem preserves (i : Reconstruction.Whole.Installation (contract t) f s d pub) : law t i :=
  i.authorized.2.1.preserves

/-- Recover the paired header even when the OCaml printer intervenes. -/
def reservation? (s : Scope) (d : Surface.Decl) (pub : Publication) : Option (Reservation s d pub) := do
  guard (s.path == ["BitwiseCompatibility"])
  let some (_, _, sig) := pub.unavailable | none
  let ⟨.compat32 o, src⟩ ← (checkSpec .isabelle s d).toOption | none
  letI := Adapter.sameScheme
  if ok : s.block.all allowed ∧ sig.scheme = (Symbol.compat32 o).scheme ∧
      pub = Elaboration.Unavailable.specPub (Symbol.compat32 o).name none sig then do
    let ⟨validated⟩ ← (Elaboration.Unavailable.validate .hol s d pub).toOption
    return ⟨o, src, ok.1, sig, ok.2.1, ok.2.2, validated (by rw [ok.2.2]; rfl)⟩
  else none

def check? (t : Surface.Target) (f : Extension w v) (s : Scope) (d : Surface.Decl) (pub : Publication) :
    Option (PLift (∃ i : Reconstruction.Whole.Installation (contract t) f s d pub, law t i)) := do
  let a ← reservation? s d pub
  if ok : (t == .hol) = true ∧ pub.valid s ∧ w.vacant (Symbol.compat32 a.op).key then
    let ⟨unchanged⟩ ← unchanged? f
    have on : t = .hol := by cases t <;> first | rfl | cases ok.1
    let zero := congrArg List.length a.noOperands
    let i : Reconstruction.Whole.Installation (contract t) f s d pub :=
      ⟨fun j => (j.cast zero).elim0, ⟨on, unchanged, ok.2.1, a, ok.2.2⟩, fun j => (j.cast zero).elim0⟩
    return ⟨i, preserves i⟩
  else none

/-- Pair with `Installation.reader` for the selected Isabelle definitions.
Accepts no value installation under any policy. -/
def unavailable {r} (p : Standard.Prepared t) (_inc : Component p.rules r p.types) :
    InstallReaderAt (law t) (some r) p.types :=
  fun {_ s d pub} _ _ i => check? t i.extension s d pub

variable {reg : Registry} {u : World} {fs : List Surface.File}

theorem Reservation.recorded (a : Reservation s d pub) (b : Build t reg u fs)
    (job : Job.install s d pub ∈ b.files.jobs) : ((Symbol.compat32 a.op).key, a.sig) ∈ b.exports.unavailable := by
  obtain ⟨_, _, _, _, _, _, issued⟩ := b.unavailableSpec job (congrArg Publication.unavailable a.published)
  simpa [Scope.key, Symbol.key, Symbol.owner, a.origin.compatibility.2.1] using issued

theorem Reservation.absent (a : Reservation s d pub) (b : Build t reg u fs)
    (job : Job.install s d pub ∈ b.files.jobs) (sep : b.separated) {z : World} (prior : Extension z b.world) :
    z.lookup (Symbol.compat32 a.op).key = none ∧ z.familyAt (Symbol.compat32 a.op).key = none :=
  b.noImplementation sep (a.recorded b job) prior

end Silmaril.Logic.Lem.Library.Word.Installation.Bitwise
