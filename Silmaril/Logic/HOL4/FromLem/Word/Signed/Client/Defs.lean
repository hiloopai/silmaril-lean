module

public import Silmaril.Logic.HOL4.FromLem.Word.Signed.Defs
public import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Comparator.Defs

@[expose] public section

/-! # Checking a generated client of an ordinary Num conversion -/

namespace Silmaril.Logic.HOL4.FromLem.Word.Signed.Client

open Lem Lem.Library.Numbers
open Lem.Standard.VerifiedTargets
open Basic.Lowering.Comparator (generated?)

def source : Width → String
  | .w32 => "int32FromInt64"
  | .w64 => "int64FromInt32"

def scheme (w : Width) : Core.Scheme := ⟨0, .arr (input w).ty w.ty⟩

def representation (w : Width) : Printers.Printer :=
  .body 1 (.typed (Printers.call key.name) w.ty)

theorem ordinary (w : Width) :
    Printers.ordinary .hol ["Num", source w] = some ((scheme w).body, representation w) := by
  cases w <;> rfl

def printer (w : Width) : Elaboration.Job → Bool
  | .install s ⟨_, .directive (.termRep .hol .function ⟨x, []⟩ xs rhs)⟩ p =>
    s.path == ["Num"] && x.val == source w && p == Printers.termSite (source w) &&
      (representation w).matches s.visible xs rhs
  | _ => false

variable {ss : Elaboration.Sources} (d : Lem.Standard.Linked .hol ss)
  (w : Width) (k : Elaboration.Key) (q : QName)

/-- Only expand the generated definition. In particular the two
ordinary Num functions remain distinct even though they share a printer. -/
def body (c : d.development.world.frag.Const (scheme w)) : Elaboration.Body d.development.world.frag (scheme w) :=
  unfoldTerm d.development.files.extension (· != k) (Indreln.Binders.global c)

structure Checked where
  original : Shallow.Value d.development ["Num", source w] (scheme w)
  exported : Shallow.Value d.development k (scheme w)
  canonical : original.key = ["Num", source w] ∧ exported.key = k
  ordinary : original.key ∈ d.development.files.jobs.filterMap Emitted.definitionKey
  generated : generated? d k = some q ∧ q ≠ key ∧ k ≠ original.key
  sites : d.development.files.jobs.any (input w).printer ∧
    d.development.files.jobs.any w.printer ∧ d.development.files.jobs.any (printer w)
  agrees : ∀ (T : Core.TypeModel) (M : @Core.Model T d.development.world.frag),
    (body d w k exported.symbol).value M = (body d w k original.symbol).value M

def check : Option (Checked d w k q) := do
  let b := d.development
  let jobs := b.files.jobs
  let c ← Shallow.value? b ["Num", source w] (scheme w)
  let u ← Shallow.value? b k (scheme w)
  if h : (c.key = ["Num", source w] ∧ u.key = k) ∧ c.key ∈ jobs.filterMap Emitted.definitionKey ∧
      (generated? d k = some q ∧ q ≠ key ∧ k ≠ c.key) ∧
      jobs.any (input w).printer ∧ jobs.any w.printer ∧ jobs.any (printer w) then
    let ⟨same⟩ ← Directives.Linker.compareFunctionsWith (s := scheme w) b.world.symbolEq
      (body d w k u.symbol) (body d w k c.symbol)
    return ⟨c, u, h.1, h.2.1, h.2.2.1, h.2.2.2, same⟩
  else none

/-- Observe a closed conversion in Standard's bit-vector carriers. -/
def run (c : d.development.world.frag.Const (scheme w))
    (x : BitVec (2 ^ (input w).level)) : BitVec (2 ^ w.level) :=
  cast (carrier d Fin.elim0 w)
    (d.development.world.runtime _ c Fin.elim0 (cast (carrier d Fin.elim0 (input w)).symm x))

variable {d w k q} {O : TypeOps}

/-- Transport the actual generated source function between the two finite word types. -/
def Checked.via (u : Checked d w k q) (H : Families O) : Vector H (input w).level → Vector H w.level :=
  bits H w.level ∘ run d w u.exported.symbol ∘ fromBits H (input w).level

end Silmaril.Logic.HOL4.FromLem.Word.Signed.Client
