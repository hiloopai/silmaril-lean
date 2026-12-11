module

public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Directives.Linker.Declaration

/-! # The eight migration declarations without a prover implementation

Original type, specifications and Lem-only printers from library/transform.lem,
Lem 3802cb0, lines 21–22, 29–30 and 86–92. See NOTICES/Lem/LICENSE.
The built-in set and pair types suffice for these declarations. -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Transform.Specifications
open Core Shallow Elaboration
set_option maxRecDepth 40000

def files := lem_files% [
  "transform.lem" => "type num = nat
declare lem target_rep type num = `nat`

val tc : forall 'a. set ('a * 'a) -> set ('a * 'a)
declare lem target_rep function tc = `Relation.transitiveClosure`

val (land) : num -> num -> num
val (lor) : num -> num -> num
val (lxor) : num -> num -> num
val lnot : num -> num
val (lsl) : num -> num -> num
val (lsr) : num -> num -> num
val (asr) : num -> num -> num"]

variable (t : Surface.Target) (on : t = .hol ∨ t = .isabelle)

def linked := files.standard t (by rcases on with rfl | rfl <;> lem_rfl)

theorem linked_ok : Standard.linkSources t _ = .ok (linked t on) :=
  files.standard_ok (by rcases on with rfl | rfl <;> lem_rfl)

/-- Signatures in source order. The registry prepends each new key. -/
def signatures : List (Key × Signature) :=
  let pairs := Sugar.Sets.ty (.prod (.param 0) (.param 0) : Ty 1)
  let binary := fun s => (["Transform", s], (⟨[], .arr .nat (.arr .nat .nat)⟩ : Signature))
  [(["Transform", "tc"], ⟨["a"], .arr pairs pairs⟩), binary "land", binary "lor", binary "lxor",
   (["Transform", "lnot"], ⟨[], .arr .nat .nat⟩), binary "lsl", binary "lsr", binary "asr"]

end Silmaril.Logic.Lem.Library.Transform.Specifications
