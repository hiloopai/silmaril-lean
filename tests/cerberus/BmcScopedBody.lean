module

import Silmaril.Cerberus.Bmc.ScopedBody.Thms
meta import Silmaril.Cerberus.Bmc.ScopedBody.Defs
meta import Silmaril.Cerberus.Codec.Mem.Defs

namespace Silmaril.Tests.Cerberus.BmcScopedBody

open Silmaril.Cerberus
open Bmc.ScopedBody Bmc.Preexec

private abbrev PE := Core.Pexpr Codec.wireModel Core.BaseType Sym
private abbrev EE := Core.Expr Codec.wireModel Unit Core.BaseType Sym
private def symbol (n : Nat) : Sym := ⟨⟨[]⟩, n, .none⟩
private def input := symbol 1
private def s := symbol 2
private def t := symbol 3
private def ref (x : Sym) : PE := .mk [] .boolean (.sym x)
private def neg (p : PE) : PE := .mk [] .boolean (.not p)
private def truth : PE := .mk [] .boolean (.val .true)
private def binder (x : Sym) : Core.Pattern Sym := .mk [] (.base (some x, .boolean))
private def wildcard : Core.Pattern Sym := .mk [] (.base (none, .unit))
private def fence : EE := .mk [] (.action (.mk .pos (.mk .unknown () (.fence .seqCst))))
private def branch (p : PE) (a b : EE) : EE := .mk [] (.if_ p a b)
private def bind (x : Sym) (p : PE) (body : EE) : EE := .mk [] (.let_ (binder x) p body)
private def expr : EE := .mk [] (.sseq wildcard
  (bind s (neg (ref input)) (branch (ref s)
    (bind t (neg (ref s)) (branch (ref t) fence fence)) (branch (ref s) fence fence))) fence)

private def outer : Bmc.CoreGuard.Bindings Sym Bool := fun x =>
  if x.key = input.key then some id else none
private def leaf (p : Bmc.CoreAdapter.Path) (_ : Core.Action Codec.wireModel Unit Core.BaseType Sym) :
    Option Bmc.CoreAdapter.Leaf := match p with
  | [0, 0, 0, 0, 0] => some ⟨11, "nested then"⟩
  | [0, 0, 0, 0, 1] => some ⟨12, "nested else"⟩
  | [0, 0, 1, 0] => some ⟨21, "sibling then"⟩
  | [0, 0, 1, 1] => some ⟨22, "sibling else"⟩
  | [1] => some ⟨30, "after sequence"⟩
  | _ => none
private def noDeps : DependencyCandidates := ⟨[], [], []⟩

#guard match lowerPreexec outer leaf expr noDeps with
  | .ok p => ids p == [11, 12, 21, 22, 30] &&
      p.po == [(11, 30), (12, 30), (21, 30), (22, 30)] &&
      (ids p).filter (activeB p false) == [12, 30] &&
      (ids p).filter (activeB p true) == [22, 30]
  | .error _ => false

private def errorOf : Except Error (Preexecution Bool) → Option Error
  | .ok _ => none
  | .error err => some err

-- Neither the opposite branch nor the right sequence receives a child's bindings.
#guard errorOf (lowerPreexec outer leaf (branch truth (bind s truth fence) (branch (ref s) fence fence))
  noDeps) == some (.invalidCondition [1])
#guard errorOf (lowerPreexec outer leaf (.mk [] (.wseq wildcard (bind s truth fence)
  (branch (ref s) fence fence))) noDeps) == some (.invalidCondition [1])
#guard errorOf (lowerPreexec outer leaf (bind s (ref s) fence) noDeps) == some (.invalidRhs [])
#guard errorOf (lowerPreexec outer leaf (.mk [] (.let_ wildcard truth fence)) noDeps) ==
  some (.unsupportedLetPattern [])
#guard errorOf (lowerPreexec outer leaf (.mk [] (.wseq (binder s) fence fence)) noDeps) ==
  some (.unsupportedSequencePattern [])
#guard errorOf (lowerPreexec outer leaf (.mk [] (.sseq (binder s) fence fence)) noDeps) ==
  some (.unsupportedSequencePattern [])

end Silmaril.Tests.Cerberus.BmcScopedBody
