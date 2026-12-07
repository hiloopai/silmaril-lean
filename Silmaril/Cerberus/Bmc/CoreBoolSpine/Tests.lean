module

import Silmaril.Cerberus.Bmc.CoreBoolSpine.Thms
meta import Silmaril.Cerberus.Bmc.CoreBoolSpine.Defs
meta import Silmaril.Cerberus.Codec.Mem.Defs

namespace Silmaril.Cerberus.Bmc.CoreBoolSpine.Tests

open Core

private abbrev P := Pexpr Codec.wireModel BaseType Sym
private def x : Sym := ⟨⟨[]⟩, 1, .none⟩
private def y : Sym := ⟨⟨[]⟩, 2, .none⟩
private def z : Sym := ⟨⟨[]⟩, 3, .none⟩
private def var (s : Sym) : P := .mk [] .boolean (.sym s)
private def negate (e : P) : P := .mk [] .boolean (.not e)
private def bind (s : Sym) (rhs body : P) : P :=
  .mk [] .boolean (.let_ (.mk [] (.base (some s, .boolean))) rhs body)

-- The first RHS reads the outer x; the second RHS reads its shadow.
-- y is local and the authorized but unused z does not get a coordinate.
private def shadow : P := bind x (negate (var x)) (bind y (var x) (var y))
#guard (admit [z, x] 2 shadow).map (fun ⟨xs, g⟩ => (xs.map Sym.key, g (fun _ => false), g (fun _ => true))) ==
  some ([x.key], true, false)
#guard (admit [z, x] 1 shadow).isNone
#guard (admit [z] 2 shadow).isNone

-- Unknown inputs are rejected even in syntactically dead arms.
private def deadUnknown : P := bind x (.mk [] .boolean (.val .false))
  (.mk [] .boolean (.if_ (var x) (var z) (.mk [] .boolean (.val .true))))
#guard (admit [] 1 deadUnknown).isNone
#guard (admit [z] 1 deadUnknown).map (fun ⟨xs, g⟩ => (xs.map Sym.key, g (fun _ => false))) ==
  some ([z.key], true)

end Silmaril.Cerberus.Bmc.CoreBoolSpine.Tests
