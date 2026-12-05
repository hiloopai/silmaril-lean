module

import Silmaril.Cerberus.Bmc.CoreLet.Thms
meta import Silmaril.Cerberus.Bmc.CoreLet.Defs
meta import Silmaril.Cerberus.Codec.Mem.Defs

namespace Silmaril.Tests.Cerberus.BmcCoreLet

open Silmaril.Cerberus
open Bmc.CoreLet Bmc.Preexec

private abbrev PE := Core.Pexpr Codec.wireModel Core.BaseType Sym
private abbrev EE := Core.Expr Codec.wireModel Unit Core.BaseType Sym
private def s : Sym := ⟨⟨[]⟩, 7, .id "binder"⟩
private def aliasSym : Sym := ⟨⟨[]⟩, 7, .id "reference"⟩
private def other : Sym := ⟨⟨[1]⟩, 7, .none⟩
private def input (t : Sym) : PE := .mk [] .boolean (.sym t)
private def truth : PE := .mk [] .boolean (.val .true)
private def pattern : Core.Pattern Sym := .mk [] (.base (some s, .boolean))
private def letExpr (rhs body : PE) : PE := .mk [] .boolean (.let_ pattern rhs body)
private def empty : Bmc.CoreGuard.Bindings Sym Bool := fun _ => none
private def outer : Bmc.CoreGuard.Bindings Sym Bool := fun t =>
  if t.key = s.key then some id else if t.key = other.key then some (fun _ => false) else none

-- Fresh binding with no pre-supplied value for the binder.
#guard (produce empty (letExpr truth (input aliasSym))).map (fun g => (g false, g true)) == some (true, true)
-- Shadow a key, not a full Sym. The RHS sees the old value; the body sees its negation.
private def shadowing : PE := letExpr (.mk [] .boolean (.not (input s))) (input aliasSym)
#guard (produce outer shadowing).map (fun g => (g false, g true)) == some (true, false)
#guard (Bmc.CoreGuard.produce outer (input aliasSym)).map (fun g => (g false, g true)) == some (false, true)
#guard (produce outer (letExpr truth (input other))).map (fun g => g false) == some false
#guard (produce empty shadowing).isNone -- the binder is not available in its own RHS
#guard (produce empty (letExpr (letExpr truth truth) truth)).isNone
#guard (produce empty (letExpr truth (letExpr truth truth))).isNone
#guard (produce empty (.mk [] .boolean (.let_ (.mk [] (.base (none, .boolean))) truth truth))).isNone
#guard (produce empty (.mk [] .boolean (.let_ (.mk [] (.base (some s, .unit))) truth truth))).isNone
#guard (produce empty (.mk [] .unit (.let_ pattern truth truth))).isNone
#guard (produce empty (letExpr (.mk [] .unit (.val .unit)) truth)).isNone

-- Pipeline regression with a fresh binder derived from another SSA value.
private def ssaPred : PE := letExpr (.mk [] .boolean (.not (input other))) (input aliasSym)
private def fence : EE := .mk [] (.action (.mk .pos (.mk .unknown () (.fence .seqCst))))
private def expr : EE := .mk [] (.if_ ssaPred fence fence)
private def facts : Bmc.CoreAdapter.Facts Codec.wireModel Unit Core.BaseType Sym Bool where
  leaf p _ := match p with
    | [0] => some ⟨1, "then"⟩
    | [1] => some ⟨2, "else"⟩
    | _ => none
  condition _ := produce (fun t => if t.key = other.key then some id else none)

#guard match Bmc.CoreAdapter.lowerPreexec facts expr ⟨[], [], []⟩ with
  | .ok p => activeB p false 1 && !(activeB p false 2) && !(activeB p true 1) && activeB p true 2
  | .error _ => false

end Silmaril.Tests.Cerberus.BmcCoreLet
