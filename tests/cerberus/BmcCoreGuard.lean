module

import Silmaril.Cerberus.Bmc.CoreGuard.Thms
meta import Silmaril.Cerberus.Bmc.CoreGuard.Defs
meta import Silmaril.Cerberus.Codec.Mem.Defs

namespace Silmaril.Tests.Cerberus.BmcCoreGuard

open Silmaril.Cerberus
open Bmc.CoreGuard Bmc.Preexec

private abbrev PE := Core.Pexpr Codec.wireModel Core.BaseType Sym
private abbrev EE := Core.Expr Codec.wireModel Unit Core.BaseType Sym
private def flag : Sym := ⟨⟨[]⟩, 17, .none⟩
private def truth : PE := .mk [] .boolean (.val .true)
private def falsity : PE := .mk [] .boolean (.val .false)
private def flagExpr : PE := .mk [] .boolean (.sym flag)
private def pred : PE := .mk [] .boolean (.if_ (.mk [] .boolean (.not flagExpr)) truth falsity)
private def bindings : Bindings Sym Bool := fun s => if s.key = flag.key then some id else none

#guard (produce bindings pred).map (fun g => (g false, g true)) == some (true, false)
#guard (produce bindings (.mk [] .unit (.val .true) : PE)).isNone
#guard (produce bindings (.mk [] .boolean (.val .unit) : PE)).isNone
#guard (produce bindings (.mk [] .boolean (.not (.mk [] .unit (.val .false))) : PE)).isNone
#guard (produce (σ := Bool) (fun _ => none) pred).isNone

-- A pure let is rejected even in an arm not selected at any valuation.
private def flagPattern : Core.Pattern Sym := .mk [] (.base (some flag, .boolean))
private def letPred : PE := .mk [] .boolean (.let_ flagPattern truth flagExpr)
#guard (produce bindings (.mk [] .boolean (.if_ truth truth letPred))).isNone

private def fence : EE := .mk [] (.action (.mk .pos (.mk .unknown () (.fence .seqCst))))
private def expr : EE := .mk [] (.if_ pred fence fence)
private def facts' : Bmc.CoreAdapter.Facts Codec.wireModel Unit Core.BaseType Sym Bool :=
  facts (fun path _ => match path with
    | [0] => some ⟨10, "then"⟩
    | [1] => some ⟨20, "else"⟩
    | _ => none) (fun path => if path.isEmpty then bindings else fun _ => none)

#guard match Bmc.CoreAdapter.lowerPreexec facts' expr ⟨[], [], []⟩ with
  | .ok p => ids p == [10, 20] && activeB p false 10 && !(activeB p false 20) &&
      !(activeB p true 10) && activeB p true 20
  | .error _ => false

#guard match Bmc.CoreAdapter.lowerPreexec facts' (.mk [] (.if_ letPred fence fence)) ⟨[], [], []⟩ with
  | .error (.missingCondition []) => true
  | _ => false

-- An effectful let wrapper does not populate the environment for its child.
private def wrapped : EE := .mk [] (.let_ flagPattern truth expr)
private def wrappedFacts : Bmc.CoreAdapter.Facts Codec.wireModel Unit Core.BaseType Sym Bool :=
  facts (fun path act => match path with
    | 0 :: rest => facts'.leaf rest act
    | _ => none) (fun _ _ => none)
#guard match Bmc.CoreAdapter.lowerPreexec wrappedFacts wrapped ⟨[], [], []⟩ with
  | .error (.missingCondition [0]) => true
  | _ => false

end Silmaril.Tests.Cerberus.BmcCoreGuard
