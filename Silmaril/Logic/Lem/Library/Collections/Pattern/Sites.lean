module

public import Silmaril.Logic.Lem.Library.Collections.Adapter.Sites
public import Silmaril.Logic.Lem.Library.Strings.Pattern.Sites

/-! # Source registration of the inexhaustive Set family -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Patterns
open Core Elaboration

abbrev publication := Strings.Patterns.publication

def family (owner : Key) : Surface.DeclNode → Bool
  | .directive (.patternMatch .all false id [.ty a] [e, c] (some elim)) =>
    owner == ["Set"] && components id == ["set"] && a.val == "a" &&
      components e == ["empty"] && components c == ["singleton"] && components elim == ["set_case"]
  | _ => false

def singletonSlot : Slot :=
  mkSlot "Set" "singleton" 1 [⟨setType, 0⟩] (.arr (.param 0) (set (.param 0)))

/-- Require the actual selected inline set literal and its sole binder.
Leave the definition and its equality checks to the source linker. -/
def singletonBody (t : Surface.Target) : Surface.DeclNode → Bool
  | .value (.inline ts b) =>
    match Directives.Linker.paramsOf b, b.body.val with
    | [p], .set [x] => selected t ts && (simple p).any (fun y => Strings.Patterns.ident x y.1.val)
    | _, _ => false
  | _ => false

def checked (t : Surface.Target) (w : Frame) (s : Scope) : Bool :=
  s.path == ["Set"] && s.visible.typeAt ["set"] == some Sugar.Sets.head &&
    [Op.empty, .cases].all (fun o => Strings.Patterns.live w s o.slot.name o.profile.lower &&
      (s.exports.symbols.sources.lookup o.slot.key).any (· matches .spec ..)) &&
    Strings.Patterns.live w s "singleton" singletonSlot.selected.lower &&
    (s.exports.symbols.sources.lookup singletonSlot.key).any (singletonBody t)

/-- Resolve through the namespace of the use. A homonym in another
file does not become a Set constructor. -/
def registered? (ns : Namespace) (id : Surface.Path) : Option Bool := do
  let key := (← (ns.resolve id.root.span (components id)).toOption).val
  guard (key == Op.empty.slot.key || key == singletonSlot.key)
  guard ((Directives.Linker.sources ns id ["Set", "pattern_match family"]).any (family ["Set"]))
  return key == singletonSlot.key

end Silmaril.Logic.Lem.Library.Collections.Patterns
