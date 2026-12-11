module

public import Silmaril.Logic.Lem.Library.Word.Agreement.Selected.Injection.Defs
import Silmaril.Proofs.Logic.Lem.Library.Word.Agreement.Selected.Injection

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Agreement.Selected.Injection
open Elaboration CrossTarget Core
variable {ss : Sources} (h : Standard.Linked .hol ss)

theorem meaning {z : (world h).frag.Const natural.scheme} {x : (world h).frag.Const Symbol.fromInt.scheme}
    {a : (world h).frag.Const widen}
    (jn : supplied h natural) (ji : supplied h .fromInt) (jw : Numbers.Agreement.provided h widenKey)
    (fn : (world h).lookup natural.key = some ⟨_,z⟩)
    (fi : (world h).lookup Symbol.fromInt.key = some ⟨_,x⟩)
    (fw : (world h).lookup widenKey = some ⟨_,a⟩) :
    (world h).runtime _ z = @Term.value _ (world h).types _ _ (world h).runtime (proxy x a) :=
  Proofs.meaning h jn ji jw fn fi fw

def get? (k : Key) (s : Scheme) :
    Option {x : (world h).frag.Const s // (world h).lookup k = some ⟨s,x⟩} := do
  let x ← Shallow.value? h.development k s
  if e : x.key = k then return ⟨x.symbol, (congrArg (world h).lookup e.symm).trans x.found⟩
  else none

/-- Compare the actual Isabelle body with a proved expansion of the
HOL4 external. Keep the two common operators during beta reduction. -/
def pair? (i : Standard.Linked .isabelle ss) (types : (world h).types = (world i).types)
    (ps : List (Compound.Pair (world h) (world i))) :
    Option (Compound.Registered (world h) (world i) natural.key) := do
  if ok : supplied h natural ∧ supplied h .fromInt ∧ Numbers.Agreement.provided h widenKey then
    let z ← get? h natural.key natural.scheme
    let x ← get? h Symbol.fromInt.key Symbol.fromInt.scheme
    let a ← get? h widenKey widen
    let ⟨s,y,fy,body,vy⟩ ← (world i).bodyAt natural.key
    if same : s = natural.scheme then (by
      subst s
      have lhs := meaning h ok.1 ok.2.1 ok.2.2 z.property x.property a.property
      exact (Compound.term? ps types (proxy x.val a.val) body 1 [Symbol.fromInt.key, widenKey]).map fun eq =>
        ⟨⟨_, z.val, y, Compound.symbols_agree lhs (funext vy) eq.down⟩, z.property, fy⟩)
    else none
  else none

end Silmaril.Logic.Lem.Library.Word.Agreement.Selected.Injection
