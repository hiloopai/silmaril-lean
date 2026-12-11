module

public import Silmaril.Logic.Lem.Classes.Grouping.Scoped.Thms
public import Silmaril.Logic.Lem.Classes.Reconstruction.Linked.Thms
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Mixed.Thms

/-! # Scoped keys at the original installation of a class-managed definition -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Grouping.Scoped
open Core Lem.Reconstruction Lem.Reconstruction.Expression
open Classes.Reconstruction.Linked (Source Definition qualified locals namedTerm namedValues)
open Elaboration (Key)
variable {t : Surface.Target} {ss : Elaboration.Sources} (d : CrossTarget.Spine t ss)
    (path : Key) (sig : Elaboration.Signature) (needs : List (Requirement sig.params.length))

/-- Keep the earlier world and ordered dictionary telescope from the
scheduled installation. All grouping checks refer to this source. -/
structure Installed where
  source : Source d path sig needs
  key : Elaboration.Shape.Scheme sig.scheme
  grouped : source.job.source.grouping? = some ⟨sig.scheme, key⟩
  body : Definition source (X := Form source.world source.context source.ns sig.params) code ready
  tracks : Shape.Tracks (Elaboration.Shape.sourceScheme source.world source.ns) rule body.result.tree (.empty _) key

def installed? (fuel := 128) : Option (Installed d path sig needs) := do
  let u ← Classes.Reconstruction.Linked.source? d path sig needs fuel
  match h : u.job.source.grouping? with
  | none => none
  | some g =>
    match eq : g.at? sig.scheme with
    | none => none
    | some k => do
      let q := qualified sig needs
      let some v := Classes.Reconstruction.openArgs? (a := sig.result) (q.domains Ty.param) u.term | none
      let site := Site.mk (Adapter.slots q) (locals q) u.rhs.val sig.result
      let guess := Shape.hint (Link.view u.world (u.context.names u.world)) u.ns sig.params fuel
      let ⟨r, ok⟩ ← Shape.read? u.ns guess (proposer u.world u.context u.ns fuel) plan fuel
        site (.empty _) k (namedTerm q v.val)
      return ⟨u, k, h.trans (congrArg some ((g.at?_iff sig.scheme k).mp eq)), ⟨v,r⟩, ok⟩

namespace Installed
variable {d path sig needs} (v : Installed d path sig needs) (θ : TyEnv sig.params.length)

theorem typed :
    let u := v.source
    Shape.Typed (registered u.world.lookup) (Elaboration.Shape.sourceScheme u.world u.ns) u.ns sig.params
      (rule (w := u.world) (ctx := u.context) (ns := u.ns))
      (Adapter.slots (qualified sig needs)) (locals (qualified sig needs)) (.empty _) u.rhs.val v.key :=
  v.tracks.typing

theorem lowers : Elaboration.Lowers v.source.world v.source.ns sig.params (Adapter.slots (qualified sig needs))
    (locals (qualified sig needs)) v.source.rhs.val sig.result (namedTerm (qualified sig needs) v.body.opened.val).erase :=
  v.body.result.lowers (licensed d.classes v.source.origin.site.rules rfl)

def denote (xs : @Env _ _ d.types θ ((qualified sig needs).domains Ty.param)) : @Val _ d.types θ sig.result :=
  letI := d.types
  let M := v.source.world.runtimeAt v.source.origin.site.types
  v.body.result.tree.denote M θ (meaning M θ) (namedValues (qualified sig needs) xs)

theorem denotes (xs : @Env _ _ d.types θ ((qualified sig needs).domains Ty.param)) :
    letI := d.types
    Curried.uncurry θ _ sig.result (v.source.value.apply θ) xs = v.denote θ xs :=
  let h := Read.Mixed.constructorsAt v.source.world v.source.origin.site.types v.source.origin.site.rules
  v.body.denotes θ _ h.1 h.2 (realizes _ θ h.1) xs

end Installed
end Silmaril.Logic.Lem.Classes.Grouping.Scoped
