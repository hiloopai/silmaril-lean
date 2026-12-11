module

public import Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Check.Bindings
public import Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Check.Curry
import Silmaril.Proofs.Logic.Lem.Datatype.Indexed.Ground.Client.Check.Curry
import Silmaril.Proofs.Logic.Lem.Datatype.Indexed.Ground.Client.Check.Saved

/-! # Exact translation of saved bodies and curried constructors -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client
open Core Adapter Elaboration

/-- Success identifies the output of the source-only translation, including
every instantiated reference and binder, with the saved destination. -/
theorem checkSavedWith?_generated {w v : World} {n} (ids : Names w.types v.types n) (go : Translator (w := w) (v := v) ids)
    (k : Key) (a : Shape n) (c : Certificate w v k (a.types ids.maps))
    (h : checkSavedWith? ids go k a = some c) :
    GeneratedBy ids go a c.src.body.erase c.dst.body.erase :=
  Proofs.generated ids go k a c h

theorem checkSaved?_generated {w v : World} {n} (ids : Names w.types v.types n) (rs : List (Binding w v ids))
    (k : Key) (a : Shape n) (c : Certificate w v k (a.types ids.maps))
    (h : checkSaved? ids rs k a = some c) :
    Generated ids rs a c.src.body.erase c.dst.body.erase :=
  checkSavedWith?_generated ids (translate? ids rs Fin.elim0) k a c h

variable {w v : World} {H : Header} {G : Group H} {heads : H.Index → TypeCtor}
  {P : Plan heads} {L : Labels G heads} {F : Fields P L}
  (same : Agrees H.old v.types w.types) (h : L.Realizes w.types) (r : F.group.Realizes v.types)
  (k : P.header.Index) (c : F.group.Tag k)
  (f : Includes w.runtime (indexed h k c)) (g : Includes v.runtime (regular r k c))
  (a : Constructor w.runtime (indexed h k c)) (b : Constructor v.runtime (regular r k c))

def Names.plan : Names w.types v.types P.names.length :=
  ⟨fun i => (Labels.self (heads (P.origin i)) (P.point i).widths).subst (P.point i).args,
    fun i => (P.header.self anchor i).subst Ty.param,
    .mk (fun i => (object same h r i).back)⟩

theorem Names.plan_maps : (Names.plan same h r).maps = object same h r := by
  funext i; unfold Names.maps Names.plan
  erw [Erased.out_mk]; rfl

def Constructor.ref {q : Focus w.types 0} (a : Constructor w.runtime q) : Ref w.frag 0 :=
  ⟨_, a.sym, q.args⟩

include f g in
theorem ctor {d} (Γ : Context w.types v.types d) :
    Elaborates w v Γ (Types.arrows (field same h r k c) (object same h r k))
      (.global a.ref) (.global b.ref) := by
  refine ⟨⟨a.term w.runtime _, b.term v.runtime _, ?_⟩, Ref.erase_term .., Ref.erase_term ..⟩
  intro ρ
  exact Proofs.function_back _ _ _ _ (constructor_back same h r k c f g a b ρ)

/-- One rule per constructor instance. The premises compare the
field coordinates, never the implementations of the two constructors. -/
def Binding.ctor (args : F.group.Slot k c → Shape P.names.length)
    (ok : ∀ j, (args j).types (object same h r) = field same h r k c j) : Binding w v (Names.plan same h r) where
  shape := Shape.arrows args (.site k)
  src := a.ref
  dst := b.ref
  valid := fun Γ => by
    rw [Names.plan_maps, Shape.types_arrows, funext ok]; exact Client.ctor same h r k c f g a b Γ

end Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client
