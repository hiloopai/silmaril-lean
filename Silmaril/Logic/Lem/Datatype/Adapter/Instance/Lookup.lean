module

public import Silmaril.Logic.Lem.Datatype.Adapter.Setup.Defs

/-! # Recover an allocated member at its individual argument profile -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Adapter
open Core Elaboration
variable {H : Header} {G : Group H} {D : TypeModel} {P : Prepared}

def Interpretation.registered (P : Prepared) : Interpretation G D → Prop
  | .regular _ => ∃ g ∈ P.families, g.schema = ⟨H, G⟩
  | .indexed (heads := cs) (L := L) _ => ∃ g ∈ P.indexed, g.schema = ⟨H, G, cs, L⟩

def Interpretation.inclusion : (h : Interpretation G D) → Pattern.Includes (basis D).reference h.model
  | .regular h => Adapter.inclusion h
  | .indexed h => indexedInclusion h

structure Active (P : Prepared) (D : TypeModel) where
  header : Header
  group : Group header
  law : Interpretation group D
  valid : law.registered P

def Active.focus (g : Active P D) (i : g.header.Index) (c : g.group.Tag i)
    (ν : Sizes (g.law.head i).numArity) {n} (σ : Fin (g.law.head i).arity → Ty n) : Focus D n :=
  ⟨g.header, g.group, g.law, i, c, ν, σ⟩

def Prepared.regularGroup (P : Prepared) (hd : D = P.types) (g : {g // g ∈ P.families}) : Active P D :=
  ⟨_, _, .regular (hd.symm ▸ P.realizes _ g.property), ⟨g, g.property, rfl⟩⟩

def Prepared.indexedGroup (P : Prepared) (hd : D = P.types) (g : {g // g ∈ P.indexed}) : Active P D :=
  ⟨_, _, .indexed (hd.symm ▸ P.realizesIndexed _ g.property), ⟨g, g.property, rfl⟩⟩

def Prepared.lookupGroup (P : Prepared) (hd : D = P.types) {α : Type} (f : Active P D → Option α) : Option α :=
  (P.families.attach.findSome? fun g => f (P.regularGroup hd g)) <|>
    (P.indexed.attach.findSome? fun g => f (P.indexedGroup hd g))

def Prepared.lookupCtor (P : Prepared) (hd : D = P.types) (key : Key) :
    Option (Σ g : Active P D, g.group.ConstructorId) :=
  P.lookupGroup hd fun g => (g.group.constructor? key).map (⟨g, ·⟩)

def Prepared.lookupField (P : Prepared) (hd : D = P.types) (key : Key) :
    Option (Σ g : Active P D, g.group.FieldId) :=
  P.lookupGroup hd fun g => (g.group.field? key).map (⟨g, ·⟩)

structure Arguments (c : TypeCtor) {n : Nat} (t : Ty n) where
  sizes : Sizes c.numArity
  args : Fin c.arity → Ty n
  eq : Ty.named c sizes args = t

theorem Arguments.subst_eq {c : TypeCtor} {n} {t : Ty n} (a : Arguments c t) :
    (Ty.named c a.sizes Ty.param).subst a.args = t := by
  rw [Ty.subst_named]; exact a.eq

def arguments? (c : TypeCtor) {n} : (t : Ty n) → Option (Arguments c t)
  | .named d ns ts => if e : d = c then by subst d; exact some ⟨ns, ts, rfl⟩ else none
  | _ => none

end Silmaril.Logic.Lem.Datatype.Adapter
