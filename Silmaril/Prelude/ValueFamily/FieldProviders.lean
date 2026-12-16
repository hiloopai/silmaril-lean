module

public import Silmaril.Prelude.ValueFamily.FieldLayouts
public import Silmaril.Prelude.ValueFamily.Slots
public import Silmaril.Prelude.CReflect.Typed

/-! # Typed providers and declaration order for C aggregates -/

@[expose] public section
namespace Silmaril.ValueFamily

variable {Fam : Type _} {A ι : Type} (abi : A) (F : Fam) [Family.{_,0,0} F] [Ordered F] [Labels F]

/-- The slot index is the original tag. Missing labels display as ordinal numbers prefixed by #. -/
abbrev orderedSlots : CReflect.Slots where
  count := Ordered.count F
  Index := Tag F
  toFin := toFin F
  fromFin := fromFin F
  from_to := Ordered.from_to
  to_from := Ordered.to_from
  name t := (label? F t).getD ("#" ++ toString (toFin F t).val)
  type := El F

instance : SlotMap F (orderedSlots F) where
  count_eq := rfl
  type_eq t := by simp [orderedSlots, fromFin, toFin, Ordered.from_to]
  label_eq t n h := by simp [orderedSlots, fromFin, toFin, Ordered.from_to, h]

def fieldProvider [l : FieldLayouts abi F] [r : FieldTrees abi F ι] (t : Tag F) :
    CReflect.Provider (El F t) ι (.explicit abi) :=
  @CReflect.Provider.explicit _ _ _ abi (l.atTag t) (r.atTag t)

open CReflect (FieldProviders Profile Provider Slots)
variable {s : Slots} [m : SlotMap F s] {p : Profile}

/-- Reindex the captured dictionaries, transporting them along the certified type equality. -/
abbrev SlotMap.atProvider (ps : FieldProviders p ι s) (t : Tag F) : Provider (El F t) ι p :=
  SlotMap.atTag F s (H := fun X => Provider X ι p) ps t

private theorem cast_layout {X Y : Type} (eq : X = Y) (x : Provider X ι p) :
    (eq ▸ x : Provider Y ι p).layout = x.layout := by cases eq; rfl

theorem SlotMap.atProvider_layout (ps : FieldProviders p ι s) (t : Tag F) :
    (SlotMap.atProvider F ps t).layout = (ps (SlotMap.index F s t)).layout :=
  cast_layout (m.type_eq t).symm _

private theorem cast_tree {X Y : Type} (eq : X = Y) (x : Provider X ι p) :
    (eq ▸ x : Provider Y ι p).tree = x.tree := by cases eq; rfl

theorem SlotMap.atProvider_tree (ps : FieldProviders p ι s) (t : Tag F) :
    (SlotMap.atProvider F ps t).tree = (ps (SlotMap.index F s t)).tree :=
  cast_tree (m.type_eq t).symm _

variable (ps : FieldProviders (.explicit abi) ι s)

abbrev layoutDictionary {abi : A} {X : Type} (r : Provider X ι (.explicit abi)) :
    HasLayoutIn abi X :=
  match r with
  | @Provider.explicit _ _ _ _ layout _ => layout

abbrev treeDictionary {abi : A} {X : Type} (r : Provider X ι (.explicit abi)) :
    @HasLayoutTreeIn _ abi X ι (layoutDictionary r) :=
  match r with
  | @Provider.explicit _ _ _ _ _ tree => tree

abbrev FieldLayouts.ofProviders : FieldLayouts abi F :=
  ⟨fun t => layoutDictionary (SlotMap.atProvider F ps t)⟩

abbrev FieldTrees.ofProviders : @FieldTrees _ _ abi F _ ι (FieldLayouts.ofProviders abi F ps) :=
  @FieldTrees.mk _ _ abi F _ ι (FieldLayouts.ofProviders abi F ps)
    (fun t => treeDictionary (SlotMap.atProvider F ps t))

theorem fieldProvider_ofProviders (t : Tag F) :
    letI := FieldLayouts.ofProviders abi F ps
    letI := FieldTrees.ofProviders abi F ps
    fieldProvider abi F t = SlotMap.atProvider F ps t := by
  change @Provider.explicit _ _ _ abi (layoutDictionary _) (treeDictionary _) = _
  generalize SlotMap.atProvider F ps t = ref; cases ref; rfl

end Silmaril.ValueFamily
