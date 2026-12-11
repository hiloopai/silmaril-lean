module

public import Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Check.Guard.Payload
public import Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Check.Guard.Translate
import Silmaril.Proofs.Logic.Lem.Datatype.Indexed.Ground.Client.Check.Guard.View

/-! # Checked nominal pattern rules for finite ground specializations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client
open Core Adapter Elaboration Guard

variable {w v : World} {H : Header} {G : Group H} {heads : H.Index → TypeCtor}
  {P : Plan heads} {L : Labels G heads} {F : Fields P L}
  (same : Agrees H.old v.types w.types) (h : L.Realizes w.types) (r : F.group.Realizes v.types)
  (k : P.header.Index) (c : F.group.Tag k)
  (f : Includes w.runtime (indexed h k c)) (g : Includes v.runtime (regular r k c))

def Binding.tag : Binding w v (Names.plan same h r) where
  shape := .arr (.site k) .bool
  src := tagRef _ f
  dst := tagRef _ g
  valid := fun Γ => by rw [Names.plan_maps]; exact Guard.Proofs.tag same h r k c f g Γ

/-- A pattern selects one right-associated payload. The constructor
and the selector use the same coordinate for each field. -/
def Guard.Selector.payload (args : F.group.Slot k c → Shape P.names.length)
    (ok : ∀ j, (args j).types (object same h r) = field same h r k c j) : Selector w v (Names.plan same h r) where
  input := .site k
  output := Shape.payload args
  src := selectorRef _ f
  dst := selectorRef _ g
  test := tagRef _ g
  valid := fun Γ _ _ _ => by
    rw [Names.plan_maps, Shape.payload_types, funext ok]
    exact Guard.Proofs.select same h r k c f g Γ

variable {n} (ids : Names w.types v.types n)
    (l : @Sugar.Library w.types _ w.runtime) (u : @Sugar.Library v.types _ v.runtime)
    (x y : Shape n)

def Program.fstOp {d} (Γ : Context w.types v.types d) (i j : Types w.types v.types) :
    Program w.runtime v.runtime Γ ((i.prod j).arr i) :=
  ⟨(Data.fst _ _).map (letI := w.types; l.data.hom), (Data.fst _ _).map (letI := v.types; u.data.hom), fun ρ => by
    simp only [run, Pattern.Includes.eval, Data.eval_fst]
    exact funext fun a => i.back.apply_symm_apply a.1⟩

def Binding.fst : Binding w v ids where
  shape := .arr (.prod x y) x
  src := ⟨_, (letI := w.types; l.data.hom _ .fst), args₂ (x.type ids.src) (y.type ids.src)⟩
  dst := ⟨_, (letI := v.types; u.data.hom _ .fst), args₂ (x.type ids.dst) (y.type ids.dst)⟩
  valid := fun Γ => by
    rw [ids.left, ids.left, ids.right, ids.right]
    exact ⟨Program.fstOp l u Γ (x.types ids.maps) (y.types ids.maps), rfl, rfl⟩

def Program.sndOp {d} (Γ : Context w.types v.types d) (i j : Types w.types v.types) :
    Program w.runtime v.runtime Γ ((i.prod j).arr j) :=
  ⟨(Data.snd _ _).map (letI := w.types; l.data.hom), (Data.snd _ _).map (letI := v.types; u.data.hom), fun ρ => by
    simp only [run, Pattern.Includes.eval, Data.eval_snd]
    exact funext fun a => j.back.apply_symm_apply a.2⟩

def Binding.snd : Binding w v ids where
  shape := .arr (.prod x y) y
  src := ⟨_, (letI := w.types; l.data.hom _ .snd), args₂ (x.type ids.src) (y.type ids.src)⟩
  dst := ⟨_, (letI := v.types; u.data.hom _ .snd), args₂ (x.type ids.dst) (y.type ids.dst)⟩
  valid := fun Γ => by
    rw [ids.left, ids.left, ids.right, ids.right]
    exact ⟨Program.sndOp l u Γ (x.types ids.maps) (y.types ids.maps), rfl, rfl⟩

end Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client
