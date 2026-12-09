module

public import Silmaril.Semantics.MaurerUB.Comparison.Defs
import Silmaril.Proofs.Semantics.MaurerUB.Comparison

/-! Embedding commutes strictly with the silent section. For the padded
section the core transports operation names by conjugation, so the square
commutes by a natural isomorphism. -/

@[expose] public section

namespace Silmaril.Semantics.MaurerUB

open CategoryTheory
universe u

theorem silentSection_forget :
    silentSection.{u} ⋙ Machine.forgetToMemory = 𝟭 WithMemory := rfl

theorem embedding_forgetToMemory :
    Machine.embedding.{u} ⋙ Machine.forgetToMemory =
      MaurerMachine.Machine.forgetToMemory ⋙ memoryEmbedding := rfl

theorem embedding_silentSection :
    memoryEmbedding.{u} ⋙ silentSection = MaurerMachine.silentSection ⋙ Machine.embedding := rfl

/-- When the target has no aliases, the operation map determines the action map. -/
theorem Machine.hom_ext {H K : Machine.{u}} (inj : Function.Injective K.op)
    {f g : H ⟶ K} (e : f.toHom = g.toHom) : f = g :=
  Machine.Hom.ext e (funext fun a => inj
    ((f.map_op a).symm.trans ((congrArg (fun k => k.op (H.op a)) e).trans (g.map_op a))))

namespace Computer

variable (C : Computer.{u})

theorem exists_extension_iff :
    (∃ H : Machine, H.computer = C) ↔ Nonempty C.M :=
  ⟨fun ⟨H, e⟩ => e ▸ H.memory_nonempty, fun hm => ⟨C.silent hm, rfl⟩⟩

theorem nameAll_interpret (r : C.BooleanCell) :
    (C.nameAll r).interpret = 𝟭 C.StateObj :=
  C.stateFunctor_id

theorem total_nameAll (T : MaurerMachine.Computer.{u}) (r : T.BooleanCell) :
    (total T).nameAll ⟨r.encoding, r.cell, r.valid⟩ = Machine.total (T.nameAll r) := rfl

theorem extend_read (a : C.extend.A) (t : C.extend.State) : C.extend.read a t = false :=
  (C.extend.read_eq_iff a t false).mpr t.property.2

/-- Padding produces a defined negative reply exactly on defined steps. -/
theorem extend_reply (a : C.extend.A) (s : C.extend.State) :
    C.extend.reply a s = (C.extend.computer.step a s).map (fun _ => false) := by
  rw [Machine.reply, show C.extend.read a = fun _ => false from funext (C.extend_read a)]
  rfl

variable {C D : Computer.{u}}

noncomputable def extendMap (f : C ⟶ D) : C.extend ⟶ D.extend :=
  let g : Hom C.extend.computer D.extend.computer := C.extendIso.inv ≫ f ≫ D.extendIso.hom
  ⟨g, g.op, fun _ => rfl, fun a s => by
    rw [C.extend_reply, D.extend_reply, ← g.map_step, Option.map_map]
    rfl⟩

noncomputable def extension : Computer.{u} ⥤ Machine.{u} where
  obj C := C.extend
  map f := extendMap f
  map_id C := Machine.hom_ext (K := C.extend) (fun _ _ e => e) (by
    change C.extendIso.inv ≫ 𝟙 C ≫ C.extendIso.hom = 𝟙 _
    simp)
  map_comp {C} {D} {E} f g := Machine.hom_ext (K := E.extend) (fun _ _ e => e) (by
    change C.extendIso.inv ≫ (f ≫ g) ≫ E.extendIso.hom =
      (C.extendIso.inv ≫ f ≫ D.extendIso.hom) ≫ (D.extendIso.inv ≫ g ≫ E.extendIso.hom)
    simp)

noncomputable def extensionForgetIso : 𝟭 Computer.{u} ≅ extension ⋙ Machine.forget :=
  NatIso.ofComponents (fun C => C.extendIso) (fun {C D} f => by
    change f ≫ D.extendIso.hom = C.extendIso.hom ≫ C.extendIso.inv ≫ f ≫ D.extendIso.hom
    simp)

noncomputable def restrictMap (f : C.extend ⟶ D.extend) : C ⟶ D :=
  C.extendIso.hom ≫ Machine.forget.map f ≫ D.extendIso.inv

@[simp] theorem restrict_extend (f : C ⟶ D) : restrictMap (extendMap f) = f := by
  change C.extendIso.hom ≫ (C.extendIso.inv ≫ f ≫ D.extendIso.hom) ≫ D.extendIso.inv = f
  simp

@[simp] theorem extend_restrict (f : C.extend ⟶ D.extend) : extendMap (restrictMap f) = f := by
  apply Machine.hom_ext (K := D.extend) (fun _ _ e => e)
  let g : C.extend.computer ⟶ D.extend.computer := f.toHom
  change C.extendIso.inv ≫ (C.extendIso.hom ≫ g ≫ D.extendIso.inv) ≫ D.extendIso.hom = g
  simp

instance : extension.{u}.Full where
  map_surjective f := ⟨restrictMap f, extend_restrict f⟩

instance : extension.{u}.Faithful where
  map_injective h := Function.LeftInverse.injective restrict_extend h

variable (T : MaurerMachine.Computer.{u})

theorem total_extend_reply (a : (total T).extend.A) (s : (total T).extend.State) :
    (total T).extend.reply a s = some false := by
  rw [extend_reply]
  rfl

theorem extend_total_reply (a : (Machine.total T.extend).A) (s : (Machine.total T.extend).State) :
    (Machine.total T.extend).reply a s = some false :=
  congrArg some (T.extend_reply a s)

/-- Both routes pad the same states. The isomorphism translates the retained
operation identities to the core's conjugated operations and back. -/
noncomputable def compareExtension : (total T).extend ≅ Machine.total T.extend :=
  let i : (total T).extend.computer ≅ (Machine.total T.extend).computer :=
    (total T).extendIso.symm ≪≫ embedding.mapIso T.extendIso
  { hom := ⟨i.hom, Hom.op i.hom, fun _ => rfl,
      fun _ _ => (total_extend_reply T _ _).trans (extend_total_reply T _ _).symm⟩
    inv := ⟨i.inv, Hom.op i.inv, fun _ => rfl,
      fun _ _ => (extend_total_reply T _ _).trans (total_extend_reply T _ _).symm⟩
    hom_inv_id := Machine.hom_ext (K := (total T).extend) (fun _ _ e => e) i.hom_inv_id
    inv_hom_id := Machine.hom_ext (K := Machine.total T.extend) (fun _ _ e => e) i.inv_hom_id }

/-- The comparison respects every total morphism. -/
noncomputable def embeddingExtensionIso :
    embedding.{u} ⋙ extension ≅ MaurerMachine.Computer.extension ⋙ Machine.embedding :=
  NatIso.ofComponents compareExtension (fun {C D} f => by
    apply Machine.hom_ext (K := Machine.total D.extend) (fun _ _ e => e)
    exact Proofs.Semantics.MaurerUB.compare_naturality f)

end Computer
end Silmaril.Semantics.MaurerUB
