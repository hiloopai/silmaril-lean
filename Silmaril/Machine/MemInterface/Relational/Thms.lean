module

public import Silmaril.Machine.MemInterface.Relational.Defs
import Silmaril.Proofs.Machine.MemInterface.Relational.Laws

/-!
# Laws for relational interface adapters

The two observation predicates compute pointwise on the complete lattice.
Composition preserves arbitrary joins in each argument. The ordinary category
on `RelInterface` uses these adapters as arrows. The faithful functor
`RelInterface.totalGraph` keeps the underlying interfaces unchanged.
-/

public section

universe uCmd uReply vCmd vReply wCmd wReply xCmd xReply

namespace Silmaril.Machine.MemInterface.Interface.RelHom

open CategoryTheory

variable {A : Interface.{uCmd, uReply}} {B : Interface.{vCmd, vReply}}
variable {C : Interface.{wCmd, wReply}} {D : Interface.{xCmd, xReply}} {ι : Sort*}

/-! ## Observation and inclusion -/

theorem le_iff (R S : RelHom A B) : R ≤ S ↔
    (∀ c d, R.request c d → S.request c d) ∧
    (∀ c d b a, R.reply c d b a → S.reply c d b a) := Iff.rfl

section Lattice

variable (R S : RelHom A B) (F : Set (RelHom A B)) (f : ι → RelHom A B)
variable (c : A.Cmd) (d : B.Cmd) (b : B.Reply d) (a : A.Reply c)

@[simp] theorem request_bot : ¬ (⊥ : RelHom A B).request c d := fun h => h

@[simp] theorem reply_bot : ¬ (⊥ : RelHom A B).reply c d b a := fun h => h

@[simp] theorem request_top : (⊤ : RelHom A B).request c d := trivial

@[simp] theorem reply_top : (⊤ : RelHom A B).reply c d b a := trivial

/-- Absence of requests suffices for bottom by support. -/
theorem eq_bot_iff : R = ⊥ ↔ ∀ c d, ¬ R.request c d :=
  ⟨fun h => h ▸ request_bot, fun h =>
    bot_unique ⟨h, fun c d _ _ p => h c d (R.support p)⟩⟩

/-- Top includes every request, even those with an empty reply fiber. -/
theorem eq_top_iff : R = ⊤ ↔ (∀ c d, R.request c d) ∧ (∀ c d b a, R.reply c d b a) :=
  ⟨fun h => h ▸ ⟨request_top, reply_top⟩, fun h =>
    top_unique ⟨fun c d _ => h.1 c d, fun c d b a _ => h.2 c d b a⟩⟩

@[simp] theorem request_sup :
    (R ⊔ S).request c d ↔ R.request c d ∨ S.request c d := Iff.rfl

@[simp] theorem reply_sup :
    (R ⊔ S).reply c d b a ↔ R.reply c d b a ∨ S.reply c d b a := Iff.rfl

@[simp] theorem request_inf :
    (R ⊓ S).request c d ↔ R.request c d ∧ S.request c d := Iff.rfl

@[simp] theorem reply_inf :
    (R ⊓ S).reply c d b a ↔ R.reply c d b a ∧ S.reply c d b a := Iff.rfl

@[simp] theorem request_sSup : (sSup F).request c d ↔ ∃ R ∈ F, R.request c d := Iff.rfl

@[simp] theorem reply_sSup : (sSup F).reply c d b a ↔ ∃ R ∈ F, R.reply c d b a := Iff.rfl

@[simp] theorem request_sInf : (sInf F).request c d ↔ ∀ R ∈ F, R.request c d := Iff.rfl

@[simp] theorem reply_sInf : (sInf F).reply c d b a ↔ ∀ R ∈ F, R.reply c d b a := Iff.rfl

@[simp] theorem request_iSup : (⨆ i, f i).request c d ↔ ∃ i, (f i).request c d := by
  simp [iSup]

@[simp] theorem reply_iSup : (⨆ i, f i).reply c d b a ↔ ∃ i, (f i).reply c d b a := by
  simp [iSup]

@[simp] theorem request_iInf : (⨅ i, f i).request c d ↔ ∀ i, (f i).request c d := by
  simp [iInf]

@[simp] theorem reply_iInf : (⨅ i, f i).reply c d b a ↔ ∀ i, (f i).reply c d b a := by
  simp [iInf]

end Lattice

/-! ## Total graphs -/

@[simp] theorem request_ofHom (f : Hom A B) (c : A.Cmd) (d : B.Cmd) :
    (ofHom f).request c d ↔ d = f.cmdMap c := Iff.rfl

theorem reply_ofHom (f : Hom A B) (c : A.Cmd) (d : B.Cmd) (b : B.Reply d) (a : A.Reply c) :
    (ofHom f).reply c d b a ↔ ∃ h : d = f.cmdMap c, f.replyMap c (h ▸ b) = a := Iff.rfl

@[simp] theorem reply_ofHom_cmdMap (f : Hom A B) (c : A.Cmd)
    (b : B.Reply (f.cmdMap c)) (a : A.Reply c) :
    (ofHom f).reply c (f.cmdMap c) b a ↔ f.replyMap c b = a :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨rfl, h⟩⟩

/-- Inclusion between graphs of total adapters forces equality, even with empty fibers. -/
@[simp] theorem ofHom_le_ofHom (f g : Hom A B) : ofHom f ≤ ofHom g ↔ f = g :=
  ⟨Proofs.Machine.MemInterface.Relational.eq_of_ofHom_le, fun h => h ▸ le_rfl⟩

theorem ofHom_injective : Function.Injective (ofHom : Hom A B → RelHom A B) :=
  fun f g h => (ofHom_le_ofHom f g).mp h.le

@[simp] theorem ofHom_id (A : Interface) : ofHom (𝟙 A) = id A := rfl

theorem ofHom_homComp (f : Hom A B) (g : Hom B C) :
    ofHom (f.comp g) = (ofHom f).comp (ofHom g) :=
  Proofs.Machine.MemInterface.Relational.ofHom_homComp f g

theorem ofHom_comp {A B C : Interface.{uCmd, uReply}} (f : A ⟶ B) (g : B ⟶ C) :
    ofHom (f ≫ g) = (ofHom f).comp (ofHom g) :=
  ofHom_homComp f g

/-! ## Composition -/

@[simp] theorem request_id (c d : A.Cmd) : (id A).request c d ↔ d = c := Iff.rfl

theorem reply_id (c d : A.Cmd) (b : A.Reply d) (a : A.Reply c) :
    (id A).reply c d b a ↔ ∃ h : d = c, (h ▸ b) = a := Iff.rfl

@[simp] theorem reply_id_self (c : A.Cmd) (b a : A.Reply c) :
    (id A).reply c c b a ↔ b = a := reply_ofHom_cmdMap (𝟙 A) c b a

@[simp] theorem request_comp (R : RelHom A B) (S : RelHom B C) (c : A.Cmd) (e : C.Cmd) :
    (R.comp S).request c e ↔ ∃ d, R.request c d ∧ S.request d e := Iff.rfl

@[simp] theorem reply_comp (R : RelHom A B) (S : RelHom B C)
    (c : A.Cmd) (e : C.Cmd) (rC : C.Reply e) (rA : A.Reply c) :
    (R.comp S).reply c e rC rA ↔ ∃ d rB, R.reply c d rB rA ∧ S.reply d e rC rB := Iff.rfl

/-- The witness for a reply also gives both legs of its request path. -/
theorem reply_comp_path {R : RelHom A B} {S : RelHom B C} {c e rC rA}
    (h : (R.comp S).reply c e rC rA) :
    ∃ d rB, R.request c d ∧ S.request d e ∧ R.reply c d rB rA ∧ S.reply d e rC rB :=
  let ⟨d, rB, hR, hS⟩ := h
  ⟨d, rB, R.support hR, S.support hS, hR, hS⟩

@[simp] theorem id_comp (R : RelHom A B) : (id A).comp R = R :=
  Proofs.Machine.MemInterface.Relational.id_comp R

@[simp] theorem comp_id (R : RelHom A B) : R.comp (id B) = R :=
  Proofs.Machine.MemInterface.Relational.comp_id R

theorem comp_assoc (R : RelHom A B) (S : RelHom B C) (T : RelHom C D) :
    (R.comp S).comp T = R.comp (S.comp T) :=
  Proofs.Machine.MemInterface.Relational.comp_assoc R S T

theorem comp_mono {R R' : RelHom A B} {S S' : RelHom B C} (h : R ≤ R') (k : S ≤ S') :
    R.comp S ≤ R'.comp S' :=
  ⟨fun _ _ ⟨d, p, q⟩ => ⟨d, h.1 _ _ p, k.1 _ _ q⟩,
   fun _ _ _ _ ⟨d, b, p, q⟩ => ⟨d, b, h.2 _ _ _ _ p, k.2 _ _ _ _ q⟩⟩

@[simp] theorem bot_comp (S : RelHom B C) : (⊥ : RelHom A B).comp S = ⊥ := by
  simp [eq_bot_iff]

@[simp] theorem comp_bot (R : RelHom A B) : R.comp (⊥ : RelHom B C) = ⊥ := by
  simp [eq_bot_iff]

theorem iSup_comp (f : ι → RelHom A B) (S : RelHom B C) :
    (⨆ i, f i).comp S = ⨆ i, (f i).comp S := by
  ext <;> simp only [request_comp, reply_comp, request_iSup, reply_iSup] <;> aesop

theorem comp_iSup (R : RelHom A B) (f : ι → RelHom B C) :
    R.comp (⨆ i, f i) = ⨆ i, R.comp (f i) := by
  ext <;> simp only [request_comp, reply_comp, request_iSup, reply_iSup] <;> aesop

theorem sSup_comp (F : Set (RelHom A B)) (S : RelHom B C) :
    (sSup F).comp S = sSup ((fun R => R.comp S) '' F) := by
  rw [sSup_eq_iSup', iSup_comp, sSup_image']

theorem comp_sSup (R : RelHom A B) (F : Set (RelHom B C)) :
    R.comp (sSup F) = sSup (R.comp '' F) := by
  rw [sSup_eq_iSup', comp_iSup, sSup_image']

theorem sup_comp (R R' : RelHom A B) (S : RelHom B C) :
    (R ⊔ R').comp S = R.comp S ⊔ R'.comp S := by
  rw [← sSup_pair, sSup_comp, Set.image_pair, sSup_pair]

theorem comp_sup (R : RelHom A B) (S S' : RelHom B C) :
    R.comp (S ⊔ S') = R.comp S ⊔ R.comp S' := by
  rw [← sSup_pair, comp_sSup, Set.image_pair, sSup_pair]

end Silmaril.Machine.MemInterface.Interface.RelHom

/-! ## Ordinary relational category -/

namespace Silmaril.Machine.MemInterface.RelInterface

open CategoryTheory

/-- Only the tagged objects use relational arrows. The category on `Interface`
continues to use total adapters. -/
instance instCategory : Category RelInterface.{uCmd, uReply} where
  Hom X Y := Interface.RelHom X.toInterface Y.toInterface
  id X := Interface.RelHom.id X.toInterface
  comp := Interface.RelHom.comp
  id_comp := Interface.RelHom.id_comp
  comp_id := Interface.RelHom.comp_id
  assoc := Interface.RelHom.comp_assoc

theorem id_eq (X : RelInterface) : 𝟙 X = Interface.RelHom.id X.toInterface := rfl

theorem comp_eq {X Y Z : RelInterface} (R : X ⟶ Y) (S : Y ⟶ Z) :
    R ≫ S = Interface.RelHom.comp R S := rfl

/-- Keep each underlying interface and send a total adapter to its two graphs. -/
@[expose] def totalGraph : Interface.{uCmd, uReply} ⥤ RelInterface.{uCmd, uReply} where
  obj := RelInterface.ofInterface
  map := Interface.RelHom.ofHom
  map_id := Interface.RelHom.ofHom_id
  map_comp := Interface.RelHom.ofHom_comp

@[simp] theorem totalGraph_obj (A : Interface) : totalGraph.obj A = RelInterface.ofInterface A := rfl

theorem totalGraph_map {A B : Interface} (f : A ⟶ B) :
    totalGraph.map f = Interface.RelHom.ofHom f := rfl

instance : totalGraph.{uCmd, uReply}.Faithful where
  map_injective h := Interface.RelHom.ofHom_injective h

end Silmaril.Machine.MemInterface.RelInterface
