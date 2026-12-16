module

public import Silmaril.Prelude.ValueFamily.Defs

/-! # Lawful assembly, arm recovery and tag discovery -/

@[expose] public section
namespace Silmaril.ValueFamily

variable {Fam FamG : Type _} {T : Type _} {F : Fam} [Family F]

/-- These two constructors are explicit to avoid circular instance search. -/
abbrev Intersection.ofFields (ops : ∀ t, ProjectField T F t) : Intersection T F :=
  ⟨fun t => (ops t).project⟩

abbrev Union.ofVariants (ops : ∀ t, InjectVariant T F t) : Union T F :=
  ⟨fun t => (ops t).inject⟩

/-- A weak view can select, repeat or forget tags. Only one direction
of the representation change is needed. -/
abbrev Intersection.reindex [Intersection T F] (G : FamG) [Family G]
    (pick : Tag G → Tag F) (convert : ∀ t, El F (pick t) → El G t) : Intersection T G :=
  ⟨fun t x => convert t (ValueFamily.project F (pick t) x)⟩

abbrev Union.reindex [Union T F] (G : FamG) [Family G]
    (pick : Tag G → Tag F) (convert : ∀ t, El G t → El F (pick t)) : Union T G :=
  ⟨fun t x => ValueFamily.inject F (pick t) (convert t x)⟩

section
variable [Intersection T F]

instance (priority := low) [p : Product T F] : PartialProduct T F where
  assemble? f := some (p.assemble f)
  project_assemble? f _ h t := by cases Option.some.inj h; exact p.project_assemble f t
  assemble?_project x := congrArg some (p.assemble_project x)

theorem PartialProduct.assemble?_iff [p : PartialProduct T F] (f : Tuple F) (x : T) :
    p.assemble? f = some x ↔ fields F x = f :=
  ⟨fun h => funext (p.project_assemble? f x h), fun h => h ▸ p.assemble?_project x⟩

theorem PartialProduct.fields_injective [p : PartialProduct T F] {x y : T}
    (h : fields F x = fields F y) : x = y :=
  Option.some.inj ((p.assemble?_project x).symm.trans ((congrArg p.assemble? h).trans (p.assemble?_project y)))

end

/-- A single test can exist even when the tags cannot be enumerated or discovered. -/
class CheckTag (T : Type _) (F : Fam) [Family F] (t : Tag F) where
  check : T → Bool

instance (priority := low) CheckTag.ofGetTag [GetTag T F] [DecidableEq (Tag F)] (t : Tag F) : CheckTag T F t :=
  ⟨fun x => decide (getTag F x = t)⟩

/-- The canonical test compares with the reported tag. Constructor agreement
additionally requires LawfulTag. Custom per-tag tests need their own evidence. -/
theorem CheckTag.ofGetTag_iff [GetTag T F] [DecidableEq (Tag F)] (t : Tag F) (x : T) :
    (ofGetTag (T := T) (F := F) t).check x = true ↔ getTag F x = t := by
  exact decide_eq_true_iff

theorem KnownArm.injective [Union T F] [k : KnownArm T F] (t : Tag F) {a b : El F t}
    (h : (inject F t a : T) = inject F t b) : a = b :=
  Option.some.inj ((k.recover_inject t a).symm.trans
    ((congrArg (k.recover? t) h).trans (k.recover_inject t b)))

theorem LawfulTag.disjoint [Union T F] [GetTag T F] [l : LawfulTag T F]
    {s t : Tag F} (ne : s ≠ t) (a : El F s) (b : El F t) :
    (inject F s a : T) ≠ inject F t b :=
  fun h => ne ((l.getTag_inject s a).symm.trans ((congrArg (getTag F) h).trans (l.getTag_inject t b)))

/-- Injected values can be discovered and recovered. Other values may still exist. -/
class LawfulVariant (T : Type _) (F : Fam) [Family F] [Union T F] [GetTag T F] [Variant T F] : Prop where
  unpack_inject : ∀ t a, unpack F (inject F t a : T) = ⟨t, a⟩

def Payload.at? [DecidableEq (Tag F)] (s : Payload F) (t : Tag F) : Option (El F t) :=
  if h : s.1 = t then some (h ▸ s.2) else none

section
variable [Union T F] [GetTag T F] [Variant T F]

instance (priority := low) [c : Coproduct T F] : LawfulVariant T F := ⟨c.unpack_inject⟩

instance (priority := low) [l : LawfulVariant T F] : LawfulTag T F :=
  ⟨fun t a => congrArg Sigma.fst (l.unpack_inject t a)⟩

theorem LawfulVariant.unpack_pack [l : LawfulVariant T F] (s : Payload F) :
    unpack F (pack F s : T) = s := l.unpack_inject s.1 s.2

instance (priority := low) [l : LawfulVariant T F] [DecidableEq (Tag F)] : KnownArm T F where
  recover? t x := (unpack F x).at? t
  recover_inject t a := by rw [l.unpack_inject]; simp [Payload.at?]

end
end Silmaril.ValueFamily
