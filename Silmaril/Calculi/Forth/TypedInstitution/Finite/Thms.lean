module

public import Silmaril.Calculi.Forth.TypedInstitution.Thms
public import Silmaril.Calculi.Forth.Typed.Thms

/-! The finite and general fragments coincide over typed, ranked dictionaries.
More generally it suffices that every typed arrow admits a finite expansion. -/

@[expose] public section
namespace Silmaril.Calculi.Forth.TypedInstitution

open CategoryTheory Silmaril.Logic.Institution Typed

variable {T : Type} {X : Signature T} {i o : Shape T}

def Signature.Expandable (X : Signature T) : Prop :=
  ∀ {i o} (a : Arrow .general X i o), Nonempty (Finite X.spec X.bodies a.code i o)

theorem Signature.expandable_of_ranked (hd : DictTyped X.spec X.calls X.bodies)
    {rank : X.alphabet.Name → ℕ} (hr : Ranked X.calls X.bodies rank) : X.Expandable :=
  fun a => a.typed.elim fun p => p.finite hd hr

variable (h : X.Expandable)

def Arrow.expand (a : Arrow .general X i o) : Arrow .finite X i o :=
  ⟨a.code, a.typed, fun _ => h a⟩

def expand : Programs .general X ⥤ Programs .finite X where
  obj p := ⟨p.shape⟩
  map a := Arrow.expand h a

def programsIso : Cat.of (Programs .finite X) ≅ Cat.of (Programs .general X) where
  hom := (generalize X).toCatHom
  inv := (expand h).toCatHom

def Sentence.expand (s : Sentence .general X) : Sentence .finite X :=
  ⟨s.input, s.output, s.assertion.map (Arrow.expand h)⟩

theorem Sentence.expand_include (s : Sentence .finite X) : s.include.expand h = s := by
  obtain ⟨_, _, s⟩ := s
  cases s <;> rfl

theorem Sentence.include_expand (s : Sentence .general X) : (s.expand h).include = s := by
  obtain ⟨_, _, s⟩ := s
  cases s <;> rfl

variable {D : Type*} {sig : D → Signature T} (B : Observation .general sig)

/-- At an expandable public signature the inclusion corridor has an inverse. -/
def Observation.roomIso : B.finite.room X ≅ B.room X where
  hom := B.toGeneral.ρ.app X
  inv := ⟨Sentence.expand h, 𝟭 _, fun m s => by
    obtain ⟨_, _, s⟩ := s
    cases s <;> rfl⟩
  hom_inv_id := Corridor.ext (funext (Sentence.expand_include h)) rfl
  inv_hom_id := Corridor.ext (funext (Sentence.include_expand h)) rfl

/-- Naturality on any diagram of expandable public signatures. -/
def Observation.expandableIso {C : Type*} [Category* C] (F : C ⥤ Signature T)
    (ok : ∀ c, (F.obj c).Expandable) : F ⋙ B.finite.rooms ≅ F ⋙ B.rooms :=
  NatIso.ofComponents (fun c => B.roomIso (ok c)) (fun {_ _} f => B.toGeneral.ρ.naturality (F.map f))

end Silmaril.Calculi.Forth.TypedInstitution
