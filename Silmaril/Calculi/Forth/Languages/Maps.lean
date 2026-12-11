module

public import Silmaril.Calculi.Forth.Languages.Defs
import Silmaril.Proofs.Calculi.Forth.Languages.Maps

/-! # Functors between word languages and natural translations of programs -/

@[expose] public section

namespace Silmaril.Calculi.Forth

open CategoryTheory Alphabet

namespace RawLanguage

variable {R S : RawLanguage}

theorem lower_map (f : R ⟶ S) (ws : List R.Token) :
    S.lower (ws.map f.token) = mapCode f.model.map (R.lower ws) :=
  Languages.Proofs.naturalLower f ws

private theorem homExt {f g : R ⟶ S} (m : f.model = g.model) (t : f.token = g.token) :
    f = g := by cases f; cases g; cases m; cases t; rfl

/-- Every model map into a full language has a unique lift to a token map
when the target uses identity decoding. No injectivity of the source decoder is needed. -/
def homEquiv (R : RawLanguage) (X : Presentation) :
    (R ⟶ Presentation.raw.obj X) ≃ (R.model ⟶ X) where
  toFun f := f.model
  invFun f := ⟨f, Alphabet.mapWord f.map ∘ R.decode, fun _ => rfl⟩
  left_inv f := by
    refine homExt rfl ?_
    exact funext fun t => (f.comm t).symm
  right_inv _ := rfl

def programs : RawLanguage ⥤ Type where
  obj X := List X.Token
  map f := ↾(List.map f.token)
  map_id X := by ext ws : 3; exact List.map_id ws
  map_comp f g := by
    ext ws : 3
    change ws.map (g.token ∘ f.token) = (ws.map f.token).map g.token
    rw [List.map_map]

/-- Decode programs naturally into the explicit syntax of the underlying models. -/
def decoding : programs ⟶ expose ⋙ Presentation.forget ⋙ Alphabet.programs where
  app R := ↾R.lower
  naturality _ _ f := by ext ws : 3; exact lower_map f ws

theorem run_map (f : R ⟶ S) (n : Nat) (ws : List R.Token) (s : List R.model.sig.Atom) :
    S.run n (ws.map f.token) (s.map f.model.map.atom) =
      (R.run n ws s).map (mapOutcome f.model.map) := by
  unfold run
  rw [lower_map]
  exact Presentation.run_map f.model ⟨R.lower ws, s, []⟩ n

end RawLanguage

namespace Presentation

variable {X Y : Presentation}

/-- Tagged naming is reversible on individual tokens. The dictionaries
and step counts of the two interpretations still differ. -/
def wordEquiv (U : Alphabet) : U.Word ≃ NamedWord (namedSig U) where
  toFun := nameWord
  invFun
    | .inl a => .lit a
    | .inr (.original n) => .call n
    | .inr (.builtin p) => .prim p
    | .inr (.select y n) => .branch y n
  left_inv w := by cases w <;> rfl
  right_inv w := by rcases w with a | (n | p | ⟨y, n⟩) <;> rfl

def namedHom (f : X ⟶ Y) : X.named ⟶ Y.named where
  map := nameMap f.map
  dict := by exact Languages.Proofs.dict f
  prim := f.prim
  test := f.test

private theorem namedExt {f g : X.named ⟶ Y.named} (h : f.map = g.map) : f = g := by
  cases f; cases g; cases h; rfl

/-- Replace explicit operations and branches by symbols backed by native dictionary entries. -/
def hide : Presentation ⥤ NamedLanguage where
  obj := named
  map := namedHom
  map_id _ := by apply namedExt; exact Languages.Proofs.nameId
  map_comp f g := by apply namedExt; exact Languages.Proofs.nameComp f.map g.map

theorem nameCode_map {U V : Alphabet} (f : U ⟶ V) (ws : List U.Word) :
    nameCode (mapCode f ws) = (nameCode ws).map (NamedWord.map (nameMap f)) :=
  Languages.Proofs.naturalCode f ws

/-- The code translation commutes with maps of data, user symbols and primitive indices. -/
def naming : forget ⋙ Alphabet.programs ⟶ hide ⋙ NamedLanguage.raw ⋙ RawLanguage.programs where
  app _ := ↾nameCode
  naturality _ _ f := by ext ws : 3; exact nameCode_map f.map ws

end Presentation

/-- Compile arbitrary decoded tokens into the atom-and-symbol language. -/
def RawLanguage.hide : RawLanguage ⥤ NamedLanguage := expose ⋙ Presentation.hide

theorem NamedLanguage.run_map {X Y : NamedLanguage} (f : X ⟶ Y) (n : Nat)
    (ws : List (NamedWord X.sig)) (s : List X.sig.Atom) :
    Y.run n (ws.map (NamedWord.map f.map)) (s.map f.map.atom) =
      (X.run n ws s).map (mapOutcome f.map) :=
  RawLanguage.run_map (NamedLanguage.raw.map f) n ws s

end Silmaril.Calculi.Forth
