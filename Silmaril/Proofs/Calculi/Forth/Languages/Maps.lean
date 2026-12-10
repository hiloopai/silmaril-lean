module

public import Silmaril.Calculi.Forth.Languages.Defs

public section

namespace Silmaril.Calculi.Forth.Languages.Proofs

open CategoryTheory Presentation Alphabet

variable {X Y Z : Alphabet}

private theorem alphabetExt {f g : X ⟶ Y} (a : f.atom = g.atom) (o : f.opcode = g.opcode)
    (n : f.name = g.name) : f = g := by
  cases f; cases g; cases a; cases o; cases n; rfl

theorem nameId : nameMap (𝟙 X) = 𝟙 (namedSig X) := by
  refine alphabetExt rfl rfl ?_
  funext n
  cases n <;> rfl

theorem nameComp (f : X ⟶ Y) (g : Y ⟶ Z) :
    nameMap (f ≫ g) = nameMap f ≫ nameMap g := by
  refine alphabetExt rfl rfl ?_
  funext n
  cases n <;> rfl

theorem naturalCode (f : X ⟶ Y) (ws : List X.Word) :
    nameCode (mapCode f ws) = (nameCode ws).map (NamedWord.map (nameMap f)) := by
  simp only [nameCode, mapCode, List.map_map]
  congr 1
  funext w
  cases w <;> rfl

theorem naturalLower {R S : RawLanguage} (f : R ⟶ S) (ws : List R.Token) :
    S.lower (ws.map f.token) = mapCode f.model.map (R.lower ws) := by
  simp only [RawLanguage.lower, mapCode, List.map_map]
  congr 1
  exact funext f.comm

theorem dict {U V : Presentation} (f : U ⟶ V) (n : (namedSig U.sig).Name) :
    V.named.model.machine.dict ((nameMap f.map).name n) =
      (U.named.model.machine.dict n).map (mapCode (nameMap f.map)) := by
  cases n with
  | builtin _ | select _ _ => rfl
  | original n =>
    simp only [NamedLanguage.model, named, nameMap, f.dict]
    cases U.machine.dict n with
    | none => rfl
    | some ws =>
      simp only [Option.map_some, Binding.lower, nameCode, mapCode, List.map_map]
      congr 2
      funext w
      cases w <;> rfl

end Silmaril.Calculi.Forth.Languages.Proofs
