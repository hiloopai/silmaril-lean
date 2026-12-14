module

public import Silmaril.Calculi.Forth.Control.Alphabet.Defs

/-! # Opcode maps through dictionary calls, routing and feedback -/

public section
namespace Silmaril.Calculi.Forth.Control.Proofs

open CategoryTheory
open Silmaril.Isotope.LambdaSSA (Tm Region)

variable {α Φ Ψ Ω : Type} {m : Nat} (f : Φ → Ψ) (g : Ψ → Ω)

private theorem prim_id (p : Prim Φ) : mapPrim id p = p := by cases p <;> rfl

private theorem prim_comp (p : Prim Φ) : mapPrim (g ∘ f) p = mapPrim g (mapPrim f p) := by
  cases p <;> rfl

private theorem name_id (a : Name α Φ) : mapName id a = a := by
  induction a using Name.rec
    (motive_2 := fun ws => mapBody id ws = ws) (motive_3 := fun w => mapWord id w = w) <;>
    simp only [mapName, mapWord, mapBody, prim_id, *]

private theorem name_comp (a : Name α Φ) : mapName (g ∘ f) a = mapName g (mapName f a) := by
  induction a using Name.rec
    (motive_2 := fun ws => mapBody (g ∘ f) ws = mapBody g (mapBody f ws))
    (motive_3 := fun w => mapWord (g ∘ f) w = mapWord g (mapWord f w)) <;>
    simp only [mapName, mapWord, mapBody, prim_comp, *]

theorem alphabetMap_id : alphabetMap α (id : Φ → Φ) = 𝟙 _ := by
  unfold alphabetMap
  rw [show mapName (α := α) (id : Φ → Φ) = id from funext name_id,
    show mapPrim (id : Φ → Φ) = id from funext prim_id]
  rfl

theorem alphabetMap_comp : alphabetMap α (g ∘ f) = alphabetMap α f ≫ alphabetMap α g := by
  unfold alphabetMap
  rw [show mapName (α := α) (g ∘ f) = mapName g ∘ mapName f from funext (name_comp f g),
    show mapPrim (g ∘ f) = mapPrim g ∘ mapPrim f from funext (prim_comp f g)]
  rfl

private theorem code_eq (p : Program α Φ) : Alphabet.mapCode (alphabetMap α f) p = mapBody f p := by
  induction p with
  | nil => rfl
  | cons w ws ih =>
    change Alphabet.mapWord (alphabetMap α f) w :: Alphabet.mapCode (alphabetMap α f) ws = mapWord f w :: mapBody f ws
    rw [ih]
    cases w <;> rfl

private theorem append (a b : Program α Φ) : mapBody f (a ++ b) = mapBody f a ++ mapBody f b := by
  rw [← code_eq, Alphabet.mapCode_append, code_eq, code_eq]

private theorem scope_map (p : Stack) (a : Program α Φ) :
    mapBody f (scope p a) = scope p (mapBody f a) := by
  simp only [scope, append, op, mapBody, mapWord, mapPrim]

private theorem choose_map (a b : Program α Φ) :
    mapBody f (choose a b) = choose (mapBody f a) (mapBody f b) := rfl

private theorem route_map (bs : Fin m → Program α Φ) :
    mapBody f (route bs) = route (fun i => mapBody f (bs i)) := by
  induction m with
  | zero => rfl
  | succ _ ih => simp only [route, append, op, choose_map, scope_map, ih, mapBody, mapWord, mapPrim]

private theorem term_map (a : Tm Φ) : mapBody (α := α) f (term a) = term (a.mapInstr f) := by
  induction a <;>
    simp only [Tm.mapInstr, term, append, choose_map, scope_map, op, mapBody, mapWord, mapPrim, *]

private theorem region_map (r : Region Φ) : mapBody (α := α) f (region r) = region (r.mapInstr f) := by
  induction r <;>
    simp only [Region.mapInstr, region, append, choose_map, scope_map, op, mapBody, mapWord, mapPrim,
      mapName, route_map, term_map, *]

theorem rename_entry (r : Region Φ) :
    Alphabet.mapCode (alphabetMap α f) (entry r) = entry (r.mapInstr f) := by
  simp only [code_eq, entry, openCode, append, op, mapBody, mapWord, mapPrim, scope_map, region_map]

theorem rename_compile (a : Fin m → Region Φ) :
    Alphabet.mapCode (alphabetMap α f) (compile a) = compile (fun i => (a i).mapInstr f) := by
  simp only [code_eq, compile, openCode, append, op, mapBody, mapWord, mapPrim, route_map, region_map]

end Silmaril.Calculi.Forth.Control.Proofs
