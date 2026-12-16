module

public import Silmaril.SSA.KrishnaswamiProtocols.Seg.ElgotFreyd.Defs
import Silmaril.Proofs.SSA.KrishnaswamiProtocols.Seg.ElgotFreyd

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/ElgotFreyd.lean
   Revision 1e57f9a6d08ccf249e943f48566cb0243248574f. See docs/ssa/ssa-v2/krishnaswami-protocols.md. -/

@[expose] public section

universe a u v

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Nom

namespace ElgotMonad

variable {𝔸 : Type a} [DecidableEq 𝔸] (M : ElgotMonad.{a, u, v} 𝔸)

section Plain

variable {D X Y Z : Type u} [Nominal 𝔸 D] [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

/-- A function with finite support and then an admissible map, in sequence. -/
theorem bind_pure_bind (m : M.T X) {t : X → Y} (ht : FsFun 𝔸 t) {l : Y → M.T Z} (hl : M.Adm l) :
    M.bind (M.bind m fun x => M.ret (t x)) l = M.bind m fun x => l (t x) :=
  proof_bind_pure_bind M m ht hl

/-- **Strength**, from naturality and uniformity: iteration beside a parameter. -/
theorem dagger_str {f : X → M.T (Y ⊕ X)} (hf : M.Adm f) (d : D) (x : X) :
    M.bind (M.dagger f x) (fun y => M.ret (d, y)) =
      M.dagger (fun q : D × X => M.bind (f q.2)
        (Sum.elim (fun y => M.ret (Sum.inl (q.1, y))) fun x' => M.ret (Sum.inr (q.1, x'))))
        (d, x) :=
  proof_dagger_str M hf d x

end Plain


variable {A B C Δ : NomCat.{a, u} 𝔸}

open Distributive in
/-- The Freyd category of a complete Elgot monad on nominal sets. -/
def toFreyd : Freyd.{max u v} (NomCat.{a, u} 𝔸) where
  Hom := M.KHom
  comp f g := M.kcomp f g
  J u := M.kJ u
  act Δ _ _ f := M.kact Δ f
  copair f g := M.kcopair f g
  id_comp := by exact (proof_toFreyd M).id_comp
  comp_id := by exact (proof_toFreyd M).comp_id
  assoc := by exact (proof_toFreyd M).assoc
  J_comp := by exact (proof_toFreyd M).J_comp
  act_comp := by exact (proof_toFreyd M).act_comp
  act_J := by exact (proof_toFreyd M).act_J
  act_natural := by exact (proof_toFreyd M).act_natural
  act_unit := by exact (proof_toFreyd M).act_unit
  act_assoc := by exact (proof_toFreyd M).act_assoc
  inl_copair := by exact (proof_toFreyd M).inl_copair
  inr_copair := by exact (proof_toFreyd M).inr_copair
  copair_ext := by exact (proof_toFreyd M).copair_ext
  zero_ext := by exact (proof_toFreyd M).zero_ext

open Distributive in
/-- **A complete Elgot monad on nominal sets is an Elgot Freyd category over the category of
nominal sets.** -/
def toElgotFreyd : ElgotFreyd.{max u v} (NomCat.{a, u} 𝔸) where
  toFreyd := M.toFreyd
  dagger f := M.kdagger f
  fixpoint := by exact (proof_toElgotFreyd M).fixpoint
  naturality := by exact (proof_toElgotFreyd M).naturality
  codiagonal := by exact (proof_toElgotFreyd M).codiagonal
  uniformity := by exact (proof_toElgotFreyd M).uniformity
  strength := by exact (proof_toElgotFreyd M).strength

/-- The indexed Elgot Freyd category of a complete Elgot monad on nominal sets. -/
def toIndexed : IndexedElgotFreyd.{max u v} (NomCat.{a, u} 𝔸) := M.toElgotFreyd.toIndexed

end ElgotMonad

end SSA
