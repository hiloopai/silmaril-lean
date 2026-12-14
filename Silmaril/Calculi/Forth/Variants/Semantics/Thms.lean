module

public import Silmaril.Calculi.Forth.Variants.Semantics.Defs
public import Silmaril.Calculi.Forth.Institution.Languages.Thms
import Silmaril.Proofs.Calculi.Forth.Variants.Semantics.Finite

/-! # Satisfaction for compiled, effectful Forth implementations -/

@[expose] public section

namespace Silmaril.Calculi.Forth.Variants

open CategoryTheory Institution Silmaril.Logic.Institution.Observational

universe v
variable {m : Type → Type v} [Monad m] [LawfulMonad m] (O : Effects.Support m)
variable {A N P W : Type}

theorem Indexed.execM_iff (dict : Indexed.Table A N P) (rules : Effects.Rules A N P)
    (h : Effects.HandlerM m A P W) (hd : ∀ n, (dict n).map Array.toList = rules.dict n)
    (c : Indexed.Config A N P W) (o : Effects.Reply A W) :
    Effects.Exec rules (O.spec h) c.view o ↔
      ∃ n, O.returns (Indexed.runM dict rules.test h n c) (.inl o) :=
  Semantics.Proofs.execIndexed O dict rules h hd c o

namespace Dialect

theorem indexed_finite (D : Dialect m) (ws : List D.sig.Word) :
    (indexed O).behavior D ws = finite.behavior (D.system O) ws :=
  Semantics.Proofs.indexedEq O D ws

/-- A sparse compiled dictionary realizes the canonical indexed model. -/
theorem compiled_iff (p : Program A P) (test : A → Bool) (h : Effects.HandlerM m A P W)
    (st : Effects.Store A W) (o : Effects.Reply A W) :
    (st, o) ∈ (indexed O).behavior (ofProgram p test h) p.main ↔
      ∃ n, O.returns ((Indexed.compile p).runM test h n st) (.inl o) := by
  apply (Set.ext_iff.mp (indexed_finite O (ofProgram p test h) p.main) (st, o)).trans
  exact Indexed.execM_iff O _ ⟨p.dict, test⟩ h (Indexed.compile_dict p) ((Indexed.compile p).start st) o

variable {X : Alphabet} (M : Model X (sig (m := m)))

theorem behavior_model (ws : List X.Word) :
    M.behavior (indexed O) ws = (model O M).behavior finite ws :=
  indexed_finite O M.target (Alphabet.mapCode M.names ws)

theorem sat_model (φ : Institution.Sentence X) :
    M.Sat (indexed O) φ ↔ (model O M).Sat finite φ := by
  cases φ <;> simp only [Model.Sat, Sentence.Holds, behavior_model] <;> rfl

/-- Identity on alphabets and sentences. The model map takes the handler's
support. It commutes with reduct even for non-injective public name maps. -/
def toFinite {n : Type → Type} [Monad n] [LawfulMonad n] (S : Effects.Support n) :
    Silmaril.Logic.Institution.Inst.Hom (indexedInstitution S) finiteInstitution where
  Φ := 𝟭 Alphabet
  η.app _ := ⟨id, Discrete.functor (fun M => Discrete.mk (model S M)),
    fun M φ => sat_model S M.as φ⟩
  η.naturality _ _ _ := Silmaril.Logic.Institution.Corridor.ext rfl (Discrete.functor_ext fun _ => rfl)

variable {E : Dialect m} (f : M.target ⟶ E)
  (cover : Function.Surjective (Transport.store f.map.atom f.world))

include cover

/-- All target inputs have a source representative. No injectivity is needed. -/
theorem behavior_retarget (ws : List X.Word) :
    (M.retarget E f.map).behavior (indexed O) ws =
      observation f '' M.behavior (indexed O) ws := by
  change (indexed O).behavior E (Alphabet.mapCode (M.names ≫ f.map) ws) = _
  rw [Alphabet.mapCode_comp, Semantics.Proofs.image O f cover]; rfl

theorem sat_retarget (φ : Institution.Sentence X) (h : M.Sat (indexed O) φ) :
    (M.retarget E f.map).Sat (indexed O) φ := by
  cases φ <;> simp only [Model.Sat, Sentence.Holds, behavior_retarget O M f cover] at *
  · rw [h]
  · exact Set.image_mono h

theorem sat_retarget_iff (inj : Function.Injective (observation f)) (φ : Institution.Sentence X) :
    (M.retarget E f.map).Sat (indexed O) φ ↔ M.Sat (indexed O) φ := by
  simpa only [Sentence.map_id, id_eq, Model.Sat] using M.sat_map_iff (indexed O) id
    ((M.retarget E f.map).behavior (indexed O)) (observation f) inj
    (behavior_retarget O M f cover) φ

end Dialect
end Silmaril.Calculi.Forth.Variants
