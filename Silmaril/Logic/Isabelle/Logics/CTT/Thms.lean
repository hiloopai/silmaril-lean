module

public import Silmaril.Logic.Isabelle.Logics.CTT.Native
public import Silmaril.Logic.Isabelle.Logics.CTT.Uniform
import Silmaril.Proofs.Logic.Isabelle.Logics.CTT.Native
import Silmaril.Proofs.Logic.Isabelle.Logics.CTT.Uniform

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.CTT

open CategoryTheory Institution TypeTheory.ExtensionalMLTT

universe u

/-- All members of any formed type are object-equal in the release. -/
theorem collapse {Γ A a b} (hA : proves false true [] (.form Γ A))
    (ha : proves false true [] (.elem Γ a A)) (hb : proves false true [] (.elem Γ b A)) :
    proves false true [] (.eqelem Γ a b A) :=
  (derives_iff ..).1 (Proofs.Logic.Isabelle.Logics.CTT.collapse
    ((derives_iff ..).2 hA) ((derives_iff ..).2 ha) ((derives_iff ..).2 hb))

namespace Native

/-- Includes every annotation and every type in the context. -/
theorem usesBelow {j q} (h : Corresponds j q) : q.UsesBelow 0 :=
  Proofs.Logic.Isabelle.Logics.CTT.usesBelow h

/-- Uniform in the universe lookup, including every actual finite tower. -/
theorem satisfaction_iff (red : Bool) (U : ℕ → ZFSet.{u}) {j q} (h : Corresponds j q) :
    ((rooms.{u} (presentation true red)).obj Ground.signature).Sat (setModel red) (sentence j) ↔
      q.ValidIn U :=
  (setModel_iff red j).trans (Proofs.Logic.Isabelle.Logics.CTT.native_iff U h)

theorem num_rep {xs Γ k} (n : ℕ) : Rep xs Γ (Expr.num n) (numeral (k := k) n) :=
  Proofs.Logic.Isabelle.Logics.CTT.num_rep n

/-- Native bounded derivability, not merely validity. -/
theorem numeral_equality_iff (red : Bool) (n m : ℕ) :
    proves true red [] (.eqelem [] (Expr.num n) (Expr.num m) .nat) ↔
      ECtx.JEqB 1 ∅ .nil .nats (numeral n) (numeral m) :=
  (Proofs.Logic.Isabelle.Logics.CTT.num_iff red n m).trans
    (Proofs.Logic.Isabelle.Logics.CTT.native_num_iff n m).symm

theorem numeral_identity_iff (red : Bool) (n m : ℕ) :
    proves true red [] (.elem [] .eq (.id .nat (Expr.num n) (Expr.num m))) ↔
      ECtx.JEqB 1 ∅ .nil (.id .nats (numeral n) (numeral m))
        (.refl (numeral n)) (.refl (numeral n)) :=
  (Proofs.Logic.Isabelle.Logics.CTT.proof_num red n m).trans
    (Proofs.Logic.Isabelle.Logics.CTT.native_proof_num n m).symm

theorem native_zero_ne_one : ¬ ECtx.JEqB 1 ∅ .nil .nats .zero (.succ .zero) :=
  fun h => Nat.zero_ne_one ((Proofs.Logic.Isabelle.Logics.CTT.native_num_iff 0 1).mp h)

/-- Quoted judgments with a native representative. -/
def represented : Set (Pure.Sentence Ground.signature) :=
  {p | ∃ q j, Corresponds j q ∧ sentence j = p}

noncomputable def translate (p : ↥represented) : Finite.Sentence 0 :=
  ⟨p.property.choose, usesBelow p.property.choose_spec.choose_spec.1⟩

/-- Pure satisfaction restricted to the common judgment language and
the graph interpretation. -/
noncomputable abbrev fragmentRoom (red : Bool) :=
  Image.room ((rooms.{u} (presentation true red)).obj Ground.signature)
    represented {setModel red}

noncomputable abbrev fragment (red : Bool) :=
  Syntactic.oneSignature (fragmentRoom.{u} red)

/-- Every zero-level tower agrees on the common language. -/
theorem translated_iff (red : Bool) (T : SetTheory.FiniteTower.{u} 0) (p : ↥represented) :
    (Finite.room 0).Sat (Discrete.mk T) (translate p) ↔
      ((rooms.{u} (presentation true red)).obj Ground.signature).Sat (setModel red) p.val :=
  (satisfaction_iff red T.U p.property.choose_spec.choose_spec.1).symm.trans
    (iff_of_eq (congrArg _ p.property.choose_spec.choose_spec.2))

noncomputable def toMLTT (red : Bool) : Inst.CoHom (fragment.{u} red) (Finite.bundled.{u} 0) where
  Φ := 𝟭 _
  ρ := Discrete.natTrans fun _ =>
    { sen := translate
      mod := Discrete.functor fun _ => Discrete.mk ⟨setModel red, rfl⟩
      sat M p := translated_iff red M.as p }

/-- A zero-level tower has no closure requirements. -/
def zeroTower : SetTheory.FiniteTower.{u} 0 :=
  ⟨fun _ => ∅, fun _ h => (Nat.not_lt_zero _ h).elim, fun _ h => (Nat.not_lt_zero _ h).elim⟩

theorem toMLTT_expansive (red : Bool) : (toMLTT.{u} red).ModelExpansive :=
  fun _ M => ⟨Discrete.mk zeroTower, congrArg Discrete.mk (Subtype.ext M.as.property.symm)⟩

theorem entails_iff (red : Bool) (H : Set ↥represented) (p : ↥represented) :
    (fragmentRoom.{u} red).Entails H p ↔ (Finite.room.{u} 0).Entails (translate '' H) (translate p) :=
  (toMLTT red).entails_iff (toMLTT_expansive red) (Discrete.mk ()) H p

/-- The same universe-free membership sentence in native syntax and in
the released CTT encoding. -/
def emptyTest : Finite.Sentence 0 := ⟨⟨.nil, .empty, .zero, .zero⟩, Nat.le_refl 0⟩

def emptySentence := sentence (w := false) (.elem [] .zero .empty)

theorem native_rejects (M : (Finite.room.{u} 0).Mod) :
    ¬ (Finite.room 0).Sat M emptyTest :=
  fun h => ZFSet.notMem_empty _ (h (fun _ => ∅) trivial).2

theorem source_accepts (M : ((rooms.{u} axioms).obj Ground.signature).Mod) :
    ((rooms axioms).obj Ground.signature).Sat M emptySentence :=
  logic_sound.{u} axioms _ _ _ empty_inhabited M (by rintro _ ⟨_, h, _⟩; cases h)

/-- Neither direction of a room comparison at the encoding signature can
identify the two membership judgments, even without model expansiveness. -/
theorem no_to_source (f : Finite.room.{u} 0 ⟶ (rooms.{u} axioms).obj Ground.signature) :
    f.sen emptyTest ≠ emptySentence := by
  intro e
  have s := f.sat (shapeModel false true) emptyTest
  exact native_rejects _ (s.1 (e.symm ▸ source_accepts _))

theorem no_from_source (f : (rooms.{u} axioms).obj Ground.signature ⟶ Finite.room.{u} 0) :
    f.sen emptySentence ≠ emptyTest := by
  intro e
  have s := f.sat (Discrete.mk zeroTower) emptySentence
  exact native_rejects _ (e ▸ s.2 (source_accepts _))

end Native

namespace Uniform

variable (D : Domain) (red : Bool)

theorem native_iff (U : ℕ → ZFSet.{u}) {j : Judgment false} {q}
    (h : Native.Corresponds (restore D j) q) :
    ((rooms.{u} (presentation D false red)).obj Ground.signature).Sat (model D red) (sentence j) ↔
      q.ValidIn U :=
  (model_iff D red j).trans (Proofs.Logic.Isabelle.Logics.CTT.native_iff U h)

theorem numeral_equality_iff (n m : ℕ) :
    proves D false red [] (.eqelem [] (Expr.num n) (Expr.num m) .nat) ↔
      ECtx.JEqB 1 ∅ .nil .nats (Native.numeral n) (Native.numeral m) :=
  (Proofs.Logic.Isabelle.Logics.CTT.Uniform.num_iff D red n m).trans
    (Proofs.Logic.Isabelle.Logics.CTT.native_num_iff n m).symm

theorem numeral_identity_iff (n m : ℕ) :
    proves D false red [] (.elem [] .eq (.id .nat (Expr.num n) (Expr.num m))) ↔
      ECtx.JEqB 1 ∅ .nil (.id .nats (Native.numeral n) (Native.numeral m))
        (.refl (Native.numeral n)) (.refl (Native.numeral n)) :=
  (Proofs.Logic.Isabelle.Logics.CTT.Uniform.proof_num D red n m).trans
    (Proofs.Logic.Isabelle.Logics.CTT.native_proof_num n m).symm

/-- λx. ⟨x,eq⟩ with its dependent result type, using ordinary source syntax. -/
theorem diagonal : proves naturals false true []
    (.elem [] (.lam (.pair (.var 0) .eq)) (.pi .nat (.sigma .nat (.id .nat (.var 1) (.var 0))))) :=
  Proofs.Logic.Isabelle.Logics.CTT.Uniform.diagonal

end Uniform
end Silmaril.Logic.Isabelle.Logics.CTT
