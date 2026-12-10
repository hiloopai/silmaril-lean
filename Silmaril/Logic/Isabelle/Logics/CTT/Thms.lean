module

public import Silmaril.Logic.Isabelle.Logics.CTT.Native
import Silmaril.Proofs.Logic.Isabelle.Logics.CTT.Native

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

end Native
end Silmaril.Logic.Isabelle.Logics.CTT
