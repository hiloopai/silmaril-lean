module

public import Silmaril.SSA.CalculusInstitution.KleisliImage

/-!
# Two effectful instructions with an ordered result

Use Neel Krishnaswami's relations and powerset comparison over Set.
The mixed signature, identification of primitives and tests are new.
-/

@[expose] public section

namespace Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage.Examples

open CategoryTheory
open _root_.SSA (Sig Interp)
open _root_.SSA.Indexed (Profile Expr institution expressions expansion)
open _root_.SSA.TypeModel (rel)

/-- A binary pure instruction returns one bit. Each nullary effect
returns three bits. All four profiles use the same base sort. -/
abbrev packets : _root_.SSA.Indexed.Signature .mixed :=
  { Base := Unit, POp := Unit, EOp := Bool
    psrc := fun _ => .prod IndexedProducts.Profile.mixed.pair (fun _ => .atom ())
    ptrg := fun _ => .prod (n := 1) (.indexed (.inr rfl)) (fun _ => .atom ())
    esrc := fun _ => .prod IndexedProducts.Profile.mixed.nil Fin.elim0
    etrg := fun _ => .prod (n := 3) (.indexed (.inr rfl)) (fun _ => .atom ()) }

abbrev packetSig : Sig := Profile.expand packets

theorem packet_profiles :
    packetSig.psrc () = .prod (.base ()) (.base ()) ∧ packetSig.ptrg () = .base () ∧
    packetSig.esrc false = .unit ∧
    packetSig.etrg true = .prod (.base ()) (.prod (.base ()) (.base ())) :=
  ⟨rfl, rfl, rfl, rfl⟩

def merge : packets ⟶ packets :=
  InducedCategory.homMk { SigMap.identity packetSig with eop := fun _ => true }

/-- The two names return opposite bits at the first and last positions. -/
def packetInterp : Interp packetSig rel.{0} where
  base _ := Bool
  pop _ := ↾fun p => p.1 && p.2
  eop b _ := {(b, false, !b)}

def packetModel : Image Type packetSig :=
  ⟨⟨rel, rel_representable⟩, packetInterp⟩

/-- The pure functor into relations has a right adjoint. For stationary
sequences of relations no right adjoint exists. -/
theorem adjoint_contrast :
    (J rel.{0}.toIndexedFreyd).IsLeftAdjoint ∧
      ¬ (J (sequences rel.{0}).toIndexedFreyd).IsLeftAdjoint :=
  ⟨isLeftAdjoint_iff.mpr packetModel.bg.property,
    fun h => rel_unrepresented (isLeftAdjoint_iff.mp h PUnit)⟩

abbrev terms := expressions .mixed .imp

def call (b : Bool) : Expr .mixed packetSig .imp [] (packetSig.etrg b) :=
  .eop b (.tuple IndexedProducts.Profile.mixed.nil Fin.elim0 (fun i => Fin.elim0 i))

def wrapped (b : Bool) : Expr .mixed packetSig .imp [] (packetSig.etrg b) :=
  .tuple (n := 1) (.indexed (.inr rfl)) (fun _ => packetSig.etrg b) (fun _ => call b)

def claim : Sentence terms.language packetSig :=
  Equation.native ⟨([], packetSig.etrg true),
    (Expr.split .mixed).classOf (wrapped false), (Expr.split .mixed).classOf (call true)⟩

theorem wrapped_class (b : Bool) :
    (Expr.split .mixed).classOf (wrapped b) = (Expr.split .mixed).classOf (call b) :=
  ((Expr.split .mixed).classOf_eq_iff _ _).mpr rfl

theorem call_result (b : Bool) :
    packetInterp.interp (call b).expand = fun _ => {(b, false, !b)} :=
  _root_.SSA.TypeModel.Rel.pure_bind _ _

theorem distinct : ¬ ((institution .mixed terms (represented Type (iter .imp))).obj packets).Sat
    packetModel claim := by
  change ¬ packetInterp.interp (call false).expand = packetInterp.interp (call true).expand
  rw [call_result, call_result]; intro h
  exact Bool.false_ne_true (congrArg Prod.fst (Set.singleton_injective (congrFun h PUnit.unit)))

theorem reconstructed_distinct :
    ¬ ((institution .mixed terms ((iter .imp).monadicIsos Type)).obj packets).Sat
      (recover packetModel) claim :=
  fun h => distinct ((sat_recover (Invariant.inherited (iter_invariant Type .imp)
    (Indexed.lower terms)) packetModel claim).mp h)

/-- Every reconstructed model satisfies the translated equation. -/
theorem merged (I : Image Type packetSig) :
    ((institution .mixed terms ((iter .imp).monadicIsos Type)).obj packets).Sat
      (recover I) (claim.map ((expansion .mixed).map merge)) :=
  (Indexed.sat_map terms (iter_invariant Type .imp) merge I claim).mpr rfl

/-- Even allowing a change of monadic representation cannot undo the
identification. Here the failure concerns *signature reduct*. -/
theorem no_expansion :
    ¬ (reduct (monadBackground (V := Type)) ((expansion .mixed).map merge)).essImage
      (recover packetModel) := by
  rintro ⟨M, ⟨e⟩⟩
  exact reconstructed_distinct ((e.hom.direct_iff (call false).expand (call true).expand).mpr rfl)

/-- Independently, the same mixed signature has categorical models outside
the Kleisli image. This time the failure concerns the *background*. -/
theorem packets_not_surjective : ¬ (embed Type packetSig).EssSurj :=
  fun h => ((set_essSurj_iff _).mp h).false ((includeImage Type packetSig).obj packetModel)

/-- Keep the packet instructions unchanged at every coordinate. -/
def repeated : Categorical Type packetSig :=
  ⟨sequences rel, constantInterp rel packetInterp⟩

theorem repeated_outside : ¬ (embed Type packetSig).essImage repeated :=
  fun h => rel_unrepresented ((essImage_iff _).mp h PUnit)

/-- Every linked equation agrees between the nonrepresentable model
and the reconstructed monadic model, including the false packet claim. -/
theorem repeated_same_theory (p : Sentence terms.language packetSig) :
    ((institution .mixed terms ((iter .imp).categoricalIsos Type)).obj packets).Sat repeated p ↔
      ((institution .mixed terms ((iter .imp).monadicIsos Type)).obj packets).Sat (recover packetModel) p :=
  (sat_constant (Pointwise.inherited (iter_pointwise Type .imp) (Indexed.lower terms)) packetInterp p).trans
    (sat_recover (Invariant.inherited (iter_invariant Type .imp) (Indexed.lower terms)) packetModel p).symm

end Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage.Examples
