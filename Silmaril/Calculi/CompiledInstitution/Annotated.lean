module

public import Silmaril.Calculi.CompiledInstitution.Thms
import Silmaril.Proofs.Calculi.CompiledInstitution.Annotated

/-!
# Literal recovery of Neel Krishnaswami's λ_iter

Retain the native, proof-relevant LetIter typing derivation. No source
witness is stored and no quotient is needed. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section
namespace Silmaril.SSA.CompiledInstitution.Annotated

open _root_.SSA (Sig Eff Tm)
open Calculi.SSABridge (Op context typeCode derivation toIter)
open Isotope.LetIter.LocallyNameless (Derivation Pure)
open CalculusInstitution
open Backend (iter region)

variable {S T : Sig} {ε : Eff} {j : Index S}

/-- The derivation is data. It retains types absent from bare positional syntax. -/
abbrev Code (S : Sig) (j : Index S) :=
  Σ t : Iter S j.1.length, Derivation (Op S) .nil (context j.1) t (typeCode j.2)

/-- At the upper effect all native derivations are admitted. -/
abbrev Side (ε : Eff) (S : Sig) (j : Index S) :=
  {x : Code S j // ε = .pure → Pure false x.1}

abbrev language (ε : Eff) : Language Sig := ⟨Index, fun {S} => Side ε S⟩
abbrev Target (ε : Eff) (S : Sig) := Equation (language ε) S

def emit (a : Tm S ε j.1 j.2) : Side ε S j :=
  ⟨⟨toIter a, derivation a⟩, ((iter_iff _).mp ⟨a, rfl⟩).2⟩

theorem injective : Function.Injective (emit (ε := ε) (j := j)) := by
  intro a b h
  obtain ⟨ht, hd⟩ := Sigma.mk.inj (congrArg Subtype.val h)
  exact eq_of_heq (Proofs.derivation_inj a b rfl ht hd)

theorem onto : Function.Surjective (emit (ε := ε) (j := j)) := by
  rintro ⟨⟨t, d⟩, hp⟩
  obtain ⟨a, ht, hd⟩ := Proofs.realize d hp
  exact ⟨a, Subtype.ext (Sigma.ext ht hd)⟩

noncomputable def terms (ε : Eff) (j : Index S) : Tm S ε j.1 j.2 ≃ Side ε S j :=
  Equiv.ofBijective emit ⟨injective, onto⟩

def compile (e : Source ε S) : Target ε S :=
  ⟨e.judgment, emit e.lhs, emit e.rhs⟩

noncomputable def equations (ε : Eff) (S : Sig) : Source ε S ≃ Target ε S where
  toFun := compile
  invFun e := ⟨e.judgment, (terms ε _).symm e.lhs, (terms ε _).symm e.rhs⟩
  left_inv e := congrArg₂ (Equation.mk e.judgment)
    ((terms ε _).symm_apply_apply e.lhs) ((terms ε _).symm_apply_apply e.rhs)
  right_inv e := congrArg₂ (Equation.mk e.judgment)
    ((terms ε _).apply_symm_apply e.lhs) ((terms ε _).apply_symm_apply e.rhs)

theorem read_compile (e : Source ε S) : (equations ε S).symm (compile e) = e :=
  (equations ε S).symm_apply_apply e

theorem compile_read (y : Target ε S) : compile ((equations ε S).symm y) = y :=
  (equations ε S).apply_symm_apply y

def eraseSide (t : Side ε S j) : iter.Side ε S j :=
  ⟨t.val.1, (iter_iff _).mpr ⟨t.val.2.toHasType, t.property⟩⟩

/-- Compute either observation without consulting the inverse. -/
def forget (b : Backend) (e : Target ε S) : b.Target ε S :=
  let t : iter.Target ε S := ⟨e.judgment, eraseSide e.lhs, eraseSide e.rhs⟩
  match b with
  | .iter => t
  | .region => CPS.compile t

theorem forget_compile (b : Backend) (e : Source ε S) : forget b (compile e) = b.compile e := by
  cases b <;> rfl

open CategoryTheory Logic.Institution
universe u

/-- Substitute through the unique typing reconstruction. Erasing this
action gives direct relabeling of the native instructions. -/
noncomputable def map (f : SigMap S T) (e : Target ε S) : Target ε T :=
  compile (f.equation ((equations ε S).symm e))

theorem natural (f : SigMap S T) (e : Source ε S) :
    compile (f.equation e) = map f (compile e) := by rw [map, read_compile]

theorem read_map (f : SigMap S T) (e : Target ε S) :
    (equations ε T).symm (map f e) = f.equation ((equations ε S).symm e) :=
  read_compile _

theorem forget_map (b : Backend) (f : SigMap S T) (e : Target ε S) :
    forget b (map f e) = b.map f (forget b e) := by
  rw [map, forget_compile, b.natural, ← forget_compile, compile_read]

noncomputable def action (ε : Eff) : Action (language ε) where
  map := map
  map_id e := by erw [map, SigMap.equation_id, compile_read]
  map_comp f g e := by erw [map, SigMap.equation_comp, natural]; rfl

def test (M : Model.{u} S) (e : Target ε S) : Prop := iter.test M (forget iter e)

theorem test_compile (M : Model.{u} S) (e : Source ε S) : test M (compile e) ↔ holds M e :=
  iter.test_compile M e

theorem forget_iff (b : Backend) (M : Model.{u} S) (e : Target ε S) :
    b.test M (forget b e) ↔ test M e := by
  cases b
  · exact Iff.rfl
  · exact CPS.satisfaction M _

theorem satisfaction (f : SigMap S T) (M : Model.{u} T) (e : Target ε S) :
    test M (map f e) ↔ test (M.restrict f) e := by
  rw [test, forget_map, iter.satisfaction]; rfl

noncomputable def target (ε : Eff) : ClassicInstitution Sig where
  Sen := (action ε).equations
  Mod := models.{u}
  Sat _ := test
  satisfaction := satisfaction

noncomputable def iso (ε : Eff) :
    (source.{u} ε).toRoomFunctor ≅ (target.{u} ε).toRoomFunctor :=
  NatIso.ofComponents
    (fun S => IndexedProducts.roomIso (equations ε S) (Iso.refl _) test_compile)
    (fun f => Room.hom_ext (funext (natural f)) rfl)

/-- A natural isomorphism on actual intrinsic equations at either effect. -/
noncomputable def institutions (ε : Eff) :
    (show CoIns from ⟨_, (source.{u} ε).toRoomFunctor⟩) ≅
    (show CoIns from ⟨_, (target.{u} ε).toRoomFunctor⟩) :=
  IndexedProducts.coInsIso (iso ε)

noncomputable def erasure (b : Backend) (ε : Eff) :
    Inst.CoHom ⟨_, (target.{u} ε).toRoomFunctor⟩ ⟨_, (b.target.{u} ε).toRoomFunctor⟩ :=
  ⟨𝟭 Sig, { app := fun _ => ⟨forget b, 𝟭 _, forget_iff b⟩
            naturality := fun _ _ f => Room.hom_ext (funext (forget_map b f)) rfl }⟩

theorem chain (b : Backend) (ε : Eff) :
    Inst.CoHom.comp (institutions.{u} ε).hom (erasure b ε) = b.raw ε := by
  cases b <;> rfl

end Silmaril.SSA.CompiledInstitution.Annotated
