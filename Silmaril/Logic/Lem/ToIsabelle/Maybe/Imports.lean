module

public import Silmaril.Logic.Lem.ToIsabelle.Variant.Thms
public import Silmaril.Logic.Lem.ToIsabelle.Variant.Slots
public import Silmaril.Logic.Lem.ToIsabelle.Maybe.Coordinates

/-! # Resolved option constructors in a linked Isabelle development -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Maybe

open Core Datatype.Adapter
open Library.Structural.Maybe (header group view)
open Isabelle.HOL.Native.Optional (carrier)
open HOLLight (Carrier)

universe u
variable {D : TypeModel} {old : List TypeCtor} (h : (group old).Realizes D)
  (ν : Fin 0 → Nat) (δ : TyEnv 1) {A : Carrier.{u}} (a : (δ 0).carrier ≃ A.val)

/-- The shared view uses Fin.elim0. Link it to the constructor anchor
or any other presentation of the empty size vector. -/
def atSize : Val δ ((header old).self ν 0) ≃ (carrier A).val :=
  (show Fin.elim0 = ν from Subsingleton.elim _ _) ▸ coordinates (view h δ).symm a

theorem make_none :
    atSize h ν δ a (h.make ν δ 0 (0 : Fin 2) (fun i : Fin 0 => i.elim0)) = none := by
  rw [show ν = Fin.elim0 from Subsingleton.elim _ _]
  exact coordinates_apply (view h δ).symm a none

theorem make_some (x : (δ 0).carrier) :
    atSize h ν δ a (h.make ν δ 0 (1 : Fin 2) (fun _ => x)) = some (a x) := by
  rw [show ν = Fin.elim0 from Subsingleton.elim _ _]
  exact coordinates_apply (view h δ).symm a (some x)

/-- Interpret the anonymous datatype test and selector in lowered
pattern rows. No selector equation on a miss is required. -/
theorem match_eq {Y : Type u} (d : Y) (f : A → Y) (x : Val δ ((header old).self ν 0)) :
    (atSize h ν δ a x).elim d f =
      if h.test ν δ 0 (1 : Fin 2) x then f (a (h.select ν δ 0 (1 : Fin 2) x (0 : Fin 1))) else d := by
  cases Subsingleton.elim ν Fin.elim0
  change ((Library.Structural.Maybe.unpack h δ x).map a).elim d f = _
  unfold Library.Structural.Maybe.unpack; split <;> rfl

variable {w : Elaboration.World} (E : Variant.Exported w (Library.Structural.Maybe.schema old))

theorem installed_none {z : w.frag.Const (scheme (group old) 0 (0 : Fin 2))}
    (found : w.lookup ["Maybe", "Nothing"] = some ⟨_, z⟩) :
    atSize E.layout anchor δ a (w.runtime _ z δ) = none := by
  have eq := E.atSymbol (i := (0 : Fin 1)) (c := (0 : Fin 2)) (x := "Nothing") rfl rfl found δ (fun i : Fin 0 => i.elim0)
  exact (congrArg _ eq).trans (make_none E.layout anchor δ a)

theorem installed_some {z : w.frag.Const (scheme (group old) 0 (1 : Fin 2))}
    (found : w.lookup ["Maybe", "Just"] = some ⟨_, z⟩) :
    a.arrowCongr (atSize E.layout anchor δ a) (w.runtime _ z δ) = some := by
  funext x
  have eq := E.atSymbol (i := (0 : Fin 1)) (c := (1 : Fin 2)) (x := "Just") rfl rfl found δ (fun _ => a.symm x)
  exact (congrArg _ eq).trans ((make_some E.layout anchor δ a _).trans (congrArg some (a.apply_symm_apply x)))

open Lem.ToHOL (AtomEquiv covers_arr)

variable {n : Nat} {l : Lem.ToHOL.Layout n} {θ : TyEnv n} {N : HOLLight.Model.{u} l.sig}
  (e : AtomEquiv w.types l θ N) (ρ : HOLLight.TypeValuation.{u}) (σ : Fin 1 → Ty n)

/-- For an occurrence of None the payload need not itself occupy
an atom in the frame. Only the complete result type is required. -/
theorem encoded_none {z : w.frag.Const (scheme (group old) 0 (0 : Fin 2))}
    (found : w.lookup ["Maybe", "Nothing"] = some ⟨_, z⟩) :
    letI := w.types
    let r := Ref.mk _ z σ
    ∀ (h : Lem.ToHOL.Covers l.types r.type) (i : Val θ (σ 0) ≃ A.val)
      (read : (HOLLight.Value N ρ (ty l.types r.type)).val ≃ Option A.val),
      (e.encode ρ r.type h).trans read = atSize E.layout anchor (Variant.params r θ) i →
      e.encode ρ r.type h (r.eval w.runtime θ) = read.symm none := by
  let _ := w.types; intro r h i read ok; apply read.injective
  rw [read.apply_symm_apply]
  exact (DFunLike.congr_fun ok (r.eval w.runtime θ)).trans (installed_none (Variant.params r θ) i E found)

/-- At an allocated instance only the payload and the result atom
need compatible coordinates. Application transport is structural. -/
theorem encoded_some {z : w.frag.Const (scheme (group old) 0 (1 : Fin 2))}
    (found : w.lookup ["Maybe", "Just"] = some ⟨_, z⟩) :
    letI := w.types
    let r := Ref.mk _ z σ
    let O := Ty.named Library.Structural.Maybe.head anchor σ
    ∀ (h : Lem.ToHOL.Covers l.types (.arr (σ 0) O))
      (read : (HOLLight.Value N ρ (ty l.types O)).val ≃ Option (HOLLight.Value N ρ (ty l.types (σ 0))).val),
      (e.encode ρ O (covers_arr.mp h).2).trans read =
        atSize E.layout anchor (Variant.params r θ) (e.encode ρ (σ 0) (covers_arr.mp h).1) →
      e.encode ρ r.type h (r.eval w.runtime θ) = (fun x => read.symm (some x)) := by
  let _ := w.types; intro r O h read ok; funext x; apply read.injective
  rw [read.apply_symm_apply]
  exact (congrArg (fun f => (e.encode ρ (σ 0) (covers_arr.mp h).1).arrowCongr f (r.eval w.runtime θ) x) ok).trans
    (congrFun (installed_some (Variant.params r θ) _ E found) x)

end Silmaril.Logic.Lem.ToIsabelle.Maybe
