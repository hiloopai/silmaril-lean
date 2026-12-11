module

public import Silmaril.Logic.Lem.Sugar.Sets.Defs
public import Silmaril.Logic.Lem.Pattern.Thms

/-! # Exact encoding of characteristic predicates -/

public section
namespace Silmaril.Logic.Lem.Sugar.Sets
open Core Pattern

variable {T : TypeModel} {F : Fragment} {M : Model F} {n d : Nat} {Γ : Ctx n d}
  {a : Ty n} (k : Codec M) (δ : TyEnv n) (ρ : Env δ Γ)

theorem Codec.read_eq (v : Val δ (ty a)) : k.read.eval M δ ρ v = k.members δ a v := by
  let t : Term fragment Γ (.arr (ty a) (setTy a)) := .global ⟨_, Sym.unbox, fun _ => a⟩
  exact congrFun (k.included.eval δ t ρ) v

theorem Codec.write_eq (u : Val δ (setTy a)) :
    k.write.eval M δ ρ u = cast (carrier k.realizes δ a).symm u := by
  let t : Term fragment Γ (.arr (setTy a) (ty a)) := .global ⟨_, Sym.box, fun _ => a⟩
  exact congrFun (k.included.eval δ t ρ) u

theorem Codec.write_iff (u : Val δ (setTy a)) (v : Val δ (ty a)) :
    k.write.eval M δ ρ u = v ↔ u = k.members δ a v := by
  rw [k.write_eq, Codec.members]
  exact cast_eq_iff_heq.trans eq_cast_iff_heq.symm

end Silmaril.Logic.Lem.Sugar.Sets
