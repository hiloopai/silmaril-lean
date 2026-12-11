module

public import Silmaril.Proofs.Logic.Lem.Sugar.Examples.PPC.Down.Imports

public section
namespace Silmaril.Logic.Lem.Sugar.Examples.PPC.Down.Proofs
open Core Elaboration Library.Collections

private theorem projected {D : TypeModel} {F : Fragment} {M : @Model D F}
    (k : Kit M) (h : Carriers D) (δ : TyEnv 2) (da db : Bool) (r : Val δ relTy)
    (j : Fin 2) (op : Term F (proCtx.push pair) (.arr pair (.param j)))
    (g : Val δ pair → Val δ (.param j)) (same : ∀ ρ, op.eval M δ ρ = g) :
    h.elts δ (.param j) ((projection k j op).value M δ da db r) = g '' h.elts δ pair r := by
  unfold projection Term.value
  dsimp only [Term.eval]
  ext y
  erw [image]
  erw [Set.mem_image]
  apply exists_congr
  intro u
  erw [eval_branch, ite_self]
  simp only [Term.eval]
  erw [same]
  change (u ∈ h.elts δ pair r ∧ true = true ∧ g u = y) ↔ _
  simp

variable {t : Surface.Target} {p : Standard.Prepared t} {r : Rules} {inc : Component p.rules r p.types}
  {fs : List Surface.File} {b : DevelopmentWith r p.types fs}
  (v : Dependencies p inc b) (lib : Client.Schemas.Imports p b) (δ : TyEnv 2)
  (ea : @Val _ p.types δ (cmpTy A)) (eb : @Val _ p.types δ (cmpTy B))
  (da db : Bool) (s : @Val _ p.types δ relTy) (y : (δ 0).carrier) (x : (δ 1).carrier)

theorem domain_eq :
    p.carriers.elts δ A (v.dom.ref.apply δ da db s) = Prod.fst '' p.carriers.elts δ pair s := by
  let _ := p.types
  erw [v.dom.value]
  exact projected v.kit p.carriers δ da db s 0 _ Prod.fst fun ρ => v.kit.logic.data.eval δ (Data.fst A B) ρ

theorem range_eq :
    p.carriers.elts δ B (v.ran.ref.apply δ da db s) = Prod.snd '' p.carriers.elts δ pair s := by
  let _ := p.types
  erw [v.ran.value]
  exact projected v.kit p.carriers δ da db s 1 _ Prod.snd fun ρ => v.kit.logic.data.eval δ (Data.snd A B) ρ

include lib

theorem edge_eq :
    v.inRel.ref.apply δ da db ea eb y x s = true ↔ (y,x) ∈ p.carriers.elts δ pair s := by
  let _ := p.types
  let ρ : Env δ edgeCtx :=
    (((((((Recursion.emptyEnv δ).push (a := .bool) da).push (a := .bool) db).push ea).push eb).push
      (a := A) y).push (a := B) x).push s
  let δ' : TyEnv 1 := fun _ => pair.denote δ
  have mem : (member v.member.ref.symbol pair).eval (model p b) δ ρ = v.member.ref.apply δ' :=
    eq_of_heq (Ref.eval_term ⟨_, v.member.ref.symbol, fun _ => pair⟩ rfl _ _ ρ)
  erw [v.inRel.value]
  change (member v.member.ref.symbol pair).eval (model p b) δ ρ (v.dict.eval (model p b) δ ρ)
    (((Data.pair A B).map v.kit.logic.data.hom).eval (model p b) δ ρ y x) s = true ↔ _
  erw [mem, member_eq v lib, v.kit.logic.data.eval]
  rfl

theorem pred_mem :
    y ∈ p.carriers.elts δ A (v.pred.ref.apply δ ea eb da db s x) ↔ (y,x) ∈ p.carriers.elts δ pair s := by
  let _ := p.types
  erw [v.pred.value]
  unfold immediate Term.value
  dsimp only [Term.eval]
  erw [image]
  simp only [Term.eval]
  erw [inst_eval v.dom.ref.symbol δ]
  refine Iff.trans (b := ∃ z ∈ p.carriers.elts δ A (v.dom.ref.apply δ da db s),
    v.inRel.ref.apply δ da db ea eb z x s = true ∧ z = y) ?_ ?_
  · apply exists_congr
    intro z
    erw [inst_eval v.inRel.ref.symbol δ]
    rfl
  rw [domain_eq]
  constructor
  · rintro ⟨_, _, h, rfl⟩
    exact (edge_eq v lib ..).mp h
  · exact fun he => ⟨y, ⟨(y,x), he, rfl⟩, (edge_eq v lib ..).mpr he, rfl⟩

end Silmaril.Logic.Lem.Sugar.Examples.PPC.Down.Proofs
