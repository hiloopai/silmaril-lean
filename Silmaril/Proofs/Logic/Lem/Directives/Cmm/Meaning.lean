module

public import Silmaril.Logic.Lem.Directives.Cmm.Defs
import Silmaril.Logic.Lem.Sugar.Operators.Thms
import Silmaril.Logic.Lem.Sugar.Sets.Thms
public import Mathlib.Data.Set.Countable

public section
namespace Silmaril.Logic.Lem.Directives.Cmm.Proofs
open Core Sugar
variable {D : TypeModel} {F : Fragment} {M : Model F}
  (L : Sugar.Library M) (k : Sets.Codec M) (q : Full M) (δ : TyEnv 1)

private theorem read {d a} {Γ : Ctx 1 d} (ρ : Env δ Γ) (s : Val δ (Sets.ty a)) (x : Val δ a) :
    k.read.eval M δ ρ s x = true ↔ members k.realizes δ a s x = true := by
  rw [k.read_eq]; rfl

theorem countable : Law k.realizes δ .countable ((countableBody L k q).value M δ) := by
  intro s
  let g := Env.push (δ := δ) (Γ := Fin.elim0) (a := set) (fun i => i.elim0) s
  refine (eval_someWhere L δ g (.unbounded (.full q) (a := elt.arr .nat)) _).trans ?_
  refine exists_congr fun f => ?_
  simp only [Domain.mem, true_and]
  let h := g.push (a := elt.arr .nat) f
  refine (eval_all δ h q (a := elt) _).trans (forall_congr' fun x => ?_)
  let i := h.push (a := elt) x
  refine (eval_all δ i q (a := elt) _).trans (forall_congr' fun y => ?_)
  let j := i.push (a := elt) y
  refine (eval_binary L δ j .imp _ _).trans (imp_congr (read k δ j s x) ?_)
  refine (eval_binary L δ j .imp _ _).trans (imp_congr (read k δ j s y) ?_)
  refine (eval_binary L δ j .imp _ _).trans (imp_congr ?_ ?_)
  · exact eval_singleton L δ j k.naturals (.app (.var 2) (.var 1)) (f y)
  · exact eval_singleton L δ j (.full q) (.var 1) y

private theorem write {d} {Γ : Ctx 1 d} (ρ : Env δ Γ) (s : Val δ elt → Bool) (x : Val δ elt) :
    members k.realizes δ elt ((k.write (a := elt)).eval M δ ρ s) x = true ↔ s x = true := by
  have e := ((k.write_iff δ ρ (a := elt) s _).mp rfl).symm
  exact (congrArg (fun f => f x = true) e).to_iff

theorem minimal : Law k.realizes δ .minimal ((minimalBody L k q).value M δ) := by
  intro s r x
  let g := Env.push (δ := δ) (Γ := Fin.elim0) (a := set) (fun i => i.elim0) s
  let h := g.push (a := rel) r
  let i := h.push (a := elt) x
  refine (write k δ h _ x).trans ?_
  refine (eval_binary L δ i .conj _ _).trans (and_congr (read k δ i s x) ?_)
  refine (eval_all δ i q (a := elt) _).trans (forall_congr' fun y => ?_)
  let j := i.push (a := elt) y
  refine (eval_binary L δ j .imp _ _).trans (imp_congr (read k δ j s y) ?_)
  refine (eval_binary L δ j .imp _ _).trans (imp_congr ?_ ?_)
  · change (k.read (a := elt.prod elt)).eval M δ j r (((Data.pair elt elt).map L.data.hom).eval M δ j y x) = true ↔ _
    rw [L.data.eval, Data.eval_pair]
    exact read k δ j r (y, x)
  · exact eval_singleton L δ j (.full q) (.var 1) y

theorem countableOn_iff {A : Type} (s : A → Bool) : CountableOn s ↔ Set.Countable {x | s x = true} := by
  rw [Set.countable_iff_exists_injOn]
  refine exists_congr fun _ => ?_
  exact ⟨fun h x hx y hy => h x y hx hy, fun h x y hx hy => h hx hy⟩

theorem minimal_eq_iff {δ : TyEnv 1} {h : Sets.Realizes D} {f : Val δ Op.minimal.type}
    (ok : Law h δ .minimal f) (s : Val δ set) (r : Val δ rel) :
    f s r = s ↔ DiagonalOn (members h δ elt s) (members h δ (elt.prod elt) r) := by
  constructor
  · intro e x y hx hy edge
    exact ((ok s r x).mp (by rw [e]; exact hx)).2 y hy edge
  · intro diagonal
    apply (members h δ elt).injective
    funext x
    apply Bool.eq_iff_iff.mpr
    exact (ok s r x).trans ⟨And.left, fun hx => ⟨hx, fun y => diagonal x y hx⟩⟩

end Silmaril.Logic.Lem.Directives.Cmm.Proofs
