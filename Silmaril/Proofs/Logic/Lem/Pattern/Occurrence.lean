module

public import Silmaril.Logic.Lem.Pattern.Occurrence.Defs
public import Silmaril.Logic.Lem.Pattern.Occurrence.Names
public import Silmaril.Logic.Lem.Pattern.Linker.Expression.Defs
import Silmaril.Proofs.Logic.Lem.Pattern.Occurrence.Names
import Mathlib.Data.List.Forall2

public section
namespace Silmaril.Logic.Lem.Pattern.Proofs
open Core
variable {I : TypeModel} {O : @Observations I} {F : Fragment} {M : Model F}
  {n : Nat} {a b : Ty n} {δ : TyEnv n} {l : Locals n}

theorem occurrences_scope (p : Pat M a) :
    p.occurrences.map (fun t => (t.name, t.type)) = p.scope [] := by
  induction p with
  | wild | bind => rfl
  | via v p ih => simpa [Pat.occurrences, BindingAt.under, Function.comp_def, Pat.scope] using ih
  | both p q ip iq =>
    simp only [Pat.occurrences, List.map_append, ip, iq, Pat.scope]
    exact (q.scope_eq _).symm

private theorem entries_push (name : String) (x : Val δ a) (ρ : Env δ l.ctx) :
    Locals.entries δ ((name,a) :: l) (ρ.push x) = (name, ⟨a,x⟩) :: l.entries δ ρ := by
  unfold Locals.entries
  rw [List.ofFn_succ]
  rfl

private theorem along {s : Shape F a b} (v : View M s) {x : Val δ a} {y : Val δ b}
    (h : s.rel M δ x y) {t : BindingAt F b} {e : Entry (I := I) δ}
    (exactAt : t.Exact M δ y e) : (t.under s).Exact M δ x e := by
  obtain ⟨z,hz,read⟩ := exactAt
  refine ⟨z,hz,fun u => ⟨?_,fun eq => ⟨y,h,(read _).mpr eq⟩⟩⟩
  rintro ⟨w,hw,hit⟩
  let env : Env δ (fun _ : Fin 1 => a) := fun _ => x
  have value := v.law δ env (.var 0)
  have eq : w = y := ((value w).mp hw).2.symm.trans ((value y).mp h).2
  exact (read _).mp (eq ▸ hit)

theorem binds (p : Pat M a) {x : Val δ a} {ρ : Env δ l.ctx} {σ : Env δ (p.scope l).ctx}
    (h : p.Matches δ x l ρ σ) : p.Binds δ x l ρ σ := by
  induction p generalizing l with
  | wild => cases h; exact ⟨[], rfl, .nil⟩
  | bind name =>
    cases h
    exact ⟨[_], entries_push name x ρ, .cons ⟨x, rfl, fun _ => eq_comm⟩ .nil⟩
  | via v p ih =>
    obtain ⟨y,hr,hm⟩ := h
    obtain ⟨es,eq,all⟩ := ih hm
    refine ⟨es,eq,List.forall₂_map_left_iff.mpr ?_⟩
    exact all.imp fun _ _ hit => along v hr hit
  | both p q ip iq =>
    obtain ⟨τ,hp,hq⟩ := h
    obtain ⟨xs,ex,hx⟩ := ip hp
    obtain ⟨ys,ey,hy⟩ := iq hq
    refine ⟨ys ++ xs, ?_, List.rel_append hy hx⟩
    exact ey.trans ((congrArg (ys ++ ·) ex).trans (List.append_assoc ..).symm)

theorem names_iff {ps : List String} {l : Locals ps.length} {a r : Ty ps.length}
    {R : Resolver M ps.length} {rows : Expression.Rows} {cs : List (Clause M l a r)}
    (h : Linker.Aligned R rows cs) (names : Surface.Pattern → List String) :
    List.Forall₂ (fun row c => names row.1 = (c.pat.scope []).map Prod.fst) rows cs ↔
      ∀ row ∈ rows, names row.1 = Expression.namesWith (R.bindsName l) row.1 := by
  have key (i : Nat) (hi : i < rows.length) (hj : i < cs.length) :
      (cs[i].pat.scope []).map Prod.fst = Expression.namesWith (R.bindsName l) rows[i].1 := by
    obtain ⟨p,rhs,e,ok⟩ := h.2 i cs[i] (List.getElem?_eq_getElem hj)
    rw [List.getElem?_eq_getElem hi] at e
    rw [Option.some.inj e]
    exact Resolver.Proofs.resolve_names R l ok
  rw [List.forall₂_iff_get]
  constructor
  · rintro ⟨_,all⟩ row hr
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hr
    have hj := h.1 ▸ hi
    exact (all i hi hj).trans (key i hi hj)
  · intro eq
    exact ⟨h.1, fun i hi hj => (eq _ (List.getElem_mem hi)).trans (key i hi hj).symm⟩

end Silmaril.Logic.Lem.Pattern.Proofs
