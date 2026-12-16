module

public import Silmaril.Proofs.SSA.ReplaceFailure.Test

/-! A top observation forces the stoup to admit an extra frame.
Adapted from the reverse stoup beta proof in BasePreservation.Invariant. -/

@[expose] public noncomputable section
namespace SSA.ReplaceFailure.Proofs
open Nom Ref SepAlg
open scoped Pointwise ProdAlg
variable {Γ : Ctx S} {l : S.LTy} {L L' : LTyR I Γ l} {γ : I.env Γ} {A : S.Ty} {F : Assn I Γ}

theorem outcome_empty {x y : I.lab l} {B D : Finset ℕ} {u : W}
    (h : Res.mk B (x, (emp : W)) = Res.mk D (y, u)) : u = emp := by
  obtain ⟨π, e, _⟩ := Res.mk_eq_mk.mp h
  exact (congrArg Prod.snd e).symm.trans (NomSepAlg.smul_emp π)

theorem emp_right {p f : W} (h : Join p f emp) : f = emp := by
  have e := Heap.join_dom h
  have hd : f.dom = ∅ := Finset.union_eq_empty.mp e.symm |>.2
  exact Heap.ext_val (funext fun a => Heap.val_eq_none (by rw [hd]; exact Finset.notMem_empty a))

theorem no_frame {c : Code l} {γ : I.env Γ} {L : LTyR I Γ l}
    {P : Set W} (ht : I.M.Triple c P (L.post γ))
    {p q w : W} (hp : p ∈ P) (hj : Join p q w) (d : Drains c w) : q = emp := by
  obtain ⟨_, _, _, hr⟩ := d
  obtain ⟨B, y, u, hx, he, hd⟩ := hr.exists_rep_disjoint (Machine.withGhost_equivariant Std.equivariant)
    (supp q ∪ supp γ)
  obtain ⟨v, j, _⟩ := ht.exits (L.supports_post γ) hp hj hx hd
  rw [outcome_empty he] at j
  exact emp_right j

theorem not_ro {c : Code l} {w : W} (d : Drains c w) (h : I.M.RoOut c w) : False := by
  obtain ⟨hne, B, y, hr⟩ := d
  have hex : I.M.ExitsTo c w (Res.mk B (y, (emp : W))) := ⟨B, y, emp, hr, rfl⟩
  rcases h.2 with h | ⟨x, _, _, hu⟩
  · exact h.2 _ hex
  · exact hne (outcome_empty (hu _ hex))

theorem reached {c : Code l} {γ : I.env Γ} {L : LTyR I Γ l}
    {P : Set W} (ht : I.M.Triple c P (L.post γ))
    {w u : W} {B : Finset ℕ} {x : I.lab l} (hw : w ∈ P)
    (hx : I.M.Exits c w B x u) (hd : Disjoint B (supp γ)) : u ∈ L.at γ x := by
  obtain ⟨v, hj, hv⟩ := ht.exits (L.supports_post γ) hw (join_emp w) hx
    (by rw [NomSepAlg.supp_emp, Finset.empty_union]; exact hd)
  obtain rfl := join_func hj (join_emp v)
  exact hv

theorem observe_test {A : S.Ty} {L : LTyR I Γ l} {Q : Assn I (A :: Γ)}
    {F : Assn I Γ} {r : RTm I (A :: Γ) l .reg} {e : Tm S .pure Γ A}
    (ht : TypReg L.wk r (((Q.subst e).star F).wk.and (Assn.eqTop e))) :
    RegTest L (.observe A Q r) ((Q.subst e).star F) := by
  rintro γ w ⟨p, q, hp, hq, hj⟩ ⟨_, f, v, hv, hne, hall, hex⟩
  let a := I.val e γ
  let δ : I.env (A :: Γ) := (γ, a)
  let P := ((Q.subst e).star F).wk.and (Assn.eqTop e)
  have hw : w ∈ P.sat δ := ⟨⟨p, q, hp, hq, hj⟩, rfl⟩
  obtain ⟨pf, _, hj'⟩ := join_assoc (join_comm hj) hv
  have hv' : v ∈ P.sat δ := ⟨⟨pf, q, hall a pf, hq, join_comm hj'⟩, rfl⟩
  obtain ⟨_, _, _, hr⟩ := hex a
  obtain ⟨B, x, u, hx, _, hd⟩ := hr.exists_rep_disjoint (Machine.withGhost_equivariant Std.equivariant)
    (supp f ∪ supp δ)
  have he := reached (ht δ) hv' hx (hd.mono_right Finset.subset_union_right)
  rw [LTyR.at_wk] at he
  obtain ⟨_, j, _⟩ := (ht δ).exits (L.wk.supports_post δ) hw hv hx hd
  exact ⟨x, u, he, fun h => hne (emp_right (h ▸ j))⟩

theorem more_wk {a : I.ty A} (h : More (L.wk (A := A)) (γ, a)) : More L γ := by
  simpa only [More, LTyR.at_wk] using h

theorem more_frame (h : More L γ) (hf : emp ∈ F.sat γ) : More (L.star F) γ := by
  obtain ⟨x, u, hu, hn⟩ := h
  refine ⟨x, u, ?_, hn⟩
  rw [LTyR.at_star]
  exact ⟨u, emp, hu, hf, join_emp u⟩

theorem more_sub (h : SubD L' L) (g : More L γ) : More L' γ := by
  obtain ⟨x, u, hu, hn⟩ := g
  exact ⟨x, u, h.sound.1 γ x hu, hn⟩

end SSA.ReplaceFailure.Proofs
