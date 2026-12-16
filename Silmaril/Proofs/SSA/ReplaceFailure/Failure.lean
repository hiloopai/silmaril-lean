module

public import Silmaril.Proofs.SSA.ReplaceFailure.Collision

/-! The reachable coarse observation forces a nonempty return heap. -/

@[expose] public noncomputable section
namespace SSA.ReplaceFailure.Proofs
open Nom Ref SepAlg Machine BaseStructure
variable {Γ : Ctx S} {l : S.LTy} {L : LTyR I Γ l} {r : RTm I Γ l .reg}
  {P : Assn I Γ} {ε : Fx} {γ : I.env Γ} {w : W}

private theorem exits (d : Der sg E (.reg .tot L r P ε)) (hp : w ∈ P.sat γ)
    {f v : W} (j : Join w f v) (D : Finset ℕ) :
    ∃ B x u p, I.M.Exits (r.den γ) v B x u ∧ Disjoint B D ∧ Join p f u ∧ p ∈ L.at γ x := by
  have t := (sound d γ).1
  obtain ⟨nd, nb⟩ := t.2 w hp f v j
  obtain ⟨_, _, _, e⟩ := exists_exit noInvent (r.supports_den γ) (t.1 w hp f v j).1 nb nd
  obtain ⟨B, x, u, e, _, hd⟩ := e.exists_rep_disjoint equiv ((supp f ∪ supp γ) ∪ D)
  obtain ⟨p, h, k⟩ := t.1.exits (L.supports_post γ) hp j e (hd.mono_right Finset.subset_union_left)
  exact ⟨B, x, u, p, e, hd.mono_right Finset.subset_union_right, h, k⟩

private theorem single_ne (n : ℕ) : single n ≠ emp := by
  intro h
  have e := Heap.single_dom n (.num 0)
  change (single n).dom = _ at e
  rw [h] at e
  change ∅ = ({n} : Finset ℕ) at e
  exact Finset.notMem_empty n (e.symm ▸ Finset.mem_singleton_self _)

private theorem erase_total (h : HeapTypicality.Exact P) :
    Der sg E (.reg .tot zeroU (erase P) P (Fx.detNb.both Fx.one)) := by
  refine .conseq (.exhale (𝓔 := E) (F := .emp) (ε := Fx.one) .unit (determine h) ?_)
    (fun _ w hw => ⟨w, emp, hw, rfl, join_emp _⟩)
  exact .conseq (.app .stoup .unit (Fx.one_le _)) (fun _ _ h => h.1)

private theorem watch_hit (h : HeapTypicality.Exact P) (hw : w ∈ P.sat γ) (hn : w ≠ emp) :
    Hit (watch P) γ () w := by
  have e := sound (see_drop h)
  have eq := e.2.2 γ w hw emp w (join_emp w)
  have nf := ((e.1.typ γ) w hw emp w (join_emp w)).1
  obtain ⟨B, x, u, p, ex, _, hj, hp⟩ := exits (erase_total h) hw (join_emp w) ∅
  have he : u = emp := (join_func hj (join_emp _)).trans hp
  subst u
  have hx := (((out_eq_iff'.mp eq).2 nf).1 _).mpr ⟨B, x, emp, ex, rfl⟩
  obtain ⟨D, y, v, hy, ev⟩ := hx
  obtain rfl := outcome_empty ev
  refine ⟨⟨hn, D, y, hy⟩, ?_⟩
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset w.dom
  have j := Heap.join_single ha (.num 0)
  refine ⟨_, _, j, single_ne a, fun _ _ => trivial, fun b => ?_⟩
  obtain ⟨F, z, u, _, hz, _⟩ := exits (γ := (γ, b)) (erase_total (P := P.wk (A := U)) (fun δ => h δ.1)) hw j ∅
  exact ⟨F, z, u, hz⟩

theorem arm_hit (γ : I.env Γ) (a : ℕ) : Hit (arm (Γ := Γ)) (γ, Val.name a) () emp := by
  let P := cell (Γ := V :: Γ) (.var .z)
  have hw : single a ∈ P.sat (γ, Val.name a) := ⟨a, by rw [Model.val_var]; rfl, rfl⟩
  refine ⟨rfl, .inl (occupied γ a).noRo, .unit, single a, hw, ?_⟩
  exact watch_hit (P := P.wk (A := U)) (fun δ => exact_cell _ δ.1) hw (single_ne a)

theorem trip_hit (γ : I.env Γ) (v : Var Γ N) : Hit trip γ () emp := by
  refine ⟨rfl, trip_guard γ v, .inl fun D => ?_⟩
  obtain ⟨B, x, u, p, hx, hd, j, ⟨a, rfl⟩, rfl⟩ := exits (γ := γ) issued rfl (join_emp emp) D
  rw [join_func j (join_emp emp)] at hx
  exact ⟨B, Val.name a, hx, hd, rfl, arm_hit γ a⟩

theorem body_hit (γ : I.env Γ) (v : Var Γ N) : Hit body γ () emp := by
  refine ⟨rfl, body_guard γ, .inr ⟨trip_hit γ v, fun y u hu => ?_⟩⟩
  obtain ⟨B, x, w, _, ex, _, j, rfl⟩ := exits (γ := (γ, y)) (fresh_type (Γ := U :: Γ)) rfl
    (join_comm (join_emp u)) ∅
  exact ⟨B, x, w, ex, fun e => hu (emp_right (e ▸ j))⟩

theorem spec_hit : Hit right .unit () emp := by
  rw [spec_eq]
  refine ⟨rfl, spec_guard, fun u => ⟨rfl, generate_guard _, fun n => ?_⟩⟩
  exact ⟨rfl, resume_guard _, .unit, emp, rfl, body_hit _ (.s .z)⟩

theorem failure (φ ε : Fx) (m : Mode) :
    ¬ Der sg E (.reg m (.arr N .emp φ) right (Assn.emp.star .emp) ε) := by
  intro d
  obtain ⟨_, _, h, k⟩ := necessary d .unit emp ⟨emp, emp, rfl, rfl, join_emp _⟩ spec_hit
  exact k h

end SSA.ReplaceFailure.Proofs
