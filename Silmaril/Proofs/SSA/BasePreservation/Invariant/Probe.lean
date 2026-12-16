module

public import Silmaril.SSA.BasePreservation.Invariant.Defs
public import Silmaril.SSA.StoupRead.Thms

/-!
# What an observation typing forces at its exit

The test follows a lambda or a stoup binding to an observation. An actual
run to the empty heap excludes read-only invariance and nonempty frames.
At the observation we test the continuation on a larger heap.
-/

@[expose] public section

namespace SSA.BasePreservation.Invariant.Proofs

open Nom Ref SSA.Std SepAlg
open scoped Pointwise ProdAlg
open Silmaril.SSA.StoupRead (Arg)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l k : sig.LTy} {X : sig.CTy}

abbrev Code (N : Type) [DecidableEq N] [Infinite N] (l : sig.LTy) :=
  (model N).T ((model N).lab l)

def Drains (t : Code N l) (w : Heap N) : Prop :=
  w ≠ emp ∧ ∃ B x, (model N).M.Exits t w B x emp

def invoke : (X : sig.CTy) → Sem (model N) l X → Arg N X → Code N l
  | .reg, c, _ => c
  | .lab _, c, x => c x

/-- Test one reachable call, with bound names avoiding an arbitrary finite set. -/
def Probe : {Γ : Ctx sig} → {l : sig.LTy} → {X : sig.CTy} →
    RTm (model N) Γ l X → (model N).env Γ → Arg N X → Heap N → Prop
  | _, _, _, .lam r, γ, a, w => Probe r (γ, a) () w
  | _, _, X, .slet t r, γ, a, w =>
    ∀ D : Finset N, ∃ B x u, (model N).M.Exits (invoke X (r.den γ) a) w B x u ∧ Disjoint B D ∧
      Drains (t.den γ x) u ∧ Probe t γ x u
  | _, _, _, .observe _ Q r, γ, _, w =>
    ∃ f v, Join w f v ∧ f ≠ emp ∧ (∀ a p, p ∈ Q.sat (γ, a)) ∧
      ∀ a, ∃ B x u, (model N).M.Exits (r.den (γ, a)) v B x u
  | _, _, _, _, _, _, _ => False

def More (L : LTyR (model N) Γ l) (γ : (model N).env Γ) : Prop :=
  ∃ x u, u ∈ L.at γ x ∧ u ≠ emp

def RegTest (L : LTyR (model N) Γ l) (r : RTm (model N) Γ l .reg) (P : Assn (model N) Γ) :=
  ∀ γ w, w ∈ P.sat γ → Drains (r.den γ) w → Probe r γ () w → More L γ

def LabTest (L : LTyR (model N) Γ l) (t : RTm (model N) Γ l (.lab k)) (M : LTyR (model N) Γ k) :=
  ∀ γ a w, w ∈ M.at γ a → Drains (t.den γ a) w → Probe t γ a w → More L γ

variable {E : EffAlg (model N)}

def Test : Judg (model N) E → Prop
  | .reg _ L r P _ => RegTest L r P
  | .lab _ L t M => LabTest L t M
  | .eqReg L r s P => RegTest L r P ∧ RegTest L s P
  | .eqLab L t u M => LabTest L t M ∧ LabTest L u M

theorem sound {j : Judg (model N) E} (h : Der (specs N) E j) : j.Valid :=
  Der.sound Std.equivariant Std.noInvent Heap.w1 Std.w2 Std.specs_valid
    (fun _ _ _ _ h => h.elim) h

theorem probe_ren (t : RTm (model N) Γ l X) (ρ : Ren Γ Δ) (δ : (model N).env Δ)
    (x : Arg N X) (w : Heap N) :
    Probe (t.ren ρ) δ x w ↔ Probe t ((model N).renEnv ρ δ) x w := by
  induction t generalizing Δ w <;> try rfl
  case lam ih => simp only [RTm.ren, Probe, ih, (model N).renEnv_lift ρ δ]
  case observe => simp only [RTm.ren, Probe, Assn.ren, Assn.map, RTm.den_ren, (model N).renEnv_lift ρ δ]
  case slet ih _ => simp only [RTm.ren, Probe, ih, RTm.den_ren]

theorem probe_wk (t : RTm (model N) Γ l X) {A : sig.Ty} (γ : (model N).env Γ) (a : (model N).ty A)
    (x : Arg N X) (w : Heap N) : Probe (t.wk (A := A)) (γ, a) x w ↔ Probe t γ x w := by
  rw [RTm.wk, probe_ren, Model.renEnv_wk]

theorem outcome_empty {x y : (model N).lab l} {B D : Finset N} {u : Heap N}
    (h : Res.mk B (x, (emp : Heap N)) = Res.mk D (y, u)) : u = emp := by
  obtain ⟨π, e, _⟩ := Res.mk_eq_mk.mp h
  exact (congrArg Prod.snd e).symm.trans (NomSepAlg.smul_emp π)

omit [Infinite N] in
private theorem emp_right {p f : Heap N} (h : Join p f emp) : f = emp := by
  have e := Heap.join_dom h
  have hd : f.dom = ∅ := Finset.union_eq_empty.mp e.symm |>.2
  exact Heap.ext_val (funext fun a => Heap.val_eq_none (by rw [hd]; exact Finset.notMem_empty a))

theorem no_frame {c : Code N l} {γ : (model N).env Γ} {L : LTyR (model N) Γ l}
    {P : Set (Heap N)} (ht : (model N).M.Triple c P (L.post γ))
    {p q w : Heap N} (hp : p ∈ P) (hj : Join p q w) (d : Drains c w) : q = emp := by
  obtain ⟨_, _, _, hr⟩ := d
  obtain ⟨B, y, u, hx, he, hd⟩ := hr.exists_rep_disjoint (Machine.withGhost_equivariant Std.equivariant)
    (supp q ∪ supp γ)
  obtain ⟨v, j, _⟩ := ht.exits (L.supports_post γ) hp hj hx hd
  rw [outcome_empty he] at j
  exact emp_right j

theorem not_ro {c : Code N l} {w : Heap N} (d : Drains c w) (h : (model N).M.RoOut c w) : False := by
  obtain ⟨hne, B, y, hr⟩ := d
  have hex : (model N).M.ExitsTo c w (Res.mk B (y, (emp : Heap N))) := ⟨B, y, emp, hr, rfl⟩
  rcases h.2 with h | ⟨x, _, _, hu⟩
  · exact h.2 _ hex
  · exact hne (outcome_empty (hu _ hex))

theorem reached {c : Code N l} {γ : (model N).env Γ} {L : LTyR (model N) Γ l}
    {P : Set (Heap N)} (ht : (model N).M.Triple c P (L.post γ))
    {w u : Heap N} {B : Finset N} {x : (model N).lab l} (hw : w ∈ P)
    (hx : (model N).M.Exits c w B x u) (hd : Disjoint B (supp γ)) : u ∈ L.at γ x := by
  obtain ⟨v, hj, hv⟩ := ht.exits (L.supports_post γ) hw (join_emp w) hx
    (by rw [NomSepAlg.supp_emp, Finset.empty_union]; exact hd)
  obtain rfl := join_func hj (join_emp v)
  exact hv

theorem observe_test {A : sig.Ty} {L : LTyR (model N) Γ l} {Q : Assn (model N) (A :: Γ)}
    {F : Assn (model N) Γ} {r : RTm (model N) (A :: Γ) l .reg} {e : Tm sig .pure Γ A}
    (ht : TypReg L.wk r (((Q.subst e).star F).wk.and (Assn.eqTop e))) :
    RegTest L (.observe A Q r) ((Q.subst e).star F) := by
  rintro γ w ⟨p, q, hp, hq, hj⟩ _ ⟨f, v, hv, hne, hall, hex⟩
  let a := (model N).val e γ
  let δ : (model N).env (A :: Γ) := (γ, a)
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

end SSA.BasePreservation.Invariant.Proofs
