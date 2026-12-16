module

public import Silmaril.SSA.BasePreservation.Coarse.Defs

/-! Type the two spellings of a singleton read and deallocation. -/

public section

namespace SSA.BasePreservation.Coarse.Proofs

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard Escape SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A B : sig.Ty} {l : sig.LTy}

open Weakening (ptr load val_ptr)

abbrev D := On (specs N) (HeapTypicality.effects N) Regular
abbrev E := On (specs N) (HeapTypicality.effects N) NoReplace

local macro "ok" : term => `(by first | unfold Regular; decide | unfold NoReplace; decide)

theorem points_at (x : Var Γ Addr) (γ : (model N).env Γ) (w : Heap N) :
    w ∈ (points N x).sat γ ↔ ∃ y, w = Heap.single ((model N).var x γ) (.name y) := by
  change (∃ y, w = Heap.single ((model N).val (.var (.s x)) (γ, y))
    ((model N).val (ptr .z) (γ, y))) ↔ _
  simp only [val_ptr, Model.val, Model.var]

variable {X : Assn (model N) (Data :: Γ)} {P : Assn (model N) Γ}

private noncomputable def extend (Q : Assn (model N) (Data :: Γ)) : Assn (model N) (Data :: A :: Γ) :=
  Q.map (fun γ => (γ.1.1, γ.2)) (fun _ _ => rfl)

private theorem free (x : Var Γ Addr) (Q : Assn (model N) (Data :: Γ)) :
    D (.reg .tot (.arr Data (extend Q) .one) (.op .free (.var (.s x)) (.app .stoup (.var (.s .z))))
      ((ptAny (.var (.s x))).star Q) (Fx.detNb.both Fx.one)) := by
  refine .op (Sg := specs N) (𝓔 := HeapTypicality.effects N) (f := .free) (ε := Fx.one)
    ok (.var (.s x)) .unit (.conseq ok (.app ok (.stoup ok) (.var (.s .z)) (Fx.one_le _)) ?_)
  rintro γ _ ⟨_, q, rfl, hq, j⟩
  rw [join_func j (join_comm (join_emp q))]
  change q ∈ Q.sat (γ.1.1, (model N).val (.var (.s .z)) γ)
  simp only [Model.val, Model.var]
  exact hq

theorem read_cell (x : Var Γ Addr)
    (h : ∀ γ w, w ∈ P.sat γ → ∃ a, w = Heap.single ((model N).var x γ) a ∧ emp ∈ X.sat (γ, a)) :
    D (.reg .tot (.arr Data X .one) (load x) P Fx.detNb) := by
  refine .subEffectReg (𝓔 := HeapTypicality.effects N) (ε := Fx.one.both (Fx.detNb.both Fx.one)) ok ?_
    ⟨False.elim, fun _ => ⟨trivial, trivial, trivial⟩, fun _ => ⟨trivial, trivial, trivial⟩⟩
  refine .conseq (P := ((pt (.var (.s x)) (.var .z)).star X).ex) ok (.exReg (A := Data) ok ?_) ?_
  · refine .op (Sg := specs N) (𝓔 := HeapTypicality.effects N) (f := .read)
      (ε := Fx.detNb.both Fx.one) ok (.var (.s x)) (.var .z) (.conseq ok (free (.s x) (extend X)) ?_)
    rintro γ w ⟨p, q, ⟨hr, hp⟩, hq, j⟩
    change γ.2 = (model N).val (.var .z) γ.1 at hr
    simp only [Model.val, Model.var] at hr
    refine ⟨p, q, ⟨γ.1.2, ?_⟩, ?_, j⟩
    · change p = Heap.single ((model N).val (.var (.s x)) γ.1) ((model N).val (.var .z) γ.1) at hp
      simpa only [Model.val, Model.var] using hp
    · change q ∈ X.sat (γ.1.1, γ.2)
      rwa [hr]
  · intro γ w hw
    obtain ⟨a, ha, hq⟩ := h γ w hw
    refine ⟨a, w, emp, ?_, hq, join_emp w⟩
    change w = Heap.single ((model N).val (Γ := Data :: Γ) (.var (.s x)) (γ, a))
      ((model N).val (Γ := Data :: Γ) (.var .z) (γ, a))
    simpa only [Model.val, Model.var] using ha

/-- Carry the restriction on environments in the observation's empty frame. -/
private noncomputable def inhabited (P : Assn (model N) Γ) : Assn (model N) Γ where
  sat γ := {w | w = emp ∧ (P.sat γ).Nonempty}
  smul_mem π γ _ h := by
    obtain ⟨rfl, p, hp⟩ := h
    exact ⟨NomSepAlg.smul_emp π, _, P.smul_mem π γ p hp⟩

theorem inspection_on (x : Var Γ Addr) (hx : P.Entails (points N x))
    (h : ∀ γ, (P.sat γ).Nonempty → ∀ y, emp ∈ X.sat (γ, Val.name y)) :
    D (.reg .tot (.arr Data X .one) (inspect N x) P Fx.detNb) := by
  refine .subEffectReg (𝓔 := HeapTypicality.effects N) (ε := Fx.one.both Fx.detNb) ok ?_
    ⟨False.elim, fun _ => ⟨trivial, trivial⟩, fun _ => ⟨trivial, trivial⟩⟩
  refine .conseq ok (.observe (𝓔 := HeapTypicality.effects N) (ε := Fx.detNb) (F := inhabited P) ok .unit
    (fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl) (read_cell (.s x) (X := extend X) ?_)) ?_
  · rintro ⟨γ, i⟩ w ⟨⟨p, _, hp, ⟨rfl, hi⟩, hj⟩, _⟩
    rw [join_func hj (join_emp p)]
    obtain ⟨y, hy⟩ := (points_at x γ p).mp hp
    exact ⟨_, by simpa only [Model.var] using hy, h γ hi y⟩
  · exact fun γ w hw => ⟨w, emp, hx γ hw, ⟨rfl, w, hw⟩, join_emp w⟩

theorem inspection (x : Var Γ Addr) (h : ∀ γ y, emp ∈ X.sat (γ, Val.name y)) :
    D (.reg .tot (.arr Data X .one) (inspect N x) (points N x) Fx.detNb) :=
  inspection_on x (fun _ _ a => a) (fun γ _ => h γ)

private noncomputable abbrev X₀ (N : Type) [DecidableEq N] [Infinite N] := freshExit (Weakening.result N)

private theorem accepts (γ : (model N).env []) (y : N) : emp ∈ (X₀ N).sat (γ, Val.name y) := by
  refine (freshExit_iff (A := Data) γ (.name y) emp).mpr ⟨y, ?_, ?_⟩
  · rw [Weakening.empty_support]; exact Finset.notMem_empty _
  · exact (Weakening.result_iff y _ _).mpr ⟨rfl, rfl⟩

private noncomputable abbrev Z (N : Type) [DecidableEq N] [Infinite N] :
    Assn (model N) [Addr, Addr] := ((allocSpec.postAt (ptr .z) .unit).star .emp)

private theorem allocated : (Z N).Entails (points N .z) := by
  rintro ⟨γ, a⟩ w ⟨p, _, hp, rfl, hj⟩
  rw [join_func hj (join_emp p)]
  change p = Heap.single a ((model N).val (ptr .z) γ) at hp
  rw [val_ptr] at hp
  exact (points_at _ _ _).mpr ⟨_, by simpa only [Model.var] using hp⟩

private noncomputable abbrev L₀ (N : Type) [DecidableEq N] [Infinite N] :=
  LTyR.arr Data (X₀ N) Fx.one

private theorem with_observation :
    D (.reg .tot (L₀ N).wk.wk (inspect N .z) (Z N) Fx.detNb) :=
  .conseq ok (inspection .z (X := extend (extend (X₀ N))) (fun δ y => accepts δ.1.1 y)) allocated

private theorem without_observation :
    D (.reg .tot (L₀ N).wk.wk (load .z) (Z N) Fx.detNb) := by
  refine read_cell .z (X := extend (extend (X₀ N))) ?_
  intro γ w hw
  obtain ⟨y, hy⟩ := (points_at _ _ _).mp (allocated γ hw)
  exact ⟨_, hy, accepts γ.1.1 y⟩

private theorem start {r : RTm (model N) [Addr, Addr] (.arr Data) .reg}
    (h : D (.reg .tot (L₀ N).wk.wk r (Z N) Fx.detNb)) :
    D (.reg .tot (L₀ N) (.new (.op .alloc (ptr .z) r)) .emp Fx.detNb) := by
  refine .subEffectReg (𝓔 := HeapTypicality.effects N) (ε := Fx.detNb.both (Fx.detNb.both Fx.detNb)) ok ?_
    ⟨False.elim, fun _ => ⟨trivial, trivial, trivial⟩, fun _ => ⟨trivial, trivial, trivial⟩⟩
  refine .new (𝓔 := HeapTypicality.effects N) (ε := Fx.detNb.both Fx.detNb) ok ?_
  exact .conseq ok (.op (Sg := specs N) (𝓔 := HeapTypicality.effects N)
    (f := .alloc) (ε := Fx.detNb) (F := .emp) ok (ptr .z) .unit h)
    (fun _ w hw => ⟨w, emp, hw.1, rfl, join_emp w⟩)

theorem total : D (code N).typing := start with_observation

theorem certificate : Producer (Weakening.result N) (Weakening.code N) .emp :=
  code_producer trivial (mono (start without_observation) (fun _ h => h.1))

theorem load_unit (x : Var Γ Addr) : (load (𝔸 := N) (Γ := .unit :: Γ) (.s x)).subst₁ .unit = load x := by
  simp only [load, RTm.subst₁, RTm.subst, Tm.subst, Subst.cons, Subst.id, Subst.lift, Tm.up_pure, Tm.wk, Tm.ren]
  rfl

theorem compare :
    E (.eqReg (.arr Data (freshExit (Weakening.result N)) .one) (issue N []) (Weakening.code N) .emp) := by
  have hd : E (.eqReg (L₀ N).wk.wk (inspect N .z) (load .z) (Z N)) := by
    rw [← load_unit (N := N) (.z : Var [Addr, Addr] Addr)]
    refine .observeLaw (P := (points N .z).wk) ok .unit (load (.s .z))
      (fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl) (fun γ w h => ⟨w, emp, allocated γ h, trivial, join_emp w⟩)
      (.forgetReg ok (regular_insert with_observation trivial))
      (ε' := Fx.detNb) ?_
    rw [load_unit]
    exact .forgetReg ok (regular_insert without_observation trivial)
  refine .congNew ok (.conseqEq ok (.congOp (Sg := specs N) (f := .alloc) (F := .emp)
    (v := ptr .z) ok .unit (fun _ => rfl) hd) ?_)
  exact fun _ w hw => ⟨w, emp, hw.1, rfl, join_emp w⟩

theorem call (a : Parameters.Call (code N) Δ) {d e δ : Fx}
    (hk : Live.Tracked (.reg .part a.L.wk a.r
      (((freshExit (Weakening.result N)).substS a.args.lift).star a.F.wk) δ)) :
    Proven (a.site d e).equation :=
  Generation.call_body a certificate (.of_covered (covered_of_noReplace compare)) hk

theorem forward_eq (Γ : Ctx sig) : Proven ((forward N Γ).site .detNb .none).equation := by
  apply call (δ := .one)
  apply Live.Tracked.of_covered
  exact covered_of_noReplace (.conseq ok (.app ok (.stoup ok) (.var .z) (Fx.le_refl _))
    (fun _ _ _ => trivial))

end SSA.BasePreservation.Coarse.Proofs
