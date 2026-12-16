module

public import Silmaril.Proofs.SSA.BasePreservation.Parallel.Transport
public import Silmaril.SSA.BaseStructure.Read.Thms
public import Silmaril.SSA.BasePreservation.Invariant.Thms

/-! Transfer the two active-invariant counterexamples to either thread.
See Neel Krishnaswami, `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section

namespace SSA.BasePreservation.Parallel.Proofs
open Ref Nom SSA.Std BaseStructure Escape Conservativity.Sequential

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy} {p : sig.CTy}
  {A B : sig.Ty}

open SepAlg
variable {L : LTyR (model N) Γ U} {P P₁ P₂ : Assn (model N) Γ}
  {Q₁ Q₂ : Assn (model N) (.unit :: Γ)} {x y : RTm (model N) Γ U .reg} {ε ε₁ ε₂ : Fx}

private theorem build (d : Proven (.reg .part (.arr .unit Q₁ .one) x P₁ ε₁))
    (e : Proven (.reg .part (.arr .unit Q₂ .one) y P₂ ε₂)) (tx : x.Thr) (ty : y.Thr)
    (hp : P.Entails (P₁.star P₂))
    (hq : ∀ γ u v w, u ∈ Q₁.sat (γ, ()) → v ∈ Q₂.sat (γ, ()) → Join u v w → w ∈ L.at γ ()) :
    Proven (.reg .part L (.par x y now) P Fx.none) := by
  cases L with
  | arr _ R φ =>
    refine .subEffectReg (.conseq (.par (𝓔 := HeapTypicality.effects N) (F := .emp)
      (ε := Fx.none) d e tx ty ?_) ?_) (Fx.le_none _)
    · refine .conseq (.app .stoup .unit (Fx.le_none _)) ?_
      rintro ⟨⟨γ, a⟩, b⟩ z ⟨w, _, ⟨u, v, hu, hv, j⟩, rfl, j'⟩
      have hy : v ∈ Q₂.sat (γ, ()) := by
        change v ∈ Q₂.sat ((model N).renEnv (Ren.wk (A := .unit)).lift ((γ, a), b)) at hv
        rwa [Model.renEnv_lift, Model.renEnv_wk] at hv
      rw [join_func j' (join_emp w)]
      exact hq γ u v w hu hy j
    · exact fun γ w h => ⟨w, emp, hp γ h, rfl, join_emp w⟩

theorem inject (left : Bool) (tx : x.Thr) (h : Proven (.reg .part L x P ε)) :
    Proven (.reg .part L (beside left x) P Fx.none) := by
  cases L with
  | arr _ Q φ =>
    have d : Proven (.reg .part (.arr .unit Q .one) x P ε) :=
      .narrowReg h (.arr (fun _ _ a => a) (Fx.one_le _))
    have e : Proven (.reg .part (.arr .unit .emp .one) (now (N := N) (Γ := Γ)) .emp Fx.one) :=
      .app .stoup .unit (Fx.le_refl _)
    have t : (now (N := N) (Γ := Γ)).Thr := fun _ => Machine.Acts.ret _ _
    cases left
    · refine build e d t tx (fun _ w h => ⟨emp, w, rfl, h, join_comm (join_emp w)⟩) ?_
      rintro γ u v w rfl hv j
      rwa [join_func (join_comm j) (join_emp v)]
    · refine build d e tx t (fun _ w h => ⟨w, emp, h, rfl, join_emp w⟩) ?_
      rintro γ u v w hu rfl j
      rwa [join_func j (join_emp u)]

private theorem dispose_thr :
    ((Invariant.receiver N (Γ := Γ)).ssubst (Invariant.dispose N)).Thr := by
  have det {Δ : Ctx sig} (P : Assn (model N) Δ) (hp : HeapTypicality.Exact P) :
      ∀ γ, ((P.wk (A := .unit)).fam γ).Determinate := by
    intro γ w p u q v x y hj hk hu hv
    obtain rfl : u = v := hp γ hu hv
    exact ⟨rfl, join_cancel hj hk⟩
  have uniq {Δ : Ctx sig} : HeapTypicality.Exact (Invariant.cell N (Γ := Δ)) :=
    fun _ _ h _ h' => h.trans h'.symm
  have wf : (RTm.slet (Invariant.dispose N) (Invariant.receiver N (Γ := Γ))).Wf :=
    ⟨⟨fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl, det _ (fun γ => uniq γ.1), trivial⟩, det _ uniq, trivial⟩
  intro γ
  rw [RTm.den_ssubst]
  exact wf.thr localAct γ

theorem expansion (left : Bool) (γ : (model N).env (Invariant.loc :: Γ)) :
    let u := Invariant.receiver N (Γ := Γ)
    let v := Invariant.dispose N
    let L := Invariant.emptyExit N
    let P := Invariant.cell N
    Proven (.reg .part L (beside left (u.ssubst v)) P Fx.none) ∧
      ∀ m ε, ¬ Proven (.reg m L (beside left (.slet v u)) P ε) :=
  ⟨inject left dispose_thr (.forgetReg Invariant.substituted),
    fun m ε d => Invariant.no_region γ m ε (project left d)⟩

theorem contraction (N : Type) [DecidableEq N] [Infinite N] (left : Bool) :
    let v : Tm sig .pure [Addr] Addr := .var .z
    let r := Read.readObserve (𝔸 := N) v
    let t := RTm.lam (A := .unit) (Read.readJump (𝔸 := N) v.wk)
    let L := LTyR.arr (I := model N) .unit .top Fx.one
    let P := pt (𝔸 := N) v (numT 0)
    Proven (.reg .part L (beside left (.slet t r)) P Fx.none) ∧
      ∀ m ε, ¬ Proven (.reg m L (beside left (r.ssubst t)) P ε) := by
  intro v r t L P
  obtain ⟨_, _, hr, ht, hn, _⟩ := Read.region_failure N
  have wf : (RTm.slet t r).Wf := ⟨trivial, fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl, trivial⟩
  exact ⟨inject left (wf.thr localAct) (.forgetReg (.sletReg (toDer ht) hr)),
    fun m ε d => hn m ε (project left d)⟩

end SSA.BasePreservation.Parallel.Proofs
