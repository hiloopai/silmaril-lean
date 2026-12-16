module

public import Silmaril.Proofs.SSA.ReplaceEndpoints.Compose

/-! Introduce the fresh binders one at a time, retaining the written caller
contract. The only syntactic transport needed is insertion below its argument. -/

public section
namespace SSA.ReplaceEndpoints.Proofs
open Nom Ref SepAlg SSA.Std BaseStructure VectorTypicality

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A B : sig.Ty} {l : sig.LTy}
  {sg : Specs (model N)} {L : LTyR (model N) Γ l} {X : Assn (model N) (A :: Γ)}
  {P F : Assn (model N) Γ} {r : RTm (model N) (A :: Γ) l .reg} {δ : Fx}

private theorem insert (b : On sg (HeapTypicality.effects N) NoReplace (.reg .part L.wk r X δ)) :
    On sg (HeapTypicality.effects N) NoReplace
      (.reg .part (L.wk (A := B)).wk (r.ren Ren.wk.lift) (X.ren Ren.wk.lift) δ) := by
  let σ := Subst.ofRen (Ren.wk (Γ := Γ) (A := B))
  have h := on_subst (heapSubst N) (by unfold NoReplace; decide)
    (fun _ => by unfold NoReplace; decide) b σ.lift (fun e => (e rfl).elim)
  have e := wk_eq_subst (A := B) (RTm.lam r)
  change RTm.lam (r.ren Ren.wk.lift) = .lam (r.subst σ.lift) at e
  injection e with _ _ _ er
  have ex : X.substS σ.lift = X.ren Ren.wk.lift := by
    apply Assn.ext
    rintro ⟨γ,x⟩
    simp only [Assn.substS,Assn.ren,Assn.map,σ]
    rw [Model.substEnv_lift, Model.renEnv_lift, Model.substEnv_ofRen]
  simp only [subst,LTyR.substS_wk,ex,← er] at h
  simpa only [heapSubst,σ,LTyR.substS_ofRen,← LTyR.wk_eq_ren] using h

private theorem inserted (X : Assn (model N) (A :: Γ)) (γ : (model N).env Γ)
    (b : (model N).ty B) (a : (model N).ty A) :
    (X.ren Ren.wk.lift).sat ((γ,b),a) = X.sat (γ,a) := by
  simp only [Assn.ren,Assn.map]
  rw [Model.renEnv_lift,Model.renEnv_wk]

private theorem det (hp : HeapTypicality.Exact P) :
    ∀ γ, ((P.wk (A := .unit)).fam γ).Determinate := by
  intro γ w p u q v x y hj hh hu hv
  have h : u = v := hp γ hu hv
  cases h
  exact ⟨rfl,join_cancel hj hh⟩

theorem one {Q : Assn (model N) (A :: .base .loc :: Γ)} (hp : HeapTypicality.Exact P)
    (b : On sg (HeapTypicality.effects N) NoReplace (.reg .part L.wk r ((hidden Q).star F.wk) δ)) :
    Der sg (HeapTypicality.effects N) (.reg .part L (statement P Q r) (P.star F) Fx.none) := by
  have t := toDer (insert (B := .base .loc) (insert (B := .unit) b))
  refine .subEffectReg (𝓔 := HeapTypicality.effects N)
    (ε := Fx.detNb.both (Fx.detNb.both (Fx.none.both δ))) ?_ (Fx.le_none _)
  refine .exhale (𝓔 := HeapTypicality.effects N) (ε := Fx.detNb.both (Fx.none.both δ)) .unit (det hp) ?_
  refine .new (𝓔 := HeapTypicality.effects N) (ε := Fx.none.both δ)
    (.inhale (𝓔 := HeapTypicality.effects N) (ε := δ) (.conseq t ?_))
  rintro ⟨⟨⟨γ,i⟩,y⟩,x⟩ w ⟨q,f,hq,⟨⟨hf,_⟩,hy⟩,hj⟩
  change q ∈ Q.sat ((model N).renEnv Ren.wk.lift.lift (((γ,i),y),x)) at hq
  rw [Model.renEnv_lift,Model.renEnv_lift,Model.renEnv_wk] at hq
  change Disjoint (supp (𝔸 := N) (show N from y)) (supp ((γ,i) : (model N).env (.unit :: Γ))) at hy
  rw [supp_name,supp_cons,Finset.disjoint_singleton_left] at hy
  rw [inserted,inserted]
  exact ⟨q,f,(Standard.freshExit_iff γ x q).mpr ⟨y,fun h => hy (Finset.mem_union_left _ h),hq⟩,hf,hj⟩

private theorem generate (n : ℕ) (Q : Post N Γ A)
    (b : On sg (HeapTypicality.effects N) NoReplace (.reg .part L.wk r X δ))
    (input : ((Q.hidden n).star F.wk).Entails X) :
    Der sg (HeapTypicality.effects N) (.reg .part L (generateThen n Q r) F Fx.none) := by
  induction n generalizing Γ with
  | zero =>
    refine .subEffectReg (𝓔 := HeapTypicality.effects N) (ε := Fx.none.both δ)
      (.inhale (𝓔 := HeapTypicality.effects N) (ε := δ) (.conseq (toDer b) ?_)) (Fx.le_none _)
    rintro ⟨γ,x⟩ w ⟨q,f,hq,hf,j⟩
    exact input (γ,x) ⟨q,f,⟨[],⟨rfl,List.nodup_nil,Finset.disjoint_empty_left _⟩,hq⟩,hf,j⟩
  | succ n ih =>
    refine .subEffectReg (𝓔 := HeapTypicality.effects N) (ε := Fx.detNb.both Fx.none)
      (.new (𝓔 := HeapTypicality.effects N) (ε := Fx.none) (ih Q.next (insert b) ?_)) (Fx.le_none _)
    rintro ⟨⟨γ,y⟩,x⟩ w ⟨q,f,⟨ys,hys,hq⟩,⟨hf,hy⟩,j⟩
    rw [inserted]
    apply input (γ,x)
    refine ⟨q,f,⟨y :: ys, (fresh_cons ..).mpr ⟨?_,?_⟩,hq⟩,hf,j⟩
    · change Disjoint (supp (𝔸 := N) (show N from y)) (supp γ) at hy
      rwa [supp_name,Finset.disjoint_singleton_left] at hy
    · change Fresh n ys (supp (𝔸 := N) ((γ,y) : (model N).env (.base .loc :: Γ))) at hys
      rw [supp_cons] at hys
      change Fresh n ys (supp γ ∪ supp (𝔸 := N) (show N from y)) at hys
      rwa [supp_name,Finset.union_singleton] at hys

theorem vector {Q : Post N Γ A} {n : ℕ} (hp : HeapTypicality.Exact P)
    (b : On sg (HeapTypicality.effects N) NoReplace (.reg .part L.wk r ((Q.hidden n).star F.wk) δ)) :
    Der sg (HeapTypicality.effects N) (.reg .part L (specThen n P Q r) (P.star F) Fx.none) := by
  refine .subEffectReg (𝓔 := HeapTypicality.effects N) (ε := Fx.detNb.both Fx.none)
    (.exhale (𝓔 := HeapTypicality.effects N) (ε := Fx.none) .unit (det hp)
      (generate n Q.skip (insert b) ?_)) (Fx.le_none _)
  rintro ⟨⟨γ,i⟩,x⟩ w ⟨q,f,⟨ys,hys,hq⟩,⟨hf,_⟩,j⟩
  rw [inserted]
  change Fresh n ys (supp (𝔸 := N) ((γ,i) : (model N).env (.unit :: Γ))) at hys
  rw [supp_cons] at hys
  exact ⟨q,f,⟨ys,⟨hys.1,hys.2.1,hys.2.2.mono_right Finset.subset_union_left⟩,hq⟩,hf,j⟩

end SSA.ReplaceEndpoints.Proofs
