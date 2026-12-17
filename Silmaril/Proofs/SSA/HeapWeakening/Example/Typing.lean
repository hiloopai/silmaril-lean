module

public import Silmaril.SSA.HeapWeakening.Example.Defs

/-! Use a two-element variant as in ObservationRelay.Example. The
first block consumes the higher rank and may call the second. -/

public section
noncomputable section
namespace SSA.HeapWeakening.Example.Proofs
open Ref Nom SSA.Std BaseStructure Standard BasePreservation Escape AllocationCongruence SepAlg

variable {N : Type} [DecidableEq N] [Infinite N]
local notation "S" => RuleCorrespondence.baseSpecs N
local notation "E" => HeapTypicality.effects N
local notation "D" => On S E NoReplace
local macro "nr" : term => `(by unfold NoReplace; decide)

private abbrev exitTy := LTyR.arr .unit (freshExit (cell N).wk) Fx.one
private abbrev targets := LTyR.prod (exitTy (N := N)) exitTy

private theorem weaken {j : Site.J N} (d : D j) (A : sig.Ty) : D (wk A j) :=
  wk_subst j A ▸ on_wk (heapSubst N) nr (fun _ => nr) (fun h => h rfl) d A

private theorem allocated : D (.reg .tot targets (allocate N) .emp Fx.nbOnly) := by
  let U := ((offer N).subst .unit).star .emp
  let V := U.wk.and (Assn.eqTop .unit)
  let W := (((S).sp .ch).postAt .unit .unit).star V.wk
  let T := targets (N := N)
  have keep : W.Entails (((freshExit (cell N).wk).subst .unit).wk.wk.wk) := by
    rintro _ w ⟨_, _, rfl, ⟨⟨v, _, ⟨_, h⟩, rfl, i⟩, _⟩, j⟩
    rw [join_func (join_comm j) (join_emp _), join_func i (join_emp v)]
    exact h
  have branches : D (.reg .tot T.wk.wk.wk
      (.case (.var .z) (.app (.fst .stoup) .unit) (.app (.snd .stoup) .unit)) W (Fx.one.both Fx.one)) := by
    refine .case (𝓔 := E) (ε := Fx.one) (ε' := Fx.one) nr ?_ ?_
    · exact .conseq nr (.app nr (.fst nr (.stoup nr)) .unit (Fx.le_refl _)) (fun γ _ h => keep γ.1 h.1)
    · exact .conseq nr (.app nr (.snd nr (.stoup nr)) .unit (Fx.le_refl _)) (fun γ _ h => keep γ.1 h.1)
  have choose := On.op (Sg := S) (𝓔 := E) (f := .ch) (F := V) (L := T.wk.wk) (ε := Fx.one.both Fx.one)
    nr .unit .unit branches
  have obs : D (.reg .tot T.wk (guard N) U (Fx.one.both Fx.nbOnly)) := by
    refine .observe (𝓔 := E) (ε := Fx.nbOnly) nr .unit (fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl) ?_
    exact .subEffectReg nr (.conseq nr choose (fun _ w h => ⟨emp, w, rfl, h, join_comm (join_emp _)⟩))
      ⟨False.elim, False.elim, fun _ => ⟨trivial, trivial, trivial⟩⟩
  have t : D (.reg .tot T (allocate N) (.star .emp .emp) (Fx.detNb.both (Fx.one.both Fx.nbOnly))) := by
    refine .opFresh (Sg := S) (𝓔 := E) (f := .alloc) (ε := Fx.one.both Fx.nbOnly) nr (numT 0) .unit rfl
      (.conseq nr obs ?_)
    rintro ⟨γ, x⟩ _ ⟨⟨v, _, h, rfl, j⟩, fresh⟩
    refine ⟨v, emp, ⟨fresh, ?_⟩, rfl, j⟩
    change Disjoint (supp (𝔸 := N) x) (supp γ) at fresh
    rw [supp_name, Finset.disjoint_singleton_left] at fresh
    exact (freshExit_iff (A := .unit) (Q := (cell N).wk) γ () v).mpr ⟨x, fresh, h⟩
  rw [star_emp] at t
  exact .subEffectReg nr t ⟨False.elim, False.elim, fun _ => ⟨trivial, trivial, trivial⟩⟩

private abbrev Bit : sig.Ty := .sum .unit .unit

private def below (x y : (model N).ty Bit) : Prop := x = .inl () ∧ y = .inr ()

private theorem equivariant (π : FinPerm N) (x y : (model N).ty Bit) (h : below x y) :
    below (π • x) (π • y) := by
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

private theorem wf : WellFounded (below (N := N)) := by
  refine ⟨fun x => .intro x ?_⟩
  rintro y ⟨rfl, _⟩
  refine .intro _ ?_
  rintro _ ⟨_, h⟩
  cases h

theorem typed : D (code N).typing := by
  let L := exitTy (N := N)
  let K := LTyR.arr (I := model N) (Γ := [Addr]) .unit .emp Fx.nbOnly
  let high : Assn (model N) [Bit, Addr] := Assn.emp.and (Assn.eqTop (.inr .unit))
  let M := LTyR.prod (K.wk.star high) (L.wk (A := Bit))
  have lam : D (.lab .tot targets (.lam (allocate N).wk) K) :=
    .lam (𝓔 := E) (ε := Fx.nbOnly) nr (weaken allocated .unit)
  have step : D (.lab .tot (.prod L.wk (M.lower below equivariant)) (body N).wk M) := by
    refine .pair nr (.sletLab nr ?_ (.frameLab nr (weaken lam Bit) high)) (.fst nr (.stoup nr))
    refine .pair nr (.subLab nr (.snd nr (.snd nr (.stoup nr))) (.arr ?_ (Fx.le_refl _)))
      (.subLab nr (.fst nr (.stoup nr)) (.arr ?_ (Fx.le_refl _)))
    · rintro ⟨⟨γ, k⟩, x⟩ w ⟨v, _, h, ⟨rfl, hk⟩, i⟩
      rw [join_func i (join_emp v)]
      change k = (model N).val (.inr .unit) γ at hk
      simp only [Model.val] at hk
      exact ⟨.inl (), ⟨rfl, hk⟩, h⟩
    · rintro _ _ ⟨v, _, h, ⟨rfl, _⟩, i⟩
      rwa [join_func i (join_emp v)]
  have loop := On.fixTotal (L := L) nr below equivariant wf (.stoup nr) step
  refine .conseq nr (.app nr (.fst nr loop) .unit (Fx.le_refl _)) ?_
  rintro γ _ rfl
  refine ⟨.inr (), emp, emp, rfl, ⟨rfl, ?_⟩, join_emp _⟩
  change Sum.inr () = (model N).val (.inr .unit) γ
  simp only [Model.val]

end SSA.HeapWeakening.Example.Proofs
