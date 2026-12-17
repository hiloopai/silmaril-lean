module

public import Silmaril.SSA.BasePreservation.ProtectedNames.Visibility.Example.Defs
public import Silmaril.SSA.BasePreservation.Limits.Thms

/-! The intervening identity is harmless for the equation, but separates
the two commands required by the total acquisition rule. -/

public section
noncomputable section
namespace SSA.BasePreservation.Visibility.Example.Proofs
open Nom Ref SSA.Std SepAlg BaseStructure Standard Escape

variable (N : Type) [DecidableEq N] [Infinite N]
local notation "E" => HeapTypicality.effects N

private abbrev cell : Assn (model N) [.unit, Addr, Addr] := (pt (.var .z) (numT 0)).wk

private theorem avail : (cell N).AvailNu := by
  intro γ w a _ ha
  refine ⟨(), Heap.single a (.num 0), ?_, _, Heap.join_single (fun h => ha (w.dom_subset_supp h)) _⟩
  change Heap.single a (.num 0) ∈ (pt (𝔸 := N) (.var .z) (numT 0)).sat (γ, a)
  simp only [pt, Set.mem_ofPred_eq, val_numT, Model.val, Model.var]

private theorem determinate : ∀ δ, (((cell N).wk (A := .unit)).fam δ).Determinate := by
  rintro δ w f u g v _ _ i j hi hj
  have same : u = v := hi.trans hj.symm
  exact ⟨rfl, join_cancel i (same.symm ▸ j)⟩

theorem no_total {L : LTyR (model N) [Addr] (.arr Addr)} {ε : Fx} {P : Assn (model N) [Addr]}
    (h : ∃ γ w, w ∈ P.sat γ) : ¬ Proven (.reg .tot L (separated N) P ε) := by
  intro d
  obtain ⟨γ, w, hw⟩ := h
  obtain ⟨a, choose⟩ := Limits.split_needs_availability d γ w hw
  obtain ⟨b, p, t, hp, j⟩ := choose (Heap.single a (.num 0))
  change p ∈ (pt (𝔸 := N) (.var .z) (numT 0)).sat (γ, a) at hp
  simp only [pt, Set.mem_ofPred_eq, val_numT, Model.val, Model.var] at hp
  subst p
  exact Finset.disjoint_left.mp j.1 (mem_dom_single _ _) (mem_dom_single _ _)

private theorem run : Proven (.reg .part (((restricted N).wk (A := Addr)).wk (A := .unit) |>.wk (A := .unit))
    (RTm.new (temporary N [Addr])).wk.wk.wk .emp Fx.none) := by
  let σ : Subst [] [.unit, .unit, Addr, Addr] := fun {_} v => nomatch v
  obtain ⟨_, _, d⟩ := producer_exit σ (Generation.Test.code N).exactPre (Generation.Test.certificate (N := N))
  have syn : (RTm.new (temporary N [])).subst σ =
      (((RTm.new (temporary N [Addr])).wk (A := Addr)).wk (A := .unit)).wk (A := .unit) := by
    simp only [temporary, RTm.subst, RTm.wk, RTm.ren, Tm.subst, Tm.wk, Tm.ren, Tm.up_pure,
      Subst.lift, Ren.lift, Ren.wk]
  rw [syn] at d
  refine .subEffectReg (.narrowReg d.forgetReg (.arr ?_ (Fx.le_refl _))) (Fx.le_none _)
  rintro ⟨⟨⟨⟨γ, x⟩, a⟩, b⟩, y⟩ w hw
  obtain ⟨z, hz, h⟩ := (freshExit_iff _ _ _).mp hw
  refine (freshExit_iff γ y w).mpr ⟨z, ?_, ?_⟩
  · erw [supp_cons (I := model N) (Γ := [.unit, Addr, Addr]) (A := .unit) ((γ, x), a) b,
      supp_cons (I := model N) (Γ := [Addr, Addr]) (A := .unit) (γ, x) a,
      supp_cons (I := model N) (Γ := [Addr]) (A := Addr) γ x] at hz
    exact fun k => hz (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ k)))
  · simp only [Assn.substS, Assn.map] at h ⊢
    erw [Model.substEnv_lift, Model.substEnv_lift] at h ⊢
    exact h

theorem scratch :
    Proven (.reg .part (restricted N) (separated N) .emp Fx.none) ∧
      Proven (.eqReg (restricted N) (separated N) (.new (temporary N [Addr])) .emp) := by
  let L := restricted N
  let r := RTm.new (temporary N [Addr])
  let u := RTm.inhale .unit (cell N) (.exhale .unit (cell N).wk r.wk.wk.wk)
  have d : Proven (.reg .part L.wk u (Assn.emp.wk.and .fresh) Fx.none) := by
    refine .subEffectReg (.inhale (𝓔 := E) (ε := Fx.none) ?_) (Fx.le_none _)
    have a := Der.exhale (𝓔 := E) (F := .emp) (ε := Fx.none) .unit (determinate N)
      ((run N).conseq (fun _ _ k => k.1))
    refine .subEffectReg (.conseq a ?_) (Fx.le_none _)
    rintro _ _ ⟨p, f, hp, ⟨hf, _⟩, j⟩
    exact ⟨p, f, hp, hf, j⟩
  have g := Der.new (𝓔 := E) (L := L) (P := .emp) (ε := Fx.none) d
  have f := Der.sletReg .stoup d
  have id : u.ssubst .stoup = u := by
    simp only [u, r, temporary, RTm.ssubst, RTm.wk, RTm.ren, Tm.ren]
  have e := Der.stoupBetaReg f (id.symm ▸ d)
  rw [id] at e
  obtain ⟨_, _, hn⟩ := (Generation.Test.reverse (N := N)).1
  have ht : Proven (.reg .part L r .emp Fx.none) := .subEffectReg hn.forgetReg (Fx.le_none _)
  exact ⟨.subEffectReg (.new (𝓔 := E) (ε := Fx.none) f) (Fx.le_none _),
    (Der.congNew e).transReg (.newInhaleExhale r (avail N) (determinate N) g ht)⟩

end SSA.BasePreservation.Visibility.Example.Proofs
