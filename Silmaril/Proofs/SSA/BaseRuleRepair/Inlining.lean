module

public import Silmaril.SSA.BaseRuleRepair.Inlining.Defs

/-!
# Why the two inlined typings of variant simulation are extra assumptions

Neel Krishnaswami's *ssa-v2*, base §4.11 and proof §§1.8–1.9.
We specialize the public `BasePreservation.FixBeta.Read` counterexample
to a simulation with the identity change of entry. The typing proofs
adapt the folded-read derivation, allowing a reassembled input record.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.BaseRuleRepair.Proofs

open Nom Ref SSA.Std SepAlg BasePreservation BasePreservation.Escape BasePreservation.FixBeta
open Invariant (finish loc)
open Silmaril.SSA.StoupRead (someZero)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}

private theorem hide : (readVariant 𝔸).ex = Read.input 𝔸 .one := by
  unfold readVariant Read.input
  simp only [LTyR.wk, LTyR.map, LTyR.ex]
  congr 1
  apply Assn.ext
  intro γ
  ext w
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩

/-- The common exit reads the specified address under the original contract. -/
theorem read_exit : Proven (.lab .tot (Read.out 𝔸) (Read.exit 𝔸) (Read.input 𝔸 .one)) := by
  unfold Read.exit Read.input Read.out Invariant.cell
  have h : Proven (N := 𝔸) (.reg .tot (.arr .unit .top .one)
      (BaseStructure.Read.readJump (Γ := [.unit, loc]) (.var (.s .z)))
      ((pt (.var (.s .z)) (numT 0)).star .emp) (Fx.one.both Fx.one)) := by
    refine .op (𝓔 := HeapTypicality.effects 𝔸) (Sg := specs 𝔸) (f := SEOp.read) (ε := Fx.one)
      (.var (.s .z)) (numT 0) (.conseq (.app .stoup .unit (Fx.one_le _)) (fun _ _ _ => trivial))
  rw [Std.star_emp, ← Std.pt_wk_num] at h
  exact .lam (𝓔 := HeapTypicality.effects 𝔸) (ε := Fx.one)
    (.subEffectReg h (Fx.le_both (Fx.le_refl _) (Fx.le_refl _)))

-- Any jump typed at the loose domains below can be used after the observation.
-- This covers both the original and the repacked projections.
private theorem observe (Q : Assn (model 𝔸) Γ) (K : LTyR (model 𝔸) Γ finish)
    (hz : Q.Entails someZero) {r : RTm (model 𝔸) (.unit :: Γ) (.prod finish finish) .reg}
    (jump : Proven (.reg .tot (.prod (.arr .unit .top .one) (.arr .unit .bot .none)) r .top Fx.one)) :
    Proven (.reg .tot (.prod (.arr .unit Q.wk .one) K) (.observe .unit someZero r) Q Fx.one) := by
  let L : LTyR (model 𝔸) Γ (.prod finish finish) :=
    .prod (.arr .unit .top .one) (.arr .unit .bot .none)
  have d : Proven (.reg .tot L (.observe .unit someZero r) Q (Fx.one.both Fx.one)) := by
    refine .conseq (.observe (𝓔 := HeapTypicality.effects 𝔸) (P := someZero) (F := .emp)
      (ε := Fx.one) .unit (fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl) ?_) ?_
    · exact jump.conseq (fun _ _ _ => trivial)
    · exact fun γ w hw => ⟨w, emp, hz γ hw, rfl, join_emp w⟩
  have i := Der.roInv d ⟨trivial, trivial⟩ Q .emp Fx.one
  refine .subEffectReg (.narrowReg (.conseq i (fun _ w hw => ⟨w, emp, ⟨hw, hw⟩, rfl, join_emp w⟩))
    (.prod (.arr ?_ (Fx.one_le _)) ?_)) (Fx.le_both (Fx.le_both (Fx.le_refl _) (Fx.le_refl _)) (Fx.le_refl _))
  · rintro γ w ⟨p, _, ⟨_, hp⟩, rfl, hj⟩
    rw [join_func hj (join_emp p)]
    exact hp
  · cases K
    exact .arr (fun _ _ ⟨_, _, ⟨h, _⟩, _⟩ => h.elim)
      ⟨fun h => h.1.elim, fun h => h.1.elim, fun h => h.1.elim⟩

/-- In particular, take the empty well-founded relation on unit. -/
theorem read_smaller (ρ : (model 𝔸).ty .unit → (model 𝔸).ty .unit → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) :
    Proven (.lab .tot (.prod (Read.input 𝔸 .one).wk ((readVariant 𝔸).lower ρ hρ))
      (Read.body 𝔸).wk (readVariant 𝔸)) := by
  refine .lam (𝓔 := HeapTypicality.effects 𝔸) (ε := Fx.one) ?_
  apply observe
  · intro γ w hw
    refine ⟨γ.1.1.2, ?_⟩
    change w ∈ (Invariant.cell 𝔸).sat γ.1.1 at hw
    simpa only [Invariant.cell, pt, Set.mem_ofPred_eq, val_numT, Model.val, Model.var] using hw
  · exact .app (.fst .stoup) .unit (Fx.one_le _)

/-- Both sides of the identity square are typed at the invariant, and
the square is derived in the full standard calculus. -/
theorem read_square :
    let L := (Read.input 𝔸 .one).prod (readVariant 𝔸).ex
    let t := Read.body 𝔸
    let x := t.ssubst (.pair (.fst .stoup) (.snd .stoup))
    Proven (.lab .part L t (readVariant 𝔸).ex) ∧ Proven (.lab .part L x (readVariant 𝔸).ex) ∧
      Proven (.eqLab L x t (readVariant 𝔸).ex) := by
  let M := Read.input 𝔸 Fx.one
  let ρ : (model 𝔸).ty .unit → (model 𝔸).ty .unit → Prop := fun _ _ => False
  let hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n) := fun _ _ _ h => h
  have ht : Proven (.lab .part (M.prod (readVariant 𝔸).ex) (Read.body 𝔸) (readVariant 𝔸).ex) :=
    .exLab (.narrowLab (.forgetLab (read_smaller ρ hρ)) (.prod (.refl _) (.ex_wk_lower ρ hρ _)))
  have hx : Proven (.lab .part (M.prod (readVariant 𝔸).ex)
      ((Read.body 𝔸).ssubst (.pair (.fst .stoup) (.snd .stoup))) (readVariant 𝔸).ex) := by
    rw [hide]
    refine .forgetLab (.lam (𝓔 := HeapTypicality.effects 𝔸) (ε := Fx.one) ?_)
    apply observe
    · intro γ w hw
      refine ⟨γ.1.2, ?_⟩
      change w ∈ (Invariant.cell 𝔸).sat γ.1 at hw
      simpa only [Invariant.cell, pt, Set.mem_ofPred_eq, val_numT, Model.val, Model.var] using hw
    · exact .app (.fst (.pair (.fst .stoup) (.snd .stoup))) .unit (Fx.one_le _)
  have k : Proven (.lab .part (M.prod (readVariant 𝔸).ex) .stoup (M.prod (readVariant 𝔸).ex)) := .stoup
  have p := Der.pair k.fst k.snd
  have e := Der.congSletLab (Der.andEta p k) ht.reflLab
  exact ⟨ht, hx, (Der.stoupBetaLab (.sletLab p ht) hx).symmLab.transLab
    (e.transLab (.stoupBetaLab (.sletLab k ht) ht))⟩

/-- Both §4.1 conclusion endpoints are the typed loop. For the identity
change of entry, the two further inlined terms coincide and neither is typable,
even with an unconstrained grade in partial mode. -/
theorem inlining_failure :
    let s := Read.exit 𝔸
    let t := Read.body 𝔸
    let h : RTm (model 𝔸) [loc] finish (.lab finish) := .stoup
    let J := (readVariant 𝔸).ex
    Proven (.lab .tot J h J) ∧ Proven (.lab .tot (Read.out 𝔸) (h.ssubst (.fix s t)) J) ∧
      ¬ Proven (.lab .part (Read.out 𝔸) (t.ssubst (.pair s (.fix s t))) (J.set .none)) ∧
      ¬ Proven (.lab .part (Read.out 𝔸) (t.ssubst (.pair s (h.ssubst (.fix s t)))) (J.set .none)) := by
  dsimp only
  rw [hide]
  exact ⟨.stoup, Read.folded, Read.no_unfold .part .none, Read.no_unfold .part .none⟩

end SSA.BaseRuleRepair.Proofs
