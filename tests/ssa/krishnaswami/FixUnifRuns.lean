module

import Silmaril.SSA.KrishnaswamiFixUnifRuns.Thms
meta import Lean.Elab.Command

/-!
# Client for Neel Krishnaswami's rule `fix-unif-N` on runs

Silmaril, 17 December 2026. See `docs/ssa/ssa-v2/comparisons/krishnaswami-fix-unif-runs.md`.
-/

-- Check both source and designated spellings, including which module owns each declaration.
open Lean in
run_cmd do
  let env ← getEnv
  let rows ← IO.FS.lines "docs/ssa/ssa-v2/fix-unif-runs-names.tsv"
  unless rows.size == 19 do throwError "Expected 18 public declarations"
  let pre := `Silmaril.SSA.KrishnaswamiFixUnifRuns
  let resolve (n : Name) := Elab.Command.liftCoreM <| realizeGlobalConstNoOverload (mkIdent n)
  let mut seen : NameHashSet := {}
  for row in rows[1:] do
    let [source, target, "added", mod] := row.splitOn "\t" | throwError "Malformed row"
    let n := target.toName
    unless (← resolve source.toName) == n && !seen.contains n do
      throwError "Wrong target or duplicate declaration for {source}"
    seen := seen.insert n
    if !(`SSA.Pool).isPrefixOf n then
      let other := n.replacePrefix `SSA.SC `SSA.Designated.SC
      unless (← resolve other) == n do throwError "Wrong target for {other}"
    let header :=
      if [`SSA.Pool.HasStart.any, `SSA.Pool.ValidRuns.of_not_hasStart,
          `SSA.Pool.ValidRuns.ret_mem_of_hasStart].contains n ||
          ((`SSA.SC.EqSemRuns).isPrefixOf n && n != `SSA.SC.EqSemRuns.pool_unifN) then
        `Defs
      else `Thms
    let expected := mod.toName.replacePrefix `SSA.SC pre ++ header
    let some idx := env.getModuleIdxFor? n | throwError "Missing declaration {n}"
    unless env.header.moduleNames[idx.toNat]! == expected do throwError "Wrong owner for {n}"

namespace SSA.Designated.SC.FixUnifExample

open Nom SepAlg SSA.Designated.Ref
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

-- For a supported return and a constant post, membership is required exactly at fitting parts.
example {X : Type} [Nominal 𝔸 X] {D : Finset 𝔸} {x : X} {p : Part 𝔸 W T.Fml}
    (Q : Set (X × Part 𝔸 W T.Fml)) (hx : Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X)) :
    Pool.ValidRuns I.Mt T.sem (fun _ => Q) (fun _ => ∅) D (Tree.ret x) p ↔
      (Pool.HasStart I.sig X T.sem ∅ p → (x, p) ∈ Q) := by
  constructor
  · intro hv hs
    obtain ⟨_, _, hq⟩ := SSA.SC.Pool.ValidRuns.ret_mem_of_hasStart hs.any hv
    exact hq
  · intro h
    by_cases hs : Pool.HasStart I.sig X T.sem D p
    · exact Pool.ValidRuns.ret hx (fun _ _ => h hs.any)
    · exact SSA.SC.Pool.ValidRuns.of_not_hasStart hs hx

-- UnifN uses the same name condition as the earlier tree-level uniformity theorem.
example (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) :
    (EqSemRuns.pool T hE hI hW1 hL).UnifOn (fun sc J τ => Pool.KeepsNames sc J τ) :=
  SSA.SC.EqSemRuns.pool_unifN T hE hI hW1 hL

variable {Γ : Ctx S} {ξ : Comp Γ} {l k a b : S.LTy}

-- Exchange the two feedback labels. The denotation changes the tag and retains the value.
private def swap : CTm T Γ ξ (.prod b a) (.lab (.prod a b)) :=
  .pair (.snd .stoup) (.fst .stoup)

private theorem swap_keeps (M : LTyR T.parts Γ (.prod a b)) :
    (swap (ξ := ξ)).KeepsNames M := by
  intro γ e e' q _ he
  cases e with
  | inl x =>
    have eq : Sum.inr x = e' := Tree.ret_inj he
    subst e'
    rw [SSA.supp_inl, SSA.supp_inr]
    exact Finset.subset_union_right.trans Finset.subset_union_left
  | inr x =>
    have eq : Sum.inl x = e' := Tree.ret_inj he
    subst e'
    rw [SSA.supp_inr, SSA.supp_inl]
    exact Finset.subset_union_right.trans Finset.subset_union_left

-- A commuting equation for one round suffices. No start witness is supplied.
example (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a)
    {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k}
    {A : LTyR T.parts Γ a} {B : LTyR T.parts Γ b}
    {s : CTm T Γ ξ l (.lab k)}
    {t : CTm T Γ ξ (.prod k (.prod a b)) (.lab (.prod a b))}
    {t' : CTm T Γ ξ (.prod k (.prod b a)) (.lab (.prod b a))}
    (hs : (scRuns T).ValidLab L s K)
    (ht : (scRuns T).ValidLab (.prod K (.prod A B)) t (.prod A B))
    (ht' : (scRuns T).ValidLab (.prod K (.prod B A)) t' (.prod B A))
    (he : PoolRelRuns.Lab (.prod K (.prod B A))
      (t.ssubst (.pair (.fst .stoup) (swap.ssubst (.snd .stoup)))) (swap.ssubst t') (.prod A B)) :
    PoolRelRuns.Lab L (.fix s t) (swap.ssubst (.fix s t')) (.prod A B) := by
  have idValid : (scRuns T).ValidLab (ξ := ξ) (.prod B A) .stoup (.prod B A) :=
    SafeRel.ValidLab.stoup scRuns_ret _
  have hh : (scRuns T).ValidLab (.prod B A) (swap (ξ := ξ)) (.prod A B) :=
    idValid.snd.pair idValid.fst
  exact SSA.SC.PoolRelRuns.Lab.fixUnifN hE hW1 hI hL
    (.pair (.snd .stoup) (.fst .stoup)) (swap_keeps (.prod A B)) hs ht ht' hh he

end SSA.Designated.SC.FixUnifExample
