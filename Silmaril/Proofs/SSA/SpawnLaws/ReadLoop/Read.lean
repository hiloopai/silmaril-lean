module

public import Silmaril.SSA.SpawnLaws.ReadLoop.Defs
public import Silmaril.SSA.SpawnLaws.Thms

public section

namespace Silmaril.SSA.SpawnLaws.Proofs

open _root_.SSA Nom Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {T : S.CTy}

open SepAlg
attribute [local instance] Machine.instNominalPUnit
variable (P : Assn I Γ) (γ : I.env Γ)

theorem unit_functional (P : Assn I (.unit :: Γ)) (γ : I.env Γ) :
    (P.fam γ).Functional := fun _ _ _ _ _ _ _ _ _ _ _ => rfl

private noncomputable def test : I.sig.Act :=
  ⟨.inr (.observe .unit), (P.wk.wk : Assn I (.unit :: .unit :: Γ)).fam (γ, PUnit.unit)⟩

private theorem loop_eq :
    (readLoop P).den γ = Tree.node (test P γ) (fun _ => (readLoop P).den γ) := by
  simp only [readLoop, RTm.den, Model.val, Tree.bind_ret]
  conv_lhs => rw [Tree.dagger_fix]
  change ((Tree.op (test P γ)).bind fun _ => Tree.ret (Sum.inr PUnit.unit)).bind _ = _
  rw [← Tree.node_eq_bind, Tree.bind_node]
  simp only [Tree.ret_bind, Sum.elim_inr]

private theorem test_eq (hW : NomSepAlg.W1 𝔸 W) {h f w : W} (hh : h ∈ P.sat γ) (hj : Join h f w) :
    I.M.step (test P γ) w = some {Res.mk ∅ (PUnit.unit, w)} := by
  change orFault (observeSet ((P.wk.wk : Assn I (.unit :: .unit :: Γ)).fam (γ, PUnit.unit)) w) = _
  rw [observeSet_eq (e := PUnit.unit) (unit_functional (P.wk.wk : Assn I (.unit :: .unit :: Γ)) (γ, PUnit.unit)) (join_comm hj) hh hW, orFault_singleton]
  rfl

-- Every finite prefix of this infinite computation has the same tree and state.
private theorem stationary {X : Type} [Nominal 𝔸 X] {c : I.T X} {a : I.sig.Act}
    {r : I.sig.R a} {w : W} (hc : c = Tree.node a (fun _ => c))
    (hs : I.M.step a w = some {Res.mk ∅ (r, w)}) {d : I.T X} {v : W}
    (reach : I.M.Reaches c w d v) : d = c ∧ v = w := by
  induction reach with
  | refl => exact ⟨rfl, rfl⟩
  | step step _ ih =>
    obtain ⟨O, b, ho, hb, _, _, _, eq⟩ := (hc ▸ step).node_inv
    rw [hs, Option.some.injEq] at ho
    subst O
    have v := congrArg Prod.snd (Res.eq_of_mk_eq_mk_empty hb).1
    dsimp only at eq v
    cases eq
    cases v
    exact ih hc hs

private theorem spin {X : Type} [Nominal 𝔸 X] {c : I.T X} {a : I.sig.Act}
    {r : I.sig.R a} {w : W} (hc : c = Tree.node a (fun _ => c))
    (hs : I.M.step a w = some {Res.mk ∅ (r, w)}) (supp : Tree.FinSupp 𝔸 c) :
    I.M.Diverges c w ∧ ¬ I.M.Faults c w ∧ ∀ o, ¬ I.M.ExitsTo c w o := by
  have one : I.M.Step c w ∅ c w := by
    have h := Machine.Step.node_fin (hc ▸ supp) hs (b := r) (w' := w) rfl
    rwa [← hc] at h
  refine ⟨⟨fun d v => d = c ∧ v = w, ⟨rfl, rfl⟩, ?_⟩, ?_, ?_⟩
  · rintro _ _ ⟨rfl, rfl⟩
    exact Or.inr ⟨_, _, _, one, rfl, rfl⟩
  · rintro ⟨_, _, b, κ, reach, hb, bad⟩
    obtain ⟨rfl, rfl⟩ := stationary hc hs reach
    cases Tree.node_act_inj (hc.symm.trans hb)
    rw [hs] at bad
    cases bad
  · have reaches : ∀ {d : I.T X} {v B x u}, I.M.Exits d v B x u → I.M.Reaches d v (.ret x) u := by
      intro d v B x u run
      induction run with
      | ret => exact .refl ..
      | step st _ ih => exact .step st ih
    rintro _ ⟨_, x, _, run, _⟩
    exact Tree.ret_ne_node x _ _ ((stationary hc hs (reaches run)).1.trans hc)

theorem readLoop_ro (hW : NomSepAlg.W1 𝔸 W) : I.M.Ro ((readLoop P).den γ) (P.sat γ) := by
  intro h hh f w hj
  obtain ⟨div, no, never⟩ := spin (loop_eq P γ) (test_eq P γ hW hh hj)
    ⟨_, (readLoop P).supports_den γ⟩
  exact ⟨no, .inl ⟨div, never⟩⟩

theorem serial_badProgram (hW : NomSepAlg.W1 𝔸 W) {h f w : W} (hh : h ∈ P.sat γ) (hj : Join h f w) :
    I.M.Diverges ((serialS (badProgram P)).den γ) w ∧
      ¬ I.M.Faults ((serialS (badProgram P)).den γ) w ∧
      ∀ o, ¬ I.M.ExitsTo ((serialS (badProgram P)).den γ) w o := by
  apply spin (a := test P γ) _ (test_eq P γ hW hh hj) ⟨_, (serialS (badProgram P)).supports_den γ⟩
  let d := fun _ : PUnit => (badRead I (.unit :: Γ)).den (γ, PUnit.unit)
  have eq : (serialS (badProgram P)).den γ = ((readLoop P).den γ).bind d := by
    change (((readLoop P).den γ).bind fun x => Tree.ret x).bind d = _
    rw [Tree.bind_ret]
  rw [eq]
  conv_lhs => rw [loop_eq, Tree.bind_node]

theorem startLoop_eq : (startLoop P).den γ = Machine.Sched.spawnR 𝔸 ((readLoop P).den γ) := by
  simp only [startLoop, STm.den, Machine.Sched.close_lift]
  exact I.sch.seqS_ret_lift _

private theorem bad_node (δ : I.env Γ) (w : W) :
    ∃ a κ, (badRead I Γ).den δ = Tree.node a κ ∧ I.M.step a w = none := by
  let a : I.sig.Act := ⟨.inr (.observe .unit), (Assn.bot : Assn I (.unit :: Γ)).fam δ⟩
  refine ⟨a, (fun _ => Tree.ret PUnit.unit), ?_, ?_⟩
  · exact (Tree.node_eq_bind a (fun _ => (Tree.ret PUnit.unit : I.T PUnit))).symm
  · change orFault (observeSet ((Assn.bot : Assn I (.unit :: Γ)).fam δ) w) = _
    have empty : observeSet ((Assn.bot : Assn I (.unit :: Γ)).fam δ) w = ∅ := by
      ext o
      constructor
      · rintro ⟨_, _, _, _, bad, _⟩
        exact bad.elim
      · exact False.elim
    simp only [empty, orFault, ↓reduceIte]
    rfl

theorem concurrent_badProgram (w : W) :
    I.M.Faults (Machine.Sched.close ((badProgram P).den γ)) w := by
  let c := (readLoop P).den γ
  let d := (badRead I (.unit :: Γ)).den (γ, PUnit.unit)
  have hs : Tree.FinSupp 𝔸 c := ⟨_, (readLoop P).supports_den γ⟩
  have eq : Machine.Sched.close ((badProgram P).den γ) =
      (I.sch.inter c d).bind fun p => Tree.ret p.2 := by
    simp only [badProgram, STm.den, startLoop_eq]
    exact close_spawn_inter I.sch c d hs
  rw [eq]
  obtain ⟨a, κ, hd, hf⟩ := bad_node (I := I) (Γ := .unit :: Γ) (γ, PUnit.unit) w
  change d = Tree.node a κ at hd
  have hc : ∀ x, c ≠ Tree.ret x := fun x e => Tree.ret_ne_node x _ _ (e.symm.trans (loop_eq P γ))
  have hn : ∀ x, d ≠ Tree.ret x := fun x e => Tree.ret_ne_node x _ _ (e.symm.trans hd)
  obtain ⟨s, hs⟩ := hs
  let t := supp (𝔸 := 𝔸) ((γ, PUnit.unit) : I.env (.unit :: Γ))
  have g : Machine.Known (s ∪ t ∪ supp w) c d w :=
    ⟨hs.mono (by simp), ((badRead I (.unit :: Γ)).supports_den (γ, PUnit.unit)).mono (fun _ h => Finset.mem_union_left _ (Finset.mem_union_right _ h)),
      Finset.subset_union_right⟩
  have st := I.sch.step_right hc hn (g.inter I.sch) w
  refine Machine.Halts.step (Machine.Step.bind (sd := ∅)
    (fun π _ p => Tree.smul_ret π p.2) st (Finset.disjoint_empty_left _)) ?_
  rw [hd, I.sch.interR_node, Tree.bind_node]
  exact Machine.faults_node_none hf

theorem not_valid_inv (h : W) (owns : h ∈ P.sat γ) (nonempty : emp ∉ P.sat γ) :
    ¬ ValidS (.arr .unit (Assn.emp.and P.wk) Fx.one) (startLoop P) P := by
  intro valid
  have safe := valid γ h owns (supp γ) (le_refl _)
  rw [startLoop_eq] at safe
  obtain ⟨_, _, _, he, _⟩ := safe.ret_mem
  exact nonempty (he.1 ▸ he.2)

end Silmaril.SSA.SpawnLaws.Proofs
