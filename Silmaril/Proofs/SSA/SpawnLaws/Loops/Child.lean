module

public import Silmaril.SSA.SpawnLaws.Loops.Defs

public section

namespace Silmaril.SSA.SpawnLaws.Proofs

open _root_.SSA Nom Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {T : S.CTy}

open SepAlg Machine
open scoped ProdAlg Pointwise

attribute [local instance] Machine.instNominalPUnit

variable {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {D : Finset 𝔸}
  {J : Set (X × W)} {Q : Set (Y × W)} {body : X → I.T ((Y ⊕ X) × I.Th)}

theorem complete_sup : FunSupports (↑D : Set 𝔸) (complete (I := I) (X := X)) := by
  intro π _ p
  simp only [complete, Tree.smul_bind, Tree.smul_ret]
  rfl

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
  (progress : Progress I) {p : X × I.Th} {h g w : W}

include hW in
theorem safe_input (hm : (p, h) ∈ residualPost I J) (D : Finset 𝔸) :
    ∃ B, D ⊆ B ∧ I.M.Safe {emp} B (Tree.ret p) h (spawnPost I.M {emp} fun _ => J) := by
  obtain ⟨a, b, j, hx, dr, loc⟩ := hm
  obtain ⟨s, hs⟩ := p.2.2
  let B := (D ∪ supp p) ∪ s
  have sp : Supports (↑B : Set 𝔸) (Tree.ret p : I.T _) := fun π hp => by
    rw [Tree.smul_ret, smul_eq_of_fixes_supp (fun a ha => hp a (by simp [B, ha]))]
  have l := loc 1
  rw [one_smul] at l
  have t := child_thread l dr
  have sc : Supports (↑B : Set 𝔸) p.2.1 := supports_mono Finset.subset_union_right hs
  exact ⟨B, Finset.subset_union_left.trans Finset.subset_union_left, safe_ret sp
    ⟨a, b, j, hx, Triple.safe hW (I.tAct_persAct hW) t.acts t.triple empty_support sc
      (Finset.empty_subset _) rfl⟩⟩

include hW hE in
theorem complete_triple (sq : Supports (↑D : Set 𝔸) J) (p : X × I.Th) :
    I.M.Triple (complete p) {h | (p, h) ∈ residualPost I J} J := by
  refine Safe.triple₀ (Machine.withGhost_equivariant hE) sq fun h hm => ?_
  obtain ⟨B, _, s⟩ := safe_input hW hm D
  have cl := s.close monotone_const
  rw [Sched.close, Tree.ret_bind] at cl
  exact ⟨B, cl⟩

include hI hW progress in
theorem child_progress {t : I.Th} (l : Acts (LocalChoice I) t.1) (dr : Drains I t h)
    (j : Join h g w) : I.M.ExitsTo t.1 w (Res.mk ∅ (PUnit.unit, g)) ∨ I.M.Diverges t.1 w := by
  have inv : I.M.LocalInv (fun (c : I.T PUnit) v => Acts (LocalChoice I) c ∧ ¬ I.M.Faults c v) :=
    localInv_acts hW (fun _ a => a.elim (fun u => u.localAct hW) (fun e => e.symm ▸ I.sch.localAct))
  have nb : I.M.Unblocked (fun (c : I.T PUnit) v => Acts (LocalChoice I) c ∧ ¬ I.M.Faults c v) := by
    rintro _ _ _ w a κ O ⟨hc, _⟩ _ rfl eq
    rcases hc.node.1 with loc | rfl
    · exact GLocal.nonempty progress loc w O eq
    · rw [I.sch.step_eq] at eq
      rw [← Option.some.inj eq]
      exact ⟨_, .inl rfl⟩
  obtain ⟨s, hs⟩ := t.2
  rcases inv.exits_or_diverges (Machine.withGhost_noInvent hI hW) nb
      ⟨l, (dr _ _ (join_emp h)).1⟩ j hs with ⟨B, x, u, ex⟩ | dv
  · have e : I.M.ExitsTo t.1 w (Res.mk B (x, u)) := ⟨_, _, _, ex, rfl⟩
    exact .inl ((dr g w j).2 _ e ▸ e)
  · exact .inr dv

include hE hI hW progress in
theorem complete_unique (hm : (p, h) ∈ residualPost I J) (j : Join h g w)
    (nd : ¬ I.M.Diverges (complete p) w) :
    ∃ y v, I.M.ExitsTo (complete p) w (Res.mk ∅ (y, v)) ∧
      ∀ o, I.M.ExitsTo (complete p) w o → o = Res.mk ∅ (y, v) := by
  obtain ⟨a, b, jab, _, dr, loc⟩ := hm
  obtain ⟨v, _, jv⟩ := join_assoc (join_comm jab) j
  have k : FunSupports (↑(supp (𝔸 := 𝔸) p.1) : Set 𝔸) (fun _ : PUnit => (Tree.ret p.1 : I.T _)) :=
    fun π hπ _ => (Tree.smul_ret π _).trans (congrArg Tree.ret (smul_eq_of_fixes_supp hπ))
  have e := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have no : ¬ I.M.Diverges p.2.1 w := fun d => nd (d.bind_left e k)
  have l := loc 1
  rw [one_smul] at l
  have ex := (child_progress hI hW progress l dr jv).resolve_right no
  obtain ⟨_, hs⟩ := p.2.2
  have eq := out_bind_uniq e (Machine.withGhost_noInvent hI hW) hs k (dr _ _ jv).1 no ex (dr _ _ jv).2
  have same := ((out_eq_iff'.mp eq.symm).2 I.M.not_faults_ret).1
  refine ⟨p.1, v, (same _).mp ⟨_, _, _, .ret _ _, rfl⟩, fun o hx => ?_⟩
  obtain ⟨_, _, _, run, rfl⟩ := (same o).mpr hx
  obtain ⟨rfl, rfl, rfl⟩ := I.M.exits_ret_iff.mp run
  rfl

end Silmaril.SSA.SpawnLaws.Proofs
