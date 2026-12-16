module

public import Silmaril.SSA.Krishnaswami.Thread.TEqRefl.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEqSmul.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqRefl.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

namespace Machine

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem SafeDFRev.proof_gives {R : SafeRelD 𝔸 S W Fml X} {G : Finset 𝔸} {k : ThrKind.{u}}
    {v : ThrKind.ArgF 𝔸 Fml k} {κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X}
    (hW1 : NomSepAlg.W1 𝔸 W)
    (hF₀ : M.SafeDFRev sem R Q Sp G (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p)
    (hp : supp p ⊆ G) {r : ThrKind.Ret 𝔸 k} {m : EndMode Fml}
    {G' : Finset 𝔸} {p' : Part 𝔸 W Fml} (hg : Gives sem G p k v r m G' p') :
    R (m.post Q) (m.stop sem Sp) G' (κ r) p' ∧ supp p' ⊆ G' := by
  have hF := hF₀.names_step hW1 hp
  have hdl_eq : ∀ {a : 𝔸} {Qf Qf' : Fml} {p₀ p₀' : Part 𝔸 W Fml}, Join p₀ (hdl W a Qf) p →
      Join p₀' (hdl W a Qf') p → Qf = Qf' ∧ p₀ = p₀' := fun {a Qf Qf' p₀ p₀'} hj hj' => by
    have e := (hdl_sub (Sub.of_join_right hj)).symm.trans (hdl_sub (Sub.of_join_right hj'))
    obtain rfl : Qf = Qf' := congrArg Excl.val (Option.some.inj e)
    exact ⟨rfl, join_cancel hj hj'⟩
  cases k with
  | fork =>
    obtain ⟨P, Qf⟩ := v
    obtain ⟨hP, pc, pp, hpc, hj, hcl⟩ := hF.fork P Qf κ rfl
    obtain ⟨pc', pp', hpc', hj', a, ha, rfl, h⟩ := hg
    obtain rfl : pc = pc' := hP p pc pc' hpc hpc' (Sub.of_join_left hj) (Sub.of_join_left hj')
    obtain rfl : pp = pp' := join_cancel (join_comm hj) (join_comm hj')
    obtain ⟨hch, hpar⟩ := hcl a ha
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hj''⟩
    · exact hch
    · exact hpar _ hj''
  | stop => exact hg.elim
  | join =>
    obtain ⟨Qf, p₀, hj, hall⟩ := hF.join v κ rfl
    obtain ⟨Qf', p₀', pq, hj', hpq, hj'', rfl, rfl⟩ := hg
    obtain ⟨rfl, rfl⟩ := hdl_eq hj hj'
    exact hall pq hpq p' hj''
  | detach =>
    obtain ⟨Qf, p₀, hj, -, hR⟩ := hF.detach v κ rfl
    obtain ⟨Qf', hj', -, rfl, rfl⟩ := hg
    obtain ⟨rfl, rfl⟩ := hdl_eq hj hj'
    exact hR
  | newlock =>
    obtain ⟨hP, pR, p₀, hpR, hj, hall⟩ := hF.newlock v κ rfl
    obtain ⟨pR', p₀', hpR', hj', hℓ, hj'', rfl, rfl⟩ := hg
    obtain rfl : pR = pR' := hP p pR pR' hpR hpR' (Sub.of_join_left hj) (Sub.of_join_left hj')
    obtain rfl : p₀ = p₀' := join_cancel (join_comm hj) (join_comm hj')
    exact hall r hℓ p' hj''
  | acquire =>
    obtain ⟨cl, p₀, hcl, hj, hall⟩ := hF.acquire v κ rfl
    obtain ⟨cl', p₀', pR, p₁', hcl', hj', hpR, hj₁', hj₂', rfl, rfl⟩ := hg
    obtain ⟨cz, hz, -⟩ := cell_sub (Sub.of_join_right hj')
    have hzh : cz.held = false := cell_unheld hj' hcl' hj₁' hz
    obtain rfl : p₁' = (p.1, p.2.1, p.2.2.1.insert v (cz.setHeld true), p.2.2.2) :=
      join_func hj₁' (cell_set hj' hz (Or.inr hzh) true)
    have h2 := cell_set hj hz (Or.inr hzh) true
    have efml : cl'.fml = cl.fml := (join_cell_fml hj' hz).symm.trans (join_cell_fml hj hz)
    exact hall pR (efml ▸ hpR) _ p' h2 hj₂'
  | release =>
    obtain ⟨cl, p₀, pR, p₁, hcl, hprec, hj, hpR, hjR, hall⟩ := hF.release v κ rfl
    obtain ⟨cl', p₀', pR', p₁', hcl', hj', hpR', hjR', hj'', rfl, rfl⟩ := hg
    obtain ⟨cz, hz, -⟩ := cell_sub (Sub.of_join_right hj)
    have efml : cl'.fml = cl.fml := (join_cell_fml hj' hz).symm.trans (join_cell_fml hj hz)
    obtain rfl : pR = pR' := hprec p pR pR' hpR (efml ▸ hpR')
      (Sub.trans (Sub.of_join_left hjR) (Sub.of_join_left hj))
      (Sub.trans (Sub.of_join_left hjR') (Sub.of_join_left hj'))
    obtain ⟨x, hx1, hx2⟩ := join_assoc hjR (cell_set hj hz (Or.inl hcl) false)
    obtain ⟨x', hx1', hx2'⟩ := join_assoc hjR' (cell_set hj' hz (Or.inl hcl') false)
    obtain rfl : x = x' := join_cancel (join_comm hx2) (join_comm hx2')
    obtain rfl : p' = x := join_func hj'' hx1'
    exact hall p' hx1
  | destroy =>
    obtain ⟨Rf, p₀, hj, hall⟩ := hF.destroy v κ rfl
    obtain ⟨Rf', p₀', pR, hj', hpR, hj'', rfl, rfl⟩ := hg
    have e := (cell_full_sub (Sub.of_join_right hj)).symm.trans
      (cell_full_sub (Sub.of_join_right hj'))
    obtain rfl : Rf = Rf' := congrArg LCell.fml (Option.some.inj e)
    obtain rfl : p₀ = p₀' := join_cancel hj hj'
    exact hall pR hpR p' hj''

theorem Bisim.proof_tEqRev (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) (hQ : Monotone Q) (hSp : Monotone Sp)
    {c' : Tree (thrSigF 𝔸 Fml S).R X} (hp : supp p ⊆ D)
    (hb : M.Bisim c c') (hs : M.SafeDRev sem Q Sp D c p) (hs' : M.SafeDRev sem Q Sp D c' p) :
    M.TEqRev sem Q Sp D c c' p := by
  refine TEqRev.coind (fun Q Sp D c c' p => M.Bisim c c' ∧ Monotone Q ∧ Monotone Sp ∧ supp p ⊆ D ∧
    M.SafeDRev sem Q Sp D c p ∧ M.SafeDRev sem Q Sp D c' p) ?_
    ⟨hb, hQ, hSp, hp, hs, hs'⟩
  clear hb hQ hSp hp hs hs'
  rintro Q Sp D c c' p ⟨hb, hQ, hSp, hp, hs, hs'⟩
  have hp1 : supp p.1 ⊆ D := supp_fst_sub hp
  refine ⟨hp, hs, hs', (hb.unfold.seg D p.1 hs.supports hs'.supports hp1).mono_exits ?_⟩
  intro E _ D₂ q hD₂ hN hq hfit B N e h₁ q₁ B' e' ex ex' hee
  have kn : AKnown E D₂ (Tree.cut c) p.1 q :=
    ⟨hN, (Tree.supports_cut hs.supports).mono (Finset.coe_subset.2 hD₂), hp1.trans hD₂, hq⟩
  have kn2 : AKnown E D₂ (Tree.cut c') p.1 q :=
    ⟨hN, (Tree.supports_cut hs'.supports).mono (Finset.coe_subset.2 hD₂), hp1.trans hD₂, hq⟩
  have kn' := ex.known hI hW kn
  obtain ⟨Da, hDa, -, hta⟩ := SafeDRev.aexits (τ := p.2) hI hW ex rfl kn hD₂ hs
  obtain ⟨Db, hDb, -, htb⟩ := SafeDRev.aexits (τ := p.2) hI hW ex' rfl kn2 hD₂ hs'
  rcases hee with ⟨x, rfl, rfl⟩ | ⟨t, t', k, v, κ, κ', rfl, rfl, e3, e4, hn⟩
  · exact Or.inl ⟨x, rfl, rfl⟩
  · have hDG : D₂ ⊆ D₂ ∪ N ∪ (B ∪ B') := Finset.subset_union_left.trans Finset.subset_union_left
    have hsp : supp ((h₁, p.2) : Part 𝔸 W Fml) ⊆ D₂ ∪ N ∪ (B ∪ B') := by
      rw [supp_prod]
      exact Finset.union_subset (kn'.part.trans ends_sub_left)
        (((supp_snd_sub hp).trans hD₂).trans hDG)
    have hst := ((hta t rfl).1).weaken (hDa.trans (ends_sub_left (B' := B')))
      (fun _ _ h => hQ h) fun _ _ h => hSp h
    have hst' := ((htb t' rfl).1).weaken (hDb.trans (ends_sub_right (B := B)))
      (fun _ _ h => hQ h) fun _ _ h => hSp h
    rw [e3] at hst
    rw [e4] at hst'
    refine Or.inr ⟨t, t', k, v, κ, κ', rfl, rfl, e3, e4, fun r m G' p' hg => ?_⟩
    obtain ⟨hR, hsup⟩ := hst.unfold.proof_gives hW hsp hg
    obtain ⟨hR', -⟩ := hst'.unfold.proof_gives hW hsp hg
    exact Or.inl ⟨hn r, m.post_mono hQ, m.stop_mono sem hSp, hsup, hR, hR'⟩

end Machine

end SSA
