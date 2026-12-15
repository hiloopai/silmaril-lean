module

public import Silmaril.SSA.Krishnaswami.Thread.TEqRefl.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqRefl.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

section Cells

variable {ℓ : 𝔸} {c cz : LCell Fml} {e z z' : Part 𝔸 W Fml}

theorem proof_cell_set (hj : Join e (cell W ℓ c) z) (hz : z.2.2.1.val ℓ = some cz)
    (hs : c.held = true ∨ cz.held = false) (b : Bool) :
    Join e (cell W ℓ (c.setHeld b)) (z.1, z.2.1, z.2.2.1.insert ℓ (cz.setHeld b), z.2.2.2) := by
  obtain ⟨h1, h2, h3, h5⟩ := hj
  refine ⟨h1, h2, fun x => ?_, h5⟩
  by_cases hx : x = ℓ
  · subst hx
    have h4 := h3 x
    rw [show (cell W x c).2.2.1.val x = some c from FMap.val_single_self x _, hz] at h4
    rw [show (cell W x (c.setHeld b)).2.2.1.val x = some (c.setHeld b) from FMap.val_single_self x _,
      FMap.val_insert_self]
    cases hex : e.2.2.1.val x with
    | none =>
      rw [hex] at h4
      obtain rfl : cz = c := Option.some.inj h4
      exact rfl
    | some c₀ =>
      rw [hex] at h4
      obtain ⟨k1, k2, k3, k4, k5⟩ := OJoin.some_iff.1 h4
      have hc₀ : c₀.held = false := by
        cases h : c₀.held
        · rfl
        · rcases hs with hc | hc
          · exact (k4 ⟨h, hc⟩).elim
          · rw [hc, h, Bool.true_or] at k5
            exact (Bool.false_ne_true k5).elim
      refine OJoin.some_iff.2 ⟨k1, k2, k3, fun h => ?_, ?_⟩
      · rw [hc₀] at h
        exact Bool.false_ne_true h.1
      · rw [hc₀, Bool.false_or]
        rfl
  · have h4 := h3 x
    rw [show (cell W ℓ c).2.2.1.val x = none from FMap.val_single_of_ne hx _] at h4
    rw [show (cell W ℓ (c.setHeld b)).2.2.1.val x = none from FMap.val_single_of_ne hx _,
      FMap.val_insert_of_ne _ hx]
    exact h4

theorem proof_cell_unheld (hj : Join e (cell W ℓ c) z) (hc : c.held = false)
    (hj' : Join e (cell W ℓ (c.setHeld true)) z') (hz : z.2.2.1.val ℓ = some cz) :
    cz.held = false := by
  have h4 := hj.2.2.1 ℓ
  have h4' := hj'.2.2.1 ℓ
  rw [show (cell W ℓ c).2.2.1.val ℓ = some c from FMap.val_single_self ℓ _, hz] at h4
  rw [show (cell W ℓ (c.setHeld true)).2.2.1.val ℓ = some (c.setHeld true) from
    FMap.val_single_self ℓ _] at h4'
  cases hex : e.2.2.1.val ℓ with
  | none =>
    rw [hex] at h4
    obtain rfl : cz = c := Option.some.inj h4
    exact hc
  | some c₀ =>
    rw [hex] at h4 h4'
    obtain ⟨-, -, -, -, k5⟩ := OJoin.some_iff.1 h4
    obtain ⟨cz', ⟨-, -, -, k4, -⟩, -⟩ := OJoin.some_some_iff.1 h4'
    have hc₀ : c₀.held = false := by
      cases h : c₀.held
      · rfl
      · exact (k4 ⟨h, rfl⟩).elim
    rw [k5, hc₀, hc]
    rfl

end Cells

namespace LocksPrecise

variable {sem : Fml → Set (Part 𝔸 W Fml)} {p q z : Part 𝔸 W Fml}

theorem proof_sub (hs : Sub p z) (hz : LocksPrecise sem z) : LocksPrecise sem p := fun ℓ c hc => by
  obtain ⟨cz, e, h⟩ := cell_sub (Sub.trans ⟨_, join_cell_erase hc⟩ hs)
  have := hz ℓ cz e
  rcases h with rfl | ⟨c₀, k1, k2, -⟩
  · exact this
  · rwa [k2, k1] at this

theorem proof_join (hp : LocksPrecise sem p) (hj : Join p q z) (hq : LocksPrecise sem q) :
    LocksPrecise sem z := fun ℓ cz hz => by
  have h4 := hj.2.2.1 ℓ
  rw [hz] at h4
  cases hp' : p.2.2.1.val ℓ with
  | none =>
    rw [hp'] at h4
    exact hq ℓ cz (OJoin.none_left_iff.1 h4).symm
  | some a =>
    cases hq' : q.2.2.1.val ℓ with
    | none =>
      rw [hp', hq'] at h4
      rw [Option.some.inj (OJoin.none_right_iff.1 h4)]
      exact hp ℓ a hp'
    | some b =>
      rw [hp', hq'] at h4
      obtain ⟨-, k2, -⟩ := OJoin.some_iff.1 h4
      have := hp ℓ a hp'
      rwa [← k2] at this

theorem proof_cell {ℓ : 𝔸} {c : LCell Fml} (h : Precise sem c.fml) : LocksPrecise sem (cell W ℓ c) :=
  fun x cz hz => by
    by_cases hx : x = ℓ
    · subst hx
      rw [show (SSA.cell W x c).2.2.1.val x = some c from FMap.val_single_self x _] at hz
      obtain rfl := Option.some.inj hz
      exact h
    · rw [show (SSA.cell W ℓ c).2.2.1.val x = none from FMap.val_single_of_ne hx _] at hz
      cases hz

theorem proof_hdl {a : 𝔸} {Q : Fml} : LocksPrecise sem (hdl W a Q) := fun x cz hz => by
  rw [show (SSA.hdl W a Q).2.2.1.val x = none from rfl] at hz
  cases hz

end LocksPrecise

namespace Machine

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem SafeDF.proof_gives {R : SafeRelD 𝔸 S W Fml X} {G : Finset 𝔸} {k : ThrKind.{u}}
    {v : ThrKind.ArgF 𝔸 Fml k} {κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X}
    (hW1 : NomSepAlg.W1 𝔸 W) (hsemL : ∀ φ p, p ∈ sem φ → LocksPrecise sem p)
    (hF₀ : M.SafeDF sem R Q Sp G (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p)
    (hp : supp p ⊆ G) (hL : LocksPrecise sem p) {r : ThrKind.Ret 𝔸 k} {m : EndMode Fml}
    {G' : Finset 𝔸} {p' : Part 𝔸 W Fml} (hg : Gives sem G p k v r m G' p') :
    R (m.post Q) (m.stop sem Sp) G' (κ r) p' ∧ supp p' ⊆ G' ∧ LocksPrecise sem p' := by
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
    · exact ⟨hch.1, hch.2, hL.proof_sub (Sub.of_join_left hj)⟩
    · have := hpar _ hj''
      exact ⟨this.1, this.2, (hL.proof_sub (Sub.of_join_right hj)).proof_join hj'' LocksPrecise.proof_hdl⟩
  | stop => exact hg.elim
  | join =>
    obtain ⟨Qf, p₀, hj, hall⟩ := hF.join v κ rfl
    obtain ⟨Qf', p₀', pq, hj', hpq, hj'', rfl, rfl⟩ := hg
    obtain ⟨rfl, rfl⟩ := hdl_eq hj hj'
    have := hall pq hpq p' hj''
    exact ⟨this.1, this.2, (hL.proof_sub (Sub.of_join_left hj)).proof_join hj'' (hsemL _ _ hpq)⟩
  | detach =>
    obtain ⟨Qf, p₀, hj, -, hR⟩ := hF.detach v κ rfl
    obtain ⟨Qf', hj', -, rfl, rfl⟩ := hg
    obtain ⟨rfl, rfl⟩ := hdl_eq hj hj'
    exact ⟨hR.1, hR.2, hL.proof_sub (Sub.of_join_left hj)⟩
  | newlock =>
    obtain ⟨hP, pR, p₀, hpR, hj, hall⟩ := hF.newlock v κ rfl
    obtain ⟨pR', p₀', hpR', hj', hℓ, hj'', rfl, rfl⟩ := hg
    obtain rfl : pR = pR' := hP p pR pR' hpR hpR' (Sub.of_join_left hj) (Sub.of_join_left hj')
    obtain rfl : p₀ = p₀' := join_cancel (join_comm hj) (join_comm hj')
    have := hall r hℓ p' hj''
    exact ⟨this.1, this.2, (hL.proof_sub (Sub.of_join_right hj)).proof_join hj'' (LocksPrecise.proof_cell hP)⟩
  | acquire =>
    obtain ⟨cl, p₀, hcl, hj, hall⟩ := hF.acquire v κ rfl
    obtain ⟨cl', p₀', pR, p₁', hcl', hj', hpR, hj₁', hj₂', rfl, rfl⟩ := hg
    obtain ⟨cz, hz, -⟩ := cell_sub (Sub.of_join_right hj')
    have hzh : cz.held = false := proof_cell_unheld hj' hcl' hj₁' hz
    obtain rfl : p₁' = (p.1, p.2.1, p.2.2.1.insert v (cz.setHeld true), p.2.2.2) :=
      join_func hj₁' (proof_cell_set hj' hz (Or.inr hzh) true)
    have h2 := proof_cell_set hj hz (Or.inr hzh) true
    have efml : cl'.fml = cl.fml := (join_cell_fml hj' hz).symm.trans (join_cell_fml hj hz)
    have hprec : Precise sem cl.fml := join_cell_fml hj hz ▸ hL v cz hz
    have := hall pR (efml ▸ hpR) _ p' h2 hj₂'
    exact ⟨this.1, this.2, ((hL.proof_sub (Sub.of_join_left hj)).proof_join h2
      (LocksPrecise.proof_cell hprec)).proof_join hj₂' (hsemL _ _ hpR)⟩
  | release =>
    obtain ⟨cl, p₀, pR, p₁, hcl, hj, hpR, hjR, hall⟩ := hF.release v κ rfl
    obtain ⟨cl', p₀', pR', p₁', hcl', hj', hpR', hjR', hj'', rfl, rfl⟩ := hg
    obtain ⟨cz, hz, -⟩ := cell_sub (Sub.of_join_right hj)
    have efml : cl'.fml = cl.fml := (join_cell_fml hj' hz).symm.trans (join_cell_fml hj hz)
    have hprec : Precise sem cl.fml := join_cell_fml hj hz ▸ hL v cz hz
    obtain rfl : pR = pR' := hprec p pR pR' hpR (efml ▸ hpR')
      (Sub.trans (Sub.of_join_left hjR) (Sub.of_join_left hj))
      (Sub.trans (Sub.of_join_left hjR') (Sub.of_join_left hj'))
    obtain ⟨x, hx1, hx2⟩ := join_assoc hjR (proof_cell_set hj hz (Or.inl hcl) false)
    obtain ⟨x', hx1', hx2'⟩ := join_assoc hjR' (proof_cell_set hj' hz (Or.inl hcl') false)
    obtain rfl : x = x' := join_cancel (join_comm hx2) (join_comm hx2')
    obtain rfl : p' = x := join_func hj'' hx1'
    have := hall p' hx1
    exact ⟨this.1, this.2, ((hL.proof_sub (Sub.of_join_left hj)).proof_sub (Sub.of_join_right hjR)).proof_join hx1
      (LocksPrecise.proof_cell hprec)⟩
  | destroy =>
    obtain ⟨Rf, p₀, hj, hall⟩ := hF.destroy v κ rfl
    obtain ⟨Rf', p₀', pR, hj', hpR, hj'', rfl, rfl⟩ := hg
    have e := (cell_full_sub (Sub.of_join_right hj)).symm.trans
      (cell_full_sub (Sub.of_join_right hj'))
    obtain rfl : Rf = Rf' := congrArg LCell.fml (Option.some.inj e)
    obtain rfl : p₀ = p₀' := join_cancel hj hj'
    have := hall pR hpR p' hj''
    exact ⟨this.1, this.2, (hL.proof_sub (Sub.of_join_left hj)).proof_join hj'' (hsemL _ _ hpR)⟩

theorem Bisim.proof_tEq (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hsemL : ∀ φ p, p ∈ sem φ → LocksPrecise sem p) (hQ : Monotone Q) (hSp : Monotone Sp)
    {c' : Tree (thrSigF 𝔸 Fml S).R X} (hp : supp p ⊆ D) (hL : LocksPrecise sem p)
    (hb : M.Bisim c c') (hs : M.SafeD sem Q Sp D c p) (hs' : M.SafeD sem Q Sp D c' p) :
    M.TEq sem Q Sp D c c' p := by
  refine TEq.coind (fun Q Sp D c c' p => M.Bisim c c' ∧ Monotone Q ∧ Monotone Sp ∧ supp p ⊆ D ∧
    LocksPrecise sem p ∧ M.SafeD sem Q Sp D c p ∧ M.SafeD sem Q Sp D c' p) ?_
    ⟨hb, hQ, hSp, hp, hL, hs, hs'⟩
  clear hb hQ hSp hp hL hs hs'
  rintro Q Sp D c c' p ⟨hb, hQ, hSp, hp, hL, hs, hs'⟩
  have hp1 : supp p.1 ⊆ D := supp_fst_sub hp
  refine ⟨hp, hs, hs', (hb.unfold.seg D p.1 hs.supports hs'.supports hp1).mono_exits ?_⟩
  intro E _ D₂ q hD₂ hN hq hfit B N e h₁ q₁ B' e' ex ex' hee
  have kn : AKnown E D₂ (Tree.cut c) p.1 q :=
    ⟨hN, (Tree.supports_cut hs.supports).mono (Finset.coe_subset.2 hD₂), hp1.trans hD₂, hq⟩
  have kn2 : AKnown E D₂ (Tree.cut c') p.1 q :=
    ⟨hN, (Tree.supports_cut hs'.supports).mono (Finset.coe_subset.2 hD₂), hp1.trans hD₂, hq⟩
  have kn' := ex.known hI hW kn
  obtain ⟨Da, hDa, -, hta⟩ := SafeD.aexits (τ := p.2) hI hW ex rfl kn hD₂ hs
  obtain ⟨Db, hDb, -, htb⟩ := SafeD.aexits (τ := p.2) hI hW ex' rfl kn2 hD₂ hs'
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
    obtain ⟨hR, hsup, hL'⟩ := hst.unfold.proof_gives hW hsemL hsp hL hg
    obtain ⟨hR', -, -⟩ := hst'.unfold.proof_gives hW hsemL hsp hL hg
    exact Or.inl ⟨hn r, m.post_mono hQ, m.stop_mono sem hSp, hsup, hL', hR, hR'⟩

end Machine

end SSA
