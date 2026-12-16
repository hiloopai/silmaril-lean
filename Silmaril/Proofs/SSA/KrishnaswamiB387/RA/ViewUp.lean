module

public import Silmaril.SSA.KrishnaswamiB387.RA.ViewUp.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/ViewUp.lean
   Revision b38772309c535fd1b8fd0c80639f50b3617641aa. See docs/ssa/guides/ssa-krishnaswami-b387.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

namespace Over

variable {S : ActSig.{0}} {W : Type} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {Mem : Type} [NomSepAlg 𝔸 Mem]

namespace MsgOrder

variable {R : Over M Mem} (L : R.MsgOrder) {Fml : Type} [Nominal 𝔸 Fml] {X : Type} [Nominal 𝔸 X]

/-- The relation of the coinduction: the thread is above a thread that is RA-safe, for
postconditions that are closed under `Up`. -/
private def UpRel (semR : RSem 𝔸 Mem Fml) : RSafeRel 𝔸 S Mem Fml X :=
  fun Q' Sp' D' V' c p' => ∃ (Q : RPostQ 𝔸 Mem Fml X) (Sp : RPostS 𝔸 Mem Fml) (D : Finset 𝔸)
    (V : RA.View 𝔸) (p : Part 𝔸 Mem Fml), D ⊆ D' ∧ supp (𝔸 := 𝔸) V' ⊆ D' ∧ L.Up V V' p p' ∧
    (∀ D₁ D₂ x V₁ V₂ q₁ q₂, D₁ ⊆ D₂ → L.Up V₁ V₂ q₁ q₂ → (x, V₁, q₁) ∈ Q D₁ →
      (x, V₂, q₂) ∈ Q' D₂) ∧
    (∀ D₁ D₂ V₁ V₂ q₁ q₂, D₁ ⊆ D₂ → L.Up V₁ V₂ q₁ q₂ → (V₁, q₁) ∈ Sp D₁ → (V₂, q₂) ∈ Sp' D₂) ∧
    RSafeD R.MR semR Q Sp D V c p

theorem proof_rSafeD_up {semR : RSem 𝔸 Mem Fml}
    (hcur : ∀ (P : Fml) (V : RA.View 𝔸) (q : Part 𝔸 Mem Fml), q ∈ semR P V → R.Cur V q.1)
    (hsem : ∀ (P : Fml) (V₁ V₂ : RA.View 𝔸) (q₁ q₂ : Part 𝔸 Mem Fml), L.Up V₁ V₂ q₁ q₂ →
      q₁ ∈ semR P V₁ → q₂ ∈ semR P V₂)
    {Q Q' : RPostQ 𝔸 Mem Fml X} {Sp Sp' : RPostS 𝔸 Mem Fml}
    (hQ : ∀ D₁ D₂ x V₁ V₂ q₁ q₂, D₁ ⊆ D₂ → L.Up V₁ V₂ q₁ q₂ → (x, V₁, q₁) ∈ Q D₁ →
      (x, V₂, q₂) ∈ Q' D₂)
    (hSp : ∀ D₁ D₂ V₁ V₂ q₁ q₂, D₁ ⊆ D₂ → L.Up V₁ V₂ q₁ q₂ → (V₁, q₁) ∈ Sp D₁ →
      (V₂, q₂) ∈ Sp' D₂)
    {D D' : Finset 𝔸} {V V' : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p p' : Part 𝔸 Mem Fml} (hs : RSafeD R.MR semR Q Sp D V c p) (hD : D ⊆ D')
    (hV' : supp (𝔸 := 𝔸) V' ⊆ D') (hup : L.Up V V' p p') :
    RSafeD R.MR semR Q' Sp' D' V' c p' := by
  refine RSafeD.coind (R := UpRel L semR) ?_ ⟨Q, Sp, D, V, p, hD, hV', hup, hQ, hSp, hs⟩
  clear hs hD hV' hup hQ hSp Q Q' Sp Sp' D D' V V' c p p'
  rintro Q' Sp' D' V' c p' ⟨Q, Sp, D, V, p, hD, hV', ⟨hV, hle, htok, hI⟩, hQ, hSp, hs⟩
  have hF := hs.unfold
  have mk : ∀ (D₁ D₁' : Finset 𝔸) (V₁ V₁' : RA.View 𝔸) (c₁ : Tree (thrSigF 𝔸 Fml S).R X)
      (q q' : Part 𝔸 Mem Fml), D₁ ⊆ D₁' → supp (𝔸 := 𝔸) V₁' ⊆ D₁' → L.Up V₁ V₁' q q' →
      RSafeD R.MR semR Q Sp D₁ V₁ c₁ q → UpRel L semR Q' Sp' D₁' V₁' c₁ q' :=
    fun _ _ _ _ _ _ _ h1 h2 h3 h4 => ⟨Q, Sp, _, _, _, h1, h2, h3, hQ, hSp, h4⟩
  have hun : ∀ (s : Finset 𝔸) (Va : RA.View 𝔸),
      supp (𝔸 := 𝔸) (V' ⊔ Va) ⊆ D' ∪ s ∪ supp Va := fun s Va =>
    (RA.View.supp_sup_subset V' Va).trans
      (Finset.union_subset_union (hV'.trans Finset.subset_union_left) subset_rfl)
  have hDu : ∀ (s : Finset 𝔸) (Va : RA.View 𝔸), D ∪ s ∪ supp Va ⊆ D' ∪ s ∪ supp Va :=
    fun s Va => Finset.union_subset_union_left (Finset.union_subset_union_left hD)
  have hVu : ∀ Va : RA.View 𝔸, V ⊔ Va ≤ V' ⊔ Va := fun Va =>
    RA.View.sup_le (hV.trans (RA.View.le_sup_left V' Va)) (RA.View.le_sup_right V' Va)
  exact
    { sup := supports_mono hD hF.sup
      view := hV'
      ret := fun x e => hQ D D' x V V' p p' hD ⟨hV, hle, htok, hI⟩ (hF.ret x e)
      stop := fun κ e => hSp D D' V V' p p' hD ⟨hV, hle, htok, hI⟩ (hF.stop κ e)
      base := fun k v κ e g w' hw' => by
        have h0 : R.MR.step (⟨k, (v, V)⟩ : (S.withView 𝔸).Act) p.1 ≠ none :=
          (hF.base k v κ e emp p.1 (join_emp _)).1
        have h0' := L.nofault k v hV hle h0
        obtain ⟨w, hw, hlw⟩ := L.join hle hw'
        obtain ⟨hnf, hst⟩ := hF.base k v κ e g w hw
        refine ⟨L.nofault k v hV hlw hnf, fun B b V₁' w₁' hstep' hd => ?_⟩
        obtain ⟨V₁, w₁, hstep, hV₁, hl₁⟩ := L.step k v B b V₁' w₁' hV hlw hnf hstep'
        obtain ⟨p₁, hj₁, hr⟩ := hst B b V₁ w₁ hstep (hd.mono_right hD)
        obtain ⟨p₁', hj₁', hc₁, -, -⟩ := R.act_cur k v hI hw'
          (fun h => h0' (R.act_fault k v V' p'.1 h)) B b V₁' w₁' hstep'
        have e2 : ∀ (U : RA.View 𝔸) (u : Mem),
            supp (𝔸 := 𝔸) (((b, U), u) : (S.Ret k × RA.View 𝔸) × Mem) =
              supp b ∪ supp U ∪ supp u := fun U u => by rw [supp_prod, supp_prod]
        refine ⟨p₁', hj₁', mk _ _ _ _ _ (p₁, p.2) (p₁', p'.2) ?_ ?_
          ⟨hV₁, L.cancel hj₁ hj₁' hl₁, htok, hc₁⟩ hr⟩
        · rw [e2, e2]
          exact Finset.union_subset_union (Finset.union_subset_union hD (L.supp_le hlw))
            (Finset.union_subset_union (Finset.union_subset_union subset_rfl
              (RA.View.supp_subset_of_le hV₁)) (L.supp_le hl₁))
        · rw [e2]
          exact (Finset.subset_union_right.trans Finset.subset_union_left).trans
            Finset.subset_union_right
      fork := fun P Qf κ e => by
        obtain ⟨hP, pc, pp, hpc, hj, hh⟩ := hF.fork P Qf κ e
        obtain ⟨pc', pp', hj', ⟨hlc, htc⟩, ⟨hlp, htp⟩⟩ := L.part_split hle htok hj
        obtain ⟨hIc, hIp⟩ := (R.cur_join hj'.1).1 hI
        refine ⟨hP, pc', pp', hsem P _ _ _ _ ⟨hV, hlc, htc, hIc⟩ hpc, hj', fun a ha => ?_⟩
        have ha' : a ∉ D := fun h => ha (hD h)
        have hDa := Finset.insert_subset_insert a hD
        have hVa := hV'.trans (Finset.subset_insert a D')
        refine ⟨⟨fun _ => ∅, stopPost semR Qf, _, _, _, hDa, hVa, ⟨hV, hlc, htc, hIc⟩,
          fun _ _ _ _ _ _ _ _ _ hm => False.elim hm,
          fun _ _ _ _ _ _ _ hup h => hsem Qf _ _ _ _ hup h, (hh a ha').1⟩, fun pn' hpn' => ?_⟩
        obtain ⟨pn, hpn, hln, htn⟩ := L.part_join hlp htp hpn'
        exact mk _ _ _ _ _ _ _ hDa hVa
          ⟨hV, hln, htn, (R.cur_join hpn'.1).2 ⟨hIp, R.cur_emp V'⟩⟩ ((hh a ha').2 pn hpn)
      join := fun a κ e => by
        obtain ⟨Qf, p₀, hj₀, hh⟩ := hF.join a κ e
        obtain ⟨p₀', t', hj', ⟨hl₀, ht₀⟩, ⟨hlt, htt⟩⟩ := L.part_split hle htok hj₀
        obtain rfl : t' = hdl Mem a Qf := L.tok_eq rfl hlt htt
        obtain ⟨hI₀, -⟩ := (R.cur_join hj'.1).1 hI
        refine ⟨Qf, p₀', hj', fun Va pq hpq pn' hpn' => ?_⟩
        obtain ⟨pn, hpn, hln, htn⟩ := L.part_join hl₀ ht₀ hpn'
        exact mk _ _ _ _ _ _ _ (hDu _ Va) (hun _ Va)
          ⟨hVu Va, hln, htn, (R.cur_join hpn'.1).2
            ⟨R.cur_mono hI₀ (RA.View.le_sup_left V' Va),
              R.cur_mono (hcur Qf Va pq hpq) (RA.View.le_sup_right V' Va)⟩⟩
          (hh Va pq hpq pn hpn)
      detach := fun a κ e => by
        obtain ⟨Qf, p₀, hj₀, he, hh⟩ := hF.detach a κ e
        obtain ⟨p₀', t', hj', ⟨hl₀, ht₀⟩, ⟨hlt, htt⟩⟩ := L.part_split hle htok hj₀
        obtain rfl : t' = hdl Mem a Qf := L.tok_eq rfl hlt htt
        obtain ⟨hI₀, -⟩ := (R.cur_join hj'.1).1 hI
        exact ⟨Qf, p₀', hj', he, mk _ _ _ _ _ _ _ hD hV' ⟨hV, hl₀, ht₀, hI₀⟩ hh⟩
      newlock := fun Rf κ e => by
        obtain ⟨hP, pR, p₀, hm, hj₀, hh⟩ := hF.newlock Rf κ e
        obtain ⟨pR', p₀', hj', ⟨hlR, htR⟩, ⟨hl₀, ht₀⟩⟩ := L.part_split hle htok hj₀
        obtain ⟨hIR, hI₀⟩ := (R.cur_join hj'.1).1 hI
        refine ⟨hP, pR', p₀', hsem Rf _ _ _ _ ⟨hV, hlR, htR, hIR⟩ hm, hj',
          fun ℓ hl pn' hpn' => ?_⟩
        obtain ⟨pn, hpn, hln, htn⟩ := L.part_join hl₀ ht₀ hpn'
        exact mk _ _ _ _ _ _ _ (Finset.insert_subset_insert ℓ hD)
          (hV'.trans (Finset.subset_insert ℓ D'))
          ⟨hV, hln, htn, (R.cur_join hpn'.1).2 ⟨hI₀, R.cur_emp V'⟩⟩
          (hh ℓ (fun h => hl (hD h)) pn hpn)
      acquire := fun ℓ κ e => by
        obtain ⟨cl, p₀, hheld, hj₀, hc⟩ := hF.acquire ℓ κ e
        obtain ⟨p₀', t', hj', ⟨hl₀, ht₀⟩, ⟨hlt, htt⟩⟩ := L.part_split hle htok hj₀
        obtain rfl : t' = SSA.cell Mem ℓ cl := L.tok_eq rfl hlt htt
        obtain ⟨hI₀, -⟩ := (R.cur_join hj'.1).1 hI
        refine ⟨cl, p₀', hheld, hj', fun Vl pR hpR p₁' pn' hp₁' hpn' => ?_⟩
        obtain ⟨p₁, hp₁, hl₁, ht₁⟩ := L.part_join hl₀ ht₀ hp₁'
        obtain ⟨pn, hpn, hln, htn⟩ := L.part_join hl₁ ht₁ hpn'
        have hI₁ : R.Cur V' p₁'.1 := (R.cur_join hp₁'.1).2 ⟨hI₀, R.cur_emp V'⟩
        exact mk _ _ _ _ _ _ _ (hDu _ Vl) (hun _ Vl)
          ⟨hVu Vl, hln, htn, (R.cur_join hpn'.1).2
            ⟨R.cur_mono hI₁ (RA.View.le_sup_left V' Vl),
              R.cur_mono (hcur cl.fml Vl pR hpR) (RA.View.le_sup_right V' Vl)⟩⟩
          (hc Vl pR hpR p₁ pn hp₁ hpn)
      release := fun ℓ κ e => by
        obtain ⟨cl, p₀, pR, p₁, hheld, hpr, hj₀, hm, hj₁, hc⟩ := hF.release ℓ κ e
        obtain ⟨p₀', t', hj', ⟨hl₀, ht₀⟩, ⟨hlt, htt⟩⟩ := L.part_split hle htok hj₀
        obtain rfl : t' = SSA.cell Mem ℓ cl := L.tok_eq rfl hlt htt
        obtain ⟨hI₀, -⟩ := (R.cur_join hj'.1).1 hI
        obtain ⟨pR', p₁', hj₁', ⟨hlR, htR⟩, ⟨hl₁, ht₁⟩⟩ := L.part_split hl₀ ht₀ hj₁
        obtain ⟨hIR, hI₁⟩ := (R.cur_join hj₁'.1).1 hI₀
        refine ⟨cl, p₀', pR', p₁', hheld, hpr, hj', hsem cl.fml _ _ _ _ ⟨hV, hlR, htR, hIR⟩ hm,
          hj₁', fun pn' hpn' => ?_⟩
        obtain ⟨pn, hpn, hln, htn⟩ := L.part_join hl₁ ht₁ hpn'
        exact mk _ _ _ _ _ _ _ hD hV'
          ⟨hV, hln, htn, (R.cur_join hpn'.1).2 ⟨hI₁, R.cur_emp V'⟩⟩ (hc pn hpn)
      destroy := fun ℓ κ e => by
        obtain ⟨Rf, p₀, hj₀, hh⟩ := hF.destroy ℓ κ e
        obtain ⟨p₀', t', hj', ⟨hl₀, ht₀⟩, ⟨hlt, htt⟩⟩ := L.part_split hle htok hj₀
        obtain rfl : t' = SSA.cell Mem ℓ (LCell.full false Rf) := L.tok_eq rfl hlt htt
        obtain ⟨hI₀, -⟩ := (R.cur_join hj'.1).1 hI
        refine ⟨Rf, p₀', hj', fun Vl pR hpR pn' hpn' => ?_⟩
        obtain ⟨pn, hpn, hln, htn⟩ := L.part_join hl₀ ht₀ hpn'
        exact mk _ _ _ _ _ _ _ (hDu _ Vl) (hun _ Vl)
          ⟨hVu Vl, hln, htn, (R.cur_join hpn'.1).2
            ⟨R.cur_mono hI₀ (RA.View.le_sup_left V' Vl),
              R.cur_mono (hcur Rf Vl pR hpR) (RA.View.le_sup_right V' Vl)⟩⟩
          (hh Vl pR hpR pn hpn) }

end MsgOrder

end Over

end RAV

end SSA
