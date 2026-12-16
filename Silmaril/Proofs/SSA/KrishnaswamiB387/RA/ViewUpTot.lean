module

public import Silmaril.SSA.KrishnaswamiB387.RA.ViewUp.Thms
public import Silmaril.SSA.KrishnaswamiDec16.RA.ConsTot.Thms
public import Silmaril.SSA.KrishnaswamiB387.RA.Mem.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/ViewUpTot.lean
   Revision b38772309c535fd1b8fd0c80639f50b3617641aa. See docs/ssa/guides/ssa-krishnaswami-b387.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

namespace Over

namespace MsgOrder

variable {S : ActSig.{0}} {W : Type} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {Mem : Type} [NomSepAlg 𝔸 Mem] {R : Over M Mem}
  (L : R.MsgOrder) {Fml : Type} [Nominal 𝔸 Fml] {X : Type} [Nominal 𝔸 X] {tot : Prop}
  {lvl : Fml → ℕ}

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 Mem] [Nominal 𝔸 Fml] in
theorem proof_noHeld_of_tok {q q' : Part 𝔸 Mem Fml} (htok : q.2 = q'.2) (h : NoHeld q) : NoHeld q' :=
  fun ℓ c e => h ℓ c (by rw [htok]; exact e)

theorem proof_rSafeDTot_up {semR : RSem 𝔸 Mem Fml}
    (hcur : ∀ (P : Fml) (V : RA.View 𝔸) (q : Part 𝔸 Mem Fml), q ∈ semR P V → R.Cur V q.1)
    (hsem : ∀ (P : Fml) (V₁ V₂ : RA.View 𝔸) (q₁ q₂ : Part 𝔸 Mem Fml), L.Up V₁ V₂ q₁ q₂ →
      q₁ ∈ semR P V₁ → q₂ ∈ semR P V₂)
    {Q Q' : RPostQT 𝔸 Mem Fml X} {Sp Sp' : RPostST 𝔸 Mem Fml}
    (hQ : ∀ O D₁ D₂ x V₁ V₂ q₁ q₂, D₁ ⊆ D₂ → L.Up V₁ V₂ q₁ q₂ → (x, V₁, q₁) ∈ Q O D₁ →
      (x, V₂, q₂) ∈ Q' O D₂)
    (hSp : ∀ O D₁ D₂ V₁ V₂ q₁ q₂, D₁ ⊆ D₂ → L.Up V₁ V₂ q₁ q₂ → (V₁, q₁) ∈ Sp O D₁ →
      (V₂, q₂) ∈ Sp' O D₂)
    {D D' : Finset 𝔸} {V V' : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p p' : Part 𝔸 Mem Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hs : RSafeDTot R.MR tot semR lvl Q Sp D V c p m O) (hD : D ⊆ D')
    (hV' : supp (𝔸 := 𝔸) V' ⊆ D') (hup : L.Up V V' p p') :
    RSafeDTot R.MR tot semR lvl Q' Sp' D' V' c p' m O := by
  refine RSafeDTot.induction (P := fun Q Sp D V c p m O =>
    ∀ (Q' : RPostQT 𝔸 Mem Fml X) (Sp' : RPostST 𝔸 Mem Fml) (D' : Finset 𝔸) (V' : RA.View 𝔸)
      (p' : Part 𝔸 Mem Fml), D ⊆ D' → supp (𝔸 := 𝔸) V' ⊆ D' → L.Up V V' p p' →
      (∀ O D₁ D₂ x V₁ V₂ q₁ q₂, D₁ ⊆ D₂ → L.Up V₁ V₂ q₁ q₂ → (x, V₁, q₁) ∈ Q O D₁ →
        (x, V₂, q₂) ∈ Q' O D₂) →
      (∀ O D₁ D₂ V₁ V₂ q₁ q₂, D₁ ⊆ D₂ → L.Up V₁ V₂ q₁ q₂ → (V₁, q₁) ∈ Sp O D₁ →
        (V₂, q₂) ∈ Sp' O D₂) →
      RSafeDTot R.MR tot semR lvl Q' Sp' D' V' c p' m O) ?_ hs Q' Sp' D' V' p' hD hV' hup hQ hSp
  clear hs hD hV' hup hQ hSp Q Q' Sp Sp' D D' V V' c p p' m O
  intro Q Sp D V c p m O hF Q' Sp' D' V' p' hD hV' hup hQ hSp
  obtain ⟨hV, hle, htok, hI⟩ := hup
  have hun : ∀ (s : Finset 𝔸) (Va : RA.View 𝔸),
      supp (𝔸 := 𝔸) (V' ⊔ Va) ⊆ D' ∪ s ∪ supp Va := fun s Va =>
    (RA.View.supp_sup_subset V' Va).trans
      (Finset.union_subset_union (hV'.trans Finset.subset_union_left) subset_rfl)
  have hDu : ∀ (s : Finset 𝔸) (Va : RA.View 𝔸), D ∪ s ∪ supp Va ⊆ D' ∪ s ∪ supp Va :=
    fun s Va => Finset.union_subset_union_left (Finset.union_subset_union_left hD)
  have hVu : ∀ Va : RA.View 𝔸, V ⊔ Va ≤ V' ⊔ Va := fun Va =>
    RA.View.sup_le (hV.trans (RA.View.le_sup_left V' Va)) (RA.View.le_sup_right V' Va)
  exact RSafeDTot.fold
    { sup := supports_mono hD hF.sup
      view := hV'
      bot := hF.bot
      ret := fun x e => hQ O D D' x V V' p p' hD ⟨hV, hle, htok, hI⟩ (hF.ret x e)
      stop := fun κ e => hSp O D D' V V' p p' hD ⟨hV, hle, htok, hI⟩ (hF.stop κ e)
      base := fun k v κ e g w' hw' => by
        have h0 : R.MR.step (⟨k, (v, V)⟩ : (S.withView 𝔸).Act) p.1 ≠ none :=
          (hF.base k v κ e emp p.1 (join_emp _)).1
        have h0' := L.nofault k v hV hle h0
        obtain ⟨w, hw, hlw⟩ := L.join hle hw'
        obtain ⟨hnf, hne, hst⟩ := hF.base k v κ e g w hw
        refine ⟨L.nofault k v hV hlw hnf, fun ht => L.noblock k v hV hlw hnf (hne ht),
          fun B b V₁' w₁' hstep' hd => ?_⟩
        obtain ⟨V₁, w₁, hstep, hV₁, hl₁⟩ := L.step k v B b V₁' w₁' hV hlw hnf hstep'
        obtain ⟨p₁, hj₁, hr⟩ := hst B b V₁ w₁ hstep (hd.mono_right hD)
        obtain ⟨p₁', hj₁', hc₁, -, -⟩ := R.act_cur k v hI hw'
          (fun h => h0' (R.act_fault k v V' p'.1 h)) B b V₁' w₁' hstep'
        have e2 : ∀ (U : RA.View 𝔸) (u : Mem),
            supp (𝔸 := 𝔸) (((b, U), u) : (S.Ret k × RA.View 𝔸) × Mem) =
              supp b ∪ supp U ∪ supp u := fun U u => by rw [supp_prod, supp_prod]
        refine ⟨p₁', hj₁', hr.2 Q' Sp' _ V₁' (p₁', p'.2) ?_ ?_
          ⟨hV₁, L.cancel hj₁ hj₁' hl₁, htok, hc₁⟩ hQ hSp⟩
        · rw [e2, e2]
          exact Finset.union_subset_union (Finset.union_subset_union hD (L.supp_le hlw))
            (Finset.union_subset_union (Finset.union_subset_union subset_rfl
              (RA.View.supp_subset_of_le hV₁)) (L.supp_le hl₁))
        · rw [e2]
          exact (Finset.subset_union_right.trans Finset.subset_union_left).trans
            Finset.subset_union_right
      fork := fun P Qf κ e => by
        obtain ⟨hP, pc, pp, hpc, hj, hn, hh⟩ := hF.fork P Qf κ e
        obtain ⟨pc', pp', hj', ⟨hlc, htc⟩, ⟨hlp, htp⟩⟩ := L.part_split hle htok hj
        obtain ⟨hIc, hIp⟩ := (R.cur_join hj'.1).1 hI
        refine ⟨hP, pc', pp', hsem P _ _ _ _ ⟨hV, hlc, htc, hIc⟩ hpc, hj',
          fun ht => proof_noHeld_of_tok htc (hn ht), fun a ha => ?_⟩
        have ha' : a ∉ D := fun h => ha (hD h)
        have hDa := Finset.insert_subset_insert a hD
        have hVa := hV'.trans (Finset.subset_insert a D')
        refine ⟨(hh a ha').1.2 (fun _ _ => ∅) (stopPostT tot semR Qf) _ V' pc' hDa hVa
          ⟨hV, hlc, htc, hIc⟩ (fun _ _ _ _ _ _ _ _ _ _ hm => False.elim hm)
          (fun _ _ _ _ _ _ _ _ hup h => ⟨hsem Qf _ _ _ _ hup h.1, h.2⟩), fun pn' hpn' => ?_⟩
        obtain ⟨pn, hpn, hln, htn⟩ := L.part_join hlp htp hpn'
        exact ((hh a ha').2 pn hpn).2 Q' Sp' _ V' pn' hDa hVa
          ⟨hV, hln, htn, (R.cur_join hpn'.1).2 ⟨hIp, R.cur_emp V'⟩⟩ hQ hSp
      join := fun a κ e => by
        obtain ⟨Qf, p₀, hj₀, hb, hh⟩ := hF.join a κ e
        obtain ⟨p₀', t', hj', ⟨hl₀, ht₀⟩, ⟨hlt, htt⟩⟩ := L.part_split hle htok hj₀
        obtain rfl : t' = hdl Mem a Qf := L.tok_eq rfl hlt htt
        obtain ⟨hI₀, -⟩ := (R.cur_join hj'.1).1 hI
        refine ⟨Qf, p₀', hj', hb, fun Va pq hpq pn' hpn' => ?_⟩
        obtain ⟨pn, hpn, hln, htn⟩ := L.part_join hl₀ ht₀ hpn'
        exact (hh Va pq hpq pn hpn).2 Q' Sp' _ (V' ⊔ Va) pn' (hDu _ Va) (hun _ Va)
          ⟨hVu Va, hln, htn, (R.cur_join hpn'.1).2
            ⟨R.cur_mono hI₀ (RA.View.le_sup_left V' Va),
              R.cur_mono (hcur Qf Va pq hpq) (RA.View.le_sup_right V' Va)⟩⟩ hQ hSp
      detach := fun a κ e => by
        obtain ⟨Qf, p₀, hj₀, he, hh⟩ := hF.detach a κ e
        obtain ⟨p₀', t', hj', ⟨hl₀, ht₀⟩, ⟨hlt, htt⟩⟩ := L.part_split hle htok hj₀
        obtain rfl : t' = hdl Mem a Qf := L.tok_eq rfl hlt htt
        obtain ⟨hI₀, -⟩ := (R.cur_join hj'.1).1 hI
        exact ⟨Qf, p₀', hj', he, hh.2 Q' Sp' D' V' p₀' hD hV' ⟨hV, hl₀, ht₀, hI₀⟩ hQ hSp⟩
      newlock := fun Rf κ e => by
        obtain ⟨hP, pR, p₀, hm, hj₀, hn, hh⟩ := hF.newlock Rf κ e
        obtain ⟨pR', p₀', hj', ⟨hlR, htR⟩, ⟨hl₀, ht₀⟩⟩ := L.part_split hle htok hj₀
        obtain ⟨hIR, hI₀⟩ := (R.cur_join hj'.1).1 hI
        refine ⟨hP, pR', p₀', hsem Rf _ _ _ _ ⟨hV, hlR, htR, hIR⟩ hm, hj',
          fun ht => proof_noHeld_of_tok htR (hn ht), fun ℓ hl pn' hpn' => ?_⟩
        obtain ⟨pn, hpn, hln, htn⟩ := L.part_join hl₀ ht₀ hpn'
        exact (hh ℓ (fun h => hl (hD h)) pn hpn).2 Q' Sp' _ V' pn'
          (Finset.insert_subset_insert ℓ hD) (hV'.trans (Finset.subset_insert ℓ D'))
          ⟨hV, hln, htn, (R.cur_join hpn'.1).2 ⟨hI₀, R.cur_emp V'⟩⟩ hQ hSp
      acquire := fun ℓ κ e => by
        obtain ⟨cl, p₀, hheld, hj₀, hb, hc⟩ := hF.acquire ℓ κ e
        obtain ⟨p₀', t', hj', ⟨hl₀, ht₀⟩, ⟨hlt, htt⟩⟩ := L.part_split hle htok hj₀
        obtain rfl : t' = SSA.cell Mem ℓ cl := L.tok_eq rfl hlt htt
        obtain ⟨hI₀, -⟩ := (R.cur_join hj'.1).1 hI
        refine ⟨cl, p₀', hheld, hj', hb, fun Vl pR hpR p₁' pn' hp₁' hpn' => ?_⟩
        obtain ⟨p₁, hp₁, hl₁, ht₁⟩ := L.part_join hl₀ ht₀ hp₁'
        obtain ⟨pn, hpn, hln, htn⟩ := L.part_join hl₁ ht₁ hpn'
        have hI₁ : R.Cur V' p₁'.1 := (R.cur_join hp₁'.1).2 ⟨hI₀, R.cur_emp V'⟩
        exact (hc Vl pR hpR p₁ pn hp₁ hpn).2 Q' Sp' _ (V' ⊔ Vl) pn' (hDu _ Vl) (hun _ Vl)
          ⟨hVu Vl, hln, htn, (R.cur_join hpn'.1).2
            ⟨R.cur_mono hI₁ (RA.View.le_sup_left V' Vl),
              R.cur_mono (hcur cl.fml Vl pR hpR) (RA.View.le_sup_right V' Vl)⟩⟩ hQ hSp
      release := fun ℓ κ e => by
        obtain ⟨cl, p₀, pR, p₁, hheld, hpr, hj₀, hm, hj₁, hn, hc⟩ := hF.release ℓ κ e
        obtain ⟨p₀', t', hj', ⟨hl₀, ht₀⟩, ⟨hlt, htt⟩⟩ := L.part_split hle htok hj₀
        obtain rfl : t' = SSA.cell Mem ℓ cl := L.tok_eq rfl hlt htt
        obtain ⟨hI₀, -⟩ := (R.cur_join hj'.1).1 hI
        obtain ⟨pR', p₁', hj₁', ⟨hlR, htR⟩, ⟨hl₁, ht₁⟩⟩ := L.part_split hl₀ ht₀ hj₁
        obtain ⟨hIR, hI₁⟩ := (R.cur_join hj₁'.1).1 hI₀
        refine ⟨cl, p₀', pR', p₁', hheld, hpr, hj', hsem cl.fml _ _ _ _ ⟨hV, hlR, htR, hIR⟩ hm,
          hj₁', fun ht => proof_noHeld_of_tok htR (hn ht), fun pn' hpn' => ?_⟩
        obtain ⟨pn, hpn, hln, htn⟩ := L.part_join hl₁ ht₁ hpn'
        exact (hc pn hpn).2 Q' Sp' D' V' pn' hD hV'
          ⟨hV, hln, htn, (R.cur_join hpn'.1).2 ⟨hI₁, R.cur_emp V'⟩⟩ hQ hSp
      destroy := fun ℓ κ e => by
        obtain ⟨Rf, p₀, hj₀, hh⟩ := hF.destroy ℓ κ e
        obtain ⟨p₀', t', hj', ⟨hl₀, ht₀⟩, ⟨hlt, htt⟩⟩ := L.part_split hle htok hj₀
        obtain rfl : t' = SSA.cell Mem ℓ (LCell.full false Rf) := L.tok_eq rfl hlt htt
        obtain ⟨hI₀, -⟩ := (R.cur_join hj'.1).1 hI
        refine ⟨Rf, p₀', hj', fun Vl pR hpR pn' hpn' => ?_⟩
        obtain ⟨pn, hpn, hln, htn⟩ := L.part_join hl₀ ht₀ hpn'
        exact (hh Vl pR hpR pn hpn).2 Q' Sp' _ (V' ⊔ Vl) pn' (hDu _ Vl) (hun _ Vl)
          ⟨hVu Vl, hln, htn, (R.cur_join hpn'.1).2
            ⟨R.cur_mono hI₀ (RA.View.le_sup_left V' Vl),
              R.cur_mono (hcur Rf Vl pR hpR) (RA.View.le_sup_right V' Vl)⟩⟩ hQ hSp }

end MsgOrder

end Over

end RAV

end SSA
