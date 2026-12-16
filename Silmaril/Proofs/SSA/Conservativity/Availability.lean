module

public import Silmaril.SSA.Conservativity.Ghosts
public import Silmaril.SSA.Krishnaswami.Std.EqTEqEff.Thms

public section

namespace SSA.Conservativity.Proofs

open Ref Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {l k : S.LTy} {p : S.CTy} {b : Bool}

-- A return is an exit even in the inert environment. Matching this exit
-- forces an actual outcome of the first inhale, on every input heap.
theorem avail_of_teq {A B : S.Ty} {Q : Assn I (A :: Γ)}
    {r : CTm T (A :: Γ) (.arr B) .reg} {L : LTyR T.parts Γ (.arr B)} {v : Tm S .pure Γ B}
    (h : TEqAt L (.inhale A Q r) (.app .stoup v) .top) : Q.Avail := by
  intro γ w
  let q : LPart 𝔸 W T.Fml := ((w, emp), emp)
  let D := supp (𝔸 := 𝔸) γ ∪ supp (𝔸 := 𝔸) q.1
  have he := (h γ q trivial D Finset.subset_union_left Finset.subset_union_right).unfold.seg.right
  simp only [CTm.den, Tree.cut_ret] at he
  obtain ⟨_, _, hx, _, _⟩ := he.exits (Env.triv 𝔸 W) D PUnit.unit subset_rfl
    (Env.triv_named D) (Env.triv_supports _ _) (Env.triv_fits _ _) ∅ ∅ _ w PUnit.unit
    (.ret _ _ _ _) ∅
  have ex := hx.exits_triv.1
  unfold Model.inhale inhaleT Tree.op at ex
  erw [Tree.thrF_node_mk (S := I.sig) (.inr (.inhale A)) (Q.fam γ) Tree.ret, Tree.bind_node, Tree.cut_node] at ex
  rcases ex.inv with ⟨hc, _⟩ | ⟨_, _, _, _, hs, _⟩
  · exact (Tree.ret_ne_node _ _ _ hc.symm).elim
  · obtain ⟨a, _, O, _, ha, hs, hm, _⟩ := hs
    obtain rfl := Tree.node_act_inj ha
    have eq : some (inhaleSet (Q.fam γ) w) = some O := I.mt_sub.step_some hs
    obtain rfl := Option.some.inj eq
    obtain ⟨x, p, wp, hp, hj, _⟩ := hm
    exact ⟨x, p, hp, wp, hj⟩

theorem probe_erase {A : S.Ty} (Q : Assn I (A :: Γ)) :
    (probe T Q).erase = some done := by
  rw [probe, CTm.erase_inhale_eq_some_iff, CTm.erase_exhale_eq_some_iff]
  simp only [← LTm.emb_ren, CTm.erase_emb]

theorem done_typed (P : CAssn T Γ) :
    CDer Sg 𝓔 Ax (.reg .part (plain T Γ (.arr .unit)) (done.emb T) P 𝓔.inhale) :=
  .conseq _ (.app _ (.stoup _) .unit ⟨𝓔.not_inhale .ro, 𝓔.not_inhale .det, 𝓔.not_inhale .nb⟩)
    (fun _ _ _ => trivial)

theorem probe_typed {A : S.Ty} {Q : Assn I (A :: Γ)}
    (hd : ∀ δ, ((Q.wk (A := .unit)).fam δ).Determinate) :
    CDer Sg 𝓔 Ax (.reg .part (plain T Γ (.arr .unit)) (probe T Q) .top
      (𝓔.seq 𝓔.inhale (𝓔.seq 𝓔.exhale 𝓔.inhale))) := by
  apply CDer.inhale
  rw [𝓔.wk_eq, 𝓔.subst_seq, 𝓔.subst_exhale, 𝓔.subst_inhale]
  refine .exhale _ .unit hd ?_
  rw [𝓔.wk_eq, 𝓔.subst_inhale]
  exact done_typed _

theorem probe_iff {Γ : Ctx Std.sig} {A : Std.sig.Ty} {Q : Assn (Std.model 𝔸) (A :: Γ)}
    (hd : ∀ δ, ((Q.wk (A := .unit)).fam δ).Determinate) :
    CDer (Std.specs 𝔸) (Std.eff 𝔸) (Std.ax 𝔸)
      (.eqReg false (plain (Std.thr 𝔸) Γ (.arr .unit)) (probe (Std.thr 𝔸) Q)
        (done.emb (Std.thr 𝔸)) .top) ↔ Q.Avail := by
  constructor
  · intro h
    exact avail_of_teq (Std.CEq.teqAt_std_inner h.toOn)
  · intro ha
    exact .law' (.inhaleExhale _ ha hd) (probe_typed hd) (done_typed .top)

theorem blocked_not_equal :
    ¬ CDer (Std.specs ℕ) (Std.eff ℕ) (Std.ax ℕ)
      (.eqReg false (plain (Std.thr ℕ) [] (.arr .unit)) (probe (Std.thr ℕ) (A := .unit) .bot)
        (done.emb (Std.thr ℕ)) .top) := by
  intro h
  obtain ⟨_, _, bad, _⟩ := avail_of_teq (Std.CEq.teqAt_std_inner h.toOn) PUnit.unit emp
  exact bad

end SSA.Conservativity.Proofs
