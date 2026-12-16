module

public import Silmaril.SSA.KrishnaswamiDec16.Par.Flip.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Flip.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X]

namespace Sched

variable (𝒮 : M.Sched)

theorem proof_fix_arg (π : FinPerm 𝔸) : π • 𝒮.ch.arg = 𝒮.ch.arg := by
  have h := 𝒮.fix_ch π
  generalize 𝒮.ch = a at h
  obtain ⟨k, v⟩ := a
  have h' : (⟨k, π • v⟩ : S.Act) = ⟨k, v⟩ := h
  simpa using h'

theorem proof_smul_op (π : FinPerm 𝔸) :
    π • (Tree.op 𝒮.ch : Tree S.R (S.R 𝒮.ch)) = Tree.op 𝒮.ch :=
  Tree.supports_op (s := ∅) (fun π _ => 𝒮.fix_ch π) π fun _ h => h.elim

theorem proof_supports_bind {s : Set 𝔸} {k : S.R 𝒮.ch → Tree S.R X} (hk : FunSupports s k) :
    Supports s (Tree.bind (Tree.op 𝒮.ch) k) := by
  intro π hπ
  rw [Tree.smul_bind, 𝒮.proof_smul_op]
  congr 1
  funext b
  rw [hk π hπ, smul_inv_smul]

theorem proof_smul_outcome (π : FinPerm 𝔸) (b : S.R 𝒮.ch) (w : W) :
    π • (Res.mk ∅ (b, w) : Res 𝔸 (S.R 𝒮.ch × W)) = Res.mk ∅ (b, π • w) := by
  have e : π • (Res.mk ∅ (b, w) : Res 𝔸 (S.R 𝒮.ch × W)) =
      Res.mk ((∅ : Finset 𝔸).map π.toEmbedding) (π • b, π • w) := rfl
  rw [e, Finset.map_empty, 𝒮.fix_res]

theorem proof_equivariant_at (π : FinPerm 𝔸) (w : W) :
    M.step (π • 𝒮.ch) (π • w) = (M.step 𝒮.ch w).map fun O => (π • ·) '' O := by
  have e : M.step (π • 𝒮.ch) (π • w) = M.step 𝒮.ch (π • w) := by
    show M.step ⟨𝒮.ch.kind, π • 𝒮.ch.arg⟩ (π • w) = _
    rw [𝒮.proof_fix_arg π]
  rw [e, 𝒮.step_eq, 𝒮.step_eq, Option.map_some]
  congr 1
  ext o
  constructor
  · rintro (rfl | rfl)
    · exact ⟨_, Or.inl rfl, 𝒮.proof_smul_outcome π _ w⟩
    · exact ⟨_, Or.inr rfl, 𝒮.proof_smul_outcome π _ w⟩
  · rintro ⟨o', rfl | rfl, rfl⟩
    · exact Or.inl (𝒮.proof_smul_outcome π _ w)
    · exact Or.inr (𝒮.proof_smul_outcome π _ w)

theorem proof_noInvent_at {w : W} {O : Set (Res 𝔸 (S.R 𝒮.ch × W))} (h : M.step 𝒮.ch w = some O)
    {o : Res 𝔸 (S.R 𝒮.ch × W)} (ho : o ∈ O) : supp (𝔸 := 𝔸) o ⊆ supp 𝒮.ch ∪ supp w := by
  rw [𝒮.step_eq] at h
  obtain rfl := Option.some.inj h
  have key : ∀ b : S.R 𝒮.ch,
      supp (𝔸 := 𝔸) (Res.mk ∅ (b, w) : Res 𝔸 (S.R 𝒮.ch × W)) ⊆ supp 𝒮.ch ∪ supp w := by
    intro b
    rw [Res.supp_mk, Finset.sdiff_empty, supp_prod, 𝒮.supp_res, Finset.empty_union]
    exact Finset.subset_union_right
  rcases ho with rfl | rfl
  · exact key _
  · exact key _

theorem proof_step_op {b : S.R 𝒮.ch} (hb : b = 𝒮.l ∨ b = 𝒮.r) (w : W) :
    M.Step (Tree.op 𝒮.ch) w ∅ (Tree.ret b) w := by
  refine step_op_iff.2 ⟨_, b, 𝒮.step_eq w, ?_, Finset.empty_subset _, Finset.disjoint_empty_left _,
    Finset.disjoint_empty_left _, rfl⟩
  rcases hb with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem proof_of_step_op {w w' : W} {B : Finset 𝔸} {x : S.R 𝒮.ch}
    (hs : M.Step (Tree.op 𝒮.ch) w B (Tree.ret x) w') :
    B = ∅ ∧ w' = w ∧ (x = 𝒮.l ∨ x = 𝒮.r) := by
  obtain ⟨O, b, hstep, hmem, hsub, -, -, hx⟩ := step_op_iff.1 hs
  obtain rfl := Tree.ret_inj hx
  exact 𝒮.mem_inv hstep hmem hsub

theorem proof_tripleTotal {P : Set W} {sP : Finset 𝔸} (hP : Supports (↑sP : Set 𝔸) P) :
    M.TripleTotal (Tree.op 𝒮.ch) P {p | p.2 ∈ P} := by
  have hQ : Supports (↑sP : Set 𝔸) {p : S.R 𝒮.ch × W | p.2 ∈ P} :=
    supports_set fun π hπ p hp => Supports.smul_mem hP hπ hp
  refine TripleTotal.op fun h hh g w hj => ⟨_, 𝒮.step_eq w, ?_, ?_⟩
  · exact Set.Nonempty.ne_empty ⟨_, Or.inl rfl⟩
  · rintro o (rfl | rfl)
    · exact ⟨∅, 𝒮.l, h, w, rfl, Finset.disjoint_empty_left _,
        ⟨sP, hQ, Finset.disjoint_empty_left _⟩, hj, hh⟩
    · exact ⟨∅, 𝒮.r, h, w, rfl, Finset.disjoint_empty_left _,
        ⟨sP, hQ, Finset.disjoint_empty_left _⟩, hj, hh⟩

theorem proof_tripleTotal_emp :
    M.TripleTotal (Tree.op 𝒮.ch) ({emp} : Set W) {p | p.2 ∈ ({emp} : Set W)} :=
  𝒮.proof_tripleTotal (sP := ∅) (supports_set fun π _ p hp => by
    rw [Set.mem_singleton_iff] at hp ⊢
    rw [hp]
    exact NomSepAlg.smul_emp (W := W) π)

theorem proof_nb (P : Set W) (D₀ : Finset 𝔸) : M.Nb D₀ (Tree.op 𝒮.ch) P := by
  refine Nb.op fun h _ g w hj => ⟨_, 𝒮.step_eq w, Set.Nonempty.ne_empty ⟨_, Or.inl rfl⟩,
    fun B x w' hmem _ => ?_⟩
  have key : ∀ b : S.R 𝒮.ch,
      (Res.mk B (x, w') : Res 𝔸 (S.R 𝒮.ch × W)) = Res.mk ∅ (b, w) →
      ∃ h', Join h' g w' ∧ supp (𝔸 := 𝔸) (x, h') ⊆ D₀ ∪ supp h ∪ B := by
    intro b e
    obtain ⟨heq, -⟩ := Res.eq_of_mk_eq_mk_empty e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    refine ⟨h, hj, ?_⟩
    rw [supp_prod, 𝒮.supp_res, Finset.empty_union]
    exact (Finset.subset_union_right (s₁ := D₀)).trans Finset.subset_union_left
  rcases hmem with e | e
  · exact key _ e
  · exact key _ e

theorem proof_outcome_ne (w : W) :
    (Res.mk ∅ (𝒮.l, w) : Res 𝔸 (S.R 𝒮.ch × W)) ≠ Res.mk ∅ (𝒮.r, w) := by
  intro e
  obtain ⟨heq, -⟩ := Res.eq_of_mk_eq_mk_empty e
  exact 𝒮.ne (Prod.mk.inj heq).1

theorem proof_exitsTo {b : S.R 𝒮.ch} (hb : b = 𝒮.l ∨ b = 𝒮.r) (w : W) :
    M.ExitsTo (Tree.op 𝒮.ch) w (Res.mk ∅ (b, w)) := by
  refine exitsTo_op_iff.2 ⟨_, 𝒮.step_eq w, ?_⟩
  rcases hb with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem proof_not_det {P : Set W} (hP : P.Nonempty) : ¬ M.Det (Tree.op 𝒮.ch) P := by
  obtain ⟨h, hh⟩ := hP
  intro H
  obtain ⟨-, ⟨-, hno⟩ | ⟨o, -, -, huniq⟩⟩ := H h hh emp h (join_emp h)
  · exact hno _ (𝒮.proof_exitsTo (Or.inl rfl) h)
  · exact 𝒮.proof_outcome_ne h ((huniq _ (𝒮.proof_exitsTo (Or.inl rfl) h)).trans
      (huniq _ (𝒮.proof_exitsTo (Or.inr rfl) h)).symm)

theorem proof_not_ro {P : Set W} (hP : P.Nonempty) : ¬ M.Ro (Tree.op 𝒮.ch) P := by
  obtain ⟨h, hh⟩ := hP
  intro H
  obtain ⟨-, ⟨-, hno⟩ | ⟨x, -, -, huniq⟩⟩ := H h hh emp h (join_emp h)
  · exact hno _ (𝒮.proof_exitsTo (Or.inl rfl) h)
  · exact 𝒮.proof_outcome_ne h ((huniq _ (𝒮.proof_exitsTo (Or.inl rfl) h)).trans
      (huniq _ (𝒮.proof_exitsTo (Or.inr rfl) h)).symm)

theorem proof_swap_l : 𝒮.swap 𝒮.l = 𝒮.r := by
  simp only [swap, ↓reduceIte]

theorem proof_swap_r : 𝒮.swap 𝒮.r = 𝒮.l := by
  simp only [swap, 𝒮.ne.symm, ↓reduceIte]

theorem proof_swap_mem {b : S.R 𝒮.ch} (hb : b = 𝒮.l ∨ b = 𝒮.r) : 𝒮.swap b = 𝒮.l ∨ 𝒮.swap b = 𝒮.r := by
  rcases hb with rfl | rfl
  · exact Or.inr 𝒮.proof_swap_l
  · exact Or.inl 𝒮.proof_swap_r

theorem proof_swap_swap {b : S.R 𝒮.ch} (hb : b = 𝒮.l ∨ b = 𝒮.r) : 𝒮.swap (𝒮.swap b) = b := by
  rcases hb with rfl | rfl
  · rw [proof_swap_l, proof_swap_r]
  · rw [proof_swap_r, proof_swap_l]

theorem proof_pick_l {α : Type*} (c c' : α) : 𝒮.pick c c' 𝒮.l = c := by
  simp only [pick, ↓reduceIte]

theorem proof_pick_r {α : Type*} (c c' : α) : 𝒮.pick c c' 𝒮.r = c' := by
  simp only [pick, 𝒮.ne.symm, ↓reduceIte]

theorem proof_funSupports_pick {α : Type*} [MulAction (FinPerm 𝔸) α] {s : Set 𝔸} {r r' : α}
    (hr : Supports s r) (hr' : Supports s r') : FunSupports s (𝒮.pick r r') := by
  intro π hπ b
  rw [𝒮.fix_res]
  unfold pick
  split_ifs
  · exact hr π hπ
  · exact hr' π hπ

theorem proof_supports_oplus {s : Set 𝔸} {r r' : Tree S.R X} (hr : Supports s r)
    (hr' : Supports s r') : Supports s (𝒮.oplus r r') :=
  𝒮.proof_supports_bind (𝒮.proof_funSupports_pick hr hr')

theorem proof_funSupports_swap {s : Set 𝔸} {k : S.R 𝒮.ch → Tree S.R X} (hk : FunSupports s k) :
    FunSupports s fun b => k (𝒮.swap b) := by
  intro π hπ b
  show π • k (𝒮.swap b) = k (𝒮.swap (π • b))
  rw [hk π hπ, 𝒮.fix_res, 𝒮.fix_res]

variable {E : Env 𝔸 W}

theorem proof_show_of {k : S.R 𝒮.ch → Tree S.R X} {D : Finset 𝔸} {h : W} {q : E.Q}
    {ob : AOb 𝔸 W E.Q X} (hs : M.AShow E D (Tree.bind (Tree.op 𝒮.ch) k) h q ob) :
    E.Idle h D q ob ∨ ∃ N₀ q₀ x ob', E.Moves h D q N₀ q₀ ∧ (x = 𝒮.l ∨ x = 𝒮.r) ∧
      M.AShow E (D ∪ N₀) (k x) h q₀ ob' ∧ ob = ob'.pre ∅ N₀ := by
  rcases AShow.of_op_bind hs with
    hid | ⟨N₀, q₀, w, w', B₁, x, h₁, ob', m, hj, hst, hj', -, hs', rfl⟩
  · exact Or.inl hid
  · obtain ⟨rfl, rfl, hx⟩ := 𝒮.proof_of_step_op hst
    obtain rfl := join_cancel hj' hj
    rw [Finset.union_empty] at hs'
    exact Or.inr ⟨N₀, q₀, x, ob', m, hx, hs', rfl⟩

theorem proof_show_mk {sd : Finset 𝔸} {k : S.R 𝒮.ch → Tree S.R X}
    (hk : FunSupports (↑sd : Set 𝔸) k) {D N₀ : Finset 𝔸} {h : W} {q q₀ : E.Q} {x : S.R 𝒮.ch}
    {ob' : AOb 𝔸 W E.Q X} (m : E.Moves h D q N₀ q₀) (hf : E.Fits h q₀)
    (hx : x = 𝒮.l ∨ x = 𝒮.r) (hs : M.AShow E (D ∪ N₀) (k x) h q₀ ob') :
    M.AShow E D (Tree.bind (Tree.op 𝒮.ch) k) h q (ob'.pre ∅ N₀) := by
  obtain ⟨w, hj⟩ := hf
  exact AShow.op_bind hk m hj (𝒮.proof_step_op hx w) hj (Finset.disjoint_empty_left _)
    (Finset.disjoint_empty_left _) (by rwa [Finset.union_empty])

theorem proof_agreeNom_discard {s : Finset 𝔸} {r : Tree S.R X} (hr : Supports (↑s : Set 𝔸) r)
    (h : W) : M.AgreeNom s (Tree.bind (Tree.op 𝒮.ch) fun _ => r) r h := by
  have hk : FunSupports (↑s : Set 𝔸) (fun _ : S.R 𝒮.ch => r) := fun π hπ _ => hr π hπ
  refine agreeNom_iff.2 ⟨refNom_of_show fun E _ D q _ _ _ _ ob hs => ?_,
    refNom_of_show fun E _ D q _ _ _ hf ob hs => ?_⟩
  · rcases 𝒮.proof_show_of hs with hid | ⟨N₀, q₀, x, ob', m, -, hs', rfl⟩
    · exact ⟨ob, hid.show _, rfl⟩
    · exact ⟨_, m.show hs', rfl⟩
  · have key := 𝒮.proof_show_mk hk (Env.Moves.refl D q) hf (Or.inl rfl) (ob' := ob)
      (by rwa [Finset.union_empty])
    rw [AOb.pre_empty] at key
    exact ⟨ob, key, rfl⟩

theorem proof_refNom_swap_aux {s : Finset 𝔸} {k k' : S.R 𝒮.ch → Tree S.R X}
    (hk' : FunSupports (↑s : Set 𝔸) k')
    (hkk : ∀ x, x = 𝒮.l ∨ x = 𝒮.r → k x = k' (𝒮.swap x)) (h : W) :
    M.RefNom s (Tree.bind (Tree.op 𝒮.ch) k) (Tree.bind (Tree.op 𝒮.ch) k') h := by
  refine refNom_of_show fun E _ D q _ _ _ hf ob hs => ?_
  rcases 𝒮.proof_show_of hs with hid | ⟨N₀, q₀, x, ob', m, hx, hs', rfl⟩
  · exact ⟨ob, hid.show _, rfl⟩
  · rw [hkk x hx] at hs'
    exact ⟨_, 𝒮.proof_show_mk hk' m (m.fits hf) (𝒮.proof_swap_mem hx) hs', rfl⟩

theorem proof_agreeNom_swap {s : Finset 𝔸} {k : S.R 𝒮.ch → Tree S.R X}
    (hk : FunSupports (↑s : Set 𝔸) k) (h : W) :
    M.AgreeNom s (Tree.bind (Tree.op 𝒮.ch) k) (Tree.bind (Tree.op 𝒮.ch) fun b => k (𝒮.swap b))
      h :=
  agreeNom_iff.2 ⟨𝒮.proof_refNom_swap_aux (𝒮.proof_funSupports_swap hk) (fun x hx => by
      show k x = k (𝒮.swap (𝒮.swap x))
      rw [𝒮.proof_swap_swap hx]) h,
    𝒮.proof_refNom_swap_aux hk (fun _ _ => rfl) h⟩

theorem proof_refNom_assoc_left {s : Finset 𝔸} {r₁ r₂ r₃ : Tree S.R X}
    (h₁ : Supports (↑s : Set 𝔸) r₁) (h₂ : Supports (↑s : Set 𝔸) r₂)
    (h₃ : Supports (↑s : Set 𝔸) r₃) (h : W) :
    M.RefNom s (𝒮.oplus (𝒮.oplus r₁ r₂) r₃) (𝒮.oplus r₁ (𝒮.oplus r₂ r₃)) h := by
  have k₂₃ := 𝒮.proof_funSupports_pick h₂ h₃
  have kR := 𝒮.proof_funSupports_pick h₁ (𝒮.proof_supports_oplus h₂ h₃)
  refine refNom_of_show fun E _ D q _ _ _ hf ob hs => ?_
  rcases 𝒮.proof_show_of hs with hid | ⟨N₀, q₀, x, ob₁, m₀, hx, hs₁, rfl⟩
  · exact ⟨ob, hid.show _, rfl⟩
  have hf₀ := m₀.fits hf
  rcases hx with rfl | rfl
  · rw [𝒮.proof_pick_l] at hs₁
    rcases 𝒮.proof_show_of hs₁ with hid | ⟨N₁, q₁, y, ob₂, m₁, hy, hs₂, rfl⟩
    · exact ⟨_, (m₀.idle hid).show _, by rw [hid.pre]⟩
    · rcases hy with rfl | rfl
      · rw [𝒮.proof_pick_l] at hs₂
        refine ⟨_, 𝒮.proof_show_mk kR m₀ hf₀ (Or.inl rfl) ?_, rfl⟩
        rw [𝒮.proof_pick_l]
        exact m₁.show hs₂
      · rw [𝒮.proof_pick_r] at hs₂
        refine ⟨_, 𝒮.proof_show_mk kR m₀ hf₀ (Or.inr rfl) ?_, rfl⟩
        rw [𝒮.proof_pick_r]
        exact 𝒮.proof_show_mk k₂₃ m₁ (m₁.fits hf₀) (Or.inl rfl) (by rw [𝒮.proof_pick_l]; exact hs₂)
  · rw [𝒮.proof_pick_r] at hs₁
    refine ⟨_, 𝒮.proof_show_mk kR m₀ hf₀ (Or.inr rfl) ?_, rfl⟩
    rw [𝒮.proof_pick_r]
    have key := 𝒮.proof_show_mk k₂₃ (Env.Moves.refl (D ∪ N₀) q₀) hf₀ (Or.inr rfl) (ob' := ob₁)
      (by rw [𝒮.proof_pick_r, Finset.union_empty]; exact hs₁)
    rwa [AOb.pre_empty] at key

theorem proof_refNom_assoc_right {s : Finset 𝔸} {r₁ r₂ r₃ : Tree S.R X}
    (h₁ : Supports (↑s : Set 𝔸) r₁) (h₂ : Supports (↑s : Set 𝔸) r₂)
    (h₃ : Supports (↑s : Set 𝔸) r₃) (h : W) :
    M.RefNom s (𝒮.oplus r₁ (𝒮.oplus r₂ r₃)) (𝒮.oplus (𝒮.oplus r₁ r₂) r₃) h := by
  have k₁₂ := 𝒮.proof_funSupports_pick h₁ h₂
  have kL := 𝒮.proof_funSupports_pick (𝒮.proof_supports_oplus h₁ h₂) h₃
  refine refNom_of_show fun E _ D q _ _ _ hf ob hs => ?_
  rcases 𝒮.proof_show_of hs with hid | ⟨N₀, q₀, x, ob₁, m₀, hx, hs₁, rfl⟩
  · exact ⟨ob, hid.show _, rfl⟩
  have hf₀ := m₀.fits hf
  rcases hx with rfl | rfl
  · rw [𝒮.proof_pick_l] at hs₁
    refine ⟨_, 𝒮.proof_show_mk kL m₀ hf₀ (Or.inl rfl) ?_, rfl⟩
    rw [𝒮.proof_pick_l]
    have key := 𝒮.proof_show_mk k₁₂ (Env.Moves.refl (D ∪ N₀) q₀) hf₀ (Or.inl rfl) (ob' := ob₁)
      (by rw [𝒮.proof_pick_l, Finset.union_empty]; exact hs₁)
    rwa [AOb.pre_empty] at key
  · rw [𝒮.proof_pick_r] at hs₁
    rcases 𝒮.proof_show_of hs₁ with hid | ⟨N₁, q₁, y, ob₂, m₁, hy, hs₂, rfl⟩
    · exact ⟨_, (m₀.idle hid).show _, by rw [hid.pre]⟩
    · rcases hy with rfl | rfl
      · rw [𝒮.proof_pick_l] at hs₂
        refine ⟨_, 𝒮.proof_show_mk kL m₀ hf₀ (Or.inl rfl) ?_, rfl⟩
        rw [𝒮.proof_pick_l]
        exact 𝒮.proof_show_mk k₁₂ m₁ (m₁.fits hf₀) (Or.inr rfl) (by rw [𝒮.proof_pick_r]; exact hs₂)
      · rw [𝒮.proof_pick_r] at hs₂
        have key := 𝒮.proof_show_mk kL (m₀.trans m₁) (m₁.fits hf₀) (Or.inr rfl) (ob' := ob₂)
          (by rw [𝒮.proof_pick_r, ← Finset.union_assoc]; exact hs₂)
        exact ⟨_, key, by simp only [AOb.pre_pre, Finset.union_empty]⟩

section Comm

variable {b : S.Act} {k : S.R 𝒮.ch → S.R b → Tree S.R X} {s : Finset 𝔸}

theorem proof_refNom_comm_left
    (hk : ∀ π : FinPerm 𝔸, (∀ a ∈ (↑s : Set 𝔸), π a = a) → ∀ x y, π • k x y = k (π • x) (π • y))
    (h : W) :
    M.RefNom s (Tree.bind (Tree.op 𝒮.ch) fun x => Tree.bind (Tree.op b) fun y => k x y)
      (Tree.bind (Tree.op b) fun y => Tree.bind (Tree.op 𝒮.ch) fun x => k x y) h := by
  have kR : FunSupports (↑s : Set 𝔸)
      (fun y : S.R b => Tree.bind (Tree.op 𝒮.ch) fun x => k x y) := by
    intro π hπ y
    rw [Tree.smul_bind, 𝒮.proof_smul_op]
    congr 1
    funext x
    rw [hk π hπ, smul_inv_smul]
  have k_y : ∀ y : S.R b, FunSupports (↑(s ∪ supp y) : Set 𝔸) (fun x : S.R 𝒮.ch => k x y) := by
    intro y π hπ x
    show π • k x y = k (π • x) y
    rw [hk π fun a ha => hπ a (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 ha))),
      smul_eq_of_fixes_supp (x := y) fun a ha =>
        hπ a (Finset.mem_coe.2 (Finset.mem_union_right _ ha))]
  refine refNom_of_show fun E _ D q hsD _ _ _ ob hs => ?_
  rcases 𝒮.proof_show_of hs with hid | ⟨N₀, q₀, x, ob₁, m₀, hx, hs₁, rfl⟩
  · exact ⟨ob, hid.show _, rfl⟩
  rcases AShow.of_op_bind hs₁ with
    hid | ⟨N₁, q₁, w, w', B₂, y, h₂, ob₂, m₁, hj, hst, hj', hB₂, hs₂, rfl⟩
  · exact ⟨_, (m₀.idle hid).show _, by rw [hid.pre]⟩
  · have s₁ := 𝒮.proof_show_mk (k_y y) (Env.Moves.refl (D ∪ N₀ ∪ N₁ ∪ B₂) q₁) ⟨w', hj'⟩ hx
      (ob' := ob₂) (by rw [Finset.union_empty]; exact hs₂)
    rw [AOb.pre_empty] at s₁
    have hB : Disjoint B₂ (D ∪ (N₀ ∪ N₁)) := by rwa [← Finset.union_assoc]
    have s₂ := AShow.op_bind kR (m₀.trans m₁) hj hst hj' hB
      (hB.mono_right (hsD.trans Finset.subset_union_left)) (ob := ob₂)
      (by rw [← Finset.union_assoc]; exact s₁)
    exact ⟨_, s₂, by simp only [AOb.pre_pre, Finset.empty_union]⟩

theorem proof_refNom_comm_right
    (hk : ∀ π : FinPerm 𝔸, (∀ a ∈ (↑s : Set 𝔸), π a = a) → ∀ x y, π • k x y = k (π • x) (π • y))
    (hb : Supports (↑s : Set 𝔸) (Tree.op b : Tree S.R (S.R b))) (h : W) :
    M.RefNom s (Tree.bind (Tree.op b) fun y => Tree.bind (Tree.op 𝒮.ch) fun x => k x y)
      (Tree.bind (Tree.op 𝒮.ch) fun x => Tree.bind (Tree.op b) fun y => k x y) h := by
  have kL : FunSupports (↑s : Set 𝔸)
      (fun x : S.R 𝒮.ch => Tree.bind (Tree.op b) fun y => k x y) := by
    intro π hπ x
    rw [Tree.smul_bind, hb π hπ]
    congr 1
    funext y
    rw [hk π hπ, smul_inv_smul]
  have k_x : ∀ x : S.R 𝒮.ch, FunSupports (↑s : Set 𝔸) (fun y : S.R b => k x y) := by
    intro x π hπ y
    show π • k x y = k x (π • y)
    rw [hk π hπ, 𝒮.fix_res]
  refine refNom_of_show fun E _ D q hsD _ _ _ ob hs => ?_
  rcases AShow.of_op_bind hs with
    hid | ⟨N₀, q₀, w, w', B₁, y, h₁, ob₁, m₀, hj, hst, hj', hB₁, hs₁, rfl⟩
  · exact ⟨ob, hid.show _, rfl⟩
  have hB₁s : Disjoint B₁ s := hB₁.mono_right (hsD.trans Finset.subset_union_left)
  have key : ∀ (x : S.R 𝒮.ch), x = 𝒮.l ∨ x = 𝒮.r → ∀ ob₂ : AOb 𝔸 W E.Q X,
      M.AShow E (D ∪ N₀ ∪ B₁) (k x y) h₁ q₀ ob₂ →
      M.AShow E D (Tree.bind (Tree.op 𝒮.ch) fun x => Tree.bind (Tree.op b) fun y => k x y) h q
        ((ob₂.pre B₁ ∅).pre ∅ N₀) := by
    intro x hx ob₂ hs₂
    have t₁ := AShow.op_bind (k_x x) (Env.Moves.refl (D ∪ N₀) q₀) hj hst hj'
      (by rwa [Finset.union_empty]) hB₁s (ob := ob₂) (by rw [Finset.union_empty]; exact hs₂)
    exact 𝒮.proof_show_mk kL m₀ ⟨w, hj⟩ hx t₁
  rcases 𝒮.proof_show_of hs₁ with hid | ⟨N₁, q₁, x, ob₂, m₁, hx, hs₂, rfl⟩
  · exact ⟨_, key 𝒮.l (Or.inl rfl) ob₁ (hid.show _), by
      simp only [AOb.pre_pre, Finset.empty_union, Finset.union_empty]⟩
  · exact ⟨_, key x hx _ (m₁.show hs₂), by
      simp only [AOb.pre_pre, Finset.empty_union, Finset.union_empty]⟩

end Comm

theorem proof_exits_op {b : S.R 𝒮.ch} (hb : b = 𝒮.l ∨ b = 𝒮.r) (w : W) :
    M.Exits (Tree.op 𝒮.ch) w ∅ b w := by
  refine exits_op_iff.2 ⟨_, 𝒮.step_eq w, ?_, Finset.empty_subset _, Finset.disjoint_empty_left _,
    Finset.disjoint_empty_left _⟩
  rcases hb with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem proof_not_duplicate (s : Finset 𝔸) (h : W) :
    ¬ M.AgreeNom s
      (Tree.bind (Tree.op 𝒮.ch) fun x => Tree.bind (Tree.op 𝒮.ch) fun y =>
        (Tree.ret (x, y) : Tree S.R (S.R 𝒮.ch × S.R 𝒮.ch)))
      (Tree.bind (Tree.op 𝒮.ch) fun x => Tree.ret (x, x)) h := by
  intro hag
  have hf := Env.triv_fits (𝔸 := 𝔸) h PUnit.unit
  have k₂ : ∀ x : S.R 𝒮.ch, FunSupports (↑s : Set 𝔸)
      (fun y : S.R 𝒮.ch => (Tree.ret (x, y) : Tree S.R (S.R 𝒮.ch × S.R 𝒮.ch))) := by
    intro x π _ y
    rw [Tree.smul_ret]
    show Tree.ret (π • x, π • y) = _
    rw [𝒮.fix_res π x]
  have k₁ : FunSupports (↑s : Set 𝔸) (fun x : S.R 𝒮.ch => Tree.bind (Tree.op 𝒮.ch) fun y =>
      (Tree.ret (x, y) : Tree S.R (S.R 𝒮.ch × S.R 𝒮.ch))) := by
    intro π hπ x
    show π • Tree.bind (Tree.op 𝒮.ch) _ = Tree.bind (Tree.op 𝒮.ch) fun y => Tree.ret (π • x, y)
    rw [𝒮.fix_res π x, 𝒮.proof_supports_bind (k₂ x) π hπ]
  have inner : M.AShow (Env.triv 𝔸 W) (s ∪ ∅ ∪ ∅)
      (Tree.ret (𝒮.l, 𝒮.r) : Tree S.R (S.R 𝒮.ch × S.R 𝒮.ch)) h PUnit.unit
      (.exit ∅ ∅ (𝒮.l, 𝒮.r) h PUnit.unit) := AExits.ret _ _ _ _
  have s₁ := 𝒮.proof_show_mk (E := Env.triv 𝔸 W) (h := h) (k₂ 𝒮.l)
    (Env.Moves.refl (s ∪ ∅) PUnit.unit) hf (Or.inr rfl) inner
  have s₂ := 𝒮.proof_show_mk (E := Env.triv 𝔸 W) (h := h) k₁ (Env.Moves.refl s PUnit.unit) hf
    (Or.inl rfl) s₁
  rw [AOb.pre_empty, AOb.pre_empty] at s₂
  obtain ⟨ob', hs', he⟩ := (agreeNom_iff.1 hag).1.show subset_rfl (Env.triv_named s)
    (Env.triv_supports _ _) hf s₂
  rcases 𝒮.proof_show_of hs' with hid | ⟨N₀, q₀, x, ob'', -, -, hs'', rfl⟩
  · cases ob' with
    | exit => exact hid
    | cover => simp [AOb.out] at he
    | div => exact hid
    | inf => simp [AOb.out] at he
  · rcases AShow.of_ret hs'' with ⟨N, q'', rfl, -⟩ | hid
    · simp only [AOb.pre, AOb.out, Finset.union_empty] at he
      injection he with _ _ he
      obtain ⟨heq, -⟩ := Res.eq_of_mk_eq_mk_empty he
      have e := (Prod.mk.inj heq).1
      exact 𝒮.ne ((Prod.mk.inj e).1.symm.trans (Prod.mk.inj e).2)
    · cases ob'' with
      | exit => exact hid
      | cover => simp [AOb.pre, AOb.out] at he
      | div => exact hid
      | inf => simp [AOb.pre, AOb.out] at he

end Sched

end Machine

end SSA
