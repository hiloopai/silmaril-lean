module

public import Silmaril.SSA.Krishnaswami.Par.Take.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Take.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

section Take

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}

theorem proof_persAct_lift {a : S.Act} (ha : M.PersAct a) :
    (M.withTake El).PersAct (ActSig.Act.mk (S := takeSig 𝔸 S El W) (.inl a.kind) a.arg) where
  safe := fun h0 hj => ha.safe h0 hj
  frame := fun h0 hj hstep hmem hsub hda hdw =>
    ha.frame h0 hj hstep hmem hsub (by rw [ActSig.supp_act] at hda ⊢; exact hda) hdw
  move := fun h0 hj hstep hmem hsub hda hdw hj' hj₂ hj₂' hd =>
    ha.move h0 hj hstep hmem hsub (by rw [ActSig.supp_act] at hda ⊢; exact hda) hdw hj' hj₂ hj₂' hd

theorem proof_persAct_take {s : Srt} (𝓟 : Fam 𝔸 (El s) W) :
    (M.withTake El).PersAct (ActSig.Act.mk (S := takeSig 𝔸 S El W) (.inr s) 𝓟) where
  safe := fun _ _ => by
    show some (takeSet (A := El s) 𝓟 _) ≠ none
    exact Option.some_ne_none _
  frame := by
    intro h g w O B b w' _ hj hstep hmem hsub _ _
    have hO : takeSet (A := El s) 𝓟 w = O := Option.some.inj hstep
    subst hO
    obtain ⟨a, p, wp, hp, hjp, e⟩ := hmem
    obtain ⟨e', rfl⟩ := res_eq_empty e hsub
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
    obtain ⟨hp', -, h2⟩ := join_assoc (join_comm hj) hjp
    exact ⟨hp', join_comm h2⟩
  move := by
    intro h g w O B b w' h' g₂ w₂ w₂' _ hj hstep hmem hsub _ _ hj' hj₂ hj₂' _
    have hO : takeSet (A := El s) 𝓟 w = O := Option.some.inj hstep
    subst hO
    obtain ⟨a, p, wp, hp, hjp, e⟩ := hmem
    obtain ⟨e', rfl⟩ := res_eq_empty e hsub
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
    obtain ⟨hp', h1, h2⟩ := join_assoc (join_comm hj) hjp
    obtain rfl : hp' = h' := join_cancel (join_comm h2) hj'
    obtain ⟨x, hx, hpx⟩ := join_assoc (join_comm h1) hj₂'
    rw [join_func hx hj₂] at hpx
    exact ⟨takeSet (A := El s) 𝓟 w₂, rfl, b, p, w₂', hp, join_comm hpx, rfl⟩

theorem proof_triple_take {s : Srt} (𝓟 : Fam 𝔸 (El s) W) {F : Set W} {sF : Finset 𝔸}
    (hF : Supports (↑sF : Set 𝔸) F) :
    (M.withTake El).Triple
      (Tree.op (R := (takeSig 𝔸 S El W).R) (ActSig.Act.mk (S := takeSig 𝔸 S El W) (.inr s) 𝓟))
      F (inhalePost 𝓟 F) :=
  Machine.Triple.op fun h hh g w hj =>
    ⟨takeSet (A := El s) 𝓟 w, rfl, fun o ho => by
      obtain ⟨a, p, wp, hp, hjp, rfl⟩ := ho
      obtain ⟨hp', h1, h2⟩ := join_assoc (join_comm hj) hjp
      exact ⟨∅, a, hp', wp, rfl, Finset.disjoint_empty_left _,
        ⟨_, supports_inhalePost 𝓟 hF, Finset.disjoint_empty_left _⟩, join_comm h2,
        p, h, hp, hh, join_comm h1⟩⟩

theorem proof_takeSet_smul {s : Srt} (π : FinPerm 𝔸) {𝓟 : Fam 𝔸 (El s) W} {w : W}
    {o : Res 𝔸 (El s × W)} (h : o ∈ takeSet 𝓟 w) : π • o ∈ takeSet (π • 𝓟) (π • w) := by
  obtain ⟨a, p, wp, hp, hj, rfl⟩ := h
  refine ⟨π • a, π • p, π • wp, Fam.mem_smul_sat.2 hp, NomSepAlg.join_smul π hj, ?_⟩
  rw [Res.smul_mk, Finset.map_empty]
  rfl

theorem proof_withTake_equivariant (h₀ : M.Equivariant) : (M.withTake El).Equivariant := by
  rintro π ⟨k, v⟩ w
  cases k with
  | inl k => exact h₀ π ⟨k, v⟩ w
  | inr s =>
    exact congrArg some (image_smul_eq (𝔸 := 𝔸)
      (fun x : Fam 𝔸 (El s) W × W => takeSet (A := El s) x.1 x.2)
      (fun π _ _ h => proof_takeSet_smul π h) π (v, w)).symm

theorem Triple.proof_withTake {a : S.Act} {P : Set W} {Q : Set (S.Ret a.kind × W)}
    (hT : M.Triple (Tree.op a) P Q) :
    (M.withTake El).Triple
      (Tree.op (R := (takeSig 𝔸 S El W).R)
        (ActSig.Act.mk (S := takeSig 𝔸 S El W) (.inl a.kind) a.arg)) P Q :=
  Machine.Triple.op fun h hh g w hj => hT.of_op h hh g w hj

end Take

section Ghost

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}
  {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

omit [(k : S₀.Kind) → Nominal 𝔸 (S₀.Arg k)] in
theorem proof_exhale_hrel (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} (𝓟 : Fam 𝔸 (El s) W) (e : El s)
    (hdet : 𝓟.Determinate) (hone : ∀ a p, p ∈ 𝓟.sat a → a = e) (h : W)
    (h0 : (M₀.withGhost El).step
      (ActSig.Act.mk (S := ghostSig 𝔸 S₀ El W) (.inr (.exhale s)) 𝓟) h ≠ none) :
    ∃ r h'', r ∈ 𝓟.sat e ∧ Join h'' r h ∧ ∀ b : El s, b = e →
      ∃ O, (M₀.withGhost El).step
        (ActSig.Act.mk (S := ghostSig 𝔸 S₀ El W) (.inr (.exhale s)) 𝓟) h = some O ∧
        Res.mk ∅ (b, h'') ∈ O := by
  obtain ⟨_, a₁, h₁, p₁, hj₁, hp₁, -⟩ := orFault_ne_none (O := exhaleSet (A := El s) 𝓟 h) h0
  obtain rfl := hone a₁ p₁ hp₁
  refine ⟨p₁, h₁, hp₁, hj₁, fun b hb => ⟨{Res.mk ∅ ((b : El s), h₁)}, ?_, rfl⟩⟩
  subst hb
  show orFault (exhaleSet (A := El s) 𝓟 h) = _
  rw [exhaleSet_eq hdet hj₁ hp₁ hW1, orFault_singleton]
  rfl

theorem proof_supports_critPost {s : Srt} (𝓟 : Fam 𝔸 (El s) W) (e : El s) {Q : Set (X × W)}
    {sQ : Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) Q) :
    Supports (↑(supp (𝔸 := 𝔸) 𝓟 ∪ supp e ∪ sQ) : Set 𝔸) (critPost 𝓟 e Q) := by
  refine supports_set fun π hπ q hq => ?_
  obtain ⟨p, f, hp, hf, hj⟩ := hq
  refine ⟨π • p, π • f, ?_, ?_, NomSepAlg.join_smul π hj⟩
  · have := Fam.smul_mem (𝓟 := 𝓟) (π := π) (fun b hb => hπ b (by simp [hb])) hp
    rwa [smul_eq_of_fixes_supp (x := e) fun b hb => hπ b (by simp [hb])] at this
  · exact Supports.smul_mem hQ (fun b hb => hπ b (by simp [Finset.mem_coe.1 hb]))
      (p := (q.1, f)) hf

theorem proof_supports_slice {Q : Set (X × W)} {sQ : Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) Q)
    (x : X) : Supports (↑(sQ ∪ supp x) : Set 𝔸) {h : W | (x, h) ∈ Q} := by
  refine supports_set fun π hπ h hh => ?_
  have := Supports.smul_mem hQ (fun b hb => hπ b (by simp [Finset.mem_coe.1 hb]))
    (p := (x, h)) hh
  rwa [Prod.smul_mk, smul_eq_of_fixes_supp (x := x) fun b hb => hπ b (by simp [hb])] at this

theorem proof_triple_critical (hE₀ : M₀.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt}
    (𝓟 : Fam 𝔸 (El s) W) (hdet : 𝓟.Determinate) (e : El s) {F : Set W} {sF : Finset 𝔸}
    (hF : Supports (↑sF : Set 𝔸) F)
    {c : El s → Tree (takeSig 𝔸 (ghostSig 𝔸 S₀ El W) El W).R X} {sc : Finset 𝔸}
    (hc : FunSupports (↑sc : Set 𝔸) c) {Q : Set (X × W)} {sQ : Finset 𝔸}
    (hQ : Supports (↑sQ : Set 𝔸) Q)
    (hT : ∀ a, ((M₀.withGhost El).withTake El).Triple (c a) {h | (a, h) ∈ inhalePost 𝓟 F}
      (critPost 𝓟 e Q)) :
    ((M₀.withGhost El).withTake El).Triple
      (Tree.bind (Tree.op (R := (takeSig 𝔸 (ghostSig 𝔸 S₀ El W) El W).R)
          (ActSig.Act.mk (S := takeSig 𝔸 (ghostSig 𝔸 S₀ El W) El W) (.inr s) 𝓟))
        fun a : El s => Tree.bind (c a) fun x =>
          Tree.bind (Tree.op (R := (takeSig 𝔸 (ghostSig 𝔸 S₀ El W) El W).R)
            (ActSig.Act.mk (S := takeSig 𝔸 (ghostSig 𝔸 S₀ El W) El W)
              (.inl (.inr (.exhale s))) 𝓟))
            fun _ : El s => Tree.ret x) F Q := by
  have hE := proof_withTake_equivariant (El := El) (withGhost_equivariant (El := El) hE₀)
  refine Triple.bind hE (Tree.supports_op (supp_supports _)) (supports_inhalePost 𝓟 hF) hQ
    (proof_triple_take 𝓟 hF) fun a => ?_
  refine Triple.bind hE (hc.apply a) (proof_supports_critPost 𝓟 e hQ) hQ (hT a) fun x => ?_
  have hx := proof_supports_slice hQ x
  have hQ₂ : Supports (↑(sQ ∪ supp x ∪ supp e) : Set 𝔸)
      {q : El s × W | q.2 ∈ {h : W | (x, h) ∈ Q} ∧ q.1 = e} := by
    refine supports_set fun π hπ q hq => ⟨Supports.smul_mem hx (fun b hb => hπ b (by
      simp only [Finset.coe_union, Set.mem_union] at hb ⊢; exact Or.inl hb)) hq.1, ?_⟩
    show π • q.1 = e
    rw [hq.2]
    exact smul_eq_of_fixes_supp fun b hb => hπ b (by simp [hb])
  refine Triple.bind hE (Tree.supports_op (supp_supports _)) hQ₂ hQ
    (Triple.proof_withTake (triple_exhale (M₀ := M₀) hW1 hdet e hx).1) fun b => ?_
  exact Triple.ret hQ fun h hh => hh.1

end Ghost

end Machine

end SSA
