module

public import Silmaril.SSA.Krishnaswami.Run.Holds.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Holds.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom

open scoped Pointwise

namespace Fx

section Restr

variable {X Y W : Type*} {π : Pred}

theorem proof_restr_starPost [SepAlg W] (Q : Set (X × W)) (F : Set W) (e : X → Fx) :
    restr (SepAlg.starPost Q F) e π = SepAlg.starPost (restr Q e π) F := by
  ext q
  constructor
  · rintro ⟨⟨h, f, hq, hf, hj⟩, he⟩
    exact ⟨h, f, ⟨hq, he⟩, hf, hj⟩
  · rintro ⟨h, f, ⟨hq, he⟩, hf, hj⟩
    exact ⟨⟨h, f, hq, hf, hj⟩, he⟩

theorem proof_supports_restr {𝔸 : Type*} [MulAction (FinPerm 𝔸) X] [MulAction (FinPerm 𝔸) W]
    {s : Set 𝔸} {Q : Set (X × W)} {e : X → Fx} (hQ : Supports s Q)
    (he : ∀ (σ : FinPerm 𝔸) x, e (σ • x) = e x) : Supports s (restr Q e π) :=
  supports_set fun σ hσ q hq => ⟨hQ.smul_mem hσ hq.1, by
    show (e (σ • q.1)).has π
    rw [he]
    exact hq.2⟩

theorem proof_sumElim_smul {𝔸 : Type*} [MulAction (FinPerm 𝔸) X] [MulAction (FinPerm 𝔸) Y]
    {e : Y → Fx} {eI : X → Fx} (he : ∀ (σ : FinPerm 𝔸) y, e (σ • y) = e y)
    (heI : ∀ (σ : FinPerm 𝔸) x, eI (σ • x) = eI x) (σ : FinPerm 𝔸) (z : Y ⊕ X) :
    Sum.elim e eI (σ • z) = Sum.elim e eI z := by
  cases z with
  | inl y => exact he σ y
  | inr x => exact heI σ x

end Restr

end Fx

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

variable {M}

theorem TripleM.proof_triple {m : Mode} {c : Tree S.R X} {P : Set W} {Q : Set (X × W)}
    (h : M.TripleM m c P Q) : M.Triple c P Q := by
  cases m with
  | part => exact h
  | tot => exact h.1

theorem Holds.proof_triple {m : Mode} {ε : Fx} {D₀ : Finset 𝔸} {c : Tree S.R X} {P : Set W}
    {Q : Set (X × W)} (h : M.Holds m ε D₀ c P Q) : M.Triple c P Q := h.1.proof_triple

theorem Holds.proof_mono {m : Mode} {ε : Fx} {D₀ : Finset 𝔸} {c : Tree S.R X} {P P' : Set W}
    {Q : Set (X × W)} (h : M.Holds m ε D₀ c P Q) (hP : P' ⊆ P) : M.Holds m ε D₀ c P' Q := by
  refine ⟨?_, fun e => (h.2.1 e).mono hP, fun e => (h.2.2.1 e).mono hP,
    fun e => (h.2.2.2 e).mono hP⟩
  cases m with
  | part => exact fun h₀ hh => h.1 h₀ (hP hh)
  | tot => exact ⟨fun h₀ hh => h.1.1 h₀ (hP hh), fun h₀ hh => h.1.2 h₀ (hP hh)⟩

theorem Holds.proof_union {m : Mode} {ε : Fx} {D₀ : Finset 𝔸} {c : Tree S.R X} {ι : Sort*}
    {P : ι → Set W} {Q : Set (X × W)} (h : ∀ i, M.Holds m ε D₀ c (P i) Q) :
    M.Holds m ε D₀ c {w | ∃ i, w ∈ P i} Q := by
  refine ⟨?_, fun e h₀ ⟨i, hh⟩ => (h i).2.1 e h₀ hh, fun e h₀ ⟨i, hh⟩ => (h i).2.2.1 e h₀ hh,
    fun e h₀ ⟨i, hh⟩ => (h i).2.2.2 e h₀ hh⟩
  cases m with
  | part => exact fun h₀ ⟨i, hh⟩ => (h i).1 h₀ hh
  | tot => exact ⟨fun h₀ ⟨i, hh⟩ => (h i).1.1 h₀ hh, fun h₀ ⟨i, hh⟩ => (h i).1.2 h₀ hh⟩

theorem Holds.proof_ret (m : Mode) (ε : Fx) (D₀ : Finset 𝔸) {x : X} {P : Set W} {Q : Set (X × W)}
    {sQ : Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) Q) (hD : supp x ⊆ D₀)
    (hPQ : ∀ h ∈ P, (x, h) ∈ Q) : M.Holds m ε D₀ (Tree.ret x) P Q := by
  have hT : M.Triple (Tree.ret x) P Q := fun h hh g w hj =>
    ⟨M.not_faults_ret, fun B y w' hex => by
      obtain ⟨rfl, rfl, rfl⟩ := M.exits_ret_iff.1 hex
      exact ⟨∅, y, h, w', rfl, Finset.disjoint_empty_left _, ⟨sQ, hQ, Finset.disjoint_empty_left _⟩,
        hj, hPQ h hh⟩⟩
  have hro : M.Ro (Tree.ret x) P := fun h _ g w _ =>
    ⟨M.not_faults_ret, Or.inr ⟨x, ⟨∅, x, w, Exits.ret x w, rfl⟩, M.not_diverges_ret,
      fun o' ⟨B, y, w', hex, ho⟩ => by
        obtain ⟨rfl, rfl, rfl⟩ := M.exits_ret_iff.1 hex
        exact ho⟩⟩
  refine ⟨?_, fun _ => hro, fun _ => hro.det, fun _ h hh g w hj => ?_⟩
  · cases m with
    | part => exact hT
    | tot =>
      refine ⟨hT, fun h _ g w _ => ⟨M.not_diverges_ret, ?_⟩⟩
      rintro ⟨c', w', a, κ, hr, hc, -⟩
      obtain ⟨rfl, rfl⟩ := M.reaches_eq_of_no_step (fun _ _ _ => M.not_step_ret) hr
      exact Tree.ret_ne_node _ _ _ hc
  · refine ⟨M.not_faults_ret, Or.inr ⟨_, ∅, x, w, Exits.ret x w, rfl⟩, fun B y w' hex _ => ?_⟩
    obtain ⟨rfl, rfl, rfl⟩ := M.exits_ret_iff.1 hex
    refine ⟨h, hj, ?_⟩
    rw [supp_prod]
    intro a ha
    have := @hD a
    simp only [Finset.mem_union] at ha ⊢
    tauto

theorem Holds.proof_frame (hW1 : NomSepAlg.W1 𝔸 W) {m : Mode} {ε : Fx} {D₀ : Finset 𝔸}
    {c : Tree S.R X} {P F : Set W} {Q : Set (X × W)} {sQ sF : Finset 𝔸}
    (hQ : Supports (↑sQ : Set 𝔸) Q) (hF : Supports (↑sF : Set 𝔸) F)
    (h : M.Holds m ε D₀ c P Q) : M.Holds m ε D₀ c (SepAlg.star P F) (SepAlg.starPost Q F) := by
  refine ⟨?_, fun e => (h.2.1 e).frame F, fun e => (h.2.2.1 e).frame F,
    fun e => (h.2.2.2 e).frame hW1 F⟩
  cases m with
  | part => exact Triple.frame hQ hF h.1
  | tot => exact TripleTotal.frame hQ hF h.1

theorem Holds.proof_bind (hE : M.Equivariant) (hI : M.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) {m : Mode}
    {ε ε' : Fx} {D₀ : Finset 𝔸} {c : Tree S.R X} {d : X → Tree S.R Y} {P : Set W}
    {Q : Set (X × W)} {Q' : Set (Y × W)} {s sd sQ sQ' : Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) c) (hd : FunSupports (↑sd : Set 𝔸) d)
    (hQ : Supports (↑sQ : Set 𝔸) Q) (hQ' : Supports (↑sQ' : Set 𝔸) Q')
    (hc : M.Holds m ε D₀ c P Q) (hdd : ∀ x, M.Holds m ε' (D₀ ∪ supp x) (d x) {h | (x, h) ∈ Q} Q') :
    M.Holds m (ε.both ε') D₀ (Tree.bind c d) P Q' := by
  refine ⟨?_, fun e => Ro.bind hE hI hs hd hQ hc.proof_triple (hc.2.1 e.1) fun x => (hdd x).2.1 e.2,
    fun e => Det.bind hE hI hs hd hQ hc.proof_triple (hc.2.2.1 e.1) fun x => (hdd x).2.2.1 e.2,
    fun e => Nb.bind hE hW1 hs hd hQ hc.proof_triple (hc.2.2.2 e.1) fun x => (hdd x).2.2.2 e.2⟩
  cases m with
  | part => exact Triple.bind hE hs hQ hQ' hc.1 fun x => (hdd x).1
  | tot => exact TripleTotal.bind hE hs hQ hQ' hc.1 fun x => (hdd x).1

theorem Nb.proof_shrink (hI : M.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) {D₁ : Finset 𝔸} {c : Tree S.R X}
    (hc : Supports (↑D₁ : Set 𝔸) c) {𝔉 : Set W → Finset 𝔸 → Prop}
    (hcl : ∀ π : FinPerm 𝔸, (∀ a ∈ D₁, π a = a) → ∀ P D, 𝔉 P D →
      𝔉 (π • P) (D.map π.toEmbedding))
    (hnb : ∀ P D, 𝔉 P D → M.Nb D c P) {P : Set W} {D : Finset 𝔸} (hF : 𝔉 P D) :
    M.Nb D₁ c P := by
  intro h hh g w hj
  obtain ⟨hnf, hne, -⟩ := hnb P D hF h hh g w hj
  refine ⟨hnf, hne, fun B x w' hex hB => ?_⟩
  obtain ⟨π, hπ, hπd⟩ := exists_fresh_perm (D \ (D₁ ∪ supp h)) (D₁ ∪ supp h) (supp g ∪ B)
    Finset.sdiff_disjoint
  have hπh : π • h = h := smul_eq_of_fixes_supp fun a ha => hπ a (by simp [ha])
  have hF' := hcl π (fun a ha => hπ a (by simp [ha])) P D hF
  have hh' : h ∈ π • P := by
    rw [← hπh]
    exact Set.smul_mem_smul_set hh
  obtain ⟨-, -, hcl'⟩ := hnb _ _ hF' h hh' g w hj
  have hmapD : ∀ a ∈ D.map π.toEmbedding,
      a ∈ D₁ ∪ supp h ∨ a ∈ (D \ (D₁ ∪ supp h)).map π.toEmbedding := by
    intro a ha
    rw [FinPerm.mem_map] at ha
    by_cases hd : π⁻¹ a ∈ D₁ ∪ supp h
    · left
      have := hπ _ hd
      rw [FinPerm.apply_inv_self] at this
      rw [this]
      exact hd
    · right
      rw [FinPerm.mem_map]
      exact Finset.mem_sdiff.2 ⟨ha, hd⟩
  have hdisj : Disjoint B (D.map π.toEmbedding ∪ supp h ∪ supp g) := by
    rw [Finset.disjoint_left]
    intro a haB ha
    have hB' := Finset.disjoint_left.1 hB haB
    simp only [Finset.mem_union] at ha hB'
    rcases ha with (ha | ha) | ha
    · rcases hmapD a ha with h1 | h1
      · simp only [Finset.mem_union] at h1
        tauto
      · have := Finset.disjoint_left.1 hπd h1
        simp only [Finset.mem_union] at this
        tauto
    · tauto
    · tauto
  obtain ⟨h', hj', hs'⟩ := hcl' B x w' hex hdisj
  refine ⟨h', hj', fun a ha => ?_⟩
  have h1 := hs' ha
  have h2 : a ∈ D₁ ∪ supp w ∪ B := by
    apply hex.supp_subset_union hI hc
    rw [supp_prod] at ha ⊢
    rw [hW1 _ _ _ hj']
    simp only [Finset.mem_union] at ha ⊢
    tauto
  rw [hW1 _ _ _ hj] at h2
  simp only [Finset.mem_union] at h1 h2 ⊢
  rcases h1 with (h1 | h1) | h1
  · rcases hmapD a h1 with h3 | h3
    · simp only [Finset.mem_union] at h3
      tauto
    · have := Finset.disjoint_left.1 hπd h3
      simp only [Finset.mem_union] at this
      tauto
  · tauto
  · tauto

theorem Holds.proof_dagger (hE : M.Equivariant) (hI : M.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    {ε : Fx} {D₀ : Finset 𝔸} {c : X → Tree S.R (Y ⊕ X)} {Q : Set (Y × W)} {I : Set (X × W)}
    {sc sQ sQI : Finset 𝔸} (hcs : FunSupports (↑sc : Set 𝔸) c) (hQ : Supports (↑sQ : Set 𝔸) Q)
    (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (hc : ∀ x, M.Holds .part ε (D₀ ∪ supp x) (c x) {h | (x, h) ∈ I} (sumPost Q I)) (x : X) :
    M.Holds .part ε (D₀ ∪ supp x) (Tree.dagger c x) {h | (x, h) ∈ I} Q :=
  ⟨Triple.dagger hE hcs hQ hQI (fun x => (hc x).1) x,
    fun e => Ro.dagger hE hI hcs hQ hQI (fun x => (hc x).1) (fun x => (hc x).2.1 e) x,
    fun e => Det.dagger hE hI hcs hQ hQI (fun x => (hc x).1) (fun x => (hc x).2.2.1 e) x,
    fun e => Nb.dagger hE hW1 hcs hQ hQI (fun x => (hc x).1) (fun x => (hc x).2.2.2 e) x⟩

theorem Holds.proof_daggerTotal (hE : M.Equivariant) (hI : M.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    {ε : Fx} {D₀ : Finset 𝔸} {c : X → Tree S.R (Y ⊕ X)} {Q : Set (Y × W)}
    {sc sQ : Finset 𝔸} (hcs : FunSupports (↑sc : Set 𝔸) c) {ι : Type*} {r : ι → ι → Prop}
    (hwf : WellFounded r) {I : ι → Set (X × W)} {sU : Finset 𝔸} {sL : ι → Finset 𝔸}
    (hQ : Supports (↑sQ : Set 𝔸) Q) (hU : Supports (↑sU : Set 𝔸) {p | ∃ n, p ∈ I n})
    (hL : ∀ n, Supports (↑(sL n) : Set 𝔸) {p | ∃ m, r m n ∧ p ∈ I m})
    (hc : ∀ x n, M.Holds .tot ε (D₀ ∪ supp x) (c x) {h | (x, h) ∈ I n}
      (sumPost Q {p | ∃ m, r m n ∧ p ∈ I m})) (x : X) (n : ι) :
    M.Holds .tot ε (D₀ ∪ supp x) (Tree.dagger c x) {h | (x, h) ∈ I n} Q := by
  have hQU := supports_sumPost hQ hU
  have hT : ∀ x, M.Triple (c x) {h | (x, h) ∈ {p : X × W | ∃ n, p ∈ I n}}
      (sumPost Q {p | ∃ n, p ∈ I n}) := fun x h ⟨n, hh⟩ =>
    Triple.conseq hE (supports_sumPost hQ (hL n)) hQU (hc x n).1.1 (le_refl _)
      (sumPost_mono Q fun p ⟨m, _, hp⟩ => ⟨m, hp⟩) h hh
  have hmono : {h | (x, h) ∈ I n} ⊆ {h | (x, h) ∈ {p : X × W | ∃ n, p ∈ I n}} :=
    fun h hh => ⟨n, hh⟩
  exact ⟨TripleTotal.dagger hE hcs hwf hQ hU hL (fun x n => (hc x n).1) x n,
    fun e => (Ro.dagger hE hI hcs hQ hQU hT (fun x h ⟨n, hh⟩ => (hc x n).2.1 e h hh) x).mono hmono,
    fun e => (Det.dagger hE hI hcs hQ hQU hT
      (fun x h ⟨n, hh⟩ => (hc x n).2.2.1 e h hh) x).mono hmono,
    fun e => (Nb.dagger hE hW1 hcs hQ hQU hT
      (fun x h ⟨n, hh⟩ => (hc x n).2.2.2 e h hh) x).mono hmono⟩

theorem Triple.proof_roInv (hE : M.Equivariant) {c : Tree S.R X} {P F' : Set W} {Q : Set (X × W)}
    {sQ sF : Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) Q) (hF : Supports (↑sF : Set 𝔸) F')
    (hT : M.Triple c P Q) (hro : M.Ro c P) : M.Triple c (P ∩ F') {q | q ∈ Q ∧ q.2 ∈ F'} := by
  have hQ' : Supports (↑(sQ ∪ sF) : Set 𝔸) {q : X × W | q ∈ Q ∧ q.2 ∈ F'} :=
    supports_set fun π hπ q hq =>
      ⟨Supports.smul_mem hQ (fun a ha => hπ a (by simp [Finset.mem_coe.1 ha])) hq.1,
        Supports.smul_mem hF (fun a ha => hπ a (by simp [Finset.mem_coe.1 ha])) hq.2⟩
  refine Triple.intro hE hQ' ∅ fun h₀ hh g w hj => ⟨(hT h₀ hh.1 g w hj).1, ?_⟩
  intro B z w' hex hB
  obtain ⟨h₁, hj₁, hm⟩ := hT.exits hQ hh.1 hj hex
    (hB.mono_right (by intro a; simp only [Finset.mem_union]; tauto))
  refine ⟨h₁, hj₁, hm, ?_⟩
  obtain ⟨-, hr | ⟨x, -, -, huniq⟩⟩ := hro h₀ hh.1 g w hj
  · exact (hr.2 _ ⟨B, z, w', hex, rfl⟩).elim
  · have := huniq _ ⟨B, z, w', hex, rfl⟩
    obtain ⟨heq, -⟩ := Res.eq_of_mk_eq_mk_empty this
    obtain ⟨-, rfl⟩ := Prod.mk.inj heq
    rw [SepAlg.join_cancel hj₁ hj]
    exact hh.2

theorem Holds.proof_roInv (hE : M.Equivariant) {m : Mode} {ε : Fx} {D₀ : Finset 𝔸}
    {c : Tree S.R X} {P F' : Set W} {Q : Set (X × W)} {sQ sF : Finset 𝔸}
    (hQ : Supports (↑sQ : Set 𝔸) Q) (hF : Supports (↑sF : Set 𝔸) F')
    (h : M.Holds m ε D₀ c P Q) (hro : ε.ro) :
    M.Holds m ε D₀ c (P ∩ F') {q | q ∈ Q ∧ q.2 ∈ F'} := by
  have hT := Triple.proof_roInv hE hQ hF h.proof_triple (h.2.1 hro)
  have h' := h.proof_mono (P' := P ∩ F') Set.inter_subset_left
  refine ⟨?_, h'.2⟩
  cases m with
  | part => exact hT
  | tot => exact ⟨hT, h'.1.2⟩

theorem Nb.proof_monoD {D₀ D₁ : Finset 𝔸} {c : Tree S.R X} {P : Set W} (h : M.Nb D₀ c P)
    (hD : D₀ ⊆ D₁) : M.Nb D₁ c P := by
  intro h₀ hh g w hj
  obtain ⟨hnf, hne, hcl⟩ := h h₀ hh g w hj
  refine ⟨hnf, hne, fun B x w' hex hB => ?_⟩
  obtain ⟨h', hj', hs⟩ := hcl B x w' hex
    (hB.mono_right (by intro a; have := @hD a; simp only [Finset.mem_union]; tauto))
  exact ⟨h', hj', hs.trans (by intro a; have := @hD a; simp only [Finset.mem_union]; tauto)⟩

theorem Nb.proof_shrinkFam (hI : M.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) {D : Finset 𝔸} {c : Tree S.R X}
    (hc : Supports (↑D : Set 𝔸) c) {Z : Type*} [Nominal 𝔸 Z] {Pf : Z → Set W}
    (hPf : ∀ π : FinPerm 𝔸, (∀ b ∈ D, π b = b) → ∀ a, π • Pf a = Pf (π • a))
    (h : ∀ a, M.Nb (D ∪ supp a) c (Pf a)) (a : Z) : M.Nb D c (Pf a) := by
  refine Nb.proof_shrink hI hW1 hc (𝔉 := fun P' D' => ∃ a, P' = Pf a ∧ D' = D ∪ supp a) ?_ ?_
    ⟨a, rfl, rfl⟩
  · rintro π hπ _ _ ⟨a, rfl, rfl⟩
    refine ⟨π • a, hPf π hπ a, ?_⟩
    rw [Finset.map_union]
    congr 1
    · ext b
      rw [FinPerm.mem_map]
      constructor
      · intro hb
        have := hπ _ hb
        rw [FinPerm.apply_inv_self] at this
        rw [this]
        exact hb
      · intro hb
        have h1 : π b = b := hπ b hb
        have h2 : π⁻¹ b = b := by
          conv_lhs => rw [← h1]
          exact FinPerm.inv_apply_self π b
        rw [h2]
        exact hb
    · ext b
      rw [mem_supp_smul, FinPerm.mem_map]
  · rintro _ _ ⟨a, rfl, rfl⟩
    exact h a

section Psi

variable {π : Pred} {D₀ : Finset 𝔸} {c : Tree S.R X} {P : Set W}

theorem Psi.proof_of_forall (h : ∀ w ∈ P, ∃ P', M.Psi π D₀ c P' ∧ w ∈ P') : M.Psi π D₀ c P := by
  cases π with
  | ro =>
    intro w hw
    obtain ⟨P', h1, h2⟩ := h w hw
    exact h1 w h2
  | det =>
    intro w hw
    obtain ⟨P', h1, h2⟩ := h w hw
    exact h1 w h2
  | nb =>
    intro w hw
    obtain ⟨P', h1, h2⟩ := h w hw
    exact h1 w h2

theorem Psi.proof_mono {P' : Set W} (h : M.Psi π D₀ c P) (hP : P' ⊆ P) : M.Psi π D₀ c P' :=
  Psi.proof_of_forall fun _ hw => ⟨P, h, hP hw⟩

theorem Psi.proof_monoD {D₁ : Finset 𝔸} (h : M.Psi π D₀ c P) (hD : D₀ ⊆ D₁) : M.Psi π D₁ c P := by
  cases π with
  | ro => exact h
  | det => exact h
  | nb => exact Nb.proof_monoD h hD

theorem Psi.proof_of_agree (hE : M.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {c' : Tree S.R X}
    (h : M.Psi π D₀ c P) (hA : M.Agree c c' P) : M.Psi π D₀ c' P := by
  cases π with
  | ro => exact Ro.of_agree h hA
  | det => exact Det.of_agree h hA
  | nb => exact Nb.of_agree hE hW1 h hA

theorem Psi.proof_frame (hW1 : NomSepAlg.W1 𝔸 W) (h : M.Psi π D₀ c P) (F : Set W) :
    M.Psi π D₀ c (SepAlg.star P F) := by
  cases π with
  | ro => exact Ro.frame h F
  | det => exact Det.frame h F
  | nb => exact Nb.frame hW1 h F

theorem Psi.proof_shrink (hI : M.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) {D : Finset 𝔸}
    (hc : Supports (↑D : Set 𝔸) c) {Z : Type*} [Nominal 𝔸 Z] {Pf : Z → Set W}
    (hPf : ∀ π : FinPerm 𝔸, (∀ b ∈ D, π b = b) → ∀ a, π • Pf a = Pf (π • a))
    (h : ∀ a, M.Psi π (D ∪ supp a) c (Pf a)) (a : Z) : M.Psi π D c (Pf a) := by
  cases π with
  | ro => exact h a
  | det => exact h a
  | nb => exact Nb.proof_shrinkFam hI hW1 hc hPf h a

theorem Psi.proof_bind (hE : M.Equivariant) (hI : M.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    {d : X → Tree S.R Y} {Q : Set (X × W)} {s sd sQ : Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) c) (hd : FunSupports (↑sd : Set 𝔸) d)
    (hQ : Supports (↑sQ : Set 𝔸) Q) (hT : M.Triple c P Q) (hc : M.Psi π D₀ c P)
    (hdd : ∀ x, M.Psi π (D₀ ∪ supp x) (d x) {h | (x, h) ∈ Q}) :
    M.Psi π D₀ (Tree.bind c d) P := by
  cases π with
  | ro => exact Ro.bind hE hI hs hd hQ hT hc hdd
  | det => exact Det.bind hE hI hs hd hQ hT hc hdd
  | nb => exact Nb.bind hE hW1 hs hd hQ hT hc hdd

theorem Psi.proof_dagger (hE : M.Equivariant) (hI : M.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    {c : X → Tree S.R (Y ⊕ X)} {Q : Set (Y × W)} {I : Set (X × W)} {sc sQ sQI : Finset 𝔸}
    (hcs : FunSupports (↑sc : Set 𝔸) c) (hQ : Supports (↑sQ : Set 𝔸) Q)
    (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (hc : ∀ x, M.Triple (c x) {h | (x, h) ∈ I} (sumPost Q I))
    (hψ : ∀ x, M.Psi π (D₀ ∪ supp x) (c x) {h | (x, h) ∈ I}) (x : X) :
    M.Psi π (D₀ ∪ supp x) (Tree.dagger c x) {h | (x, h) ∈ I} := by
  cases π with
  | ro => exact Ro.dagger hE hI hcs hQ hQI hc hψ x
  | det => exact Det.dagger hE hI hcs hQ hQI hc hψ x
  | nb => exact Nb.dagger hE hW1 hcs hQ hQI hc hψ x

end Psi

theorem proof_holds_iff {m : Mode} {ε : Fx} {D₀ : Finset 𝔸} {c : Tree S.R X} {P : Set W}
    {Q : Set (X × W)} :
    M.Holds m ε D₀ c P Q ↔ M.TripleM m c P Q ∧ ∀ π, ε.has π → M.Psi π D₀ c P :=
  ⟨fun h => ⟨h.1, fun π hπ => by
      cases π <;> [exact h.2.1 hπ; exact h.2.2.1 hπ; exact h.2.2.2 hπ]⟩,
    fun h => ⟨h.1, h.2 .ro, h.2 .det, h.2 .nb⟩⟩

theorem Holds.proof_psi {m : Mode} {ε : Fx} {D₀ : Finset 𝔸} {c : Tree S.R X} {P : Set W}
    {Q : Set (X × W)} (h : M.Holds m ε D₀ c P Q) {π : Pred} (hπ : ε.has π) : M.Psi π D₀ c P :=
  (proof_holds_iff.1 h).2 π hπ

section HoldsL

variable {m : Mode} {ε : Fx} {D₀ : Finset 𝔸} {c : Tree S.R X} {P : Set W} {Q : Set (X × W)}
  {e : X → Fx}

theorem HoldsL.proof_holds (h : M.HoldsL m ε D₀ c P Q e) : M.Holds m ε D₀ c P Q :=
  proof_holds_iff.2 ⟨h.1, fun π hπ => (h.2 π hπ).1⟩

theorem HoldsL.proof_seq (h : M.HoldsL m ε D₀ c P Q e) (δ : Fx) :
    M.HoldsL m (ε.both δ) D₀ c P Q fun x => (e x).both δ := by
  refine ⟨h.1, fun π hπ => ?_⟩
  obtain ⟨h1, h2⟩ := Fx.has_both.1 hπ
  have e1 : Fx.restr Q (fun x => (e x).both δ) π = Fx.restr Q e π := by
    ext q
    exact ⟨fun hq => ⟨hq.1, (Fx.has_both.1 hq.2).1⟩, fun hq => ⟨hq.1, Fx.has_both.2 ⟨hq.2, h2⟩⟩⟩
  rw [e1]
  exact h.2 π h1

theorem HoldsL.proof_roInv (hE : M.Equivariant) {F' : Set W} {sQ sF : Finset 𝔸}
    (hQ : Supports (↑sQ : Set 𝔸) Q) (hF : Supports (↑sF : Set 𝔸) F')
    (he : ∀ (σ : FinPerm 𝔸) y, e (σ • y) = e y) (h : M.HoldsL m ε D₀ c P Q e) (hro : ε.ro) :
    M.HoldsL m ε D₀ c (P ∩ F') {q | q ∈ Q ∧ q.2 ∈ F'} e := by
  have hR : M.Ro c P := (h.2 .ro hro).1
  refine ⟨(h.proof_holds.proof_roInv hE hQ hF hro).1, fun π hπ =>
    ⟨(h.2 π hπ).1.proof_mono Set.inter_subset_left, ?_⟩⟩
  have e1 : Fx.restr {q | q ∈ Q ∧ q.2 ∈ F'} e π = {q | q ∈ Fx.restr Q e π ∧ q.2 ∈ F'} := by
    ext q
    exact and_right_comm
  rw [e1]
  exact Triple.proof_roInv hE (Fx.proof_supports_restr hQ he) hF (h.2 π hπ).2 hR

theorem HoldsL.proof_bind (hE : M.Equivariant) (hI : M.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    {d : X → Tree S.R Y} {Q' : Set (Y × W)} {e' : Y → Fx} {s sd sQ sQ' : Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) c) (hd : FunSupports (↑sd : Set 𝔸) d)
    (hQ : Supports (↑sQ : Set 𝔸) Q) (hQ' : Supports (↑sQ' : Set 𝔸) Q')
    (he : ∀ (σ : FinPerm 𝔸) y, e (σ • y) = e y) (he' : ∀ (σ : FinPerm 𝔸) y, e' (σ • y) = e' y)
    (hc : M.HoldsL m ε D₀ c P Q e)
    (hdd : ∀ x, M.HoldsL m (e x) (D₀ ∪ supp x) (d x) {h | (x, h) ∈ Q} Q' e') :
    M.HoldsL m ε D₀ (Tree.bind c d) P Q' e' := by
  refine ⟨?_, fun π hπ => ?_⟩
  · cases m with
    | part => exact Triple.bind hE hs hQ hQ' hc.1 fun x => (hdd x).1
    | tot => exact TripleTotal.bind hE hs hQ hQ' hc.1 fun x => (hdd x).1
  · obtain ⟨hψ, hT⟩ := hc.2 π hπ
    have hQπ := Fx.proof_supports_restr (π := π) hQ he
    refine ⟨Psi.proof_bind hE hI hW1 hs hd hQπ hT hψ fun x => ?_,
      Triple.bind hE hs hQπ (Fx.proof_supports_restr hQ' he') hT fun x => ?_⟩
    · exact Psi.proof_of_forall fun w hw => ⟨_, ((hdd x).2 π hw.2).1, hw.1⟩
    · exact fun h hh => ((hdd x).2 π hh.2).2 h hh.1

theorem Holds.proof_bindL (hE : M.Equivariant) (hI : M.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    {ε' : Fx} {d : X → Tree S.R Y} {Q' : Set (Y × W)} {e' : Y → Fx} {s sd sQ sQ' : Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) c) (hd : FunSupports (↑sd : Set 𝔸) d)
    (hQ : Supports (↑sQ : Set 𝔸) Q) (hQ' : Supports (↑sQ' : Set 𝔸) Q')
    (he' : ∀ (σ : FinPerm 𝔸) y, e' (σ • y) = e' y) (hc : M.Holds m ε D₀ c P Q)
    (hdd : ∀ x, M.HoldsL m ε' (D₀ ∪ supp x) (d x) {h | (x, h) ∈ Q} Q' e') :
    M.HoldsL m (ε.both ε') D₀ (Tree.bind c d) P Q' e' := by
  refine ⟨(Holds.proof_bind hE hI hW1 hs hd hQ hQ' hc fun x => (hdd x).proof_holds).1, fun π hπ => ?_⟩
  obtain ⟨h1, h2⟩ := Fx.has_both.1 hπ
  exact ⟨Psi.proof_bind hE hI hW1 hs hd hQ hc.proof_triple (hc.proof_psi h1) fun x => ((hdd x).2 π h2).1,
    Triple.bind hE hs hQ (Fx.proof_supports_restr hQ' he') hc.proof_triple fun x => ((hdd x).2 π h2).2⟩

theorem HoldsL.proof_dagger (hE : M.Equivariant) (hI : M.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    {D₀ : Finset 𝔸} {c : X → Tree S.R (Y ⊕ X)} {Q : Set (Y × W)} {I : Set (X × W)}
    {e : Y → Fx} {eI : X → Fx} {sc sQ sQI : Finset 𝔸}
    (hcs : FunSupports (↑sc : Set 𝔸) c) (hQ : Supports (↑sQ : Set 𝔸) Q)
    (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (he : ∀ (σ : FinPerm 𝔸) y, e (σ • y) = e y) (heI : ∀ (σ : FinPerm 𝔸) x, eI (σ • x) = eI x)
    (hc : ∀ x, M.HoldsL .part (eI x) (D₀ ∪ supp x) (c x) {h | (x, h) ∈ I} (sumPost Q I)
      (Sum.elim e eI)) (x : X) :
    M.HoldsL .part (eI x) (D₀ ∪ supp x) (Tree.dagger c x) {h | (x, h) ∈ I} Q e := by
  refine ⟨Triple.dagger hE hcs hQ hQI (fun x => (hc x).1) x, fun π hπ => ?_⟩
  -- the invariant at the labels with `π`
  have hQπ := Fx.proof_supports_restr (π := π) hQ he
  have hQIπ : Supports (↑sQI : Set 𝔸) (sumPost (Fx.restr Q e π) (Fx.restr I eI π)) := by
    rw [← Fx.restr_sumPost]
    exact Fx.proof_supports_restr hQI (Fx.proof_sumElim_smul he heI)
  have hT : ∀ x, M.Triple (c x) {h | (x, h) ∈ Fx.restr I eI π}
      (sumPost (Fx.restr Q e π) (Fx.restr I eI π)) := fun x => by
    rw [← Fx.restr_sumPost]
    exact fun h hh => ((hc x).2 π hh.2).2 h hh.1
  have hψ : ∀ x, M.Psi π (D₀ ∪ supp x) (c x) {h | (x, h) ∈ Fx.restr I eI π} := fun x =>
    Psi.proof_of_forall fun w hw => ⟨_, ((hc x).2 π hw.2).1, hw.1⟩
  have hmono : {h | (x, h) ∈ I} ⊆ {h | (x, h) ∈ Fx.restr I eI π} := fun h hh => ⟨hh, hπ⟩
  exact ⟨(Psi.proof_dagger hE hI hW1 hcs hQπ hQIπ hT hψ x).proof_mono hmono,
    fun h hh => Triple.dagger hE hcs hQπ hQIπ hT x h (hmono hh)⟩

theorem HoldsL.proof_daggerTotal (hE : M.Equivariant) (hI : M.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    {D₀ : Finset 𝔸} {c : X → Tree S.R (Y ⊕ X)} {Q : Set (Y × W)} {e : Y → Fx} {eI : X → Fx}
    {sc sQ : Finset 𝔸} (hcs : FunSupports (↑sc : Set 𝔸) c) {ι : Type*} {r : ι → ι → Prop}
    (hwf : WellFounded r) {I : ι → Set (X × W)} {sU : Finset 𝔸} {sL : ι → Finset 𝔸}
    (hQ : Supports (↑sQ : Set 𝔸) Q) (hU : Supports (↑sU : Set 𝔸) {p | ∃ n, p ∈ I n})
    (hL : ∀ n, Supports (↑(sL n) : Set 𝔸) {p | ∃ m, r m n ∧ p ∈ I m})
    (he : ∀ (σ : FinPerm 𝔸) y, e (σ • y) = e y) (heI : ∀ (σ : FinPerm 𝔸) x, eI (σ • x) = eI x)
    (hc : ∀ x n, M.HoldsL .tot (eI x) (D₀ ∪ supp x) (c x) {h | (x, h) ∈ I n}
      (sumPost Q {p | ∃ m, r m n ∧ p ∈ I m}) (Sum.elim e eI)) (x : X) (n : ι) :
    M.HoldsL .tot (eI x) (D₀ ∪ supp x) (Tree.dagger c x) {h | (x, h) ∈ I n} Q e := by
  refine ⟨TripleTotal.dagger hE hcs hwf hQ hU hL (fun x n => (hc x n).1) x n, fun π hπ => ?_⟩
  -- the invariant: the union over the variant, at the labels with `π`
  have hQπ := Fx.proof_supports_restr (π := π) hQ he
  have hUπ := Fx.proof_supports_restr (π := π) hU heI
  have hQUπ := supports_sumPost hQπ hUπ
  have hT : ∀ x, M.Triple (c x) {h | (x, h) ∈ Fx.restr {p | ∃ n, p ∈ I n} eI π}
      (sumPost (Fx.restr Q e π) (Fx.restr {p | ∃ n, p ∈ I n} eI π)) := by
    rintro x h ⟨⟨n, hh⟩, hx⟩
    refine Triple.conseq hE
      (Fx.proof_supports_restr (supports_sumPost hQ (hL n)) (Fx.proof_sumElim_smul he heI)) hQUπ
      ((hc x n).2 π hx).2 (le_refl _) ?_ h hh
    rw [Fx.restr_sumPost]
    exact sumPost_mono _ fun p ⟨⟨m, _, hp⟩, hpe⟩ => ⟨⟨m, hp⟩, hpe⟩
  have hψ : ∀ x, M.Psi π (D₀ ∪ supp x) (c x) {h | (x, h) ∈ Fx.restr {p | ∃ n, p ∈ I n} eI π} :=
    fun x => Psi.proof_of_forall fun w hw => by
      obtain ⟨⟨n, hh⟩, hx⟩ := hw
      exact ⟨_, ((hc x n).2 π hx).1, hh⟩
  have hmono : {h | (x, h) ∈ I n} ⊆ {h | (x, h) ∈ Fx.restr {p | ∃ n, p ∈ I n} eI π} :=
    fun h hh => ⟨⟨n, hh⟩, hπ⟩
  exact ⟨(Psi.proof_dagger hE hI hW1 hcs hQπ hQUπ hT hψ x).proof_mono hmono,
    fun h hh => Triple.dagger hE hcs hQπ hQUπ hT x h (hmono hh)⟩

end HoldsL

end Machine

end SSA
