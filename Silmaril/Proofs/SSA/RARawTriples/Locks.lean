module

public import Silmaril.SSA.RARawTriples.Defs

/-!
New proof for named locks. The freshening arguments generalize Neel Krishnaswami's
`Run/Equivariant`, `Run/Names`, `Run/ComposeEnd` and `Par/Safe` to renamings
between two trees satisfying the same action discipline.
-/

public section

namespace Silmaril.Proofs.SSA.RARawTriples

open _root_.SSA Nom RA Machine SepAlg Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]

section Renaming

variable {S : ActSig.{0}} {W : Type}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W]
  {M : Machine A S W} {K : Finset A} {G : S.Act → Prop} {π : FinPerm A}

/-- A name moved out of the bound by a fresh swap cannot be another name in it. -/
private def FreshOn (K : Finset A) (π : FinPerm A) : Prop :=
  ∀ a ∈ K, π a ∈ K → π a = a

private theorem FreshOn.fix (hf : FreshOn K π) {x : X}
    (hx : supp x ⊆ K) (hy : supp (π • x) ⊆ K) : π • x = x :=
  smul_eq_of_fixes_supp fun a ha => hf a (hx ha) (hy (by
    rw [mem_supp_smul, FinPerm.inv_apply_self]; exact ha))

/-- Only preservation between admissible actions is needed. -/
private def MapsOn (M : Machine A S W) (K : Finset A) (G : S.Act → Prop) : Prop :=
  ∀ π : FinPerm A, FreshOn K π → ∀ (a : S.Act) (w : W), G a → G (π • a) →
    (M.step a w = none → M.step (π • a) (π • w) = none) ∧
    (∀ O o, M.step a w = some O → o ∈ O →
      ∃ O', M.step (π • a) (π • w) = some O' ∧ π • o ∈ O')

private theorem acts_next {c c' : Tree S.R X} {w w' : W} {B : Finset A}
    (h : M.Step c w B c' w') (hg : Acts G c) : Acts G c' := by
  obtain ⟨a, κ, O, b, rfl, -, -, -, -, -, rfl⟩ := h
  exact hg.node.2 b

private theorem map_step (hm : MapsOn M K G) (hf : FreshOn K π)
    {c c' : Tree S.R X} {w w' : W} {B N : Finset A}
    (h : M.StepN c w B N c' w') (hg : Acts G c) (hg' : Acts G (π • c)) :
    M.StepN (π • c) (π • w) (B.map π.toEmbedding) (N.map π.toEmbedding) (π • c') (π • w') := by
  obtain ⟨a, κ, O, b, rfl, hstep, hmem, hsub, hav, hdis, rfl, rfl⟩ := h
  rw [Tree.smul_node] at hg'
  obtain ⟨O', hstep', hmem'⟩ := (hm π hf a w hg.node.1 hg'.node.1).2 _ _ hstep hmem
  refine ⟨π • a, fun r => π • κ (π⁻¹ • r : S.Ret a.kind), O', π • b,
    Tree.smul_node π a κ, hstep', hmem', ?_, hav.smul π, ?_, ?_, map_supp π (b, w')⟩
  · exact fun e he => (mem_supp_smul (π := π) (x := (b, w'))).2 (hsub (FinPerm.mem_map.1 he))
  · exact Finset.disjoint_left.mpr fun _ he he' =>
      Finset.disjoint_left.mp hdis (FinPerm.mem_map.1 he) (mem_supp_smul.1 he')
  · change π • κ b = π • κ (π⁻¹ • π • b)
    rw [inv_smul_smul]

private theorem map_exit (hm : MapsOn M K G) (hf : FreshOn K π) {D : Finset A}
    {c : Tree S.R X} {w w' : W} {B : Finset A} {x : X} (h : M.ExitsAv D c w B x w')
    (hg : Acts G c) (hg' : Acts G (π • c)) :
    M.ExitsAv (D.map π.toEmbedding) (π • c) (π • w) (B.map π.toEmbedding) (π • x) (π • w') := by
  induction h with
  | ret D x w =>
    rw [Tree.smul_ret, Finset.map_empty]
    exact .ret _ _ _
  | step hs hd _ ih =>
    have hs' := map_step hm hf hs hg hg'
    rw [Finset.map_union]
    refine .step hs' ((Finset.disjoint_map _).2 hd) ?_
    rw [← map_supp, ← Finset.map_union, ← Finset.map_union]
    exact ih (acts_next hs.step hg) (acts_next hs'.step hg')

private def Bad (M : Machine A S W) (c : Tree S.R X) (w : W) : Prop :=
  ∃ a κ, c = Tree.node a κ ∧ M.step a w = none

private theorem map_fault (hm : MapsOn M K G) (hf : FreshOn K π) {D : Finset A}
    {c c' : Tree S.R X} {w w' : W} (h : M.ReachesAv D c w c' w')
    (hg : Acts G c) (hg' : Acts G (π • c)) (hb : Bad M c' w') :
    M.ReachesAv (D.map π.toEmbedding) (π • c) (π • w) (π • c') (π • w') ∧
      Bad M (π • c') (π • w') := by
  induction h with
  | refl D c w =>
    refine ⟨.refl _ _ _, ?_⟩
    obtain ⟨a, κ, rfl, h0⟩ := hb
    rw [Tree.smul_node] at hg' ⊢
    exact ⟨_, _, rfl, (hm π hf a w hg.node.1 hg'.node.1).1 h0⟩
  | step hs hd _ ih =>
    have hs' := map_step hm hf hs hg hg'
    obtain ⟨hr, hb'⟩ := ih (acts_next hs.step hg) (acts_next hs'.step hg') hb
    refine ⟨.step hs' ((Finset.disjoint_map _).2 hd) ?_, hb'⟩
    rw [← map_supp, ← Finset.map_union, ← Finset.map_union]
    exact hr

private theorem fresh_step {c c' : Tree S.R X} {w w' : W} {B : Finset A}
    (hs : M.Step c w B c' w') (K D : Finset A) :
    ∃ ρ : FinPerm A, FreshOn K ρ ∧ ρ • c = c ∧ ρ • w = w ∧
      Disjoint (B.map ρ.toEmbedding) D ∧ ∀ a ∈ D, a ∉ B → ρ a = a := by
  obtain ⟨s, hsup, hBs⟩ := hs.avoids
  let T := K ∪ D ∪ s ∪ supp w
  obtain ⟨ρ, hfix, hd⟩ := exists_fresh_swap B T
  have fix (a : A) (ha : a ∈ T) (hb : a ∉ B) : ρ a = a :=
    hfix a hb fun hn => Finset.disjoint_left.1 hd hn ha
  refine ⟨ρ, ?_, hsup ρ ?_, smul_eq_of_fixes_supp ?_,
    hd.mono_right (fun a ha => by simp [T, ha]), fun a ha => fix a (by simp [T, ha])⟩
  · intro a ha hρa
    refine fix a (by simp [T, ha]) fun hb => Finset.disjoint_left.1 hd ?_ (show ρ a ∈ T by simp [T, hρa])
    exact Finset.mem_map.2 ⟨a, hb, rfl⟩
  · exact fun a ha => fix a (by simp [T, Finset.mem_coe.1 ha])
      (fun hb => Finset.disjoint_left.1 hBs hb ha)
  · exact fun a ha => fix a (by simp [T, ha]) (fun hb => Finset.disjoint_left.1 hs.disjoint hb ha)

private theorem exit_avoiding (hm : MapsOn M K G) {c : Tree S.R X} {w w' : W}
    {B : Finset A} {x : X} (h : M.Exits c w B x w') (hg : Acts G c) (D : Finset A) :
    ∃ B₁ x₁ w₁, M.ExitsAv D c w B₁ x₁ w₁ ∧ Res.mk B (x, w') = Res.mk B₁ (x₁, w₁) := by
  induction h generalizing D with
  | ret x w => exact ⟨∅, x, w, .ret D x w, rfl⟩
  | @step c c' w w' w'' B B' x hs _ ih =>
    obtain ⟨N, hsN⟩ := hs.stepN
    obtain ⟨ρ, hf, hc, hw, hd, hfix⟩ := fresh_step hs K (D ∪ supp (x, w''))
    have hs' := map_step hm hf hsN hg (by rwa [hc])
    rw [hc, hw] at hs'
    have hg₁ := acts_next hs hg
    obtain ⟨B₂, x₂, w₂, hav, heq⟩ :=
      ih hg₁ ((D ∪ supp w ∪ N.map ρ.toEmbedding).map ρ⁻¹.toEmbedding)
    have hav' := map_exit hm hf hav hg₁ (acts_next hs'.step hg)
    rw [FinPerm.map_inv_map] at hav'
    refine ⟨_, _, _, .step hs' (hd.mono_right Finset.subset_union_left) hav', ?_⟩
    have he : ρ • Res.mk (B ∪ B') (x, w'') = Res.mk (B ∪ B') (x, w'') :=
      smul_eq_of_fixes_supp fun a ha => by
        rw [Res.supp_mk, Finset.mem_sdiff, Finset.mem_union, not_or] at ha
        exact hfix a (Finset.mem_union_right _ ha.1) ha.2.1
    rw [← he, Res.smul_mk, Finset.map_union, ← Res.nu_mk, ← Res.nu_mk]
    congr 1
    exact congrArg (ρ • ·) heq

private theorem fault_avoiding (hm : MapsOn M K G) {c c' : Tree S.R X} {w w' : W}
    (h : M.Reaches c w c' w') (hg : Acts G c) (hb : Bad M c' w') (D : Finset A) :
    ∃ u v, M.ReachesAv D c w u v ∧ Bad M u v := by
  induction h generalizing D with
  | refl c w => exact ⟨c, w, .refl _ _ _, hb⟩
  | @step c c₁ c' w w₁ w' B hs _ ih =>
    obtain ⟨N, hsN⟩ := hs.stepN
    obtain ⟨ρ, hf, hc, hw, hd, -⟩ := fresh_step hs K D
    have hs' := map_step hm hf hsN hg (by rwa [hc])
    rw [hc, hw] at hs'
    have hg₁ := acts_next hs hg
    obtain ⟨_, _, hav, hbad⟩ :=
      ih hg₁ hb ((D ∪ supp w ∪ N.map ρ.toEmbedding).map ρ⁻¹.toEmbedding)
    obtain ⟨hr, hb'⟩ := map_fault hm hf hav hg₁ (acts_next hs'.step hg) hbad
    rw [FinPerm.map_inv_map] at hr
    exact ⟨_, _, .step hs' hd hr, hb'⟩

private theorem triple_on (hm : MapsOn M K G) {P I : Set W} {Q : Set (X × W)}
    {sI sQ : Finset A} (hI : Supports (↑sI : Set A) I) (hQ : Supports (↑sQ : Set A) Q)
    {c : Tree S.R X} (ha : Acts G c) (H : ∀ h ∈ P, ∃ D, M.Safe I D c h (fun _ => Q)) :
    M.Triple c (star P I) (starPost Q I) := by
  rintro k ⟨h, s, hh, hsI, hj⟩ g w hg
  obtain ⟨D, safe⟩ := H h hh
  constructor
  · rintro ⟨_, _, a, κ, hr, he, hn⟩
    obtain ⟨_, v, hr', a', κ', rfl, hn'⟩ := fault_avoiding hm hr ha ⟨a, κ, he, hn⟩ D
    obtain ⟨_, _, s', hs', hI', hj', hg', safe'⟩ := safe.reachesAv hr' hsI hj hg
    exact (safe'.unfold.2.2 s' hs' g v hI' hj' hg').1 a' κ' rfl hn'
  intro B x w' hex
  obtain ⟨B₁, x₁, w₁, hav, heq⟩ := exit_avoiding hm hex ha (D ∪ (supp g ∪ (sQ ∪ sI)))
  obtain ⟨h', s', hs', hI', hj', hg', hq⟩ :=
    Safe.exitsAv (hav.mono Finset.subset_union_left) safe hsI hj hg
  refine ⟨B₁, x₁, hs', w₁, heq,
    hav.disjoint.mono_right (Finset.subset_union_left.trans Finset.subset_union_right),
    ⟨sQ ∪ sI, ?_, hav.disjoint.mono_right (Finset.subset_union_right.trans Finset.subset_union_right)⟩,
    hg', h', s', hq, hI', hj'⟩
  rw [Finset.coe_union]
  exact supports_starPost hQ hI

end Renaming

variable {V Sorts L : Type} [DecidableEq L] [Nominal A V] {El : Sorts → Type}
  [∀ i, Nominal A (El i)]

omit [DecidableEq A] [Infinite A] in
theorem determinesReply_of_inhabited {Y W : Type} [Nominal A Y] [NomSepAlg A W]
    {f : Fam A Y W} {e : Y} (one : ∀ a p, p ∈ f.sat a → a = e)
    (inh : (f.sat e).Nonempty) : determinesReply f e := by
  obtain ⟨p, hp⟩ := inh
  intro π hf
  have h : π • p ∈ (π • f).sat (π • e) := Fam.mem_smul_sat.2 hp
  rw [hf] at h
  exact one _ _ h

section Locks

variable (I : L → HInv A V) (l : L → A) (s : L → Sorts) (e : ∀ i, El (s i))
  (inj : Function.Injective fun i =>
    (⟨s i, viewLock (I i) (l i) (s i) (e i)⟩ : Σ t, Fam A (El t) (WStore A V)))
  {K : Finset A}

private abbrev acq (i : L) : (raLockSig A V El).Act :=
  ⟨.inr (s i), viewLock (I i) (l i) (s i) (e i)⟩

private abbrev rel (i : L) : (raLockSig A V El).Act :=
  ⟨.inl (.inr (.exhale (s i))), viewLock (I i) (l i) (s i) (e i)⟩

omit [DecidableEq L] in
private theorem fixed_or_other (π : FinPerm A) (hf : FreshOn K π)
    (a : (raLockSig A V El).Act) (ha : staticFamilies K a) (ha' : staticFamilies K (π • a)) :
    π • a = a ∨ (∀ i, a.kind ≠ (acq I l s e i).kind ∧ a.kind ≠ (rel I l s e i).kind) := by
  obtain ⟨k, f⟩ := a
  rcases k with (k | k) | t
  · exact .inr (fun i => ⟨(by intro he; cases he), (by intro he; cases he)⟩)
  · cases k
    case exhale t =>
      change Fam A (El t) (WStore A V) at f
      have h : π • f = f := hf.fix ha ha'
      left
      change ActSig.Act.mk (S := raLockSig A V El) (.inl (.inr (.exhale t))) (π • f) = _
      rw [h]
    all_goals exact .inr (fun i => ⟨(by intro he; cases he), (by intro he; cases he)⟩)
  · change Fam A (El t) (WStore A V) at f
    have h : π • f = f := hf.fix ha ha'
    left
    change ActSig.Act.mk (S := raLockSig A V El) (.inr t) (π • f) = _
    rw [h]

private theorem maps_locks
    (he : ∀ i, determinesReply (viewLock (I i) (l i) (s i) (e i)) (e i)) :
    MapsOn (lockMachine (raLocks I l s e inj)) K (staticFamilies K) := by
  let ℒ := raLocks I l s e inj
  rintro π hf a ⟨w, F⟩ ha ha'
  have hc := fixed_or_other I l s e π hf a ha ha'
  have hop : ℒ.op (π • a) = ℒ.op a := by
    rcases hc with h | h
    · rw [h]
    · have other (b : (raLockSig A V El).Act) (hb : b.kind = a.kind) : ℒ.op b = none :=
        famOp_none.2 ⟨fun i eq => (h i).1 (hb.symm.trans (congrArg ActSig.Act.kind eq)),
          fun i eq => (h i).2 (hb.symm.trans (congrArg ActSig.Act.kind eq))⟩
      exact (other (π • a) rfl).trans (other a rfl).symm
  have hok (b : (raLockSig A V El).Ret a.kind) (hb : ℒ.ok a b) : ℒ.ok (π • a) (π • b) := by
    constructor
    · intro i hi
      change π • a = acq I l s e i at hi
      have haeq : a = acq I l s e i := by
        rcases hc with h | h
        · exact h.symm.trans hi
        · have heq := congrArg ActSig.Act.kind hi
          exact ((h i).1 heq).elim
      subst a
      obtain ⟨b', hb', heq⟩ := hb.1 i rfl
      obtain rfl := eq_of_heq hb'
      have hfix : π • viewLock (I i) (l i) (s i) (e i) = viewLock (I i) (l i) (s i) (e i) :=
        eq_of_heq (ActSig.Act.mk.inj hi).2
      refine ⟨π • b, HEq.rfl, ?_⟩
      change (b : El (s i)) = e i at heq
      change π • (b : El (s i)) = e i
      rw [heq]
      exact he i π hfix
    · intro i hi
      change π • a = rel I l s e i at hi
      have haeq : a = rel I l s e i := by
        rcases hc with h | h
        · exact h.symm.trans hi
        · have heq := congrArg ActSig.Act.kind hi
          exact ((h i).2 heq).elim
      subst a
      obtain ⟨b', hb', heq⟩ := hb.2 i rfl
      obtain rfl := eq_of_heq hb'
      have hfix : π • viewLock (I i) (l i) (s i) (e i) = viewLock (I i) (l i) (s i) (e i) :=
        eq_of_heq (ActSig.Act.mk.inj hi).2
      refine ⟨π • b, HEq.rfl, ?_⟩
      change (b : El (s i)) = e i at heq
      change π • (b : El (s i)) = e i
      rw [heq]
      exact he i π hfix
  change (lockStep ℒ a (w, F) (ℒ.op a) = none →
    lockStep ℒ (π • a) (π • w, F) (ℒ.op (π • a)) = none) ∧
    ∀ O o, lockStep ℒ a (w, F) (ℒ.op a) = some O → o ∈ O →
      ∃ O', lockStep ℒ (π • a) (π • w, F) (ℒ.op (π • a)) = some O' ∧ π • o ∈ O'
  rw [hop]
  cases ℒ.op a with
  | none =>
    simp only [lockStep]
    rw [raLockM_equivariant π a w]
    cases (raLockM A V El).step a w with
    | none => simp only [Option.map_none, reduceCtorEq, false_implies, implies_true, and_self]
    | some O =>
      refine ⟨fun hn => (Option.some_ne_none _ hn).elim, fun _ o hs hm => ?_⟩
      obtain rfl := Option.some.inj hs
      obtain ⟨B, b, w', hb, rfl⟩ := hm
      exact ⟨_, rfl, B.map π.toEmbedding, π • b, π • w', ⟨_, hb, rfl⟩, rfl⟩
  | some op =>
    cases op with
    | acq i =>
      refine ⟨fun hn => (Option.some_ne_none _ hn).elim, fun _ o hs hm => ?_⟩
      obtain rfl := Option.some.inj hs
      obtain ⟨b, F', hF, hi, hb, rfl⟩ := hm
      exact ⟨_, rfl, π • b, F', hF, hi, hok b hb, by rw [Res.smul_mk, Finset.map_empty]; rfl⟩
    | rel i =>
      refine ⟨fun hn => (Option.some_ne_none _ hn).elim, fun _ o hs hm => ?_⟩
      obtain rfl := Option.some.inj hs
      obtain ⟨b, F', hF, hb, rfl⟩ := hm
      exact ⟨_, rfl, π • b, F', hF, hok b hb, by rw [Res.smul_mk, Finset.map_empty]; rfl⟩

theorem supports_raLockInv
    (hk : ∀ i, supp (viewLock (I i) (l i) (s i) (e i)) ⊆ K)
    (he : ∀ i, determinesReply (viewLock (I i) (l i) (s i) (e i)) (e i)) :
    Supports (↑K : Set A) (LockInv (raLocks I l s e inj)) := by
  refine supports_set fun π hf _ ⟨F, ρ, γ, hF, hρ, hj⟩ =>
    ⟨F, π • ρ, π • γ, hF, ?_, NomSepAlg.join_smul π hj⟩
  have fix (i : L) : π • viewLock (I i) (l i) (s i) (e i) = viewLock (I i) (l i) (s i) (e i) :=
    smul_eq_of_fixes_supp fun a ha => hf a (hk i ha)
  clear hF hj
  induction hρ with
  | nil => rw [NomSepAlg.smul_emp]; exact .nil
  | @cons _ i _ _ _ hi hr _ hj ih =>
    exact .cons hi (Fam.smul_mem_sat (fix i) (he i π (fix i)) hr) ih (NomSepAlg.join_smul π hj)

theorem raLocks_triple
    (hk : ∀ i, supp (viewLock (I i) (l i) (s i) (e i)) ⊆ K)
    (he : ∀ i, determinesReply (viewLock (I i) (l i) (s i) (e i)) (e i))
    {c : Tree (raLockSig A V El).R X} {P : Set (WStore A V)} {Q : Set (X × WStore A V)}
    (t : (raLockM A V El).Thread (TAct El (raW A V)) c P Q)
    (hc : Acts (staticFamilies K) c) :
    (lockMachine (raLocks I l s e inj)).Triple c
      (star (up L P) (LockInv (raLocks I l s e inj)))
      (starPost (upPost L Q) (LockInv (raLocks I l s e inj))) := by
  obtain ⟨d, hd⟩ := t.sup
  obtain ⟨q, hq⟩ := t.supQ
  refine triple_on (maps_locks I l s e inj he) (supports_raLockInv I l s e inj hk he)
    (supports_upPost hq) hc ?_
  rintro ⟨h, F⟩ ⟨hp, hF⟩
  change F = Free.none at hF
  subst F
  exact ⟨d ∪ q, raLock_safe I l s e inj t.acts t.triple hq
    (supports_mono Finset.subset_union_left hd) Finset.subset_union_right hp⟩

theorem raLocks_par {Y : Type} [Nominal A Y]
    (hk : ∀ i, supp (viewLock (I i) (l i) (s i) (e i)) ⊆ K)
    (he : ∀ i, determinesReply (viewLock (I i) (l i) (s i) (e i)) (e i))
    {c₁ : Tree (raLockSig A V El).R X} {c₂ : Tree (raLockSig A V El).R Y}
    {P₁ P₂ : Set (WStore A V)} {Q₁ : Set (X × WStore A V)} {Q₂ : Set (Y × WStore A V)}
    (t₁ : (raLockM A V El).Thread (TAct El (raW A V)) c₁ P₁ Q₁)
    (t₂ : (raLockM A V El).Thread (TAct El (raW A V)) c₂ P₂ Q₂)
    (hc₁ : Acts (staticFamilies K) c₁) (hc₂ : Acts (staticFamilies K) c₂) :
    (lockMachine (raLocks I l s e inj)).Triple ((raLockSched I l s e inj).inter c₁ c₂)
      (star (up L (star P₁ P₂)) (LockInv (raLocks I l s e inj)))
      (starPost (upPost L (parPost A Q₁ Q₂)) (LockInv (raLocks I l s e inj))) := by
  obtain ⟨d₁, hd₁⟩ := t₁.sup
  obtain ⟨d₂, hd₂⟩ := t₂.sup
  obtain ⟨q₁, hq₁⟩ := t₁.supQ
  obtain ⟨q₂, hq₂⟩ := t₂.supQ
  have hQ : Supports (↑(q₁ ∪ q₂) : Set A) (upPost L (parPost A Q₁ Q₂)) := by
    rw [Finset.coe_union]
    exact supports_upPost (supports_parPost hq₁ hq₂)
  refine triple_on (maps_locks I l s e inj he) (supports_raLockInv I l s e inj hk he) hQ
    (Acts.inter (raLockSched I l s e inj) trivial hc₁ hc₂) ?_
  rintro ⟨k, F⟩ ⟨⟨h₁, h₂, hp₁, hp₂, hj⟩, hF⟩
  change F = Free.none at hF
  subst F
  refine ⟨d₁ ∪ d₂ ∪ (q₁ ∪ q₂), Safe.conseq
    (raLock_safe_par I l s e inj t₁.acts t₂.acts t₁.triple t₂.triple hq₁ hq₂
      (supports_mono ?_ hd₁) (supports_mono ?_ hd₂) ?_ ?_ hp₁ hp₂ hj)
    fun _ => parPost_upPost⟩
  · exact Finset.subset_union_left.trans Finset.subset_union_left
  · exact Finset.subset_union_right.trans Finset.subset_union_left
  · exact Finset.subset_union_left.trans Finset.subset_union_right
  · exact Finset.subset_union_right.trans Finset.subset_union_right

end Locks
end Silmaril.Proofs.SSA.RARawTriples
