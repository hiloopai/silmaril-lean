module

public import Silmaril.SSA.Krishnaswami.Ghost.Comm.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ghost/Comm.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

section Sets

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {A W : Type*} [Nominal 𝔸 A] [NomSepAlg 𝔸 W]

theorem proof_newSet_mk {w w' : W} {B : Finset 𝔸} {x : 𝔸} (h : Res.mk B (x, w') ∈ newSet w)
    (hB : B ⊆ supp (x, w')) (hBw : Disjoint B (supp w)) : w' = w ∧ B = {x} ∧ x ∉ supp w := by
  obtain ⟨l₀, hl₀, heq⟩ := h
  obtain ⟨π, hπ, hfix, -, hiff⟩ := Res.exists_perm_of_mk_eq heq (supp w) hBw
    (Finset.disjoint_singleton_left.2 hl₀)
  have e1 : π • x = l₀ := congrArg Prod.fst hπ
  have e2 : π • w' = w := congrArg Prod.snd hπ
  have hw : π • w = w := smul_eq_of_fixes_supp hfix
  have hww : w' = w := by
    have : π • w' = π • w := by rw [e2, hw]
    exact MulAction.injective π this
  subst hww
  have hl : x ∈ supp (𝔸 := 𝔸) ((x, w') : 𝔸 × W) := by
    rw [supp_prod, supp_name]
    simp
  have hxB : x ∈ B := (hiff x hl).2 (by rw [Finset.mem_singleton]; exact e1)
  refine ⟨rfl, ?_, fun hx => Finset.disjoint_left.1 hBw hxB hx⟩
  ext a
  rw [Finset.mem_singleton]
  constructor
  · intro ha
    have h1 := hB ha
    rw [supp_prod, supp_name, Finset.mem_union, Finset.mem_singleton] at h1
    exact h1.resolve_right (Finset.disjoint_left.1 hBw ha)
  · rintro rfl
    exact hxB

theorem proof_inhaleSet_mk (hW1 : NomSepAlg.W1 𝔸 W) {𝓟 : Fam 𝔸 A W} {w w' : W} {B : Finset 𝔸}
    {x : A} (h : Res.mk B (x, w') ∈ inhaleSet 𝓟 w) (hB : B ⊆ supp (x, w'))
    (hBd : Disjoint B (supp w ∪ supp 𝓟)) :
    ∃ p, p ∈ 𝓟.sat x ∧ Join w p w' ∧ B = supp (𝔸 := 𝔸) (x, p) \ supp 𝓟 := by
  obtain ⟨a, p₀, wp, hp, hj, hd, heq⟩ := h
  have hN : Disjoint (supp (𝔸 := 𝔸) (a, p₀) \ supp 𝓟) (supp w ∪ supp 𝓟) :=
    Finset.disjoint_union_right.2 ⟨hd, Finset.sdiff_disjoint⟩
  obtain ⟨π, hπ, hfix, -, hiff⟩ := Res.exists_perm_of_mk_eq heq (supp w ∪ supp 𝓟) hBd hN
  have e1 : π • x = a := congrArg Prod.fst hπ
  have e2 : π • w' = wp := congrArg Prod.snd hπ
  have hfixi : ∀ c ∈ supp (𝔸 := 𝔸) w ∪ supp 𝓟, π⁻¹ c = c := fun c hc => by
    have := hfix c hc
    conv_lhs => rw [← this]
    simp
  have hx : π⁻¹ • a = x := by rw [← e1, inv_smul_smul]
  have hw' : π⁻¹ • wp = w' := by rw [← e2, inv_smul_smul]
  have hw : π⁻¹ • w = w := smul_eq_of_fixes_supp fun c hc => hfixi c (by simp [hc])
  have hpm : π⁻¹ • p₀ ∈ 𝓟.sat x := by
    have := Fam.smul_mem (𝓟 := 𝓟) (π := π⁻¹) (fun c hc => hfixi c (by simp [hc])) hp
    rwa [hx] at this
  have hjm : Join w (π⁻¹ • p₀) w' := by
    have := NomSepAlg.join_smul π⁻¹ hj
    rwa [hw, hw'] at this
  refine ⟨π⁻¹ • p₀, hpm, hjm, ?_⟩
  have hsm : ∀ c, c ∈ supp (𝔸 := 𝔸) (x, π⁻¹ • p₀) ↔ π c ∈ supp (𝔸 := 𝔸) (a, p₀) := fun c => by
    have e : (x, π⁻¹ • p₀) = π⁻¹ • (a, p₀) := by rw [← hx]; rfl
    rw [e, mem_supp_smul, inv_inv]
  have hsub : supp (𝔸 := 𝔸) (x, π⁻¹ • p₀) ⊆ supp (x, w') := by
    rw [supp_prod, supp_prod, hW1 _ _ _ hjm]
    intro c
    simp only [Finset.mem_union]
    tauto
  ext c
  rw [Finset.mem_sdiff]
  constructor
  · intro hc
    have h1 := (hiff c (hB hc)).1 hc
    rw [Finset.mem_sdiff] at h1
    exact ⟨(hsm c).2 h1.1, fun h => Finset.disjoint_left.1 hBd hc (by simp [h])⟩
  · rintro ⟨hc1, hc2⟩
    refine (hiff c (hsub hc1)).2 ?_
    rw [Finset.mem_sdiff]
    refine ⟨(hsm c).1 hc1, fun h => hc2 ?_⟩
    have := hfixi (π c) (by simp [h])
    rw [FinPerm.inv_apply_self] at this
    rw [this]
    exact h

theorem proof_exhaleSet_mk (hW1 : NomSepAlg.W1 𝔸 W) {𝓟 : Fam 𝔸 A W} (hd : 𝓟.Determinate) {w w' : W}
    {B : Finset 𝔸} {x : A} (h : Res.mk B (x, w') ∈ exhaleSet 𝓟 w) (hB : B ⊆ supp (x, w')) :
    ∃ p, p ∈ 𝓟.sat x ∧ Join w' p w ∧ B = ∅ := by
  have h0 := h
  obtain ⟨a, w₀, p, hj, hp, -⟩ := h
  rw [exhaleSet_eq hd hj hp hW1] at h0
  obtain ⟨heq, hdis⟩ := Res.eq_of_mk_eq_mk_empty (Set.mem_singleton_iff.1 h0)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  refine ⟨p, hp, hj, Finset.eq_empty_of_forall_notMem fun c hc => ?_⟩
  exact Finset.disjoint_left.1 hdis hc (hB hc)

theorem proof_inhaleSet_comm {A' : Type*} [Nominal 𝔸 A'] (hW1 : NomSepAlg.W1 𝔸 W) {𝓟 : Fam 𝔸 A W}
    {𝓠 : Fam 𝔸 A' W} {w w' w₂ : W} {B B' : Finset 𝔸} {x : A} {y : A'}
    (hx : Res.mk B (x, w') ∈ inhaleSet 𝓟 w) (hsub : B ⊆ supp (x, w'))
    (hBw : Disjoint B (supp w)) (hBP : Disjoint B (supp 𝓟)) (hBQ : Disjoint B (supp 𝓠))
    (hy : Res.mk B' (y, w₂) ∈ inhaleSet 𝓠 w') (hsub' : B' ⊆ supp (y, w₂))
    (hB'w' : Disjoint B' (supp w')) (hB'Q : Disjoint B' (supp 𝓠)) (hB'B : Disjoint B' B)
    (hB'w : Disjoint B' (supp w)) :
    ∃ wq, Res.mk B' (y, wq) ∈ inhaleSet 𝓠 w ∧ Res.mk B (x, w₂) ∈ inhaleSet 𝓟 wq ∧
      Disjoint B (supp y) ∧ B ⊆ supp (x, w₂) ∧ B' ⊆ supp (y, wq) := by
  obtain ⟨p, hp, hj, hBeq⟩ := proof_inhaleSet_mk hW1 hx hsub
    (Finset.disjoint_union_right.2 ⟨hBw, hBP⟩)
  obtain ⟨q, hq, hj', hB'eq⟩ := proof_inhaleSet_mk hW1 hy hsub'
    (Finset.disjoint_union_right.2 ⟨hB'w', hB'Q⟩)
  obtain ⟨pq, j1, j2⟩ := join_assoc hj hj'
  obtain ⟨wq, j3, j4⟩ := join_assoc' j2 (join_comm j1)
  -- a name of `B` is not a name of `(y, q)`
  have hBy : ∀ c ∈ B, c ∉ supp (𝔸 := 𝔸) (y, q) := fun c hc hcy => by
    have : c ∈ B' := by
      rw [hB'eq, Finset.mem_sdiff]
      exact ⟨hcy, fun h => Finset.disjoint_left.1 hBQ hc h⟩
    exact Finset.disjoint_left.1 hB'B this hc
  have m1 : Res.mk B' (y, wq) ∈ inhaleSet 𝓠 w := by
    refine ⟨y, q, wq, hq, j3, ?_, by rw [hB'eq]⟩
    rw [← hB'eq]
    exact hB'w
  have m2 : Res.mk B (x, w₂) ∈ inhaleSet 𝓟 wq := by
    refine ⟨x, p, w₂, hp, j4, ?_, by rw [hBeq]⟩
    rw [← hBeq, hW1 _ _ _ j3, Finset.disjoint_union_right]
    refine ⟨hBw, Finset.disjoint_left.2 fun c hc hcq => hBy c hc ?_⟩
    rw [supp_prod, Finset.mem_union]
    exact Or.inr hcq
  refine ⟨wq, m1, m2, ?_, ?_, ?_⟩
  · refine Finset.disjoint_left.2 fun c hc hcy => hBy c hc ?_
    rw [supp_prod, Finset.mem_union]
    exact Or.inl hcy
  · intro c hc
    have h1 : c ∈ supp (𝔸 := 𝔸) (x, p) := by
      rw [hBeq] at hc
      exact (Finset.mem_sdiff.1 hc).1
    rw [supp_prod, Finset.mem_union] at h1
    rw [supp_prod, hW1 _ _ _ j4, Finset.mem_union, Finset.mem_union]
    exact h1.imp_right Or.inr
  · intro c hc
    have h1 : c ∈ supp (𝔸 := 𝔸) (y, q) := by
      rw [hB'eq] at hc
      exact (Finset.mem_sdiff.1 hc).1
    rw [supp_prod, Finset.mem_union] at h1
    rw [supp_prod, hW1 _ _ _ j3, Finset.mem_union, Finset.mem_union]
    exact h1.imp_right Or.inr

theorem proof_exhaleSet_comm {A' : Type*} [Nominal 𝔸 A'] (hW1 : NomSepAlg.W1 𝔸 W) {𝓟 : Fam 𝔸 A W}
    {𝓠 : Fam 𝔸 A' W} (hdP : 𝓟.Determinate) (hdQ : 𝓠.Determinate) {w w' w₂ : W}
    {B B' : Finset 𝔸} {x : A} {y : A'} (hx : Res.mk B (x, w') ∈ exhaleSet 𝓟 w)
    (hsub : B ⊆ supp (x, w')) (hy : Res.mk B' (y, w₂) ∈ exhaleSet 𝓠 w')
    (hsub' : B' ⊆ supp (y, w₂)) :
    ∃ v, exhaleSet 𝓠 w = {Res.mk ∅ (y, v)} ∧ exhaleSet 𝓟 v = {Res.mk ∅ (x, w₂)} ∧ B = ∅ ∧
      B' = ∅ := by
  obtain ⟨p, hp, hj, rfl⟩ := proof_exhaleSet_mk hW1 hdP hx hsub
  obtain ⟨q, hq, hj', rfl⟩ := proof_exhaleSet_mk hW1 hdQ hy hsub'
  obtain ⟨qp, j1, j2⟩ := join_assoc hj' hj
  obtain ⟨v, j3, j4⟩ := join_assoc' j2 (join_comm j1)
  exact ⟨v, exhaleSet_eq hdQ j4 hq hW1, exhaleSet_eq hdP j3 hp hW1, rfl, rfl⟩

end Sets

section Machine

open Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}
  {Z : Type u} [Nominal 𝔸 Z]

-- The upstream signature includes this instance even though the action fixes the name.
omit [∀ k, Nominal 𝔸 (S₀.Ret k)] in
theorem proof_supp_newA [∀ k, Nominal 𝔸 (S₀.Ret k)] : supp (𝔸 := 𝔸) (newA 𝔸 S₀ El W) = ∅ :=
  Finset.subset_empty.1 (supp_subset fun _ _ => rfl)

theorem proof_exitsTo_new_comm (hM : (M₀.withGhost El).Equivariant) (hN : (M₀.withGhost El).NoInvent)
    (b : (ghostSig 𝔸 S₀ El W).Act) {f : 𝔸 → (ghostSig 𝔸 S₀ El W).R b → Z}
    (hf : ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y)) (w : W) (o : Res 𝔸 (Z × W)) :
    (M₀.withGhost El).ExitsTo (two (newA 𝔸 S₀ El W) b f) w o ↔
      (M₀.withGhost El).ExitsTo (two b (newA 𝔸 S₀ El W) fun y x => f x y) w o := by
  -- the names of an outcome of `b`
  have hinv : ∀ {w₁ w₂ : W} {Ob : Set (Res 𝔸 ((ghostSig 𝔸 S₀ El W).R b × W))} {B' : Finset 𝔸}
      {y : (ghostSig 𝔸 S₀ El W).R b} {x : 𝔸}, (M₀.withGhost El).step b w₁ = some Ob →
      Res.mk B' (y, w₂) ∈ Ob → x ∉ B' → x ∉ supp b → x ∉ supp w₁ →
      x ∉ supp (𝔸 := 𝔸) (y, w₂) := by
    intro w₁ w₂ Ob B' y x hb hy hxB hxb hxw hx
    have h1 : x ∈ supp (𝔸 := 𝔸) (Res.mk B' (y, w₂)) := by
      rw [Res.supp_mk, Finset.mem_sdiff]
      exact ⟨hx, hxB⟩
    have h2 := (hN b w₁ Ob hb _ hy) h1
    rw [Finset.mem_union] at h2
    tauto
  constructor
  · refine exitsTo_two_comm hM hN (a := newA 𝔸 S₀ El W) (b := b) (f := f) hf (supp b) ?_
    intro B (x : 𝔸) w' B' y w₂ Oa Ob ha hx hsub hd hb hy hsub' hd'
    have ha' : some (newSet (𝔸 := 𝔸) w) = some Oa := ha
    obtain rfl := Option.some.inj ha'
    simp only [Finset.disjoint_union_right] at hd hd'
    obtain ⟨hww, hBx, hxw⟩ := proof_newSet_mk (𝔸 := 𝔸) hx hsub hd.1.2
    subst hBx
    rw [hww] at hb
    have hxb : x ∉ supp b := Finset.disjoint_singleton_left.1 hd.1.1
    have hxB' : x ∉ B' := fun h =>
      Finset.disjoint_left.1 hd'.1.1.1.1.2 h (Finset.mem_singleton_self x)
    have hxy := hinv hb hy hxB' hxb hxw
    rw [supp_prod] at hxy
    have hxy1 : x ∉ supp (𝔸 := 𝔸) y := fun h => hxy (Finset.mem_union_left _ h)
    have hxy2 : x ∉ supp (𝔸 := 𝔸) w₂ := fun h => hxy (Finset.mem_union_right _ h)
    have m : Res.mk {x} (x, w₂) ∈ newSet (𝔸 := 𝔸) w₂ := ⟨x, hxy2, rfl⟩
    refine ⟨w₂, Ob, newSet w₂, hb, hy, rfl, m, ?_, Finset.disjoint_singleton_left.2 hxy1⟩
    rw [proof_supp_newA]
    exact Finset.disjoint_empty_right _
  · refine exitsTo_two_comm hM hN (a := b) (b := newA 𝔸 S₀ El W) (f := fun y x => f x y)
      (fun π y x => hf π x y) (supp b) ?_
    intro B y v B' (x : 𝔸) w₂ Ob Oa hb hy hsub hd ha hx hsub' hd'
    have ha' : some (newSet (𝔸 := 𝔸) v) = some Oa := ha
    obtain rfl := Option.some.inj ha'
    simp only [Finset.disjoint_union_right] at hd hd'
    obtain ⟨hww, hBx, hxv⟩ := proof_newSet_mk (𝔸 := 𝔸) hx hsub' hd'.1.2
    subst hBx
    subst hww
    have hxw : x ∉ supp w := Finset.disjoint_singleton_left.1 hd'.1.1.2
    have m : Res.mk {x} (x, w) ∈ newSet (𝔸 := 𝔸) w := ⟨x, hxw, rfl⟩
    refine ⟨w, newSet w, Ob, rfl, m, hb, hy,
      Finset.disjoint_singleton_left.2 (Finset.disjoint_singleton_left.1 hd'.1.1.1.1.1), ?_⟩
    have e : supp (𝔸 := 𝔸) x = {x} := supp_name x
    refine Finset.disjoint_left.2 fun c hc hcx => ?_
    have hcx' : c ∈ ({x} : Finset 𝔸) := e ▸ hcx
    rw [Finset.mem_singleton] at hcx'
    subst hcx'
    exact Finset.disjoint_left.1 hd'.1.1.1.1.2 (Finset.mem_singleton_self c) hc

theorem proof_exitsTo_inhale_comm (hW1 : NomSepAlg.W1 𝔸 W) (hM : (M₀.withGhost El).Equivariant)
    (hN : (M₀.withGhost El).NoInvent) {s t : Srt} (𝓟 : Fam 𝔸 (El s) W) (𝓠 : Fam 𝔸 (El t) W)
    {f : El s → El t → Z} (hf : ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y)) {w : W}
    {o : Res 𝔸 (Z × W)}
    (h : (M₀.withGhost El).ExitsTo (two (inhA S₀ s 𝓟) (inhA S₀ t 𝓠) f) w o) :
    (M₀.withGhost El).ExitsTo (two (inhA S₀ t 𝓠) (inhA S₀ s 𝓟) fun y x => f x y) w o := by
  refine exitsTo_two_comm hM hN (a := inhA S₀ s 𝓟) (b := inhA S₀ t 𝓠) (f := f) hf
    (supp 𝓟 ∪ supp 𝓠) ?_ h
  intro B (x : El s) w' B' (y : El t) w₂ Oa Ob ha hx hsub hd hb hy hsub' hd'
  have ha' : some (inhaleSet (A := El s) 𝓟 w) = some Oa := ha
  obtain rfl := Option.some.inj ha'
  have hb' : some (inhaleSet (A := El t) 𝓠 w') = some Ob := hb
  obtain rfl := Option.some.inj hb'
  simp only [Finset.disjoint_union_right] at hd hd'
  obtain ⟨wq, m1, m2, hBy, -, -⟩ := proof_inhaleSet_comm (A := El s) (A' := El t) hW1 hx hsub hd.1.2
    hd.1.1.1 hd.1.1.2 hy hsub' hd'.1.2 hd'.1.1.1.1.1.2 hd'.1.1.1.1.2 hd'.1.1.2
  refine ⟨wq, inhaleSet 𝓠 w, inhaleSet 𝓟 wq, rfl, m1, rfl, m2, ?_, hBy⟩
  have e : supp (𝔸 := 𝔸) (inhA S₀ s 𝓟) = supp 𝓟 := ActSig.supp_act _
  rw [e]
  exact hd'.1.1.1.1.1.1

theorem proof_exitsTo_exhale_comm (hW1 : NomSepAlg.W1 𝔸 W) (hM : (M₀.withGhost El).Equivariant)
    (hN : (M₀.withGhost El).NoInvent) {s t : Srt} {𝓟 : Fam 𝔸 (El s) W} {𝓠 : Fam 𝔸 (El t) W}
    (hdP : 𝓟.Determinate) (hdQ : 𝓠.Determinate)
    {f : El s → El t → Z} (hf : ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y)) {w : W}
    {o : Res 𝔸 (Z × W)}
    (h : (M₀.withGhost El).ExitsTo (two (exhA S₀ s 𝓟) (exhA S₀ t 𝓠) f) w o) :
    (M₀.withGhost El).ExitsTo (two (exhA S₀ t 𝓠) (exhA S₀ s 𝓟) fun y x => f x y) w o := by
  refine exitsTo_two_comm hM hN (a := exhA S₀ s 𝓟) (b := exhA S₀ t 𝓠) (f := f) hf ∅ ?_ h
  intro B (x : El s) w' B' (y : El t) w₂ Oa Ob ha hx hsub hd hb hy hsub' hd'
  have ha' : orFault (exhaleSet (A := El s) 𝓟 w) = some Oa := ha
  obtain rfl := orFault_eq_some ha'
  have hb' : orFault (exhaleSet (A := El t) 𝓠 w') = some Ob := hb
  obtain rfl := orFault_eq_some hb'
  obtain ⟨v, e1, e2, rfl, rfl⟩ :=
    proof_exhaleSet_comm (A := El s) (A' := El t) hW1 hdP hdQ hx hsub hy hsub'
  have s1 : (M₀.withGhost El).step (exhA S₀ t 𝓠) w = some {Res.mk ∅ (y, v)} := by
    show orFault (exhaleSet (A := El t) 𝓠 w) = _
    rw [e1, orFault_singleton]
    rfl
  have s2 : (M₀.withGhost El).step (exhA S₀ s 𝓟) v = some {Res.mk ∅ (x, w₂)} := by
    show orFault (exhaleSet (A := El s) 𝓟 v) = _
    rw [e2, orFault_singleton]
    rfl
  exact ⟨v, _, _, s1, rfl, s2, rfl, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _⟩

end Machine

end SSA
