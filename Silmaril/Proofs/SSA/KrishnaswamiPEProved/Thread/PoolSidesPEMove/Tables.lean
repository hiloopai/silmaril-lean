module

public import Silmaril.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEMove.Defs
public import Silmaril.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEInv.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSidesPEMove.lean
   Revision 2d0080c609ab86c94ceec0991a2a93b69b488fdf. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V2d0080c6.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.Vc314fd3e.SC.Pool
open _root_.SSA.Veacde6ef.SC.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {own : W → Finset 𝔸}

namespace PEMove

theorem proof_rel_ins
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
    {β : Type u} {m m' n n' : FMap 𝔸 β} {y : 𝔸} {v : β}
    (hR : ∀ x, Rel (m.val x) (m'.val x) (n.val x) (n'.val x)) (hm' : m' = m.insert y v)
    (hne : m.val y ≠ some v) : n.val y = m.val y ∧ n' = n.insert y v := by
  subst hm'
  have hy := hR y
  rw [FMap.val_insert_self] at hy
  have h1 : n.val y = m.val y ∧ n'.val y = some v := by
    rcases hy with h | ⟨h, -⟩
    · exact h
    · exact absurd h hne
  refine ⟨h1.1, FMap.ext_val (funext fun x => ?_)⟩
  by_cases hx : x = y
  · subst hx
    rw [FMap.val_insert_self]
    exact h1.2
  · rw [FMap.val_insert_of_ne _ hx]
    have := hR x
    rw [FMap.val_insert_of_ne _ hx] at this
    rcases this with ⟨h, h'⟩ | ⟨-, h⟩
    · rw [h, h']
    · exact h.symm

theorem proof_rel_del
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
    {β : Type u} {m m' n n' : FMap 𝔸 β} {y : 𝔸}
    (hR : ∀ x, Rel (m.val x) (m'.val x) (n.val x) (n'.val x)) (hm' : m' = m.erase y)
    (hne : m.val y ≠ none) : n.val y = m.val y ∧ n' = n.erase y := by
  subst hm'
  have hy := hR y
  rw [FMap.val_erase_self] at hy
  have h1 : n.val y = m.val y ∧ n'.val y = none := by
    rcases hy with h | ⟨h, -⟩
    · exact h
    · exact absurd h hne
  refine ⟨h1.1, FMap.ext_val (funext fun x => ?_)⟩
  by_cases hx : x = y
  · subst hx
    rw [FMap.val_erase_self]
    exact h1.2
  · rw [FMap.val_erase_of_ne _ hx]
    have := hR x
    rw [FMap.val_erase_of_ne _ hx] at this
    rcases this with ⟨h, h'⟩ | ⟨-, h⟩
    · rw [h, h']
    · exact h.symm

theorem proof_rel_same
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
    {β : Type u} {m m' n n' : FMap 𝔸 β}
    (hR : ∀ x, Rel (m.val x) (m'.val x) (n.val x) (n'.val x)) (hm' : m' = m) : n' = n := by
  subst hm'
  refine FMap.ext_val (funext fun x => ?_)
  rcases hR x with ⟨h, h'⟩ | ⟨-, h⟩
  · rw [h, h']
  · exact h.symm

theorem proof_tbl_ext
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
    [Nominal 𝔸 Fml]
    {A B : Tbl 𝔸 W Fml} (h1 : A.lk = B.lk) (h2 : A.th = B.th) : A = B := by
  cases A
  cases B
  cases h1
  cases h2
  rfl

theorem proof_tact_tr {T T' T₂ T₂' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p')
    (hL : ∀ x, Rel (T.lk.val x) (T'.lk.val x) (T₂.lk.val x) (T₂'.lk.val x))
    (hT : ∀ x, Rel (T.th.val x) (T'.th.val x) (T₂.th.val x) (T₂'.th.val x)) :
    TAct sem T₂ p l T₂' p' := by
  cases h with
  | fork a Q hn hj =>
    obtain ⟨h1, h2⟩ := proof_rel_ins (m := T.th) hT rfl (by rw [hn]; simp)
    rw [proof_tbl_ext (B := T₂.thIns a _) (proof_rel_same (m := T.lk) hL rfl) h2]
    exact TAct.fork a Q (h1.trans hn) hj
  | stop a Q pq ht hq hj =>
    obtain ⟨h1, h2⟩ := proof_rel_ins (m := T.th) hT rfl (by rw [ht]; simp)
    rw [proof_tbl_ext (B := T₂.thIns a _) (proof_rel_same (m := T.lk) hL rfl) h2]
    exact TAct.stop a Q pq (h1.trans ht) hq hj
  | join a Q pq hj ht hj' =>
    obtain ⟨h1, h2⟩ := proof_rel_del (m := T.th) hT rfl (by rw [ht]; simp)
    rw [proof_tbl_ext (B := T₂.thDel a) (proof_rel_same (m := T.lk) hL rfl) h2]
    exact TAct.join a Q pq hj (h1.trans ht) hj'
  | detach a Q e hj hemp ht he =>
    obtain ⟨h1, h2⟩ := proof_rel_del (m := T.th) hT rfl (by rw [ht]; simp)
    rw [proof_tbl_ext (B := T₂.thDel a) (proof_rel_same (m := T.lk) hL rfl) h2]
    exact TAct.detach a Q e hj hemp (h1.trans ht) he
  | newlock ℓ R pR hP hn hR hj hj' =>
    obtain ⟨h1, h2⟩ := proof_rel_ins (m := T.lk) hL rfl (by rw [hn]; simp)
    rw [proof_tbl_ext (B := T₂.lkIns ℓ _) h2 (proof_rel_same (m := T.th) hT rfl)]
    exact TAct.newlock ℓ R pR hP (h1.trans hn) hR hj hj'
  | acquire ℓ cl r hh hj ht hj₁ hj' =>
    obtain ⟨h1, h2⟩ := proof_rel_ins (m := T.lk) hL rfl (by rw [ht]; simp)
    rw [proof_tbl_ext (B := T₂.lkIns ℓ _) h2 (proof_rel_same (m := T.th) hT rfl)]
    exact TAct.acquire ℓ cl r hh hj (h1.trans ht) hj₁ hj'
  | release ℓ cl pR hh hj ht hR hj₁ hj' =>
    obtain ⟨h1, h2⟩ := proof_rel_ins (m := T.lk) hL rfl (by rw [ht]; simp)
    rw [proof_tbl_ext (B := T₂.lkIns ℓ _) h2 (proof_rel_same (m := T.th) hT rfl)]
    exact TAct.release ℓ cl pR hh hj (h1.trans ht) hR hj₁ hj'
  | destroy ℓ R r hj ht hj' =>
    obtain ⟨h1, h2⟩ := proof_rel_del (m := T.lk) hL rfl (by rw [ht]; simp)
    rw [proof_tbl_ext (B := T₂.lkDel ℓ) h2 (proof_rel_same (m := T.th) hT rfl)]
    exact TAct.destroy ℓ R r hj (h1.trans ht) hj'

theorem proof_eact_tr {T T' T₂ T₂' : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : EAct sem T g l T' g')
    (hL : ∀ x, Rel (T.lk.val x) (T'.lk.val x) (T₂.lk.val x) (T₂'.lk.val x))
    (hT : ∀ x, Rel (T.th.val x) (T'.th.val x) (T₂.th.val x) (T₂'.th.val x))
    (hn : ∀ a, T.th.val a = none → T₂.th.val a = none) :
    EAct sem T₂ g l T₂' g' := by
  cases h with
  | fork a Q hact hj => exact .fork a Q (proof_tact_tr hact hL hT) hj
  | stop a Q pq hj ht hact =>
    have h1 : T₂.th.val a = T.th.val a := by
      cases hact with
      | stop _ _ _ ht' _ _ => exact (proof_rel_ins (m := T.th) hT rfl (by rw [ht']; simp)).1
    exact .stop a Q pq hj (h1.trans ht) (proof_tact_tr hact hL hT)
  | gone a Q pq hj ht hq =>
    rw [proof_tbl_ext (B := T₂) (proof_rel_same (m := T.lk) hL rfl) (proof_rel_same (m := T.th) hT rfl)]
    exact .gone a Q pq hj (hn a ht) hq
  | node hl hact => exact .node hl (proof_tact_tr hact hL hT)

theorem proof_rel_mix
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
    {β : Type u} [MulAction (FinPerm 𝔸) β] {π : FinPerm 𝔸} {P P₁ : Finset 𝔸}
    {m m₁ : FMap 𝔸 β} (hP : ∀ a, a ∈ P₁ ↔ a ∈ P ∧ m₁.val a = m.val a)
    (hfix : ∀ a ∈ P, π a = a)
    (hent : ∀ a ∈ P, m₁.val a ≠ m.val a → (m.val a).map (fun b => π • b) = m.val a) (x : 𝔸) :
    Rel ((π • m).val x) ((π • m₁).val x) ((mixMap P π m).val x) ((mixMap P₁ π m₁).val x) := by
  rw [mixMap_val, mixMap_val]
  by_cases hx : x ∈ P
  · have hinv : π⁻¹ x = x := by
      conv_lhs => rw [← hfix x hx]
      exact FinPerm.inv_apply_self π x
    simp only [hx, ↓reduceIte, FMap.smul_val, hinv]
    by_cases hc : m₁.val x = m.val x
    · have hx₁ : x ∈ P₁ := (hP x).2 ⟨hx, hc⟩
      simp only [hx₁, ↓reduceIte, hc]
      exact Or.inr ⟨rfl, rfl⟩
    · have hx₁ : x ∉ P₁ := fun h => hc ((hP x).1 h).2
      simp only [hx₁, ↓reduceIte]
      exact Or.inl ⟨(hent x hx hc).symm, rfl⟩
  · have hy : π⁻¹ x ∉ P := fun h => by
      have e := hfix _ h
      rw [FinPerm.apply_inv_self] at e
      rw [← e] at h
      exact hx h
    have hx₁ : x ∉ P₁ := fun h => hx ((hP x).1 h).1
    have hy₁ : π⁻¹ x ∉ P₁ := fun h => hy ((hP _).1 h).1
    simp only [hx, hy, hx₁, hy₁, ↓reduceIte]
    exact Or.inl ⟨rfl, rfl⟩

theorem proof_mix_none
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
    {β : Type u} [MulAction (FinPerm 𝔸) β] {π : FinPerm 𝔸} {P : Finset 𝔸}
    {m : FMap 𝔸 β} (hfix : ∀ a ∈ P, π a = a) (x : 𝔸) (hx : (π • m).val x = none) :
    (mixMap P π m).val x = none := by
  rw [mixMap_val]
  by_cases hxP : x ∈ P
  · have hinv : π⁻¹ x = x := by
      conv_lhs => rw [← hfix x hxP]
      exact FinPerm.inv_apply_self π x
    simp only [hxP, ↓reduceIte]
    rw [FMap.smul_val, hinv, Option.map_eq_none_iff] at hx
    exact hx
  · simp only [hxP, ↓reduceIte]
    split_ifs
    · rfl
    · exact hx

theorem proof_ne_insert
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
    {β : Type u} {m : FMap 𝔸 β} {a y : 𝔸} {v : β}
    (h : m.val y ≠ (m.insert a v).val y) : y = a := by
  by_contra hy
  exact h (FMap.val_insert_of_ne _ hy _).symm

theorem proof_ne_erase
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
    {β : Type u} {m : FMap 𝔸 β} {a y : 𝔸}
    (h : m.val y ≠ (m.erase a).val y) : y = a := by
  by_contra hy
  exact h (FMap.val_erase_of_ne _ hy).symm

theorem proof_eact_touch {T T' : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : EAct sem T g l T' g') :
    (∀ y, T.lk.val y ≠ T'.lk.val y →
      (T.lk.val y = none ∧ y ∈ l.made) ∨ (T.lk.val y ≠ none ∧ ∃ c, g.2.2.1.val y = some c)) ∧
    (∀ y, T.th.val y ≠ T'.th.val y → (T.th.val y = none ∧ y ∈ l.made) ∨
      (T.th.val y ≠ none ∧ ((∃ Q, g.2.1.val y = some Q) ∨ ∃ Q, g.2.2.2.val y = some Q))) := by
  cases h with
  | fork a Q hact hj =>
    cases hact with
    | fork _ _ hn _ =>
      refine ⟨fun y hy => absurd rfl hy, fun y hy => ?_⟩
      obtain rfl := proof_ne_insert hy
      exact Or.inl ⟨hn, Finset.mem_singleton_self _⟩
  | stop a Q pq hj ht hact =>
    cases hact with
    | stop _ _ _ _ _ _ =>
      refine ⟨fun y hy => absurd rfl hy, fun y hy => ?_⟩
      obtain rfl := proof_ne_insert hy
      exact Or.inr ⟨by rw [ht]; simp, Or.inr ⟨_, runTok_sub ⟨_, hj⟩⟩⟩
  | gone a Q pq hj ht hq => exact ⟨fun y hy => absurd rfl hy, fun y hy => absurd rfl hy⟩
  | node hl hact =>
    cases hact with
    | fork _ _ _ _ => exact hl.elim
    | stop _ _ _ _ _ _ => exact hl.elim
    | join a Q pq hj ht hj' =>
      refine ⟨fun y hy => absurd rfl hy, fun y hy => ?_⟩
      obtain rfl := proof_ne_erase hy
      exact Or.inr ⟨by rw [ht]; simp, Or.inl ⟨_, hdl_sub ⟨_, hj⟩⟩⟩
    | detach a Q e hj hemp ht he =>
      refine ⟨fun y hy => absurd rfl hy, fun y hy => ?_⟩
      obtain rfl := proof_ne_erase hy
      exact Or.inr ⟨by rw [ht]; simp, Or.inl ⟨_, hdl_sub ⟨_, hj⟩⟩⟩
    | newlock ℓ R pR hP hn hR hj hj' =>
      refine ⟨fun y hy => ?_, fun y hy => absurd rfl hy⟩
      obtain rfl := proof_ne_insert hy
      exact Or.inl ⟨hn, Finset.mem_singleton_self _⟩
    | acquire ℓ cl r hh hj ht hj₁ hj' =>
      refine ⟨fun y hy => ?_, fun y hy => absurd rfl hy⟩
      obtain rfl := proof_ne_insert hy
      obtain ⟨cz, e, -⟩ := cell_sub ⟨_, hj⟩
      exact Or.inr ⟨by rw [ht]; simp, cz, e⟩
    | release ℓ cl pR hh hj ht hR hj₁ hj' =>
      refine ⟨fun y hy => ?_, fun y hy => absurd rfl hy⟩
      obtain rfl := proof_ne_insert hy
      obtain ⟨cz, e, -⟩ := cell_sub ⟨_, hj⟩
      exact Or.inr ⟨by rw [ht]; simp, cz, e⟩
    | destroy ℓ R r hj ht hj' =>
      refine ⟨fun y hy => ?_, fun y hy => absurd rfl hy⟩
      obtain rfl := proof_ne_erase hy
      obtain ⟨cz, e, -⟩ := cell_sub ⟨_, hj⟩
      exact Or.inr ⟨by rw [ht]; simp, cz, e⟩

theorem proof_chg_ins
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
    {β : Type u} {m : FMap 𝔸 β} {y : 𝔸} {v : β} (h : m.val y ≠ some v) :
    m.val y ≠ (m.insert y v).val y := by
  rw [FMap.val_insert_self]
  exact h

theorem proof_chg_del
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
    {β : Type u} {m : FMap 𝔸 β} {y : 𝔸} (h : m.val y ≠ none) :
    m.val y ≠ (m.erase y).val y := by
  rw [FMap.val_erase_self]
  exact h

theorem proof_new_ins {β : Type u} {m : FMap 𝔸 β} {a y : 𝔸} {v e : β}
    (h : m.val y ≠ (m.insert a v).val y) (he : (m.insert a v).val y = some e) : e = v := by
  obtain rfl := proof_ne_insert h
  rw [FMap.val_insert_self] at he
  exact (Option.some.inj he).symm

theorem proof_new_del {β : Type u} {m : FMap 𝔸 β} {a y : 𝔸} {e : β}
    (h : m.val y ≠ (m.erase a).val y) (he : (m.erase a).val y = some e) : False := by
  obtain rfl := proof_ne_erase h
  rw [FMap.val_erase_self] at he
  cases he

end PEMove

end SSA.V2d0080c6.SC.Pool
