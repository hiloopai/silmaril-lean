module

public import Silmaril.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEInv.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEStepA.Tables
import Silmaril.Proofs.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEStepA.Tokens

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSidesPEStepA.lean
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

namespace PEStep

variable {π : FinPerm 𝔸} {u u' : 𝔸}

theorem inv_of_fix {x : 𝔸} (h : π x = x) : π⁻¹ x = x :=
  proof_inv_of_fix h

/-- The mixed map at a name that `π` fixes, with its cell fixed if it is not of `P`. -/
theorem mixMap_at {β : Type u} [SMul (FinPerm 𝔸) β] {P : Finset 𝔸} {m : FMap 𝔸 β} {x : 𝔸}
    (h : x ∉ P → π x = x ∧ (m.val x).map (fun b => π • b) = m.val x) :
    (mixMap P π m).val x = m.val x :=
  proof_mixMap_at h

theorem mixMap_changed {β : Type u} [SMul (FinPerm 𝔸) β] {P P₁ : Finset 𝔸} {m m' : FMap 𝔸 β}
    (hP : ∀ y, y ∈ P₁ ↔ y ∈ P ∨ m'.val y ≠ m.val y) {y : 𝔸} (hy : m'.val y ≠ m.val y) :
    (mixMap P₁ π m').val y = m'.val y :=
  proof_mixMap_changed hP hy

theorem mixMap_same {β : Type u} [SMul (FinPerm 𝔸) β] {P P₁ : Finset 𝔸} {m m' : FMap 𝔸 β}
    (hP : ∀ y, y ∈ P₁ ↔ y ∈ P ∨ m'.val y ≠ m.val y)
    (hfix : ∀ y, m'.val y ≠ m.val y → π y = y) {y : 𝔸} (hy : m'.val y = m.val y) :
    (mixMap P₁ π m').val y = (mixMap P π m).val y :=
  proof_mixMap_same hP hfix hy

theorem mixTbl_eq {PL PT PL₁ PT₁ : Finset 𝔸} {T T' T'' : Tbl 𝔸 W Fml}
    (hPL : ∀ ℓ, ℓ ∈ PL₁ ↔ ℓ ∈ PL ∨ T'.lk.val ℓ ≠ T.lk.val ℓ)
    (hPT : ∀ a, a ∈ PT₁ ↔ a ∈ PT ∨ T'.th.val a ≠ T.th.val a)
    (hxL : ∀ ℓ, T'.lk.val ℓ ≠ T.lk.val ℓ → π ℓ = ℓ)
    (hxT : ∀ a, T'.th.val a ≠ T.th.val a → π a = a)
    (h1 : ∀ ℓ, T'.lk.val ℓ ≠ T.lk.val ℓ → T''.lk.val ℓ = T'.lk.val ℓ)
    (h2 : ∀ ℓ, T'.lk.val ℓ = T.lk.val ℓ → T''.lk.val ℓ = (mixTbl π PL PT T).lk.val ℓ)
    (h3 : ∀ a, T'.th.val a ≠ T.th.val a → T''.th.val a = T'.th.val a)
    (h4 : ∀ a, T'.th.val a = T.th.val a → T''.th.val a = (mixTbl π PL PT T).th.val a) :
    mixTbl π PL₁ PT₁ T' = T'' :=
  proof_mixTbl_eq hPL hPT hxL hxT h1 h2 h3 h4

variable {PL PT PL₁ PT₁ : Finset 𝔸} {T : Tbl 𝔸 W Fml} {x : 𝔸}

theorem eq_of_ins {β : Type u} {m : FMap 𝔸 β} {b : β} {y : 𝔸}
    (h : (m.insert x b).val y ≠ m.val y) : y = x :=
  proof_eq_of_ins h

theorem eq_of_del {β : Type u} {m : FMap 𝔸 β} {y : 𝔸}
    (h : (m.erase x).val y ≠ m.val y) : y = x :=
  proof_eq_of_del h

theorem mixTbl_lkIns {e : Fml × LockE (Part 𝔸 W Fml)}
    (hPL : ∀ ℓ, ℓ ∈ PL₁ ↔ ℓ ∈ PL ∨ (T.lkIns x e).lk.val ℓ ≠ T.lk.val ℓ)
    (hPT : ∀ a, a ∈ PT₁ ↔ a ∈ PT ∨ (T.lkIns x e).th.val a ≠ T.th.val a) (hx : π x = x)
    (hc : T.lk.val x ≠ some e) :
    mixTbl π PL₁ PT₁ (T.lkIns x e) = (mixTbl π PL PT T).lkIns x e :=
  proof_mixTbl_lkIns hPL hPT hx hc

theorem mixTbl_lkDel
    (hPL : ∀ ℓ, ℓ ∈ PL₁ ↔ ℓ ∈ PL ∨ (T.lkDel x).lk.val ℓ ≠ T.lk.val ℓ)
    (hPT : ∀ a, a ∈ PT₁ ↔ a ∈ PT ∨ (T.lkDel x).th.val a ≠ T.th.val a) (hx : π x = x)
    (hc : T.lk.val x ≠ none) :
    mixTbl π PL₁ PT₁ (T.lkDel x) = (mixTbl π PL PT T).lkDel x :=
  proof_mixTbl_lkDel hPL hPT hx hc

theorem mixTbl_thIns {e : Fml × ThrE (Part 𝔸 W Fml)}
    (hPL : ∀ ℓ, ℓ ∈ PL₁ ↔ ℓ ∈ PL ∨ (T.thIns x e).lk.val ℓ ≠ T.lk.val ℓ)
    (hPT : ∀ a, a ∈ PT₁ ↔ a ∈ PT ∨ (T.thIns x e).th.val a ≠ T.th.val a) (hx : π x = x)
    (hc : T.th.val x ≠ some e) :
    mixTbl π PL₁ PT₁ (T.thIns x e) = (mixTbl π PL PT T).thIns x e :=
  proof_mixTbl_thIns hPL hPT hx hc

theorem mixTbl_thDel
    (hPL : ∀ ℓ, ℓ ∈ PL₁ ↔ ℓ ∈ PL ∨ (T.thDel x).lk.val ℓ ≠ T.lk.val ℓ)
    (hPT : ∀ a, a ∈ PT₁ ↔ a ∈ PT ∨ (T.thDel x).th.val a ≠ T.th.val a) (hx : π x = x)
    (hc : T.th.val x ≠ none) :
    mixTbl π PL₁ PT₁ (T.thDel x) = (mixTbl π PL PT T).thDel x :=
  proof_mixTbl_thDel hPL hPT hx hc

theorem agL {T : Tbl 𝔸 W Fml} {y : 𝔸}
    (h : y ∉ PL → π y = y ∧ ∀ e, T.lk.val y = some e → π • e = e) :
    (mixTbl π PL PT T).lk.val y = T.lk.val y :=
  proof_agL h

theorem agT {T : Tbl 𝔸 W Fml} {y : 𝔸}
    (h : y ∉ PT → π y = y ∧ ∀ e, T.th.val y = some e → π • e = e) :
    (mixTbl π PL PT T).th.val y = T.th.val y :=
  proof_agT h

/-- **A node of the table, done on the mixed table**, if the entry that it changes is at a name that
`π` fixes and is, if it is of the side of the environment, fixed by `π`. -/
theorem tact_mix {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p')
    (hPL : ∀ ℓ, ℓ ∈ PL₁ ↔ ℓ ∈ PL ∨ T'.lk.val ℓ ≠ T.lk.val ℓ)
    (hPT : ∀ a, a ∈ PT₁ ↔ a ∈ PT ∨ T'.th.val a ≠ T.th.val a)
    (hfL : ∀ ℓ, T'.lk.val ℓ ≠ T.lk.val ℓ → π ℓ = ℓ)
    (hfT : ∀ a, T'.th.val a ≠ T.th.val a → π a = a)
    (hxL : ∀ ℓ, T'.lk.val ℓ ≠ T.lk.val ℓ → ℓ ∉ PL → ∀ e, T.lk.val ℓ = some e → π • e = e)
    (hxT : ∀ a, T'.th.val a ≠ T.th.val a → a ∉ PT → ∀ e, T.th.val a = some e → π • e = e) :
    TAct sem (mixTbl π PL PT T) p l (mixTbl π PL₁ PT₁ T') p' :=
  proof_tact_mix h hPL hPT hfL hfT hxL hxT

theorem hdl_val (a : 𝔸) (Q : Fml) : (hdl W a Q).2.1.val a = some ⟨Q⟩ :=
  proof_hdl_val a Q

theorem cell_val (ℓ : 𝔸) (c : LCell Fml) : (cell W ℓ c).2.2.1.val ℓ = some c :=
  proof_cell_val ℓ c

/-- The entry that a node changes: the part has a token of it with its formula, or it is new and the
node makes it, or the node is a `stop`. -/
theorem tact_touch {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') :
    (∀ y, T'.lk.val y ≠ T.lk.val y →
      (∃ c : LCell Fml, p.2.2.1.val y = some c ∧ ∀ e, T.lk.val y = some e → e.1 = c.fml) ∨
        (T.lk.val y = none ∧ ∃ R r, l = .newlock y R r)) ∧
    (∀ y, T'.th.val y ≠ T.th.val y →
      (∃ Q : Excl Fml, p.2.1.val y = some Q ∧ (∀ e, T.th.val y = some e → e.1 = Q.val) ∧
        T.th.val y ≠ none) ∨
        (T.th.val y = none ∧ ∃ Q, l = .fork y Q) ∨ (∃ pq, l = .stop y pq)) :=
  proof_tact_touch h

theorem ptok_hdl {a : 𝔸} {Q : Fml} (ha : a ∈ PT) : PTokOk π u PL PT (hdl W a Q) :=
  proof_ptok_hdl ha

theorem ptok_cell {ℓ : 𝔸} {c : LCell Fml} (hℓ : ℓ ∈ PL) : PTokOk π u PL PT (cell W ℓ c) :=
  proof_ptok_cell hℓ

theorem ptok_runTok {a : 𝔸} {Q : Fml} (ha : a ∈ PT) : PTokOk π u PL PT (runTok W a Q) :=
  proof_ptok_runTok ha

/-- **The tokens after a node**: the part and the entries that it changes are `PTokOk`. -/
theorem tact_ptok {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') (hp : PTokOk π u PL₁ PT₁ p)
    (hPL : ∀ ℓ, T'.lk.val ℓ ≠ T.lk.val ℓ → ℓ ∈ PL₁)
    (hPT : ∀ a, T'.th.val a ≠ T.th.val a → a ∈ PT₁)
    (hoL : ∀ ℓ, T'.lk.val ℓ ≠ T.lk.val ℓ → ∀ e, T.lk.val ℓ = some e →
      PTokOk π u PL₁ PT₁ e.2.part)
    (hoT : ∀ a, T'.th.val a ≠ T.th.val a → ∀ e, T.th.val a = some e →
      PTokOk π u PL₁ PT₁ e.2.part) :
    PTokOk π u PL₁ PT₁ p' ∧
      (∀ ℓ, T'.lk.val ℓ ≠ T.lk.val ℓ → ∀ e, T'.lk.val ℓ = some e →
        PTokOk π u PL₁ PT₁ e.2.part) ∧
      (∀ a, T'.th.val a ≠ T.th.val a → ∀ e, T'.th.val a = some e →
        PTokOk π u PL₁ PT₁ e.2.part) :=
  proof_tact_ptok h hp hPL hPT hoL hoT

/-- An entry that goes to the side of the pool has a formula fixed by `π`: a token of it of a part
of the side of the environment has that formula. -/
theorem etok_extend {q r z : Part 𝔸 W Fml}
    (hq : ETokOk π PL PT q) (hj : Join q r z) (hA : T.Agree z)
    (hfL : ∀ ℓ ∈ PL₁, ℓ ∉ PL → ∀ e, T.lk.val ℓ = some e → π • e.1 = e.1)
    (hfT : ∀ a ∈ PT₁, a ∉ PT → (∀ e, T.th.val a = some e → π • e.1 = e.1) ∧
      (T.th.val a = none → z.2.2.2.val a = none)) :
    ETokOk π PL₁ PT₁ q :=
  proof_etok_extend hq hj hA hfL hfT

/-- The slots after a step: a slot that the step does not change, or one of the side of the pool. -/
theorem slot_cases {σ σ₁ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml}
    (hPL : ∀ ℓ, ℓ ∈ PL₁ ↔ ℓ ∈ PL ∨ σ₁.lk.val ℓ ≠ σ.lk.val ℓ)
    (hPT : ∀ a, a ∈ PT₁ ↔ a ∈ PT ∨ σ₁.th.val a ≠ σ.th.val a)
    (hpool : ∀ a, σ₁.pool.val a ≠ σ.pool.val a → PTokOk π u PL₁ PT₁ (σ₁.part g (.thr a)))
    (htok : ∀ a, σ₁.tok.val a ≠ σ.tok.val a → PTokOk π u PL₁ PT₁ (σ₁.part g (.tok a)))
    (hout : ∀ a, σ₁.out.val a ≠ σ.out.val a → PTokOk π u PL₁ PT₁ (σ₁.part g (.out a)))
    (hrest : σ₁.rest ≠ σ.rest → PTokOk π u PL₁ PT₁ σ₁.rest)
    (hlk : ∀ ℓ, σ₁.lk.val ℓ ≠ σ.lk.val ℓ → PTokOk π u PL₁ PT₁ (σ₁.part g (.lock ℓ)))
    (hth : ∀ a, σ₁.th.val a ≠ σ.th.val a → PTokOk π u PL₁ PT₁ (σ₁.part g (.ent a))) :
    ∀ s ∈ σ₁.slots, (s ∈ σ.slots ∧ σ₁.part g s = σ.part g s ∧
        (Slot.PoolSide PL₁ PT₁ s → Slot.PoolSide PL PT s)) ∨
      (Slot.PoolSide PL₁ PT₁ s ∧ PTokOk π u PL₁ PT₁ (σ₁.part g s)) :=
  proof_slot_cases hPL hPT hpool htok hout hrest hlk hth

theorem nmem {P P₁ : Finset 𝔸} {ch : 𝔸 → Prop} (hP : ∀ y, y ∈ P₁ ↔ y ∈ P ∨ ch y) {y : 𝔸}
    (h1 : y ∉ P) (h2 : ¬ ch y) : y ∉ P₁ :=
  proof_nmem hP h1 h2

/-- **The invariant after a step**, from the slots that it changes. -/
theorem inv_of_changes {σ σ₁ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml}
    (hI : PEInv π u u' PL PT σ g) (hf : FitsAt sem σ g z)
    (hPL : ∀ ℓ, ℓ ∈ PL₁ ↔ ℓ ∈ PL ∨ σ₁.lk.val ℓ ≠ σ.lk.val ℓ)
    (hPT : ∀ a, a ∈ PT₁ ↔ a ∈ PT ∨ σ₁.th.val a ≠ σ.th.val a)
    (hcL : ∀ ℓ, σ₁.lk.val ℓ ≠ σ.lk.val ℓ → ℓ ≠ u ∧ ℓ ≠ u')
    (hcT : ∀ a, σ₁.th.val a ≠ σ.th.val a → a ≠ u ∧ a ≠ u')
    (hfL : ∀ ℓ, ℓ ∉ PL → σ₁.lk.val ℓ ≠ σ.lk.val ℓ → ∀ e, σ.lk.val ℓ = some e → π • e.1 = e.1)
    (hfT : ∀ a, a ∉ PT → σ₁.th.val a ≠ σ.th.val a →
      (∀ e, σ.th.val a = some e → π • e.1 = e.1) ∧ (σ.th.val a = none → z.2.2.2.val a = none))
    (hsl : ∀ s ∈ σ₁.slots, (s ∈ σ.slots ∧ σ₁.part g s = σ.part g s ∧
        (Slot.PoolSide PL₁ PT₁ s → Slot.PoolSide PL PT s)) ∨
      (Slot.PoolSide PL₁ PT₁ s ∧ PTokOk π u PL₁ PT₁ (σ₁.part g s))) :
    PEInv π u u' PL₁ PT₁ σ₁ g :=
  proof_inv_of_changes hI hf hPL hPT hcL hcT hfL hfT hsl

end PEStep

end SSA.V2d0080c6.SC.Pool
