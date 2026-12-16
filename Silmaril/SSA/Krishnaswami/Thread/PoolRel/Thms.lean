module

public import Silmaril.SSA.Krishnaswami.Thread.PoolRel.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolRel

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolRel.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

section MRel

variable {𝔸 : Type*} {β γ : Type*}

namespace MRel

variable {r : β → γ → Prop} {m : FMap 𝔸 β} {m' : FMap 𝔸 γ}

theorem left (h : MRel r m m') {a : 𝔸} {x : β} (e : m.val a = some x) :
    ∃ y, m'.val a = some y ∧ r x y :=
  proof_left h e

theorem right (h : MRel r m m') {a : 𝔸} {y : γ} (e : m'.val a = some y) :
    ∃ x, m.val a = some x ∧ r x y :=
  proof_right h e

theorem none_left (h : MRel r m m') {a : 𝔸} (e : m.val a = none) : m'.val a = none :=
  proof_none_left h e

theorem none_right (h : MRel r m m') {a : 𝔸} (e : m'.val a = none) : m.val a = none :=
  proof_none_right h e

theorem dom_eq (h : MRel r m m') : m'.dom = m.dom :=
  proof_dom_eq h

theorem flip (h : MRel r m m') : MRel (fun y x => r x y) m' m :=
  proof_flip h

theorem mono {r' : β → γ → Prop} (h : MRel r m m') (hr : ∀ x y, r x y → r' x y) :
    MRel r' m m' :=
  proof_mono h hr

theorem empty : MRel r (FMap.empty : FMap 𝔸 β) FMap.empty := fun _ => Or.inl ⟨rfl, rfl⟩

variable [DecidableEq 𝔸]

theorem insert (h : MRel r m m') (a : 𝔸) {x : β} {y : γ} (hr : r x y) :
    MRel r (m.insert a x) (m'.insert a y) :=
  proof_insert h a hr

theorem erase (h : MRel r m m') (a : 𝔸) : MRel r (m.erase a) (m'.erase a) :=
  proof_erase h a

theorem single (a : 𝔸) {x : β} {y : γ} (hr : r x y) :
    MRel r (FMap.single a x) (FMap.single a y) :=
  proof_single a hr

end MRel

end MRel

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

namespace PRel

variable {Rt : Tree (thrSigF 𝔸 Fml S).R X → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {Rx : X → Y → Prop} {σ : Cfg 𝔸 S W Fml X} {τ : Cfg 𝔸 S W Fml Y}

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A thread of the first pool is a thread of the second, with the same part. -/
theorem thr (h : PRel Rt Rx σ τ) {s : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hs : σ.pool.val s = some (c, p)) : ∃ c', τ.pool.val s = some (c', p) ∧ Rt c c' :=
  proof_thr h hs

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A thread of the second pool is a thread of the first, with the same part. -/
theorem thr' (h : PRel Rt Rx σ τ) {s : 𝔸} {c' : Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    (hs : τ.pool.val s = some (c', p)) : ∃ c, σ.pool.val s = some (c, p) ∧ Rt c c' := by
  obtain ⟨⟨c, p'⟩, e, hr, rfl⟩ := h.pool.right hs
  exact ⟨c, e, hr⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem flip (h : PRel Rt Rx σ τ) : PRel (fun c' c => Rt c c') (fun y x => Rx x y) τ σ :=
  ⟨h.tbl.symm, h.rest.symm, h.pool.flip.mono fun _ _ hr => ⟨hr.1, hr.2.symm⟩,
    h.out.flip.mono fun _ _ hr => ⟨hr.1, hr.2.symm⟩, h.tok.symm⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem mono {Rt' : Tree (thrSigF 𝔸 Fml S).R X → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {Rx' : X → Y → Prop} (h : PRel Rt Rx σ τ) (ht : ∀ c c', Rt c c' → Rt' c c')
    (hx : ∀ x y, Rx x y → Rx' x y) : PRel Rt' Rx' σ τ :=
  ⟨h.tbl, h.rest, h.pool.mono fun _ _ hr => ⟨ht _ _ hr.1, hr.2⟩,
    h.out.mono fun _ _ hr => ⟨hx _ _ hr.1, hr.2⟩, h.tok⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem slots_eq (h : PRel Rt Rx σ τ) : τ.slots = σ.slots :=
  proof_slots_eq h

/-- The parts are the same. -/
theorem part_eq (h : PRel Rt Rx σ τ) (g : Part 𝔸 W Fml) : τ.part g = σ.part g :=
  proof_part_eq h g

/-- The two pools fit the same parts, with the same whole. -/
theorem fitsAt (h : PRel Rt Rx σ τ) {g z : Part 𝔸 W Fml} (hF : FitsAt sem σ g z) :
    FitsAt sem τ g z :=
  ⟨by rw [h.part_eq, h.slots_eq]; exact hF.prod, by rw [h.tbl]; exact hF.agree,
    by rw [h.tbl]; exact hF.good, by rw [h.pool.dom_eq, h.out.dom_eq]; exact hF.out⟩

theorem fitsAt_iff (h : PRel Rt Rx σ τ) {g z : Part 𝔸 W Fml} :
    FitsAt sem τ g z ↔ FitsAt sem σ g z :=
  ⟨h.flip.fitsAt, h.fitsAt⟩

theorem fits_iff (h : PRel Rt Rx σ τ) {g : Part 𝔸 W Fml} : Fits sem τ g ↔ Fits sem σ g :=
  ⟨fun ⟨z, hz⟩ => ⟨z, h.fitsAt_iff.1 hz⟩, fun ⟨z, hz⟩ => ⟨z, h.fitsAt_iff.2 hz⟩⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem withTbl (h : PRel Rt Rx σ τ) (T : Tbl 𝔸 W Fml) : PRel Rt Rx (σ.withTbl T) (τ.withTbl T) :=
  proof_withTbl h T

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem setThr (h : PRel Rt Rx σ τ) (s : 𝔸) {c : Tree (thrSigF 𝔸 Fml S).R X}
    {c' : Tree (thrSigF 𝔸 Fml S).R Y} (hc : Rt c c') (p : Part 𝔸 W Fml) :
    PRel Rt Rx (σ.setThr s c p) (τ.setThr s c' p) :=
  proof_setThr h s hc p

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem dropThr (h : PRel Rt Rx σ τ) (s : 𝔸) : PRel Rt Rx (σ.dropThr s) (τ.dropThr s) :=
  proof_dropThr h s

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem putOut (h : PRel Rt Rx σ τ) (s : 𝔸) {x : X} {y : Y} (hx : Rx x y) (p : Part 𝔸 W Fml) :
    PRel Rt Rx (σ.putOut s x p) (τ.putOut s y p) :=
  proof_putOut h s hx p

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem dropOut (h : PRel Rt Rx σ τ) (s : 𝔸) : PRel Rt Rx (σ.dropOut s) (τ.dropOut s) :=
  proof_dropOut h s

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem setRest (h : PRel Rt Rx σ τ) (r : Part 𝔸 W Fml) :
    PRel Rt Rx (σ.setRest r) (τ.setRest r) :=
  proof_setRest h r

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem setTok (h : PRel Rt Rx σ τ) (s : 𝔸) (Q : Fml) :
    PRel Rt Rx (σ.setTok s Q) (τ.setTok s Q) :=
  proof_setTok h s Q

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem dropTok (h : PRel Rt Rx σ τ) (s : 𝔸) : PRel Rt Rx (σ.dropTok s) (τ.dropTok s) :=
  proof_dropTok h s

theorem tokPart_eq (h : PRel Rt Rx σ τ) (s : 𝔸) : τ.tokPart s = σ.tokPart s :=
  proof_tokPart_eq h s

end PRel

namespace Head

variable {Rt : Tree (thrSigF 𝔸 Fml S).R X → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {Rx : X → Y → Prop}

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] in
theorem ret_inv {x : X} {c' : Tree (thrSigF 𝔸 Fml S).R Y} (h : Head Rt Rx (Tree.ret x) c') :
    ∃ y, c' = Tree.ret y ∧ Rx x y :=
  proof_ret_inv h

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] in
theorem node_inv {a : (thrSigF 𝔸 Fml S).Act}
    {κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R X}
    {c' : Tree (thrSigF 𝔸 Fml S).R Y} (h : Head Rt Rx (Tree.node a κ) c') :
    ∃ κ', c' = Tree.node a κ' ∧ ∀ r, Rt (κ r) (κ' r) :=
  proof_node_inv h

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] in
theorem flip {c : Tree (thrSigF 𝔸 Fml S).R X} {c' : Tree (thrSigF 𝔸 Fml S).R Y}
    (h : Head Rt Rx c c') : Head (fun c' c => Rt c c') (fun y x => Rx x y) c' c := by
  cases h with
  | ret hx => exact .ret hx
  | node hκ => exact .node hκ

end Head

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] [Nominal 𝔸 Y] in
/-- **A step, in a pool with the same parts.**  Let the trees of the thread `s` in the two pools
have the same root.  Then a step of `s` in `σ` is a step of `s` in `τ`, with the same names. -/
theorem Step.rel {Rt : Tree (thrSigF 𝔸 Fml S).R X → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {Rx : X → Y → Prop} {σ σ' : Cfg 𝔸 S W Fml X} {τ : Cfg 𝔸 S W Fml Y} {g : Part 𝔸 W Fml}
    {s : 𝔸} {B N : Finset 𝔸} (hR : PRel Rt Rx σ τ) (h : Step M sem σ g s B N σ')
    (hh : ∀ c c' p, σ.pool.val s = some (c, p) → τ.pool.val s = some (c', p) → c ≠ ⊥ →
      Head Rt Rx c c') :
    ∃ τ', Step M sem τ g s B N τ' ∧ PRel Rt Rx σ' τ' :=
  Step.proof_rel hR h hh

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  [Nominal 𝔸 Y] in
theorem LRel.flip {Rx : X → Y → Prop} {l : MvLbl 𝔸 W Fml X} {l' : MvLbl 𝔸 W Fml Y}
    (h : LRel Rx l l') : LRel (fun y x => Rx x y) l' l :=
  LRel.proof_flip h

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  [Nominal 𝔸 Y] in
/-- **A move, beside a pool with the same parts.**  A move of the environment beside `σ` is a move
beside `τ`, with the same label but for the value of a result. -/
theorem Move.rel {Rt : Tree (thrSigF 𝔸 Fml S).R X → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {Rx : X → Y → Prop} {σ σ' : Cfg 𝔸 S W Fml X} {τ : Cfg 𝔸 S W Fml Y} {g g' : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X} (hR : PRel Rt Rx σ τ) (h : Move sem σ g l σ' g') :
    ∃ l' τ', Move sem τ g l' τ' g' ∧ PRel Rt Rx σ' τ' ∧ LRel Rx l l' :=
  Move.proof_rel hR h

end Pool

end SSA
