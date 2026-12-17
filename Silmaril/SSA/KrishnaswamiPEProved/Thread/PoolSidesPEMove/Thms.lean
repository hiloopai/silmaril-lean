module

public import Silmaril.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEMove.Defs
public import Silmaril.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEInv.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEMove.Tables
import Silmaril.Proofs.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEMove.Tokens
import Silmaril.Proofs.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEMove.Node
import Silmaril.Proofs.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEMove.Transfer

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

theorem rel_ins {β : Type u} {m m' n n' : FMap 𝔸 β} {y : 𝔸} {v : β}
    (hR : ∀ x, Rel (m.val x) (m'.val x) (n.val x) (n'.val x)) (hm' : m' = m.insert y v)
    (hne : m.val y ≠ some v) : n.val y = m.val y ∧ n' = n.insert y v :=
  proof_rel_ins hR hm' hne

theorem rel_del {β : Type u} {m m' n n' : FMap 𝔸 β} {y : 𝔸}
    (hR : ∀ x, Rel (m.val x) (m'.val x) (n.val x) (n'.val x)) (hm' : m' = m.erase y)
    (hne : m.val y ≠ none) : n.val y = m.val y ∧ n' = n.erase y :=
  proof_rel_del hR hm' hne

theorem rel_same {β : Type u} {m m' n n' : FMap 𝔸 β}
    (hR : ∀ x, Rel (m.val x) (m'.val x) (n.val x) (n'.val x)) (hm' : m' = m) : n' = n :=
  proof_rel_same hR hm'

theorem tbl_ext {A B : Tbl 𝔸 W Fml} (h1 : A.lk = B.lk) (h2 : A.th = B.th) : A = B :=
  proof_tbl_ext h1 h2

/-- A line of the table, done on a table that agrees with it where it touches it. -/
theorem tact_tr {T T' T₂ T₂' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p')
    (hL : ∀ x, Rel (T.lk.val x) (T'.lk.val x) (T₂.lk.val x) (T₂'.lk.val x))
    (hT : ∀ x, Rel (T.th.val x) (T'.th.val x) (T₂.th.val x) (T₂'.th.val x)) :
    TAct sem T₂ p l T₂' p' :=
  proof_tact_tr h hL hT

/-- A line of the environment, done on a table that agrees with it where it touches it. -/
theorem eact_tr {T T' T₂ T₂' : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : EAct sem T g l T' g')
    (hL : ∀ x, Rel (T.lk.val x) (T'.lk.val x) (T₂.lk.val x) (T₂'.lk.val x))
    (hT : ∀ x, Rel (T.th.val x) (T'.th.val x) (T₂.th.val x) (T₂'.th.val x))
    (hn : ∀ a, T.th.val a = none → T₂.th.val a = none) :
    EAct sem T₂ g l T₂' g' :=
  proof_eact_tr h hL hT hn

/-- The mixed maps agree with the renamed maps where the map changes, if an entry of `P` that
changes is fixed by `π`. -/
theorem rel_mix {β : Type u} [MulAction (FinPerm 𝔸) β] {π : FinPerm 𝔸} {P P₁ : Finset 𝔸}
    {m m₁ : FMap 𝔸 β} (hP : ∀ a, a ∈ P₁ ↔ a ∈ P ∧ m₁.val a = m.val a)
    (hfix : ∀ a ∈ P, π a = a)
    (hent : ∀ a ∈ P, m₁.val a ≠ m.val a → (m.val a).map (fun b => π • b) = m.val a) (x : 𝔸) :
    Rel ((π • m).val x) ((π • m₁).val x) ((mixMap P π m).val x) ((mixMap P₁ π m₁).val x) :=
  proof_rel_mix hP hfix hent x

theorem mix_none {β : Type u} [MulAction (FinPerm 𝔸) β] {π : FinPerm 𝔸} {P : Finset 𝔸}
    {m : FMap 𝔸 β} (hfix : ∀ a ∈ P, π a = a) (x : 𝔸) (hx : (π • m).val x = none) :
    (mixMap P π m).val x = none :=
  proof_mix_none hfix x hx

theorem ne_insert {β : Type u} {m : FMap 𝔸 β} {a y : 𝔸} {v : β}
    (h : m.val y ≠ (m.insert a v).val y) : y = a :=
  proof_ne_insert h

theorem ne_erase {β : Type u} {m : FMap 𝔸 β} {a y : 𝔸}
    (h : m.val y ≠ (m.erase a).val y) : y = a :=
  proof_ne_erase h

/-- A line of the environment changes an entry that has none, if it makes its name, or one that the
part of the environment has a token of. -/
theorem eact_touch {T T' : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : EAct sem T g l T' g') :
    (∀ y, T.lk.val y ≠ T'.lk.val y →
      (T.lk.val y = none ∧ y ∈ l.made) ∨ (T.lk.val y ≠ none ∧ ∃ c, g.2.2.1.val y = some c)) ∧
    (∀ y, T.th.val y ≠ T'.th.val y → (T.th.val y = none ∧ y ∈ l.made) ∨
      (T.th.val y ≠ none ∧ ((∃ Q, g.2.1.val y = some Q) ∨ ∃ Q, g.2.2.2.val y = some Q))) :=
  proof_eact_touch h

theorem chg_ins {β : Type u} {m : FMap 𝔸 β} {y : 𝔸} {v : β} (h : m.val y ≠ some v) :
    m.val y ≠ (m.insert y v).val y :=
  proof_chg_ins h

theorem chg_del {β : Type u} {m : FMap 𝔸 β} {y : 𝔸} (h : m.val y ≠ none) :
    m.val y ≠ (m.erase y).val y :=
  proof_chg_del h

theorem new_ins {β : Type u} {m : FMap 𝔸 β} {a y : 𝔸} {v e : β}
    (h : m.val y ≠ (m.insert a v).val y) (he : (m.insert a v).val y = some e) : e = v :=
  proof_new_ins h he

theorem new_del {β : Type u} {m : FMap 𝔸 β} {a y : 𝔸} {e : β}
    (h : m.val y ≠ (m.erase a).val y) (he : (m.erase a).val y = some e) : False :=
  proof_new_del h he

section Tok

variable {π : FinPerm 𝔸} {PL PT : Finset 𝔸}

theorem etok_hdl {a : 𝔸} {Q : Fml} (ha : a ∉ PT) : ETokOk π PL PT (hdl W a Q) :=
  proof_etok_hdl ha

theorem etok_run {a : 𝔸} {Q : Fml} (ha : a ∉ PT) : ETokOk π PL PT (runTok W a Q) :=
  proof_etok_run ha

theorem etok_cell {ℓ : 𝔸} {c : LCell Fml} (hℓ : ℓ ∉ PL) : ETokOk π PL PT (cell W ℓ c) :=
  proof_etok_cell hℓ

/-- A part fixed by `π`, if `π` fixes the entries of the side of the pool. -/
theorem etok_fixed {p : Part 𝔸 W Fml} (hp : π • p = p) (hL : ∀ a ∈ PL, π a = a)
    (hT : ∀ a ∈ PT, π a = a) : ETokOk π PL PT p :=
  proof_etok_fixed hp hL hT

theorem etok_of_snd {p q : Part 𝔸 W Fml} (h : p.2 = q.2) (hq : ETokOk π PL PT q) :
    ETokOk π PL PT p :=
  proof_etok_of_snd h hq

/-- What a line of the environment leaves to the environment and puts in the table has its tokens
of the side of the pool fixed, if what it takes has. -/
theorem eact_etok {L P : Finset 𝔸} {T T' : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml}
    {l : SSA.Pool.Lbl 𝔸 W Fml} (h : EAct sem T g l T' g') (hg : ETokOk π L P g)
    (hL : ∀ y, T.lk.val y ≠ T'.lk.val y → y ∉ L ∧
      ∀ e, T.lk.val y = some e → ETokOk π L P e.2.part)
    (hT : ∀ y, T.th.val y ≠ T'.th.val y → y ∉ P ∧
      ∀ e, T.th.val y = some e → ETokOk π L P e.2.part) :
    ETokOk π L P g' ∧
      (∀ y e, T.lk.val y ≠ T'.lk.val y → T'.lk.val y = some e → ETokOk π L P e.2.part) ∧
      (∀ y e, T.th.val y ≠ T'.th.val y → T'.th.val y = some e → ETokOk π L P e.2.part) :=
  proof_eact_etok h hg hL hT

end Tok

section Fml

variable {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml}

theorem fml_hdl (hf : FitsAt sem σ g z) {s : Slot 𝔸} (hs : s ∈ σ.slots) {a : 𝔸} {Q : Excl Fml}
    {e : Fml × ThrE (Part 𝔸 W Fml)} (hp : (σ.part g s).2.1.val a = some Q)
    (he : σ.th.val a = some e) : Q.val = e.1 :=
  proof_fml_hdl hf hs hp he

theorem fml_cell (hf : FitsAt sem σ g z) {s : Slot 𝔸} (hs : s ∈ σ.slots) {a : 𝔸}
    {c : LCell Fml} {e : Fml × LockE (Part 𝔸 W Fml)} (hp : (σ.part g s).2.2.1.val a = some c)
    (he : σ.lk.val a = some e) : c.fml = e.1 :=
  proof_fml_cell hf hs hp he

theorem fml_run (hf : FitsAt sem σ g z) {s : Slot 𝔸} (hs : s ∈ σ.slots) {a : 𝔸} {Q : Excl Fml}
    {e : Fml × ThrE (Part 𝔸 W Fml)} (hp : (σ.part g s).2.2.2.val a = some Q)
    (he : σ.th.val a = some e) : Q.val = e.1 :=
  proof_fml_run hf hs hp he

/-- The names of the part of a slot of the pool are in a support of the pool. -/
theorem supp_slot {D : Finset 𝔸} (hD : Supports (↑D : Set 𝔸) σ) {s : Slot 𝔸}
    (hs : s ∈ σ.slots) (hne : s ≠ .env) : supp (𝔸 := 𝔸) (σ.part g s) ⊆ D :=
  proof_supp_slot hD hs hne

theorem mem_supp_hdl {p : Part 𝔸 W Fml} {a : 𝔸} {Q : Excl Fml} (e : p.2.1.val a = some Q) :
    a ∈ supp (𝔸 := 𝔸) p :=
  proof_mem_supp_hdl e

theorem mem_supp_cell {p : Part 𝔸 W Fml} {a : 𝔸} {c : LCell Fml} (e : p.2.2.1.val a = some c) :
    a ∈ supp (𝔸 := 𝔸) p :=
  proof_mem_supp_cell e

theorem mem_supp_run {p : Part 𝔸 W Fml} {a : 𝔸} {Q : Excl Fml} (e : p.2.2.2.val a = some Q) :
    a ∈ supp (𝔸 := 𝔸) p :=
  proof_mem_supp_run e

end Fml

theorem lockE_fix {π : FinPerm 𝔸} {st : LockE (Part 𝔸 W Fml)} (h : π • st.part = st.part) :
    π • st = st :=
  proof_lockE_fix h

theorem thrE_fix {π : FinPerm 𝔸} {st : ThrE (Part 𝔸 W Fml)} (h : π • st.part = st.part) :
    π • st = st :=
  proof_thrE_fix h

theorem lbl_new_made (l : SSA.Pool.Lbl 𝔸 W Fml) : l.new ⊆ l.made :=
  proof_lbl_new_made l

theorem lbl_made_names (l : SSA.Pool.Lbl 𝔸 W Fml) : l.made ⊆ l.names :=
  proof_lbl_made_names l

theorem part_withTbl {σ : Cfg 𝔸 S W Fml X} {T : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml}
    {s : Slot 𝔸} (h1 : ∀ ℓ, s ≠ .lock ℓ) (h2 : ∀ a, s ≠ .ent a) (h3 : s ≠ .env) :
    (σ.withTbl T).part g' s = σ.part g s :=
  proof_part_withTbl h1 h2 h3

theorem node_case
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {π : FinPerm 𝔸} {u u' : 𝔸} {D D₁ PL PT PL₁ PT₁ : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}
    {g g₁ z : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml} {T₁ : Tbl 𝔸 W Fml}
    (hN : PENames π u u' D σ g) (hI : PEInv π u u' PL PT σ g) (hf : FitsAt sem σ g z)
    (hE : EAct sem σ.toTbl g l T₁ g₁) (hnew : Disjoint l.new (σ.pool.dom ∪ σ.out.dom))
    (hmade : Disjoint l.made D) (hl : l.names ⊆ D₁) (hu'₁ : u' ∉ D₁)
    (hPL : ∀ ℓ, ℓ ∈ PL₁ ↔ ℓ ∈ PL ∧ T₁.lk.val ℓ = σ.lk.val ℓ)
    (hPT : ∀ a, a ∈ PT₁ ↔ a ∈ PT ∧ T₁.th.val a = σ.th.val a)
    (hfL : ∀ ℓ ∈ PL, T₁.lk.val ℓ ≠ σ.lk.val ℓ →
      ∀ e, σ.lk.val ℓ = some e → π • e.2.part = e.2.part)
    (hfT : ∀ a ∈ PT, T₁.th.val a ≠ σ.th.val a →
      ∀ e, σ.th.val a = some e → π • e.2.part = e.2.part) :
    PEInv π u u' PL₁ PT₁ (σ.withTbl T₁) g₁ ∧
      Move sem (mixCfg π PL PT σ) (π • g) (.node (π • l)) (mixCfg π PL₁ PT₁ (σ.withTbl T₁))
        (π • g₁) :=
  proof_node_case hsem hN hI hf hE hnew hmade hl hu'₁ hPL hPT hfL hfT

theorem quiet_case {π : FinPerm 𝔸} {u u' : 𝔸} {PL PT : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}
    {g g₁ : Part 𝔸 W Fml} (hI : PEInv π u u' PL PT σ g) (hq : g₁.2 = g.2) :
    PEInv π u u' PL PT σ g₁ ∧
      Move sem (mixCfg π PL PT σ) (π • g) (π • (MvLbl.quiet : MvLbl 𝔸 W Fml X))
        (mixCfg π PL PT σ) (π • g₁) :=
  proof_quiet_case hI hq

theorem cont_case {π : FinPerm 𝔸} {u u' : 𝔸} {D PL PT : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}
    {g g₁ p p' : Part 𝔸 W Fml} {t : 𝔸} {x : X}
    (hN : PENames π u u' D σ g) (hI : PEInv π u u' PL PT σ g)
    (ho : σ.out.val t = some (x, p)) (hj : Join p (σ.tokPart t) p') (hj' : Join g p' g₁)
    (ht : π t = t) (hx : π • x = x) (hp : π • p = p) (hQ : π • σ.tok.val t = σ.tok.val t) :
    PEInv π u u' PL PT ((σ.dropOut t).dropTok t) g₁ ∧
      Move sem (mixCfg π PL PT σ) (π • g) (π • MvLbl.cont t x p (σ.tok.val t))
        (mixCfg π PL PT ((σ.dropOut t).dropTok t)) (π • g₁) :=
  proof_cont_case hN hI ho hj hj' ht hx hp hQ

end PEMove

open PEMove in
/-- **A move of the environment, renamed.**  A move of the environment in the run, in which every
part that it takes from the side of the pool is fixed by `π`, is the renamed move of the renamed
run, to the renamed state after it, and the invariant of the tokens is kept. -/
theorem PEInv.move (hP : PEHyp M sem own) {π : FinPerm 𝔸} {u u' : 𝔸}
    {D D₁ PL PT PL₁ PT₁ : Finset 𝔸} {σ σ₁ : Cfg 𝔸 S W Fml X} {g g₁ z z' : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X}
    (hN : PENames π u u' D σ g) (hI : PEInv π u u' PL PT σ g) (hf : FitsAt sem σ g z)
    (hm : Move sem σ g l σ₁ g₁) (hf₁ : Fits sem σ₁ g₁) (hmade : Disjoint l.made D)
    (hσ₁ : Supports (↑D₁ : Set 𝔸) σ₁) (hg₁ : supp (𝔸 := 𝔸) g₁ ⊆ D₁)
    (hl : l.names ⊆ D₁) (hu'₁ : u' ∉ D₁)
    (hPL : ∀ ℓ, ℓ ∈ PL₁ ↔ ℓ ∈ PL ∧ σ₁.lk.val ℓ = σ.lk.val ℓ)
    (hPT : ∀ a, a ∈ PT₁ ↔ a ∈ PT ∧ σ₁.th.val a = σ.th.val a)
    (hfL : ∀ ℓ ∈ PL, σ₁.lk.val ℓ ≠ σ.lk.val ℓ →
      ∀ e, σ.lk.val ℓ = some e → π • e.2.part = e.2.part)
    (hfT : ∀ a ∈ PT, σ₁.th.val a ≠ σ.th.val a →
      ∀ e, σ.th.val a = some e → π • e.2.part = e.2.part)
    (hfO : ∀ (t : 𝔸) (x : X) (p : Part 𝔸 W Fml), σ.out.val t = some (x, p) →
      σ₁.out.val t = none → π t = t ∧ π • x = x ∧ π • p = p ∧ π • σ.tok.val t = σ.tok.val t)
    (hf' : FitsAt sem (mixCfg π PL PT σ) (π • g) z') :
    PEInv π u u' PL₁ PT₁ σ₁ g₁ ∧
      Move sem (mixCfg π PL PT σ) (π • g) (π • l) (mixCfg π PL₁ PT₁ σ₁) (π • g₁) :=
  PEInv.proof_move hP hN hI hf hm hf₁ hmade hσ₁ hg₁ hl hu'₁ hPL hPT hfL hfT hfO hf'

end SSA.V2d0080c6.SC.Pool
