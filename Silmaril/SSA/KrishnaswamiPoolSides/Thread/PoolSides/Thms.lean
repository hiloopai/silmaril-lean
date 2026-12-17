module

public import Silmaril.SSA.KrishnaswamiPoolSides.Thread.PoolSides.Defs
import Silmaril.Proofs.SSA.KrishnaswamiPoolSides.Thread.PoolSides

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSides.lean
   Revision efc4d371f26243b144b542219110dfae3b6fc4c4. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace FMap

variable {𝔸 : Type*} {β : Type*} [DecidableEq 𝔸] {m : FMap 𝔸 β} {a n : 𝔸} {b x : β}

theorem val_insert_eq_some (h : (m.insert a b).val n = some x) :
    m.val n = some x ∨ (n = a ∧ x = b) :=
  Proofs.val_insert_eq_some h

theorem val_erase_eq_some (h : (m.erase a).val n = some x) : m.val n = some x :=
  Proofs.val_erase_eq_some h

end FMap

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

/-- Token keys of a join are the union of the two sets of keys. -/
theorem tk_join {p q r : Part 𝔸 W Fml} (h : Join p q r) : tk r = tk p ∪ tk q :=
  Proofs.tk_join h

theorem tk_subset_left {p q r : Part 𝔸 W Fml} (h : Join p q r) : tk p ⊆ tk r :=
  Proofs.tk_subset_left h

theorem tk_subset_right {p q r : Part 𝔸 W Fml} (h : Join p q r) : tk q ⊆ tk r :=
  Proofs.tk_subset_right h

omit [NomSepAlg 𝔸 W] in
/-- Token support includes every key. It can also contain names inside formulas. -/
theorem tk_subset_supp (p : Part 𝔸 W Fml) : tk p ⊆ supp (𝔸 := 𝔸) p.2 :=
  Proofs.tk_subset_supp p

theorem tk_subset_supp_part (p : Part 𝔸 W Fml) : tk p ⊆ supp (𝔸 := 𝔸) p :=
  Proofs.tk_subset_supp_part p

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem tk_eq_of_snd {p q : Part 𝔸 W Fml} (h : p.2 = q.2) : tk p = tk q :=
  Proofs.tk_eq_of_snd h

namespace Tbl

variable {T : Tbl 𝔸 W Fml} {n a : 𝔸} {φ Q : Fml} {r : Part 𝔸 W Fml}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Has.of_thIns {e : ThrE (Part 𝔸 W Fml)} (h : (T.thIns a (Q, e)).Has n φ) :
    T.Has n φ ∨ (n = a ∧ φ = Q) :=
  Proofs.Tbl.Has.of_thIns h

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Keeps.of_thIns {e : ThrE (Part 𝔸 W Fml)} (h : (T.thIns a (Q, e)).Keeps n φ r) :
    T.Keeps n φ r ∨ (n = a ∧ φ = Q ∧ e = .stopped r) :=
  Proofs.Tbl.Keeps.of_thIns h

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Has.of_lkIns {e : LockE (Part 𝔸 W Fml)} (h : (T.lkIns a (Q, e)).Has n φ) :
    T.Has n φ ∨ (n = a ∧ φ = Q) :=
  Proofs.Tbl.Has.of_lkIns h

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Keeps.of_lkIns {e : LockE (Part 𝔸 W Fml)} (h : (T.lkIns a (Q, e)).Keeps n φ r) :
    T.Keeps n φ r ∨ (n = a ∧ φ = Q ∧ e = .free r) :=
  Proofs.Tbl.Keeps.of_lkIns h

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Has.of_thDel (h : (T.thDel a).Has n φ) : T.Has n φ :=
  Proofs.Tbl.Has.of_thDel h

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Keeps.of_thDel (h : (T.thDel a).Keeps n φ r) : T.Keeps n φ r :=
  Proofs.Tbl.Keeps.of_thDel h

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Has.of_lkDel (h : (T.lkDel a).Has n φ) : T.Has n φ :=
  Proofs.Tbl.Has.of_lkDel h

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Keeps.of_lkDel (h : (T.lkDel a).Keeps n φ r) : T.Keeps n φ r :=
  Proofs.Tbl.Keeps.of_lkDel h

end Tbl

variable {sem : Fml → Set (Part 𝔸 W Fml)} {D₀ N₁ N₂ No Nf : Finset 𝔸}

omit [NomSepAlg 𝔸 W] in
theorem TblSides.symm {T : Tbl 𝔸 W Fml} (h : TblSides D₀ N₁ N₂ T) : TblSides D₀ N₂ N₁ T :=
  Proofs.TblSides.symm h

omit [NomSepAlg 𝔸 W] in
theorem TblSides.sub {T T' : Tbl 𝔸 W Fml} (h : TblSides D₀ N₁ N₂ T)
    (hH : ∀ n φ, T'.Has n φ → T.Has n φ) (hK : ∀ n φ r, T'.Keeps n φ r → T.Keeps n φ r) :
    TblSides D₀ N₁ N₂ T' :=
  Proofs.TblSides.sub h hH hK

/-- A thread action records its new entries on its own side. Stops must be on that side or at an old entry. -/
theorem TAct.sides (hF : TokNamed sem) {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml}
    {l : Lbl 𝔸 W Fml} (h : TAct sem T p l T' p') (hT : TblSides D₀ No Nf T)
    (hp : Disjoint (tk p) Nf) (hNo : Disjoint No D₀) (hmade : Disjoint l.made Nf)
    (hkept : ∀ n φ r, T.Keeps n φ r → Disjoint (tk r) l.made)
    (hstop : ∀ a pq, l = .stop a pq → a ∉ Nf) :
    TblSides D₀ (No ∪ l.made) Nf T' ∧ Disjoint (tk p') Nf :=
  Proofs.TAct.sides hF h hT hp hNo hmade hkept hstop

/-- At an environment stop, the run token excludes the opposite side. -/
theorem EAct.sides (hF : TokNamed sem) {T T' : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml}
    {l : Lbl 𝔸 W Fml} (h : EAct sem T g l T' g') (hT : TblSides D₀ No Nf T)
    (hg : Disjoint (tk g) Nf) (hNo : Disjoint No D₀) (hmade : Disjoint l.made Nf)
    (hkept : ∀ n φ r, T.Keeps n φ r → Disjoint (tk r) l.made) :
    TblSides D₀ (No ∪ l.made) Nf T' ∧ Disjoint (tk g') Nf :=
  Proofs.EAct.sides hF h hT hg hNo hmade hkept

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]
  {A NA NB D D' : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {q q' : E.Q}

theorem Known.tk_thr (hK : Known E D σ q) {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (c, p)) : tk p ⊆ D :=
  Proofs.Known.tk_thr hK ht

theorem Known.tk_keeps (hK : Known E D σ q) {n : 𝔸} {φ : Fml} {r : Part 𝔸 W Fml}
    (h : σ.toTbl.Keeps n φ r) : tk r ⊆ D :=
  Proofs.Known.tk_keeps hK h

theorem Known.tk_out (hK : Known E D σ q) {t : 𝔸} {x : X} {r : Part 𝔸 W Fml}
    (h : σ.out.val t = some (x, r)) : tk r ⊆ D :=
  Proofs.Known.tk_out hK h

theorem Known.tk_env (hK : Known E D σ q) : tk (E.part q) ⊆ D :=
  Proofs.Known.tk_env hK

/-- Start with known names, a chosen subset of ids and no new entries. -/
theorem Sides.init (hK : Known E D σ q) (hA : A ⊆ D) : Sides E D A ∅ ∅ (D, σ, q) :=
  Proofs.Sides.init hK hA

/-- Extend each set with fresh names and check new threads, payloads and outbox entries. -/
theorem Sides.frame {FA FNA FNB : Finset 𝔸} (h : Sides E D₀ A NA NB (D, σ, q))
    (hK : Known E D' σ' q') (hD : D ⊆ D')
    (hFA : Disjoint FA D) (hFNA : Disjoint FNA D) (hFNB : Disjoint FNB D)
    (hFA' : FA ⊆ D') (hFNA' : FNA ⊆ D') (hFNB' : FNB ⊆ D') (hFF : Disjoint FA FNB)
    (htbl : TblSides D₀ (NA ∪ FNA) (NB ∪ FNB) σ'.toTbl)
    (hpool : ∀ t c' p', σ'.pool.val t = some (c', p') →
      (∃ c p, σ.pool.val t = some (c, p) ∧ tk p' ⊆ tk p) ∨
      ((t ∈ A ∪ FA → Disjoint (tk p') (NB ∪ FNB)) ∧ (t ∉ A ∪ FA → Disjoint (tk p') (NA ∪ FNA)) ∧
        (t ∈ NA ∪ FNA → t ∈ A ∪ FA)))
    (henv : q' = q ∨ Disjoint (tk (E.part q')) (NA ∪ FNA))
    (hout : ∀ t x r, σ'.out.val t = some (x, r) →
      σ.out.val t = some (x, r) ∨ (t ∉ NA ∪ FNA ∧ Disjoint (tk r) (NA ∪ FNA))) :
    Sides E D₀ (A ∪ FA) (NA ∪ FNA) (NB ∪ FNB) (D', σ', q') :=
  Proofs.Sides.frame h hK hD hFA hFNA hFNB hFA' hFNA' hFNB' hFF htbl hpool henv hout

/-- Keep the sets fixed when the table is unchanged and thread keys can only shrink. -/
theorem Sides.keep (h : Sides E D₀ A NA NB (D, σ, q)) (hK : Known E D' σ' q') (hD : D ⊆ D')
    (htbl : σ'.toTbl = σ.toTbl)
    (hpool : ∀ t c' p', σ'.pool.val t = some (c', p') →
      ∃ c p, σ.pool.val t = some (c, p) ∧ tk p' ⊆ tk p)
    (henv : q' = q ∨ Disjoint (tk (E.part q')) NA)
    (hout : ∀ t x r, σ'.out.val t = some (x, r) →
      σ.out.val t = some (x, r) ∨ (t ∉ NA ∧ Disjoint (tk r) NA)) :
    Sides E D₀ A NA NB (D', σ', q') :=
  Proofs.Sides.keep h hK hD htbl hpool henv hout

/-- Charge a fresh entry to the acting thread’s side and extend the side on fork. -/
theorem Sides.node (hF : TokNamed sem) {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p₀ p p' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml} {T' : Tbl 𝔸 W Fml}
    (h : Sides E D₀ A NA NB (D, σ, q)) (ht : σ.pool.val t = some (c, p₀)) (hsub : tk p ⊆ tk p₀)
    (hact : TAct sem σ.toTbl p l T' p') (hl : Disjoint l.made D)
    (hstop : ∀ a pq, l = .stop a pq → a = t)
    (hK : Known E D' σ' q) (hD : D ⊆ D') (hmade : l.made ⊆ D')
    (htbl : σ'.toTbl = T') (hout : σ'.out = σ.out)
    (hpool : ∀ t' c' p'', σ'.pool.val t' = some (c', p'') →
      (∃ c₁, σ.pool.val t' = some (c₁, p'')) ∨ (t' = t ∧ p'' = p') ∨
        (t' ∈ l.new ∧ tk p'' ⊆ tk p₀)) :
    ∃ A' NA' NB', A ⊆ A' ∧ NA ⊆ NA' ∧ NB ⊆ NB' ∧ (∀ a ∈ A', a ∈ A ∨ a ∉ D) ∧
      Sides E D₀ A' NA' NB' (D', σ', q) :=
  Proofs.Sides.node hF h ht hsub hact hl hstop hK hD hmade htbl hout hpool

/-- Specialize to a plain action that replaces a single thread. -/
theorem Sides.node_set (hF : TokNamed sem) {t : 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    {p p' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml} {T' : Tbl 𝔸 W Fml}
    (h : Sides E D₀ A NA NB (D, σ, q)) (ht : σ.pool.val t = some (c, p))
    (hact : TAct sem σ.toTbl p l T' p') (hl : Disjoint l.made D) (hplain : l.plain)
    (hK : Known E D' ((σ.withTbl T').setThr t c' p') q) (hD : D ⊆ D') (hmade : l.made ⊆ D') :
    ∃ A' NA' NB', A ⊆ A' ∧ NA ⊆ NA' ∧ NB ⊆ NB' ∧ (∀ a ∈ A', a ∈ A ∨ a ∉ D) ∧
      Sides E D₀ A' NA' NB' (D', (σ.withTbl T').setThr t c' p', q) :=
  Proofs.Sides.node_set hF h ht hact hl hplain hK hD hmade

/-- Advance one pool step when no thread of the current side is at a return. -/
theorem Sides.step (hF : TokNamed sem) (hW : NomSepAlg.W1 𝔸 W)
    {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : Sides E D₀ A NA NB s)
    (hs : (sys M sem E).step s s')
    (hret : ∀ t ∈ A, ∀ x p, s.2.1.pool.val t ≠ some (Tree.ret x, p)) :
    ∃ A' NA' NB', A ⊆ A' ∧ NA ⊆ NA' ∧ NB ⊆ NB' ∧ (∀ a ∈ A', a ∈ A ∨ a ∉ s.1) ∧
      Sides E D₀ A' NA' NB' s' :=
  Proofs.Sides.step hF hW h hs hret

/-- An environment move can extend only the other side’s entry set. -/
theorem Sides.move (hF : TokNamed sem) {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : Sides E D₀ A NA NB s) {acc : Bool} (hm : (sys M sem E).move s acc s') :
    ∃ NB', NB ⊆ NB' ∧ Sides E D₀ A NA NB' s' :=
  Proofs.Sides.move hF h hm

/-- (T0) Propagate both exclusions to a reachable state. Every reachable return must
have an id known at the starting state and outside the starting side. -/
theorem Sides.reach (hF : TokNamed sem) (hW : NomSepAlg.W1 𝔸 W)
    {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : Sides E D₀ A NA NB s)
    (hr : (sys M sem E).Reach s s')
    (hret : ∀ s₁, (sys M sem E).Reach s s₁ → ∀ t x p,
      s₁.2.1.pool.val t = some (Tree.ret x, p) → t ∈ s.1 ∧ t ∉ A) :
    ∃ A' NA' NB', A ⊆ A' ∧ NA ⊆ NA' ∧ NB ⊆ NB' ∧ (∀ a ∈ A', a ∈ A ∨ a ∉ s.1) ∧
      Sides E D₀ A' NA' NB' s' :=
  Proofs.Sides.reach hF hW h hr hret

end SC.Pool

namespace Pool.TAct
export _root_.SSA.SC.Pool.TAct (sides)
end Pool.TAct

namespace Pool.EAct
export _root_.SSA.SC.Pool.EAct (sides)
end Pool.EAct

namespace Pool.Known
export _root_.SSA.SC.Pool.Known (tk_thr tk_keeps tk_out tk_env)
end Pool.Known

end SSA
