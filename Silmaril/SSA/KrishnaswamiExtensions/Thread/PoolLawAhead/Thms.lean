module

public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawAhead.Defs
import Silmaril.Proofs.SSA.KrishnaswamiExtensions.Thread.PoolLawAhead

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawAhead.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

namespace Tbl

variable {T : Tbl 𝔸 W Fml} {a b : 𝔸}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem thDel_comm (a b : 𝔸) : (T.thDel a).thDel b = (T.thDel b).thDel a :=
  proof_thDel_comm a b

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem thDel_thIns_self (a : 𝔸) (e : Fml × ThrE (Part 𝔸 W Fml)) :
    (T.thIns a e).thDel a = T.thDel a :=
  proof_thDel_thIns_self a e

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem thIns_self {e : Fml × ThrE (Part 𝔸 W Fml)} (h : T.th.val a = some e) : T.thIns a e = T :=
  proof_thIns_self h

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem thIns_thDel (a : 𝔸) (e : Fml × ThrE (Part 𝔸 W Fml)) :
    (T.thDel a).thIns a e = T.thIns a e :=
  proof_thIns_thDel a e

end Tbl

/-- Two handles of one thread do not compose. -/
theorem no_two_hdl {a : 𝔸} {Q Q' : Fml} {p₀ g y : Part 𝔸 W Fml} (h : Join p₀ (hdl W a Q') g)
    (hy : Join (hdl W a Q) g y) : False :=
  proof_no_two_hdl h hy

/-- The id of a handle of a part is a name of the part. -/
theorem mem_supp_of_hdl {a : 𝔸} {Q : Fml} {p₀ p : Part 𝔸 W Fml} (h : Join p₀ (hdl W a Q) p) :
    a ∈ supp (𝔸 := 𝔸) p :=
  proof_mem_supp_of_hdl h

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem RunOk.of_eq {T T₁ : Tbl 𝔸 W Fml} {a : 𝔸} {z z' : Part 𝔸 W Fml} (h : RunOk T a z)
    (e : T₁.th.val a = T.th.val a) (e' : z'.2.2.2.val a = z.2.2.2.val a) : RunOk T₁ a z' :=
  RunOk.proof_of_eq h e e'

/-- **A node done on the table without `a`**, which does not make `a`, is done on the table, and
leaves the entry of `a` as it was. -/
theorem TAct.thDel_down {T T' : Tbl 𝔸 W Fml} {a : 𝔸} {g g' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    (hact : TAct sem (T.thDel a) g l T' g') (hm : a ∉ l.made) :
    ∃ T₁, TAct sem T g l T₁ g' ∧ T₁.thDel a = T' ∧ T₁.th.val a = T.th.val a :=
  TAct.proof_thDel_down hact hm

namespace Behind

variable {a : 𝔸} {Q : Fml} {pq : Part 𝔸 W Fml} {T T₁ : Tbl 𝔸 W Fml}

/-- The entry of `a`. -/
theorem entry (h : Behind sem a Q pq T) : ∃ e, T.th.val a = some (Q, e) ∧ e.part = pq :=
  proof_entry h

/-- A table with the same entry of `a` is behind. -/
theorem of_eq (h : Behind sem a Q pq T) (e : T₁.th.val a = T.th.val a) :
    Behind sem a Q pq T₁ :=
  proof_of_eq h e

/-- The node that takes `a` off the table: a `join`, or a `detach`. -/
theorem tact (h : Behind sem a Q pq T) {p₀ p p' : Part 𝔸 W Fml} (hj : Join p₀ (hdl W a Q) p)
    (hj' : Join p₀ pq p') : ∃ l : Lbl 𝔸 W Fml, l.plain ∧ TAct sem T p l (T.thDel a) p' :=
  proof_tact h hj hj'

/-- **A node done on the table** is done on the table without `a`, if its part composes with the
handle of `a` and it is not a `stop` of `a`.  It leaves the entry of `a` as it was. -/
theorem act_up (h : Behind sem a Q pq T) {g g' y : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    (hact : TAct sem T g l T₁ g') (hy : Join (hdl W a Q) g y) (hns : ∀ pq', l ≠ .stop a pq') :
    TAct sem (T.thDel a) g l (T₁.thDel a) g' ∧ T₁.th.val a = T.th.val a :=
  proof_act_up h hact hy hns

/-- **A node of the environment done on the table without `a`**, which does not make `a`, is done on
the table, if a run token of `a` in the part is that of the entry of `a`.  The move `gone` of `a` is
the `stop` of `a`.  The table after is behind; an entry of `a` that has stopped stays; and the run
tokens agree with the entry of `a` after as before. -/
theorem eact_down (h : Behind sem a Q pq T) {g g' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    {T' : Tbl 𝔸 W Fml} (hact : EAct sem (T.thDel a) g l T' g') (hm : a ∉ l.made)
    (hrun : ∀ Q', g.2.2.2.val a = some ⟨Q'⟩ → T.th.val a = some (Q', .running)) :
    ∃ T₁, EAct sem T g l T₁ g' ∧ Behind sem a Q pq T₁ ∧ T₁.thDel a = T' ∧
      (∀ x, T.th.val a = some (Q, .stopped x) → T₁.th.val a = some (Q, .stopped x)) ∧
      ∀ z : Part 𝔸 W Fml, RunOk T a z → RunOk T₁ a (l.adj z) :=
  proof_eact_down h hact hm hrun

/-- **A node of the environment done on the table** is done on the table without `a`, if its part
composes with the handle of `a`.  The `stop` of `a` is the move `gone` of `a`.  The table after is
behind. -/
theorem eact_up (h : Behind sem a Q pq T) {g g' y : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    (hact : EAct sem T g l T₁ g') (hy : Join (hdl W a Q) g y) :
    EAct sem (T.thDel a) g l (T₁.thDel a) g' ∧ Behind sem a Q pq T₁ :=
  proof_eact_up h hact hy

end Behind

/-! ## The run tokens of the whole after a move -/

/-- The whole after the environment gives up a part `f` of its part. -/
theorem Cfg.whole_env {σ : Cfg 𝔸 S W Fml X} {g g' f z z' : Part 𝔸 W Fml}
    (hz : BigJoin (σ.part g) σ.slots z) (hz' : BigJoin (σ.part g') σ.slots z')
    (hj : Join g' f g) : Join z' f z :=
  Cfg.proof_whole_env hz hz' hj

/-- **The run tokens of the whole after a move**: those before, with the token of the thread that
a `fork` makes, and without the one that a `stop` takes. -/
theorem Move.whole_runs {σ σ' : Cfg 𝔸 S W Fml X} {g g' z z' : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X} (hm : Move sem σ g l σ' g') (hF : FitsAt sem σ g z)
    (hz' : BigJoin (σ'.part g') σ'.slots z') :
    z'.2.2.2 = match l with
      | .node l₀ => (l₀.adj z).2.2.2
      | _ => z.2.2.2 :=
  Move.proof_whole_runs hm hF hz'

/-! ## The fit of the pool ahead, and of the pool behind -/

namespace Behind

variable {a : 𝔸} {Q : Fml} {pq : Part 𝔸 W Fml} {T : Tbl 𝔸 W Fml} {t : 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p₀ p p' : Part 𝔸 W Fml} {tk : FMap 𝔸 Fml}
  {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest g z : Part 𝔸 W Fml}

/-- **The pool ahead fits where the pool behind does**, with the same state of the model and the
same run tokens. -/
theorem fits_up (h : Behind sem a Q pq T) (hj : Join p₀ (hdl W a Q) p) (hj' : Join p₀ pq p')
    (hF : FitsAt sem (⟨T, FMap.single t (c, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) g z) :
    ∃ z', FitsAt sem (⟨T.thDel a, FMap.single t (c', p'), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) g z' ∧
      z'.1 = z.1 ∧ z'.2.2.2 = z.2.2.2 :=
  proof_fits_up h hj hj' hF

/-- **The pool behind fits where the pool ahead does**, if the run tokens of the whole agree with
its entry of `a`: with the same state of the model and the same run tokens. -/
theorem fits_down (h : Behind sem a Q pq T) (hj : Join p₀ (hdl W a Q) p) (hj' : Join p₀ pq p')
    (hF : FitsAt sem (⟨T.thDel a, FMap.single t (c, p'), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) g z)
    (hr : RunOk T a z) :
    ∃ z', FitsAt sem (⟨T, FMap.single t (c', p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) g z' ∧
      z'.1 = z.1 ∧ z'.2.2.2 = z.2.2.2 :=
  proof_fits_down h hj hj' hF hr

end Behind

/-! ## A thread with a handle -/

/-- **A thread of a pool that fits, with the handle of a thread that has stopped, can join it.**  The
formula of the handle is that of the entry. -/
theorem FitsAt.join {σ : Cfg 𝔸 S W Fml X} {g z p p₀ pq : Part 𝔸 W Fml} {t a : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {Q Q' : Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (c, p)) (hj : Join p₀ (hdl W a Q) p)
    (ha : σ.th.val a = some (Q', .stopped pq)) :
    Q' = Q ∧ ∃ y, Join p₀ pq y ∧ TAct sem σ.toTbl p (.join a pq) (σ.toTbl.thDel a) y :=
  FitsAt.proof_join hF ht hj ha

/-- **A thread of a pool that fits, with a handle whose formula has only the empty part, can
detach.**  The table has an entry of the thread of the handle, with the formula of the handle,
and the empty part. -/
theorem FitsAt.detach {σ : Cfg 𝔸 S W Fml X} {g z p p₀ : Part 𝔸 W Fml} {t a : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {Q : Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (c, p)) (hj : Join p₀ (hdl W a Q) p)
    (hQ : ∀ x ∈ sem Q, x = emp) :
    ∃ e : ThrE (Part 𝔸 W Fml), σ.th.val a = some (Q, e) ∧ e.part = emp ∧
      TAct sem σ.toTbl p (.detach a) (σ.toTbl.thDel a) p₀ :=
  FitsAt.proof_detach hF ht hj hQ

/-- A thread with a handle whose formula has only the empty part, in a pool that fits: the
table is behind. -/
theorem Behind.of_fit {σ : Cfg 𝔸 S W Fml X} {g z p p₀ : Part 𝔸 W Fml} {t a : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {Q : Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (c, p)) (hj : Join p₀ (hdl W a Q) p)
    (hQ : ∀ x ∈ sem Q, x = emp) : Behind sem a Q emp σ.toTbl :=
  Behind.proof_of_fit hF ht hj hQ

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

/-! ## The step of a thread at `join` and at `detach` -/

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.join_inv {σ σ₁ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    {a : 𝔸} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .join, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (h : Step M sem σ g s B N σ₁)
    (hs : σ.pool.val s = some (Tree.node ⟨.inr .join, a⟩ κ, p)) :
    ∃ (pq p' : Part 𝔸 W Fml) (T' : Tbl 𝔸 W Fml), B = ∅ ∧ N = supp pq ∧
      TAct sem σ.toTbl p (.join a pq) T' p' ∧
      σ₁ = (σ.withTbl T').setThr s (κ PUnit.unit) p' :=
  Step.proof_join_inv h hs

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.detach_inv {σ σ₁ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    {a : 𝔸} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .detach, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (h : Step M sem σ g s B N σ₁)
    (hs : σ.pool.val s = some (Tree.node ⟨.inr .detach, a⟩ κ, p)) :
    ∃ (p' : Part 𝔸 W Fml) (T' : Tbl 𝔸 W Fml), B = ∅ ∧ N = ∅ ∧
      TAct sem σ.toTbl p (.detach a) T' p' ∧
      σ₁ = (σ.withTbl T').setThr s (κ PUnit.unit) p' :=
  Step.proof_detach_inv h hs

/-! ## Moves beside the pool ahead, and beside the pool behind -/

section Moves

variable {E : Env 𝔸 W Fml X} {a : 𝔸} {Q : Fml} {pq p₀ p p' : Part 𝔸 W Fml} {t : 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **A move beside the pool behind is a move beside the pool ahead.**  The table after is behind.
The pool ahead may know fewer names. -/
theorem EMove.behind_up (hj : Join p₀ (hdl W a Q) p) (hj' : Join p₀ pq p')
    {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml} {out : FMap 𝔸 (X × Part 𝔸 W Fml)}
    {rest : Part 𝔸 W Fml} {q : E.Q} (hD : D' ⊆ D) (hB : Behind sem a Q pq T) {acc : Bool}
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hm : (sys M sem E).move (D, ⟨T, FMap.single t (c, p), tk, out, rest⟩, q) acc u') :
    ∃ (D₁ D₁' : Finset 𝔸) (T₁ : Tbl 𝔸 W Fml) (tk₁ : FMap 𝔸 Fml)
      (out₁ : FMap 𝔸 (X × Part 𝔸 W Fml)) (q₁ : E.Q),
      u' = (D₁, ⟨T₁, FMap.single t (c, p), tk₁, out₁, rest⟩, q₁) ∧ D ⊆ D₁ ∧ D₁' ⊆ D₁ ∧
      Behind sem a Q pq T₁ ∧
      (sys M sem E).move (D', ⟨T.thDel a, FMap.single t (c', p'), tk, out, rest⟩, q) acc
        (D₁', ⟨T₁.thDel a, FMap.single t (c', p'), tk₁, out₁, rest⟩, q₁) :=
  EMove.proof_behind_up hj hj' hD hB hm

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **A move beside the pool ahead is a move beside the pool behind**, if the pool behind fits,
the id `a` is known, and a move of the environment makes the names of its label.  The table
after is behind, with an entry of `a` that has stopped as it was, and the pool behind fits
again.  The pool behind may know fewer names. -/
theorem EMove.ahead_down (hfr : ∀ q B N l acc q', E.move q B N l acc q' → l.made ⊆ B)
    (hj : Join p₀ (hdl W a Q) p) (hj' : Join p₀ pq p')
    {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml} {out : FMap 𝔸 (X × Part 𝔸 W Fml)}
    {rest : Part 𝔸 W Fml} {q : E.Q} (hD : D' ⊆ D) (haD : a ∈ D) (hB : Behind sem a Q pq T)
    (hFv : Fits sem (⟨T, FMap.single t (c', p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) (E.part q))
    {acc : Bool} {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hm : (sys M sem E).move (D, ⟨T.thDel a, FMap.single t (c, p'), tk, out, rest⟩, q) acc u') :
    ∃ (D₁ D₁' : Finset 𝔸) (T₁ : Tbl 𝔸 W Fml) (tk₁ : FMap 𝔸 Fml)
      (out₁ : FMap 𝔸 (X × Part 𝔸 W Fml)) (q₁ : E.Q),
      u' = (D₁, ⟨T₁.thDel a, FMap.single t (c, p'), tk₁, out₁, rest⟩, q₁) ∧ D ⊆ D₁ ∧ D₁' ⊆ D₁ ∧
      Behind sem a Q pq T₁ ∧
      (∀ x, T.th.val a = some (Q, .stopped x) → T₁.th.val a = some (Q, .stopped x)) ∧
      Fits sem (⟨T₁, FMap.single t (c', p), tk₁, out₁, rest⟩ : Cfg 𝔸 S W Fml X) (E.part q₁) ∧
      (sys M sem E).move (D', ⟨T, FMap.single t (c', p), tk, out, rest⟩, q) acc
        (D₁', ⟨T₁, FMap.single t (c', p), tk₁, out₁, rest⟩, q₁) :=
  EMove.proof_ahead_down hfr hj hj' hD haD hB hFv hm

end Moves

end Pool

end SSA
