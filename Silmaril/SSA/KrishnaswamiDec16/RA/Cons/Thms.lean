module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Cons.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.RA.Cons

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Cons.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

namespace Over

variable {S : ActSig.{0}} {W : Type} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {Mem : Type} [NomSepAlg 𝔸 Mem] (R : Over M Mem)
  {Fml : Type} [Nominal 𝔸 Fml]

theorem supp_eraseP (p : Part 𝔸 Mem Fml) : supp (𝔸 := 𝔸) (R.eraseP p) ⊆ supp p :=
  proof_supp_eraseP R p

theorem supp_liftP (q : Part 𝔸 W Fml) : supp (𝔸 := 𝔸) (R.liftP q) = supp q :=
  proof_supp_liftP R q

/-- The names known with the lift of a part and its view are those with the part. -/
theorem union_supp_liftP (D : Finset 𝔸) (q : Part 𝔸 W Fml) :
    D ∪ supp (R.liftP q) ∪ supp (R.vlift q.1) = D ∪ supp q :=
  proof_union_supp_liftP R D q

variable {R}

omit [Nominal 𝔸 Fml] in
theorem CurIn.mono {V V' : RA.View 𝔸} {D D' : Finset 𝔸} {p : Part 𝔸 Mem Fml}
    (h : R.CurIn V D p) (hV : V ≤ V') (hD : D ⊆ D') : R.CurIn V' D' p :=
  CurIn.proof_mono h hV hD

theorem CurIn.join {V : RA.View 𝔸} {D : Finset 𝔸} {p q r : Part 𝔸 Mem Fml}
    (hp : R.CurIn V D p) (hq : R.CurIn V D q) (hj : Join p q r) : R.CurIn V D r :=
  CurIn.proof_join hp hq hj

theorem CurIn.split {V : RA.View 𝔸} {D : Finset 𝔸} {p q r : Part 𝔸 Mem Fml}
    (hr : R.CurIn V D r) (hj : Join p q r) : R.CurIn V D p ∧ R.CurIn V D q :=
  CurIn.proof_split hr hj

variable (R)

omit [Nominal 𝔸 Fml] in
/-- A part with tokens only is current at each view, and its memory has no name. -/
theorem curIn_tok (V : RA.View 𝔸) (D : Finset 𝔸) {t : Part 𝔸 Mem Fml} (ht : t.1 = emp) :
    R.CurIn V D t :=
  proof_curIn_tok R V D ht

/-- The lift of an SC part is current at its view, and its names are those of the part. -/
theorem curIn_liftP (q : Part 𝔸 W Fml) : R.CurIn (R.vlift q.1) (supp q) (R.liftP q) :=
  proof_curIn_liftP R q

variable (sem : Fml → Set (Part 𝔸 W Fml)) {X : Type} [Nominal 𝔸 X]

omit [Nominal 𝔸 Fml] in
/-- (RA-K): the meaning of a formula is monotone in the view. -/
theorem semUp_mono : (R.semUp sem).Mono := fun _ _ _ hV _ hq => ⟨hq.1, R.cur_mono hq.2 hV⟩

omit [Nominal 𝔸 Fml] in
/-- The lift of an SC part is in the meaning of the formula at its view. -/
theorem liftP_mem {Q : Fml} {q : Part 𝔸 W Fml} (hq : q ∈ sem Q) :
    R.liftP q ∈ R.semUp sem Q (R.vlift q.1) :=
  proof_liftP_mem R sem hq

omit [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
theorem upQ_empty :
    R.upQ (fun _ => (∅ : Set (X × Part 𝔸 W Fml))) = fun _ => ∅ :=
  proof_upQ_empty R

omit [Nominal 𝔸 Fml] in
/-- The postcondition at `stop` of a child is the lift of the SC one. -/
theorem stopPost_semUp (Qf : Fml) : stopPost (R.semUp sem) Qf = R.upS (fun _ => sem Qf) :=
  rfl

omit [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
theorem upQ_mono {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} (h : ∀ D, Q D ⊆ Q' D) (D : Finset 𝔸) :
    R.upQ Q D ⊆ R.upQ Q' D :=
  fun _ hy => ⟨h D hy.1, hy.2⟩

omit [Nominal 𝔸 Fml] in
theorem upS_mono {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)} (h : ∀ D, Sp D ⊆ Sp' D)
    (D : Finset 𝔸) : R.upS Sp D ⊆ R.upS Sp' D :=
  fun _ hy => ⟨h D hy.1, hy.2⟩

/-- A formula is precise at each view, in the reading of step 1, exactly if it is precise. -/
theorem rPrecise_semUp {P : Fml} : RPrecise (R.semUp sem) P ↔ Precise sem P :=
  proof_rPrecise_semUp R sem

/-! ## (RA-C), from SC to RA -/

variable {sem}

/-- **(RA-C), from SC to RA.**  A thread tree that is SC-safe with the erasure of a part is RA-safe
with the part at a view that is current for it, for the lifts of the postconditions.  The names of
the view are known.

The postconditions are monotone in the names known: at an action the RA thread learns the names of
the RA memory, which has names that its erasure has not (the views in the messages of a frame), so
the SC thread is asked to know more names than its own step shows ((K3) (e), `SafeD.weaken`).  In
the notes a postcondition does not depend on the names known, so the hypothesis is not seen
there. -/
theorem rSafeD_of_safeD {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂)
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂) {D : Finset 𝔸} {V : RA.View 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml} (hc : R.Cur V p.1)
    (hV : supp (𝔸 := 𝔸) V ⊆ D) (hs : M.SafeDRev sem Q Sp D c (R.eraseP p)) :
    RSafeD R.MR (R.semUp sem) (R.upQ Q) (R.upS Sp) D V c p :=
  proof_rSafeD_of_safeD R hQ hSp hc hV hs

/-! ## (RA-C), from RA to SC -/

/-- **(RA-C), from RA to SC.**  A thread tree that is RA-safe with a part at a view that is current
for it, for the lifts of the postconditions, is SC-safe with the erasure of the part.  The names of
the memory of the part are known (those of the view are, by RA-safety).  The SC states have (W1)
(`Over.sc_w1`), which is used at an action.

At `join`, `acquire` and `destroy` the RA thread is given the lift of the SC part, at the view of the
lift.  At an action the frame is the lift of the SC frame; the action at the view faults where the
SC action faults ((RA-A) (0)), and a step of the SC action is the erasure of a step at the view
((RA-A′)).  The two threads know the same names at each step, so nothing is asked of the
postconditions. -/
theorem safeD_of_rSafeD {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {V : RA.View 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml} (hc : R.Cur V p.1)
    (hp : supp (𝔸 := 𝔸) p.1 ⊆ D)
    (hs : RSafeD R.MR (R.semUp sem) (R.upQ Q) (R.upS Sp) D V c p) :
    M.SafeDRev sem Q Sp D c (R.eraseP p) :=
  proof_safeD_of_rSafeD R hc hp hs

/-! ## (RA-C) -/

/-- **(RA-C).**  At a view that is current for the part, with the names of the view and of the
memory of the part known, a thread tree is RA-safe for the lifts of the postconditions exactly if
it is SC-safe with the erasure of the part.  The postconditions are monotone in the names known. -/
theorem rSafeD_iff {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂)
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂) {D : Finset 𝔸} {V : RA.View 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml} (hc : R.Cur V p.1)
    (hV : supp (𝔸 := 𝔸) V ⊆ D) (hp : supp (𝔸 := 𝔸) p.1 ⊆ D) :
    RSafeD R.MR (R.semUp sem) (R.upQ Q) (R.upS Sp) D V c p ↔
      M.SafeDRev sem Q Sp D c (R.eraseP p) :=
  proof_rSafeD_iff R hQ hSp hc hV hp

/-- (RA-C) for postconditions that do not read the names known, as those of a typing judgement
are (`Ref.SafeAt`). -/
theorem rSafeD_iff_const {Q₀ : Set (X × Part 𝔸 W Fml)}
    {S₀ : Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {V : RA.View 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml} (hc : R.Cur V p.1)
    (hV : supp (𝔸 := 𝔸) V ⊆ D) (hp : supp (𝔸 := 𝔸) p.1 ⊆ D) :
    RSafeD R.MR (R.semUp sem) (R.upQ fun _ => Q₀) (R.upS fun _ => S₀) D V c p ↔
      M.SafeDRev sem (fun _ => Q₀) (fun _ => S₀) D c (R.eraseP p) :=
  proof_rSafeD_iff_const R hc hV hp

/-- **(RA-C), with SC-safety knowing fewer names.**  The SC thread knows `D₀`, which has the names
of the erased part and supports the tree and the postconditions; the RA thread knows also the names
of the view and of the memory.  The postconditions do not read the names known.  From RA to SC the
names are forgotten by (K3) (i) (`SafeD.forget_names`), which asks that the meaning of the formulas
is equivariant; the SC machine is (`Over.sc_equivariant`). -/
theorem rSafeD_iff_names (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (q : Part 𝔸 W Fml), q ∈ sem φ → π • q ∈ sem (π • φ))
    {Q₀ : Set (X × Part 𝔸 W Fml)} {S₀ : Set (Part 𝔸 W Fml)} {D₀ : Finset 𝔸} {V : RA.View 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml}
    (hQ : Supports (↑D₀ : Set 𝔸) Q₀) (hS : Supports (↑D₀ : Set 𝔸) S₀)
    (hc : Supports (↑D₀ : Set 𝔸) c) (hp : supp (𝔸 := 𝔸) (R.eraseP p) ⊆ D₀)
    (hcur : R.Cur V p.1) :
    RSafeD R.MR (R.semUp sem) (R.upQ fun _ => Q₀) (R.upS fun _ => S₀)
        (D₀ ∪ (supp V ∪ supp p.1)) V c p ↔
      M.SafeDRev sem (fun _ => Q₀) (fun _ => S₀) D₀ c (R.eraseP p) :=
  proof_rSafeD_iff_names R hsem hQ hS hc hp hcur

/-! ## The view -/

/-- For lifted postconditions RA-safety does not depend on the view, among the views that are
current for the part and whose names are known.  In particular it is monotone in the view there. -/
theorem rSafeD_view {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂)
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂) {D : Finset 𝔸} {V V' : RA.View 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml} (hc : R.Cur V p.1)
    (hc' : R.Cur V' p.1) (hV' : supp (𝔸 := 𝔸) V' ⊆ D) (hp : supp (𝔸 := 𝔸) p.1 ⊆ D)
    (hs : RSafeD R.MR (R.semUp sem) (R.upQ Q) (R.upS Sp) D V c p) :
    RSafeD R.MR (R.semUp sem) (R.upQ Q) (R.upS Sp) D V' c p :=
  R.rSafeD_of_safeD hQ hSp hc' hV' (R.safeD_of_rSafeD hc hp hs)

/-! ## The frame rule and sequencing, for lifted postconditions -/

omit [Nominal 𝔸 X] in
/-- The lift of a postcondition beside the erasure of a frame: the part at the end is a part of the
lifted postcondition beside a frame with the erasure of `f`, for which the view at the end is
current.  The frame at the end need not be `f`. -/
theorem mem_upQ_frame {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {f : Part 𝔸 Mem Fml}
    {D : Finset 𝔸} {x : X} {V : RA.View 𝔸} {pf : Part 𝔸 Mem Fml} :
    (x, V, pf) ∈ R.upQ (Machine.framePostD Q (R.eraseP f)) D ↔
      ∃ p' f', Join p' f' pf ∧ R.eraseP f' = R.eraseP f ∧ (x, V, p') ∈ R.upQ Q D ∧
        R.Cur V f'.1 :=
  proof_mem_upQ_frame R

/-- **The frame rule**, for lifted postconditions, from the SC rule.  The view is current for the
frame and the names of its memory are known; at the end the erasure of the frame is beside the
part, and the view at the end is current for the whole (`mem_upQ_frame`). -/
theorem rSafeD_frame {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂)
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂) {D : Finset 𝔸} {V : RA.View 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 Mem Fml} (hj : Join p f pf)
    (hc : R.Cur V pf.1) (hp : supp (𝔸 := 𝔸) pf.1 ⊆ D)
    (hs : RSafeD R.MR (R.semUp sem) (R.upQ Q) (R.upS Sp) D V c p) :
    RSafeD R.MR (R.semUp sem) (R.upQ (Machine.framePostD Q (R.eraseP f)))
      (R.upS (Machine.frameStopD Sp (R.eraseP f))) D V c pf :=
  proof_rSafeD_frame R hQ hSp hj hc hp hs

/-- **Sequencing**, for lifted postconditions, from the SC rule.  The second tree is RA-safe from
each view and part of the lifted postcondition of the first, with the names of the view and of the
memory known.  The postcondition of the first tree bounds the names of the state by the names
known: the SC rule gives the second tree an SC part, the RA thread is run from its lift, and the
names of the lift have to be known. -/
theorem rSafeD_bind {Y : Type} [Nominal 𝔸 Y]
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hQn : ∀ D x (h : Part 𝔸 W Fml), (x, h) ∈ Q D → supp (𝔸 := 𝔸) h.1 ⊆ D)
    (hQ' : ∀ D₁ D₂, D₁ ⊆ D₂ → Q' D₁ ⊆ Q' D₂) (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    {D : Finset 𝔸} {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {d : X → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 Mem Fml} {sd : Finset 𝔸}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D) (hc : R.Cur V p.1)
    (hp : supp (𝔸 := 𝔸) p.1 ⊆ D)
    (hs : RSafeD R.MR (R.semUp sem) (R.upQ Q) (R.upS Sp) D V c p)
    (hk : ∀ D' x V' p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) →
      (x, V', p') ∈ R.upQ Q D' → supp (𝔸 := 𝔸) V' ⊆ D' → supp (𝔸 := 𝔸) p'.1 ⊆ D' →
      RSafeD R.MR (R.semUp sem) (R.upQ Q') (R.upS Sp) D' V' (d x) p') :
    RSafeD R.MR (R.semUp sem) (R.upQ Q') (R.upS Sp) D V (Tree.bind c d) p :=
  proof_rSafeD_bind R hQn hQ' hSp hd hsd hc hp hs hk

end Over

/-! ## RA-safety is not monotone in the view -/

/-- RA-safety is not monotone in the view, for a postcondition that is not closed under larger
views: `ret` is safe at the view `0` for the postcondition "the view is `0`", and at no other
view.  This holds of every machine and every meaning of the formulas. -/
theorem not_rSafeD_view_mono {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
    (MR : Machine 𝔸 (S.withView 𝔸) Mem) {Fml : Type} [Nominal 𝔸 Fml] (semR : RSem 𝔸 Mem Fml)
    (a : 𝔸) :
    ∃ (Q : RPostQ 𝔸 Mem Fml PUnit) (V V' : RA.View 𝔸), V ≤ V' ∧ supp (𝔸 := 𝔸) V' ⊆ {a} ∧
      RSafeD MR semR Q (fun _ => ∅) {a} V
        (Tree.ret PUnit.unit : Tree (thrSigF 𝔸 Fml S).R PUnit) emp ∧
      ¬ RSafeD MR semR Q (fun _ => ∅) {a} V'
        (Tree.ret PUnit.unit : Tree (thrSigF 𝔸 Fml S).R PUnit) emp :=
  proof_not_rSafeD_view_mono MR semR a

/-! ## The standard instance -/

/-- **(RA-C) at the standard model**: the RA machine of `RA/Act.lean` over the standard machine,
with heaps for the SC states. -/
theorem std_rSafeD_iff {Fml : Type} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 (Heap 𝔸) Fml)}
    {X : Type} [Nominal 𝔸 X] {Q : Finset 𝔸 → Set (X × Part 𝔸 (Heap 𝔸) Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 (Heap 𝔸) Fml)} (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂)
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂) {D : Finset 𝔸} {V : RA.View 𝔸}
    {c : Tree (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R X} {p : Part 𝔸 (Mem 𝔸) Fml} (hc : Cur V p.1)
    (hV : supp (𝔸 := 𝔸) V ⊆ D) (hp : supp (𝔸 := 𝔸) p.1 ⊆ D) :
    RSafeD (mach 𝔸) ((over 𝔸).semUp sem) ((over 𝔸).upQ Q) ((over 𝔸).upS Sp) D V c p ↔
      (Std.machD16 𝔸).SafeDRev sem Q Sp D c ((over 𝔸).eraseP p) :=
  (over 𝔸).rSafeD_iff hQ hSp hc hV hp

end RAV

end SSA
