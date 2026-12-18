module

public import Silmaril.SSA.KrishnaswamiForwardNames.Thread.PoolLazyFwd.Thms
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackShared.Thms
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackAux.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawAhead.Thms
public import Silmaril.SSA.KrishnaswamiForwardNames.Thread.PoolLazyFwdEnvLem.Thms
import Silmaril.Proofs.SSA.KrishnaswamiForwardNames.Thread.PoolLazyFwdKey

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdKey.lean
   Revision 086d6bf5475828856f8feeec52f913435c46d3e7. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V086d6bf5.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

/-- The tokens of a product are within any set that has the tokens of each factor. -/
theorem fwdk_bigJoin_sub {ι : Type*} [DecidableEq ι] {f : ι → Part 𝔸 W Fml} {s : Finset ι}
    {x : Part 𝔸 W Fml} {T : Finset 𝔸} (h : BigJoin f s x) (hf : ∀ i ∈ s, tkn (f i) ⊆ T) :
    tkn x ⊆ T :=
  proof_fwdk_bigJoin_sub h hf

/-- The clause `keyFree` after the threads, the results and the entries of the lazy rest grow by
names `B` that are not in `A`, the keys of the lazy pool staying. -/
theorem fwdk_keyFree_rest {k e f e' f' h h' A B : Finset 𝔸}
    (he : e' ∪ f' ⊆ e ∪ f ∪ B) (hh : h' ⊆ h ∪ B)
    (h0 : Disjoint (k ∪ e ∪ f ∪ h) A) (hB : Disjoint B A) : Disjoint (k ∪ e' ∪ f' ∪ h') A :=
  proof_fwdk_keyFree_rest he hh h0 hB

/-- A node makes at most the entry that it names as made. -/
theorem fwd_tact_dom {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') : T'.lk.dom ∪ T'.th.dom ⊆ T.lk.dom ∪ T.th.dom ∪ l.made :=
  proof_fwd_tact_dom h

/-- The keys of the lazy pool, from the clause `keyFree`. -/
theorem fwdk_keys_of {a b c d e f h A : Finset 𝔸} (h0 : Disjoint (a ∪ b ∪ c ∪ d ∪ e ∪ f ∪ h) A) :
    Disjoint (a ∪ b ∪ c ∪ d) A :=
  proof_fwdk_keys_of h0

/-- The clause `keyFree` after the keys of the lazy pool grow by names `B` that are not in `A`. -/
theorem fwdk_keyFree {a b c d a' b' c' d' e f h A B : Finset 𝔸}
    (hK : a' ∪ b' ∪ c' ∪ d' ⊆ a ∪ b ∪ c ∪ d ∪ B)
    (h0 : Disjoint (a ∪ b ∪ c ∪ d ∪ e ∪ f ∪ h) A) (hB : Disjoint B A) :
    Disjoint (a' ∪ b' ∪ c' ∪ d' ∪ e ∪ f ∪ h) A :=
  proof_fwdk_keyFree hK h0 hB

/-- The clause `slotFree` with another part of the environment, if that part has no token in `A`. -/
theorem fwdk_slotFree_env {σ : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {A : Finset 𝔸}
    (h : ∀ i ∈ σ.slots, Disjoint (tkn (σ.part g i)) A) (h' : Disjoint (tkn g') A) :
    ∀ i ∈ σ.slots, Disjoint (tkn (σ.part g' i)) A :=
  proof_fwdk_slotFree_env h h'

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

/-- **The keys of a pool after a step** are those before and the names that the step makes. -/
theorem fwd_step_keys {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g t B N σ') :
    σ'.pool.dom ∪ σ'.out.dom ∪ σ'.lk.dom ∪ σ'.th.dom ⊆
      σ.pool.dom ∪ σ.out.dom ∪ σ.lk.dom ∪ σ.th.dom ∪ B :=
  proof_fwd_step_keys h

/-- The run tokens of the whole after a step are those before and the names that the step makes. -/
theorem fwd_step_runs {σ σ' : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g t B N σ') (hF : FitsAt sem σ g z) :
    ∃ z', FitsAt sem σ' g z' ∧ z'.2.2.2.dom ⊆ z.2.2.2.dom ∪ B :=
  proof_fwd_step_runs h hF

/-- The handles and the cells of a whole that agrees with a table are at its entries. -/
theorem fwdk_tkn_agree {T : Tbl 𝔸 W Fml} {z : Part 𝔸 W Fml} (h : T.Agree z) :
    tkn z ⊆ T.lk.dom ∪ T.th.dom ∪ z.2.2.2.dom :=
  proof_fwdk_tkn_agree h

/-- **No slot after a step has a token in `A`** if no key and no slot before has one and the step
makes no name in `A`. -/
theorem fwd_step_slotFree {σ σ' : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {t : 𝔸} {B N A : Finset 𝔸}
    (h : Step M sem σ g t B N σ') (hF : FitsAt sem σ g z)
    (hk : Disjoint (σ.pool.dom ∪ σ.out.dom ∪ σ.lk.dom ∪ σ.th.dom) A)
    (hs : ∀ i ∈ σ.slots, Disjoint (tkn (σ.part g i)) A) (hB : Disjoint B A) :
    ∀ i ∈ σ'.slots, Disjoint (tkn (σ'.part g i)) A :=
  proof_fwd_step_slotFree h hF hk hs hB

/-- A node done by the environment makes at most the entry that it names as made. -/
theorem fwd_eact_dom {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : EAct sem T p l T' p') : T'.lk.dom ∪ T'.th.dom ⊆ T.lk.dom ∪ T.th.dom ∪ l.made :=
  proof_fwd_eact_dom h

/-- The run tokens of a whole after a node: those before and the name that it makes. -/
theorem fwd_adj_runs (l : SSA.Pool.Lbl 𝔸 W Fml) (z : Part 𝔸 W Fml) :
    (l.adj z).2.2.2.dom ⊆ z.2.2.2.dom ∪ l.made :=
  proof_fwd_adj_runs l z

/-- **The keys of a pool after a move** are those before and the name that the label makes. -/
theorem fwd_move_keys {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (hm : Move sem σ g l σ' g') :
    σ'.pool.dom ∪ σ'.out.dom ∪ σ'.lk.dom ∪ σ'.th.dom ⊆
      σ.pool.dom ∪ σ.out.dom ∪ σ.lk.dom ∪ σ.th.dom ∪ l.made :=
  proof_fwd_move_keys hm

/-- **No slot after a move has a token in `A`** if no key and no slot before has one and the label
makes no name in `A`. -/
theorem fwd_move_slotFree {σ σ' : Cfg 𝔸 S W Fml X} {g g' z : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X} {A : Finset 𝔸}
    (hm : Move sem σ g l σ' g') (hF : FitsAt sem σ g z) (hF' : Fits sem σ' g')
    (hk : Disjoint (σ.pool.dom ∪ σ.out.dom ∪ σ.lk.dom ∪ σ.th.dom) A)
    (hs : ∀ i ∈ σ.slots, Disjoint (tkn (σ.part g i)) A) (hB : Disjoint l.made A) :
    ∀ i ∈ σ'.slots, Disjoint (tkn (σ'.part g' i)) A :=
  proof_fwd_move_slotFree hm hF hF' hk hs hB

/-- **A step of a thread by `out`** (it makes no entry): no id is new, a result goes from a thread to
the outbox, and the table stays. -/
theorem fwd_bstep_keys {σ σ' : Cfg 𝔸 S W Fml X} {t : 𝔸} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    (h : BStep M sem σ t B N l σ') (hm : l.made = ∅) :
    σ'.pool.dom ∪ σ'.out.dom ⊆ σ.pool.dom ∪ σ.out.dom :=
  proof_fwd_bstep_keys h hm

/-- The clause `keyFree` after the keys of the lazy pool grow by names `B` that are not in `A` and
the threads and the results of the lazy rest do not grow. -/
theorem fwdk_keyFree' {a b c d a' b' c' d' e f e' f' h A B : Finset 𝔸}
    (hK : a' ∪ b' ∪ c' ∪ d' ⊆ a ∪ b ∪ c ∪ d ∪ B) (he : e' ∪ f' ⊆ e ∪ f)
    (h0 : Disjoint (a ∪ b ∪ c ∪ d ∪ e ∪ f ∪ h) A) (hB : Disjoint B A) :
    Disjoint (a' ∪ b' ∪ c' ∪ d' ∪ e' ∪ f' ∪ h) A :=
  proof_fwdk_keyFree' hK he h0 hB

/-- **The threads and the results of a pool after a step** are those before and the names that the
step makes (whatever the table). -/
theorem fwd_step_pool {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g t B N σ') :
    σ'.pool.dom ∪ σ'.out.dom ⊆ σ.pool.dom ∪ σ.out.dom ∪ B :=
  proof_fwd_step_pool h

variable [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Zr]

/-- **The stand-ins of the liberal environment that are not made are known on the lazy side.** -/
theorem FwdAt.free_known {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x r l) : x.env.free ⊆ l.1 :=
  FwdAt.proof_free_known hat

/-- **The part of the liberal environment has no token at a name that the lazy side does not know**:
the clause `privTk` after `priv` grows by fresh names. -/
theorem FwdAt.privTk_fresh {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x r l) {B : Finset 𝔸} (hB : Disjoint B l.1) :
    Disjoint (tkn ((SSA.SC.Pool.Env.liberal M sem E F).part x.env)) (x.priv ∪ B) :=
  FwdAt.proof_privTk_fresh hat hB

end SSA.V086d6bf5.SC.Pool
