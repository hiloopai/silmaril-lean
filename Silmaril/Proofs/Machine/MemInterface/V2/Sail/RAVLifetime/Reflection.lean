module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Word
public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Laws

/-! Invert a raw scheduler turn when only the thread in the script can step.
At reads, all typed machine replies must agree with the byte in the script. -/

@[expose] public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Proofs

open _root_.SSA (Val St Thr)
open _root_.SSA.RAV
open LifetimeOwnership (Event Cell)
open Silmaril.X86.MemoryModel.Tso (Execution)
open SchedulerRA (value)

variable {X : Type} [SSA.Nom.Nominal Nat X]

def Only (σ : Pool X) (t : Nat) : Prop := ∀ i, σ.Enabled i → i = slot t

def Serial (σ : Pool X) (e : Event) (τ : Pool X) : Prop :=
  Request σ e τ ∧ match e with
    | .sync _ .finish => True
    | .sync t _ | .alloc t .. | .read t .. | .write t .. | .free t .. => Only σ t

private abbrev A := SSA.thrSig Nat Sig

private def Move (σ : Pool X) (s : Data) (B : Finset Nat) (q : Config X) (i : Thr Nat) :
    (k : A.Kind) → A.Arg k → (A.Ret k → Code X) → Prop
  | .inl k, v, κ => ∃ r U m, (mach Nat).ActStep ⟨k, (v, s.views.view i)⟩ s.mem B (r, U) m ∧
      Disjoint B (SSA.Nom.supp s.views) ∧ q = ((σ.setTree i (κ r), s.views.setView i U), m)
  | .inr .fork, _, κ => ∃ j, B = {j} ∧ Fresh s j ∧
      q = (((σ.setTree i (κ (.inl j))).addThr j (κ (.inr .unit)), s.views.setView (.inl j) (s.views.view i)), s.mem)
  | .inr .join, j, κ => q = (((σ.setTree i (κ .unit)).dropThr j,
      (s.views.setView i (s.views.view i ⊔ s.views.view (.inl j))).dropThr j), s.mem)
  | _, _, _ => True

private theorem witness {σ : Pool X} {s : Data} {B : Finset Nat} {q : Config X}
    (go : Step ((σ, s.views), s.mem) B q) :
    ∃ i k v κ, σ.tree i = some (SSA.Tree.node (R := A.R) ⟨k, v⟩ κ) ∧
      σ.Enabled i ∧ Move σ s B q i k v κ := by
  rcases s with ⟨V, m⟩
  rcases q with ⟨⟨τ, U⟩, u⟩
  cases go with
  | base node step _ hv => exact ⟨_, _, _, _, node, ⟨_, node, St.enabledT_base ..⟩, _, _, _, step, hv, rfl⟩
  | fork node _ hv hm => exact ⟨_, _, _, _, node, ⟨_, node, St.enabledT_fork ..⟩, _, rfl, ⟨hv, hm⟩, rfl⟩
  | join node ok => exact ⟨_, _, _, _, node, ⟨_, node, St.enabledT_join_iff.2 ok.not_joinWait⟩, rfl⟩
  | detach node _ => exact ⟨_, _, _, _, node, ⟨_, node, St.enabledT_detach ..⟩, trivial⟩
  | newlock node _ _ _ => exact ⟨_, _, _, _, node, ⟨_, node, St.enabledT_newlock ..⟩, trivial⟩
  | acquire node free =>
    exact ⟨_, _, _, _, node, ⟨_, node, St.enabledT_acquire_iff.2 (by simp [free])⟩, trivial⟩
  | release node _ => exact ⟨_, _, _, _, node, ⟨_, node, St.enabledT_release ..⟩, trivial⟩
  | destroy node _ => exact ⟨_, _, _, _, node, ⟨_, node, St.enabledT_destroy ..⟩, trivial⟩

private theorem move {σ : Pool X} {s : Data} {t : Nat} {B : Finset Nat} {q : Config X}
    {k : A.Kind} {v : A.Arg k} {κ : A.Ret k → Code X}
    (node : σ.tree (slot t) = some (SSA.Tree.node (R := A.R) ⟨k, v⟩ κ))
    (only : Only σ t) (go : Step ((σ, s.views), s.mem) B q) :
    Move σ s B q (slot t) k v κ := by
  obtain ⟨i, k', v', κ', act, en, step⟩ := witness go
  obtain rfl := only i en
  have eq := Option.some.inj (act.symm.trans node)
  have ek : k' = k := SSA.Tree.node_kind_eq eq
  subst k'
  obtain ⟨rfl, rfl⟩ := SSA.Tree.node_mk_inj eq
  exact step

private def Expected (s : Data) : Event → Prop
  | .read t c d => ∀ v z, s.acts t .read c.addr ∅ v z → v = value d
  | _ => True

private def Follows (s : Data) (es : List Event) : Prop :=
  es.foldr (fun e rest u => Expected u e ∧ ∀ z, Reply u e z → rest z) (fun _ => True) s

private theorem head {σ τ : Pool X} {s : Data} {e : Event} {q : Config X}
    (script : Serial σ e τ) (ok : Expected s e) (real : ∀ t, e ≠ .sync t .finish)
    (go : Step ((σ, s.views), s.mem) e.binder.toList.toFinset q) :
    ∃ z, Reply s e z ∧ q = ((τ, z.views), z.mem) := by
  obtain ⟨cmd, only⟩ := script
  cases cmd with
  | finish => exact (real _ rfl).elim
  | @alloc t c b κ node _ =>
    obtain ⟨r, U, m, act, hv, out⟩ := move node only go
    obtain ⟨_, phase, hit, sub, _⟩ := show _ from act
    have eq : {c.addr} = ({r} : Finset Nat) := (alloc_mem phase hit sub).1
    have hr : r = c.addr := Finset.singleton_inj.1 eq.symm
    subst r
    exact ⟨⟨_, m⟩, ⟨Finset.disjoint_singleton_left.1 hv, U, act, rfl⟩, out⟩
  | @read t c b κ node =>
    obtain ⟨v, U, m, act, _, out⟩ := move node only go
    let z : Data := ⟨s.views.setView (slot t) U, m⟩
    have answer : s.acts t .read c.addr ∅ v z := ⟨U, act, rfl⟩
    have eq := ok v z answer
    subst v
    exact ⟨z, answer, out⟩
  | write node | free node =>
    obtain ⟨r, U, m, act, _, out⟩ := move node only go
    cases r
    exact ⟨⟨_, m⟩, ⟨U, act, rfl⟩, out⟩
  | @fork t j κ node _ _ =>
    obtain ⟨a, eq, fresh, out⟩ := move node only go
    have ha : j = a := Finset.singleton_inj.1 eq
    subst a
    exact ⟨_, ⟨fresh.1, fresh.2, rfl⟩, out⟩
  | join node _ =>
    exact ⟨_, rfl, move node only go⟩

private theorem reflect {σ τ : Pool X} {s : Data} {es : List Event} {q : Config X}
    (script : Execution Serial σ es τ) (ok : Follows s es)
    (go : Execution Step ((σ, s.views), s.mem) (binders es) q) :
    ∃ z, Execution Reply s es z ∧ q = ((τ, z.views), z.mem) := by
  induction script generalizing s with
  | nil => cases go; exact ⟨s, .nil _, rfl⟩
  | @cons σ ρ τ e es node _ ih =>
    by_cases stop : ∃ t, e = .sync t .finish
    · obtain ⟨_, rfl⟩ := stop
      cases node.1
      obtain ⟨z, tail, eq⟩ := ih (ok.2 s rfl) go
      exact ⟨z, .cons rfl tail, eq⟩
    · have real := not_exists.1 stop
      have tape : binders (e :: es) = e.binder.toList.toFinset :: binders es := by
        cases e with
        | sync _ op => cases op <;> first | rfl | exact (real _ rfl).elim
        | _ => rfl
      rw [tape] at go
      cases go with
      | cons step rest =>
        obtain ⟨u, h, rfl⟩ := head node ok.1 real step
        obtain ⟨z, tail, eq⟩ := ih (ok.2 u h) rest
        exact ⟨z, .cons h tail, eq⟩

private theorem follows {a b n i j : Nat} (nz : j ≠ 0) (s : Data) : Follows s (word a b n i j 1) := by
  -- No read in the first lifetime. Start a new separated part at the second allocation.
  refine ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ =>
    ⟨trivial, fun _ _ => ⟨trivial, fun p _ => ?_⟩⟩⟩⟩⟩
  refine ⟨trivial, fun _ alloc => ⟨trivial, fun _ spawn => ⟨trivial, fun _ write =>
    ⟨trivial, fun _ ack => ⟨trivial, fun u join => ?_⟩⟩⟩⟩⟩
  obtain ⟨_, _, rfl⟩ := spawn
  cases ack
  subst u
  have born := after_alloc (fresh_of_alloc alloc) alloc
  have sent := holds_spawn born nz
  have back := holds_join (after_write sent write) nz nz.symm
  refine ⟨?_, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩
  rintro v z ⟨_, ⟨_, phase, hit, sub, _⟩, _⟩
  obtain ⟨_, l, W, eq, _⟩ := back
  have entry := eq ▸ wr_val_self p.mem b l l.property (value 1) W
  change @Eq (Val Nat) v (value 1)
  exact (read_mem entry phase hit sub).2.2.1.trans (Hist.lastVal_one ..)

theorem reflect_word {σ τ : Pool X} {s : Data} {a b n i j : Nat} {q : Config X}
    (nz : j ≠ 0) (script : Execution Serial σ (word a b n i j 1) τ)
    (go : Execution Step ((σ, s.views), s.mem) (binders (word a b n i j 1)) q) :
    ∃ z, Execution Reply s (word a b n i j 1) z ∧ q = ((τ, z.views), z.mem) :=
  reflect script (follows nz s) go

private theorem follows_prefix {s : Data} {xs ys : List Event} (h : Follows s (xs ++ ys)) :
    Follows s xs := by
  induction xs generalizing s with
  | nil => trivial
  | cons _ _ ih => exact ⟨h.1, fun u step => ih (h.2 u step)⟩

theorem reflect_prefix {σ τ ρ : Pool X} {s z : Data} {a b n i j : Nat} {xs ys : List Event}
    (nz : j ≠ 0) (pre : xs ++ ys = word a b n i j 1) (script : Execution Serial σ xs ρ)
    (go : Execution Step ((σ, s.views), s.mem) (binders xs) ((τ, z.views), z.mem)) :
    Runs σ s xs τ z := by
  have ok : Follows s xs := follows_prefix (ys := ys) (by rw [pre]; exact follows nz s)
  obtain ⟨u, rep, endpt⟩ := reflect script ok go
  have code : τ = ρ := congrArg (fun p => p.1.1) endpt
  have data : z = u := congrArg (fun p => Data.mk p.1.2 p.2) endpt
  subst τ
  subst z
  exact ⟨script.map id (fun cmd => cmd.1), rep⟩

theorem alone {σ : Pool X} (h : σ.thr.dom = ∅) : Only σ 0 := by
  rintro i ⟨p, hp, _⟩
  have mem := St.mem_threads.2 ⟨_, hp⟩
  dsimp only [St.threads] at mem
  change i = Thr.main
  simpa [h] using mem

private theorem either {σ : Pool X} {j : Nat} {i : Thr Nat}
    (h : σ.thr.dom = {j}) (en : σ.Enabled i) : i = Thr.main ∨ i = .inl j := by
  obtain ⟨_, hp, _⟩ := en
  have mem := St.mem_threads.2 ⟨_, hp⟩
  cases i with
  | inr _ => exact .inl rfl
  | inl k =>
    dsimp only [St.threads] at mem
    have eq : k = j := by simpa [h] using mem
    exact .inr (congrArg Sum.inl eq)

theorem waiting {σ : Pool X} {j : Nat} {κ : PUnit → Code X}
    (h : σ.thr.dom = {j}) (nz : j ≠ 0) (wait : σ.JoinWait j)
    (node : σ.tree Thr.main = some (SSA.Tree.node ⟨.inr .join, j⟩ κ)) : Only σ j := by
  intro i en
  rcases either h en with rfl | rfl
  · obtain ⟨_, ht, he⟩ := en
    rw [Option.some.inj (ht.symm.trans node)] at he
    exact (St.enabledT_join_iff.1 he wait).elim
  · exact (ite_eq_right nz).symm

theorem ready_main {σ : Pool X} {j : Nat}
    (h : σ.thr.dom = {j}) (ready : σ.JoinReady j) : Only σ 0 := by
  intro i en
  rcases either h en with rfl | rfl
  · rfl
  · obtain ⟨_, ht, he⟩ := en
    obtain ⟨_, _, hv, done⟩ := St.joinReady_iff.1 ready
    exact (he.1 (Option.some.inj (hv.symm.trans ht) ▸ done)).elim

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Proofs
