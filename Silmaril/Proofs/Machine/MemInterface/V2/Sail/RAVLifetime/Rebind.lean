module

public import Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Workers.Thms
import Silmaril.SSA.KrishnaswamiDec16.RA.SchedNom.Thms

/-! Move just the two child IDs of an existing offered word.
No permutation of a Sail address, generation, layout, or payload is needed. -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Proofs
open _root_.SSA.Nom LifetimeOwnership RaceUB
open _root_.SSA (Val St Thr)
open Silmaril.X86.MemoryModel.Tso (Execution)
open MixedScheduler (Site)
open SchedulerRA (value)

private noncomputable def site (π : FinPerm Nat) (q : Site (Val Nat)) : Site (Val Nat) :=
  ⟨π • q.pool, q.known.map π.toEmbedding⟩

private def turn (π : FinPerm Nat) : Event → Event
  | .alloc t c d => .alloc (π t) c d
  | .read t c d => .read (π t) c d
  | .write t c d => .write (π t) c d
  | .free t c => .free (π t) c
  | .sync t (.spawn j) => .sync (π t) (.spawn (π j))
  | .sync t (.join j) => .sync (π t) (.join (π j))
  | .sync t op => .sync (π t) op

private def fixed (π : FinPerm Nat) : Event → Prop
  | .alloc _ c _ | .read _ c _ | .write _ c _ | .free _ c => π c.addr = c.addr
  | .sync _ (.spawn _) | .sync _ (.join _) | .sync _ .finish => True
  | _ => False

variable {π : FinPerm Nat} {e : Event} {q z : Site (Val Nat)}

private theorem tid (zero : π 0 = 0) (t : Thr Nat) : π (SSA.Pool.tid 0 t) = SSA.Pool.tid 0 (π • t) := by
  cases t
  · rfl
  · exact zero

private theorem issue (zero : π 0 = 0) (fix : fixed π e) (act : Issue 0 q e z) :
    Issue 0 (site π q) (turn π e) (site π z) := by
  cases act with
  | @alloc t c b κ node known out =>
    change π c.addr = c.addr at fix
    have nd := St.tree_smul_node node π
    have fresh := SSA.not_mem_supp_smul out π
    rw [fix] at fresh
    have unknown : c.addr ∉ (site π q).known := by
      simpa only [site, FinPerm.mem_map, FinPerm.inv_apply_of_fixes fix] using known
    simp only [turn, site, tid zero, St.smul_setTree, Finset.map_union,
      Finset.map_singleton, FinPerm.toEmbedding_apply, fix]
    have go := Issue.alloc (root := 0) (q := site π q) (i := π • t) (c := c) (b := b) nd unknown fresh
    change Issue 0 _ _ ⟨(π • q.pool).setTree (π • t) (π • κ (π⁻¹ c.addr)), _⟩ at go
    rw [FinPerm.inv_apply_of_fixes fix] at go
    exact go
  | @free t c κ node =>
    change π c.addr = c.addr at fix
    have nd := St.tree_smul_node node π
    change (π • q.pool).tree (π • t) =
      some (SSA.Tree.node ⟨.inl (.inl .free), π c.addr⟩ (fun _ => π • κ .unit)) at nd
    rw [fix] at nd
    simp only [turn, site, tid zero, St.smul_setTree]
    exact Issue.free (q := site π q) (c := c) (i := π • t) nd
  | read act =>
    cases act with
    | mem h =>
      cases h
      rename_i c b t κ node
      change π c.addr = c.addr at fix
      have nd := St.tree_smul_node node π
      change (π • q.pool).tree (π • t) =
        some (SSA.Tree.node ⟨.inl (.inl .read), π c.addr⟩ (fun v => π • κ (π⁻¹ • v))) at nd
      rw [fix] at nd
      simp only [turn, site, tid zero, St.smul_setTree]
      exact Issue.read (.mem (.read (i := π • t) (b := b) nd))
  | write act =>
    cases act with
    | mem h =>
      cases h
      rename_i c b t κ node
      change π c.addr = c.addr at fix
      have nd := St.tree_smul_node node π
      change (π • q.pool).tree (π • t) =
        some (SSA.Tree.node ⟨.inl (.inl .write), (π c.addr, value b)⟩ (fun _ => π • κ .unit)) at nd
      rw [fix] at nd
      simp only [turn, site, tid zero, St.smul_setTree]
      exact Issue.write (.mem (.write (i := π • t) (b := b) nd))
  | sync h =>
    cases h with
    | acquire | release => cases fix
    | @fork t a f node fresh known =>
      have out : π a ∉ (site π q).known := by simpa [site, FinPerm.mem_map] using known
      have go := MixedScheduler.Issue.fork (root := 0) (q := site π q) (i := π • t)
        (St.tree_smul_node node π) (SSA.not_mem_supp_smul fresh π) out
      simp only [turn, site, tid zero, St.smul_addThr, St.smul_setTree, Finset.map_union,
        Finset.map_singleton, FinPerm.toEmbedding_apply]
      apply Issue.sync
      change MixedScheduler.Issue 0 _ _ ⟨((π • q.pool).setTree (π • t)
        (π • f (.inl (π⁻¹ (π a))))).addThr (π a) (π • f (.inr .unit)), _⟩ at go
      rw [FinPerm.inv_apply_self] at go
      exact go
    | @join t a f node ready =>
      simp only [turn, site, tid zero, St.smul_dropThr, St.smul_setTree]
      exact Issue.sync (.join (q := site π q) (i := π • t) (a := π a)
        (St.tree_smul_node node π) (St.joinReady_smul.2 ready))
    | @finish t v node done =>
      have eq : (π • q.pool).tree (π • t) = some (π • v) := by rw [St.smul_tree, node]; rfl
      simp only [turn, tid zero]
      exact Issue.sync (.finish (q := site π q) (i := π • t) eq (SSA.ended_smul.2 done))

private def world (φ : FinPerm Nat) (w : Protocol.World Nat) : Protocol.World Nat :=
  { w with status := fun t => w.status (φ⁻¹ t) }

private theorem update (w : Protocol.World Nat) (t : Nat) (v : Protocol.Status) :
    world π { w with status := Function.update w.status t v } =
      { world π w with status := Function.update (world π w).status (π t) v } := by
  unfold world
  congr 1
  funext u
  by_cases h : u = π t
  · subst u; simp
  · have ne : π⁻¹ u ≠ t := fun hh => h ((FinPerm.apply_inv_self _ _).symm.trans (congrArg π hh))
    simp [ne, h]

private theorem ready {w u : Protocol.World Nat} (fix : fixed π e)
    (h : MixedScheduler.Ready w e.action u) :
    MixedScheduler.Ready (world π w) (turn π e).action (world π u) := by
  cases e with
  | read t | alloc t | write t | free t =>
    obtain ⟨live, room, eq⟩ := h
    subst u
    exact ⟨by change w.status (π⁻¹ (π t)) = _; rw [FinPerm.inv_apply_self]; exact live, room, rfl⟩
  | sync t op =>
    have atId (i : Nat) : (world π w).status (π i) = w.status i := by simp [world]
    cases op with
    | acquire | release => cases fix
    | spawn | join | finish =>
      dsimp only [turn, Event.action, MixedScheduler.Ready, Protocol.next] at h ⊢
      simp only [atId, ← update]
      split at h <;> simp_all

private noncomputable def cut (φ : FinPerm Nat) (q : Cut (Val Nat)) : Cut (Val Nat) :=
  ⟨site φ q.site, world φ q.world, q.ledger⟩

private theorem offers {p v : Cut (Val Nat)} {es : List Event} (zero : π 0 = 0)
    (ok : ∀ e ∈ es, fixed π e) (h : Execution (Offer 0) p es v) :
    Execution (Offer 0) (cut π p) (es.map (turn π)) (cut π v) := by
  induction h with
  | nil => exact .nil _
  | @cons q z _ e es step _ ih =>
    have fix := ok e (by simp)
    refine .cons (t := cut π z) ⟨issue zero fix step.issue, ready fix step.ready, ?_, ?_⟩
      (ih fun x hx => ok x (List.mem_cons_of_mem _ hx))
    · cases e with
      | sync _ op => cases op <;> trivial
      | _ => exact step.admits
    · cases e with
      | sync _ op => cases op <;> exact step.next
      | _ => exact step.next

private theorem calls {h k : Alloc.Heap} {es : List Event} (r : Execution Calls h es k) :
    Execution Calls h (es.map (turn π)) k := by
  induction r with
  | nil => exact .nil _
  | @cons _ _ _ e _ act _ ih =>
    refine .cons ?_ ih
    cases e with
    | sync _ op => cases op <;> exact act
    | _ => exact act

private theorem move_two {D : Finset Nat} {u v i j : Nat}
    (hu : u ∉ D) (hv : v ∉ D) (hi : i ∉ D) (hj : j ∉ D) (old : u ≠ v) (new : i ≠ j) :
    ∃ φ : FinPerm Nat, φ u = i ∧ φ v = j ∧ ∀ x ∈ D, φ x = x := by
  let f := FinPerm.swap u i
  have left : f u = i := FinPerm.swap_apply_left ..
  have fix (x) (h : x ∈ D) : f x = x :=
    FinPerm.swap_apply_of_ne_of_ne (by grind) (by grind)
  have ne : i ≠ f v := fun e => old (f.injective (left.trans e))
  refine ⟨FinPerm.swap (f v) j * f, ?_, by simp, ?_⟩
  · rw [FinPerm.mul_apply, left, FinPerm.swap_apply_of_ne_of_ne ne new]
  · intro x hx
    rw [FinPerm.mul_apply, fix x hx]
    exact FinPerm.swap_apply_of_ne_of_ne
      (fun e => hv (f.injective ((fix x hx).trans e) ▸ hx)) (by grind)

private theorem reentry (g : SSA.Heap Nat) (h : Alloc.Heap)
    (fix : ∀ x ∈ insert 0 (supp g), π x = x) :
    cut π (Workers.entry g h) = Workers.entry g h := by
  let q := Workers.entry g h
  obtain ⟨_, _, _, _, rel, _, sub, _⟩ := Workers.certified g
  have eq : π • q.site.pool = q.site.pool := rel.corr.supports π (fun x hx => fix x (sub hx))
  have known : q.site.known.map π.toEmbedding = q.site.known := FinPerm.map_eq_of_fixes fix
  have zero : π 0 = 0 := fix 0 (by simp)
  have parent : world π MixedScheduler.parent = MixedScheduler.parent := by
    unfold world MixedScheduler.parent Protocol.initial
    congr 1
    funext x
    have iff0 : π⁻¹ x = 0 ↔ x = 0 :=
      ⟨fun e => (FinPerm.apply_inv_self _ _).symm.trans ((congrArg π e).trans zero),
       fun e => by subst x; exact FinPerm.inv_apply_of_fixes zero⟩
    simp [iff0]
  change Cut.mk (Site.mk _ _) (world π MixedScheduler.parent) _ = q
  rw [eq, known, parent]
  rfl

theorem generate {g : SSA.Heap Nat} {h : Alloc.Heap} {a b i j : Nat}
    (first : Handoff.Compatible g h a) (second : Handoff.Compatible g h b) (ne : a ≠ b)
    (hi : i ∉ insert a (insert b (insert 0 (supp g))))
    (hj : j ∉ insert a (insert b (insert 0 (supp g)))) (diff : i ≠ j) :
    ∃ z, Execution (Offer 0) (Workers.entry g h) (Workers.word a b h.table.next i j) z ∧
      Execution Calls h (Workers.word a b h.table.next i j) (Handoff.result (Handoff.result h)) := by
  obtain ⟨u, v, z, _, _, _, run, _, _, _, path, _⟩ := Workers.runs first second ne
  obtain ⟨nd, outside, _⟩ := fresh_binders run
  change [u, a, b, v].Nodup at nd
  change Disjoint [u, a, b, v].toFinset (insert 0 (supp g)) at outside
  have hu := Finset.disjoint_left.1 outside (show u ∈ [u, a, b, v].toFinset by simp)
  have hv := Finset.disjoint_left.1 outside (show v ∈ [u, a, b, v].toFinset by simp)
  simp at nd
  obtain ⟨φ, one, two, fix⟩ := move_two (u := u) (v := v) (by simp [hu]; grind) (by simp [hv]; grind)
    hi hj (by grind) diff
  have zero := fix 0 (by simp)
  have fa := fix a (by simp)
  have fb := fix b (by simp)
  have hs : ∀ e ∈ Workers.word a b h.table.next u v, fixed φ e := by
    dsimp only [Workers.word, Workers.first, Handoff.word]
    simp [fixed, fa, fb]
  have word_eq : (Workers.word a b h.table.next u v).map (turn φ) = Workers.word a b h.table.next i j := by
    dsimp only [Workers.word, Workers.first, Handoff.word]
    simp [turn, zero, one, two]
  have o := offers zero hs run
  rw [word_eq, reentry g h (fun x hx => fix x (by simp [hx]))] at o
  exact ⟨_, o, word_eq ▸ calls (π := φ) (erase path).2.2⟩

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Proofs
