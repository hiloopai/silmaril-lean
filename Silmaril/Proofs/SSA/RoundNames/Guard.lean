module

public import Silmaril.SSA.RoundNames.Guard.Defs
import Silmaril.SSA.RoundNames.Repair.Thms
import Silmaril.Proofs.SSA.RoundNames.Routes
import Silmaril.SSA.Krishnaswami.Thread.PoolLawHeld.Thms

namespace SSA.Pool.RoundNames.Proofs
open _root_.SSA Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 Fml X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] {S : ActSig}
  {sem : Fml → Set (Part 𝔸 (Heap 𝔸) Fml)}

variable {G D : Finset 𝔸} {g g' r : Part 𝔸 (Heap 𝔸) Fml} {a : 𝔸} {T T' : Tbl 𝔸 (Heap 𝔸) Fml}

private theorem take_names_eq (act : TAct sem T g (.acquire a r) T' g') :
    a ∈ supp g ∧ supp (𝔸 := 𝔸) g' = supp g ∪ supp r := by
  obtain ⟨cl, _, _, _, orig, _, flipped, taken, _⟩ := act.acquire_inv
  rw [part_W1 Heap.w1 _ _ _ orig, part_W1 Heap.w1 _ _ _ taken, part_W1 Heap.w1 _ _ _ flipped,
    supp_cell, supp_cell]
  exact ⟨by simp, rfl⟩

private theorem put_names_eq (act : TAct sem T g (.release a r) T' g') :
    a ∈ supp g ∧ supp (𝔸 := 𝔸) g = supp g' ∪ supp r := by
  obtain ⟨cl, _, _, _, orig, _, _, sep, flipped, _⟩ := act.release_inv
  rw [part_W1 Heap.w1 _ _ _ orig, part_W1 Heap.w1 _ _ _ sep, part_W1 Heap.w1 _ _ _ flipped,
    supp_cell, supp_cell]
  exact ⟨by simp, by simp [LCell.setHeld, Finset.union_comm, Finset.union_left_comm]⟩

variable [Nominal 𝔸 X] {l : MvLbl 𝔸 (Heap 𝔸) Fml X}

private theorem perm_edit (π : FinPerm 𝔸) (fixes : ∀ x ∈ G, π x = x) (h : Edit G g l g') :
    Edit G (π • g) (π • l) (π • g') := by
  cases h with
  | take key eq =>
    apply Edit.take
    · rw [supp_smul]; exact Finset.mem_map.mpr ⟨_, key, rfl⟩
    · rw [supp_smul, supp_smul, supp_smul, eq, Finset.map_union]
  | put key eq =>
    apply Edit.put
    · rw [supp_smul]; exact Finset.mem_map.mpr ⟨_, key, rfl⟩
    · rw [supp_smul, supp_smul, supp_smul, eq, Finset.map_union]
  | write bound =>
    apply Edit.write
    rw [supp_smul, supp_smul, ← FinPerm.map_eq_of_fixes fixes, ← Finset.map_union]
    exact Finset.map_subset_map.mpr bound

private theorem bound_edit (h : Edit G g l g') (known : G ⊆ D) (before : supp g ⊆ D) :
    supp g' ⊆ D ∪ l.given ∧ l.names ⊆ D ∪ l.given := by
  cases h with
  | take key eq =>
    exact ⟨eq ▸ Finset.union_subset_union_left before,
      Finset.insert_subset (Finset.mem_union_left _ (before key)) Finset.subset_union_right⟩
  | put key eq =>
    have sub := Finset.union_subset_iff.mp (eq ▸ before)
    exact ⟨sub.1.trans Finset.subset_union_left,
      (Finset.insert_subset (before key) sub.2).trans Finset.subset_union_left⟩
  | write bound =>
    exact ⟨(bound.trans (Finset.union_subset known before)).trans Finset.subset_union_left,
      Finset.empty_subset _⟩

public theorem editor_named (G : Finset 𝔸) : (editor G Fml X).Named G where
  part _ _ _ := rfl
  move π fix _ _ _ _ _ _ h := by
    obtain ⟨rfl, rfl, rfl, h⟩ := h
    exact ⟨Finset.map_empty _, Finset.map_empty _, rfl, perm_edit π fix h⟩
  known _ _ _ _ _ _ h := h.1 ▸ Finset.empty_subset _
  fresh _ _ _ _ _ _ h := by cases h.2.2.2 <;> exact Finset.empty_subset _
  made _ _ _ _ _ _ _ sub prev h := by
    obtain ⟨rfl, _, _, edit⟩ := h
    obtain ⟨p, lab⟩ := bound_edit edit sub (supports_iff_supp.mp prev)
    rw [Finset.union_empty]
    exact ⟨supports_iff_supp.mpr p, MvLbl.supports_iff.mpr lab⟩

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {σ τ : Cfg 𝔸 S (Heap 𝔸) Fml X} {r' : Part 𝔸 (Heap 𝔸) Fml} {Q : Fml}

private theorem step_edit (known : Known (editor G Fml X) D σ g) (fit : Fits sem σ g)
    (edit : Edit G g l g') (move : Move sem σ g l τ g') (after : Fits sem τ g') :
    Edits sem G D σ g τ g' ∧ Known (editor G Fml X) D τ g' := by
  have ok : (editor G Fml X).move g ∅ ∅ l false g' := ⟨rfl, rfl, rfl, edit⟩
  obtain ⟨z, hz⟩ := fit
  have eq : D ∪ ∅ ∪ supp z.1 = D := by
    rw [Finset.union_empty, Finset.union_eq_left.mpr (known.supp_whole hz)]
  refine ⟨Relation.ReflTransGen.single ?_, ?_⟩
  · have edge := EMove.mk (D := D) (part := (editor G Fml X).part)
      (mv := fun q B N l q' => (editor G Fml X).move q B N l false q') hz ok move after
      (Finset.disjoint_empty_left _)
    rwa [eq] at edge
  · simpa using known.made ok move

private theorem direct_edit (known : Known (editor G Fml X) D σ g) (fit : Fits sem σ g)
    (repair : Repair sem σ g a Q r r') (names : supp r' ⊆ G ∪ supp r) :
    let done := σ.withTbl (σ.toTbl.lkIns a (Q, .free r'))
    Edits sem G D σ g done g ∧ Known (editor G Fml X) D done g ∧ Fits sem done g := by
  obtain ⟨g₁, g₂, get, fit₁, same, fit₂, put, fit₃⟩ := repair
  obtain ⟨key₁, take⟩ := take_names_eq get
  obtain ⟨key₂, leave⟩ := put_names_eq put
  have sub : supp g₂ ⊆ G ∪ supp g₁ := by
    rw [take, leave]
    exact Finset.union_subset (Finset.subset_union_left.trans Finset.subset_union_right)
      (names.trans (Finset.union_subset_union_right Finset.subset_union_right))
  obtain ⟨first, k₁⟩ := step_edit known fit (.take key₁ take)
    (.node (.node trivial get) (Finset.disjoint_empty_left _)) fit₁
  obtain ⟨mid, k₂⟩ := step_edit k₁ fit₁ (.write sub) (.quiet same.2) fit₂
  obtain ⟨last, k₃⟩ := step_edit k₂ fit₂ (.put key₂ leave)
    (.node (.node trivial put) (Finset.disjoint_empty_left _)) fit₃
  exact ⟨Relation.ReflTransGen.trans first (Relation.ReflTransGen.trans mid last), k₃, fit₃⟩

private theorem chain (path : LockPath sem a T g) (tbl : σ.toTbl = T)
    (known : Known (editor G Fml X) D σ g) (fit : Fits sem σ g)
    (free : T.lk.val a = some (Q, .free r)) (same : SameLayout r r') (ok : r' ∈ sem Q)
    (names : supp r' ⊆ G ∪ supp r) :
    let done := σ.withTbl (T.lkIns a (Q, .free r'))
    Edits sem G D σ g done g ∧ Known (editor G Fml X) D done g ∧ Fits sem done g := by
  induction path generalizing σ with
  | here share =>
    subst_vars
    exact direct_edit known fit ((repair_iff fit free same).mpr ⟨share, ok⟩) names
  | @under T g b p T' g' ne act _ ih =>
    subst T
    obtain ⟨_, hz⟩ := fit
    obtain ⟨R, held, guard, rfl⟩ := Held.of_acquire act hz.good
    let U := σ.toTbl.lkIns b (R, .held)
    let V := U.lkIns a (Q, .free r')
    have state : Fits sem (σ.withTbl U) g' := act.fitsAt_env trivial hz
    obtain ⟨key, sub⟩ := take_names_eq act
    obtain ⟨first, k₁⟩ := step_edit known ⟨_, hz⟩ (.take key sub)
      (.node (.node trivial act) (Finset.disjoint_empty_left _)) state
    have still : U.lk.val a = some (Q, .free r) := by simpa [U, Tbl.lkIns, ne.symm] using free
    obtain ⟨mid, k₂, f₂⟩ := ih (σ := σ.withTbl U) rfl k₁ state still
    have rh : V.lk.val b = some (R, .held) := by simp [V, U, Tbl.lkIns, ne]
    have undo := held.release rh
    have restored : V.lkIns b (R, .free p) = σ.toTbl.lkIns a (Q, .free r') := by
      unfold V U
      rw [Tbl.lkIns_comm ne.symm, Tbl.lkIns_lkIns, Tbl.lkIns_self guard]
    rw [restored] at undo
    have f₃ := undo.fitsAt_env (σ := σ.withTbl V) trivial f₂.choose_spec
    obtain ⟨key', sub'⟩ := put_names_eq undo
    obtain ⟨last, k₃⟩ := step_edit k₂ f₂ (.put key' sub')
      (.node (.node trivial undo) (Finset.disjoint_empty_left _)) f₃
    exact ⟨Relation.ReflTransGen.trans first (Relation.ReflTransGen.trans mid last), k₃, f₃⟩

/-- Open the guards, replace a payload, then close the guards in
reverse order. The original actor part and every other entry are
restored exactly. The added steps are unmarked and mint no names. -/
public theorem repair_path (path : LockPath sem a σ.toTbl g) (fit : Fits sem σ g)
    (free : σ.lk.val a = some (Q, .free r)) (same : SameLayout r r') (ok : r' ∈ sem Q)
    (names : supp r' ⊆ G ∪ supp r) (extra : G ⊆ D)
    (ks : Supports (↑D : Set 𝔸) σ) (kg : supp g ⊆ D) :
    let done := σ.withTbl (σ.toTbl.lkIns a (Q, .free r'))
    Edits sem G D σ g done g ∧ Known (editor G Fml X) D done g ∧ Fits sem done g := by
  have known : Known (editor G Fml X) D σ g :=
    ⟨(editor_named G).mono extra, ks, supports_iff_supp.mpr kg⟩
  exact chain path rfl known fit free same ok names

variable {M : Machine 𝔸 S (Heap 𝔸)}

omit [Nominal 𝔸 X] [∀ k, Nominal 𝔸 (S.Arg k)] in
/-- Forget the restriction to unmarked moves. -/
public theorem edits_reach (h : Edits sem G D σ g τ g') :
    (sys M sem (editor G Fml X)).Reach (D, σ, g) (D, τ, g') := by
  exact Relation.ReflTransGen.lift (fun u => (D, u)) (fun _ _ edge => .inr ⟨false, edge⟩) _ _ h

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- The finite read test detects even a share hidden along this path.
The same path can enable repair on the opposite side. -/
public theorem path_access {w : 𝔸} (path : LockPath sem a T g) (fit : Fits sem σ g)
    (tbl : σ.toTbl = T) (free : T.lk.val a = some (Q, .free r)) (has : w ∈ supp r) :
    Access sem w T g := by
  induction path generalizing σ with
  | here share =>
    subst_vars
    obtain ⟨_, take⟩ := can_acquire fit free share
    exact .hit .lock take has
  | @under T g b p U h ne take _ ih =>
    subst T
    have next := take.fitsAt_env trivial fit.choose_spec
    have same := (take.lkSet (ℓ := a) (by simpa [Lbl.lockOf] using ne) none).2
    exact .more .lock take (ih next rfl (same.trans free))

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- Use absence of potential disclosure to separate a free entry
from *every* share reachable by the outside, including its own. -/
public theorem separated_lock {w : 𝔸} (fit : Fits sem σ g) (absent : ¬ Access sem w σ.toTbl g)
    (free : σ.lk.val a = some (Q, .free r)) (has : w ∈ supp r) :
    a ∉ g.2.2.1.dom ∧ ∀ b ∈ g.2.2.1.dom, ¬ Relation.ReflTransGen (Guards σ.toTbl) b a := by
  have off : ¬ LockPath sem a σ.toTbl g := fun h => absent (path_access h fit rfl free has)
  exact ⟨fun share => off (.here share),
    fun b root path => off ((lockPath_iff fit).mpr ⟨b, root, path⟩)⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- A stopped thread containing the name has no outside handle. -/
public theorem separated_thread {w : 𝔸} (fit : Fits sem σ g) (absent : ¬ Access sem w σ.toTbl g)
    (stopped : σ.th.val a = some (Q, .stopped r)) (has : w ∈ supp r) :
    a ∉ g.2.1.dom := by
  intro handle
  obtain ⟨_, take⟩ := can_join fit stopped handle
  exact absent (.hit .thread take has)

end SSA.Pool.RoundNames.Proofs
