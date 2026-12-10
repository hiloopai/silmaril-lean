module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Defs
public import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Terms

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Proofs
open Packet Relations Event WitnessSmt InstalledOrder

open Silmaril.Logic.Smt

variable {fs gs : Table}

def Agree (fs gs : Table) (r : SE) := ∀ n ∈ atoms r, fs.lookup n = gs.lookup n

private theorem flat (xs : List SE) : atomsList xs = xs.flatMap atoms := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [atomsList,ih,List.flatMap_cons]

private theorem sub {xs : List SE} {x : SE} (h : Agree fs gs (.list xs))
    (m : x ∈ xs) : Agree fs gs x := by
  intro n hn
  apply h
  rw [atoms,flat]
  exact List.mem_flatMap.mpr ⟨x,m,hn⟩

private theorem leaf {n : String} (h : Agree fs gs (.atom n)) :
    fs.lookup n = gs.lookup n := h n (by simp [atoms])

private theorem app {n : String} (h : fs.lookup n = gs.lookup n) (args : List Packed) :
    applyOp fs n args = applyOp gs n args := by unfold applyOp; rw [h]

private theorem traverse {α β : Type} {f g : α → Option β} {xs : List α}
    (h : ∀ a ∈ xs, f a = g a) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.mapM_cons,List.mapM_cons,h a (.head _),ih (fun x m => h x (.tail _ m))]

private theorem reify_eq (env : Locals) (k : Nat) (r : SE) (h : Agree fs gs r) :
    reify fs env k r = reify gs env k r := by
  induction k generalizing env r with
  | zero => rfl
  | succ k ih =>
    unfold reify
    split <;> try rfl
    · unfold atom
      rw [leaf h]
    · rename_i eq
      cases Nat.succ.inj eq
      congr 1
      · apply traverse
        intro b m
        split
        · split
          · have subrhs := sub (sub (sub h (.tail _ (.head _))) m) (.tail _ (.head _))
            rw [ih _ _ subrhs]
          · rfl
        · rfl
      · funext a
        rw [ih _ _ (sub h (.tail _ (.tail _ (.head _))))]
    · rename_i eq
      cases Nat.succ.inj eq
      congr 1
      · exact traverse fun _ m => ih _ _ (sub h (.tail _ m))
      · exact funext (app (leaf (sub h (.head _))))

private theorem alternatives_eq (env : Locals) (k : Nat) (r : SE) (h : Agree fs gs r) :
    alternatives fs env k r = alternatives gs env k r := by
  induction k generalizing env r with
  | zero => rfl
  | succ k ih =>
    unfold alternatives
    split <;> try rfl
    · unfold atom
      rw [leaf h]
    · rename_i eq
      cases Nat.succ.inj eq
      dsimp only
      congr 1
      · funext locals
        rw [ih _ _ (sub h (.tail _ (.tail _ (.head _))))]
      · apply congrArg products
        apply List.map_congr_left
        intro b m
        split
        · have subrhs := sub (sub (sub h (.tail _ (.head _))) m) (.tail _ (.head _))
          rw [ih _ _ subrhs]
        · rfl
    · rename_i eq
      cases Nat.succ.inj eq
      rw [ih _ _ (sub h (.tail _ (.head _)))]
    · rename_i eq
      cases Nat.succ.inj eq
      congr 1
      · funext args
        unfold applications
        split <;> try rfl
        rw [app (leaf (sub h (.head _)))]
      · apply congrArg products
        exact List.map_congr_left fun _ m => ih _ _ (sub h (.tail _ m))

theorem resolve_eq (r : SE) (h : Agree fs gs r) : resolve fs r = resolve gs r := by
  unfold resolve formula
  rw [reify_eq _ _ _ h,alternatives_eq _ _ _ h]

variable {s : Bodies} {c : Extension} {rs : Rows}

theorem extendsBindings (inv : inventoryOK fs = true)
    (b : gs.map (fun p => fs.lookup p.1) = gs.map (fun p => some p.2)) :
    Extends gs fs := by
  constructor
  · intro n f h
    obtain ⟨l,r,h,_⟩ := List.lookup_eq_some_iff.mp h
    apply List.map_eq_map_iff.mp b (n,f)
    rw [h]
    exact List.mem_append_right _ (.head _)
  · intro n num
    apply List.lookup_eq_none_iff.mpr
    intro p hp
    have fresh := List.all_eq_true.mp (Bool.and_eq_true_iff.mp inv).2 p hp
    by_cases e : n = p.1
    · rw [e,Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp fresh).1] at num
      contradiction
    · exact bne_iff_ne.mpr e

theorem extendsTable (a : Admits s fs) : Extends s.table fs :=
  extendsBindings a.inventory a.bindings

abbrev eval {t : Ty} (c : Extension) (x : Term t) := x.eval c .e0 .e0

theorem lookupIn (a : Extends gs fs) (c : Extension) {r : SE} {t : Ty} {x : Term t}
    (ok : reify gs [] 24 r = some ⟨t,x⟩) : value fs c t r = some (eval c x) := by
  unfold value
  rw [weaken a _ _ _ _ ok]
  simp [expect,eval]

theorem lookup (a : Admits s fs) (c : Extension) {r : SE} {t : Ty} {x : Term t}
    (ok : reify s.table [] 24 r = some ⟨t,x⟩) : value fs c t r = some (eval c x) :=
  lookupIn (extendsTable a) c ok

/-- Every truth used below is an inversion of a member of the
selected ordered stream. -/
structure Evidence (s : Bodies) (fs : Table) (c : Extension) : Prop where
  admitted : Admits s fs
  sat : Satisfied fs c families.flatten

theorem atTruthIn (a : Extends gs fs) (sat : Satisfied fs c rs)
    {k : Nat} {x : T} (ok : (rs[k]?.bind fun r => formula gs r.2) = some x) : eval c x = true := by
  obtain ⟨r,hit,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨t,typed,holds⟩ := sat r (List.mem_of_getElem? hit)
  obtain ⟨p,raw,eq⟩ := Option.bind_eq_some_iff.mp ok
  have clean : formula fs r.2 = some x := by
    unfold formula
    rw [weaken a _ _ _ _ raw]
    exact eq
  unfold resolve at typed
  rw [clean] at typed
  cases typed
  exact holds

theorem atTruth (a : Admits s fs) (sat : Satisfied fs c rs)
    {k : Nat} {x : T} (ok : atF s rs k = some x) : eval c x = true :=
  atTruthIn (k := k) (extendsTable a) sat ok

variable (h : Evidence s fs c)
include h

theorem truth {k : Nat} {x : T} (family : rs ∈ families) (ok : atF s rs k = some x) :
    eval c x = true :=
  atTruth h.admitted (fun r hr => h.sat r (List.mem_flatten.mpr ⟨rs,family,hr⟩)) ok

theorem rfTruth {r : Nat × SE} {x : T} (mem : r ∈ inverse)
    (ok : resolve s.table r.2 = some x) : eval c x = true := by
  obtain ⟨t,typed,holds⟩ := h.sat r (List.mem_flatten.mpr ⟨inverse,.head _,mem⟩)
  have agree : Agree fs s.table r.2 := fun n hn =>
    List.map_eq_map_iff.mp h.admitted.scope n
      (List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨r,mem,hn⟩))
  rw [resolve_eq _ agree,ok] at typed
  cases typed
  exact holds

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Proofs
