module

public import Silmaril.Calculi.ForspMaps.Defs

public section
namespace Silmaril.Calculi.Forsp.Map.Proofs

variable {S D P W S' D' P' W' S'' D'' P'' W'' : Type}
variable (f : Map S D P W S' D' P' W') (g : Map S' D' P' W' S'' D'' P'' W'')

mutual
  theorem idObj (v : Obj S D P) : (Map.id (W := W)).obj v = v := by
    cases v with
    | pair a b i => simp only [obj, idObj a, idObj b]
    | closure a e i => simp only [obj, idObj a, idEnv e]
    | nil | sym | data | prim => rfl
  termination_by structural v

  theorem idEnv (e : Env S D P) : (Map.id (W := W)).env e = e := by
    cases e with
    | nil => rfl
    | cons xv es =>
      obtain ⟨x, v⟩ := xv
      simp only [env, idObj v, idEnv es]
      rfl
  termination_by structural e
end

mutual
  theorem compObj (v : Obj S D P) : g.obj (f.obj v) = (g.comp f).obj v := by
    cases v with
    | pair a b i => simp only [obj, compObj a, compObj b]
    | closure a e i => simp only [obj, compObj a, compEnv e]
    | nil | sym | data | prim => rfl
  termination_by structural v

  theorem compEnv (e : Env S D P) : g.env (f.env e) = (g.comp f).env e := by
    cases e with
    | nil => rfl
    | cons xv es =>
      obtain ⟨x, v⟩ := xv
      simp only [env, compObj v, compEnv es]
      rfl
  termination_by structural e
end

theorem lookupEnv [DecidableEq S] [DecidableEq S'] (hi : Function.Injective f.sym)
    (x : S) (e : Env S D P) :
    lookup (f.sym x) (f.env e) = (lookup x e).map f.obj := by
  induction e with
  | nil => rfl
  | cons xv es ih =>
    obtain ⟨y, v⟩ := xv
    by_cases h : x = y <;> simp [env, lookup, hi.eq_iff, h, ih]

mutual
  theorem objEq (hs : Function.Injective f.sym) (hd : Function.Injective f.data)
      (hp : Function.Injective f.prim) (v u : Obj S D P) : f.obj v = f.obj u ↔ v = u := by
    cases v <;> cases u
    case pair.pair x y i x' y' j =>
      simp only [obj, Obj.pair.injEq, objEq hs hd hp x x', objEq hs hd hp y y']
    case closure.closure x e i x' e' j =>
      simp only [obj, Obj.closure.injEq, objEq hs hd hp x x', envEq hs hd hp e e']
    all_goals simp [obj, hs.eq_iff, hd.eq_iff, hp.eq_iff]
  termination_by structural v

  theorem envEq (hs : Function.Injective f.sym) (hd : Function.Injective f.data)
      (hp : Function.Injective f.prim) (e d : Env S D P) : f.env e = f.env d ↔ e = d := by
    cases e <;> cases d
    case cons.cons xv es yu ds =>
      obtain ⟨x, v⟩ := xv
      obtain ⟨y, u⟩ := yu
      simp only [env, List.cons.injEq, Prod.mk.injEq, hs.eq_iff, objEq hs hd hp v u, envEq hs hd hp es ds]
    all_goals simp [env]
  termination_by structural e
end

theorem resultInjective (hs : Function.Injective f.sym) (hd : Function.Injective f.data)
    (hp : Function.Injective f.prim) (hw : Function.Injective f.world) : Function.Injective f.result := by
  have ho := objEq f hs hd hp
  have he := envEq f hs hd hp
  have hk (k l : List (Obj S D P × Env S D P)) : f.frames k = f.frames l ↔ k = l :=
    List.map_inj_right (by rintro ⟨_, _⟩ ⟨_, _⟩; simp [Prod.map, ho, he])
  have hst (s t : ListStore S D P W) : f.store s = f.store t ↔ s = t := by
    cases s; cases t
    simp [store, he, List.map_inj_right (fun v u => (ho v u).mp), hw.eq_iff]
  have hctrl (x y : Control S D P) : f.control x = f.control y ↔ x = y := by
    cases x <;> cases y <;> simp [control, ho]
  have hc (c d : ListConfig S D P W) : f.config c = f.config d ↔ c = d := by
    cases c; cases d
    simp [config, hctrl, hst, hk]
  have hf (x y : Fault S) : f.fault x = f.fault y ↔ x = y := by
    cases x <;> cases y <;> simp [fault, hs.eq_iff]
  intro u v
  cases u <;> cases v <;> simp [result, hc, hst, hf]

end Silmaril.Calculi.Forsp.Map.Proofs
