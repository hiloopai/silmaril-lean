theory Inspect
  imports Garden Sprout Graft
begin

lemma rise_selector: "(case Rise p of Leaf _ \<Rightarrow> None | Rise y \<Rightarrow> Some y) = Some p"
  by simp

lemma back_selector: "(case Back xs of Load _ \<Rightarrow> None | Back ys \<Rightarrow> Some ys) = Some xs"
  by simp

lemma read_bud: "Client.read (bud x) = x"
  by (simp add: bud_def)

lemma read_back: "Client.read (Rise (a, Back xs)) = False"
  by simp

lemma hit: "Client.read (bud True)"
  by (simp add: read_bud)

lemma miss: "\<not> Client.read fallen"
  by (simp add: fallen_def)

lemma read_cases:
  "Client.read t = (case t of Leaf _ \<Rightarrow> False | Rise p \<Rightarrow>
    (case snd p of Load q \<Rightarrow> snd q | Back _ \<Rightarrow> False))"
  by (cases t) (auto split: knot3.splits prod.splits)

lemma higher_order:
  "\<forall>f :: vine2 list \<Rightarrow> bool. \<forall>xs. Client.read (bud (f xs)) = f xs"
  by (simp add: read_bud)

lemma read_plant: "Client.read (Garden.plant b) = b"
  by (cases b) (simp_all add: plant_def read_bud miss)

lemma read_swap: "Client.read (Garden.swap b) = (\<not> b)"
  by (cases b) (simp_all add: Garden.swap_def read_bud miss)

lemma distinct_results: "Garden.plant b \<noteq> Garden.swap b"
  by (metis read_plant read_swap)

lemma read_tip: "Client.read (Sprout.tip x) = False"
  by (simp add: Sprout.tip_def)

lemma pick_tip: "Sprout.pick d (Sprout.tip x) = x"
  by (simp add: Sprout.tip_def)

lemma pick_rise: "Sprout.pick d (Vine.Rise p) = d"
  by simp

lemma got: "Sprout.pick False (Sprout.tip True)"
  by (simp add: pick_tip)

lemma fetch_cases: "Graft.fetch d (t::'a Layers.vine) =
    (case t of Leaf0 _ \<Rightarrow> d | Rise0 p \<Rightarrow>
      (case snd p of Load0 q \<Rightarrow> snd q | Back0 _ \<Rightarrow> d))"
  by (cases t) (auto split: knot.splits prod.splits)

lemma fetch_grow: "Graft.fetch d (Graft.grow f (x::'a)) = x"
  by (simp add: Graft.grow_def)

lemma fetch_leaf: "Graft.fetch d (Layers.Leaf0 (x::'a)) = d"
  by simp

lemma fetch_back: "Graft.fetch d (Layers.Rise0 (f::'a, Layers.Back0 xs)) = d"
  by simp

fun lift_k :: "knot3 \<Rightarrow> (bool * bool) knot" where
  "lift_k (Load p) = Load0 p"
| "lift_k (Back xs) = Back0 xs"

fun lower_k :: "(bool * bool) knot \<Rightarrow> knot3" where
  "lower_k (Load0 p) = Load p"
| "lower_k (Back0 xs) = Back xs"

fun lift_v :: "vine2 \<Rightarrow> bool vine" where
  "lift_v (Leaf x) = Leaf0 x"
| "lift_v (Rise (f, k)) = Rise0 (f, lift_k k)"

fun lower_v :: "bool vine \<Rightarrow> vine2" where
  "lower_v (Leaf0 x) = Leaf x"
| "lower_v (Rise0 (f, k)) = Rise (f, lower_k k)"

lemma lower_lift_k: "lower_k (lift_k k) = k"
  by (cases k) simp_all

lemma lift_lower_k: "lift_k (lower_k k) = k"
  by (cases k) simp_all

lemma lower_lift_v: "lower_v (lift_v t) = t"
  by (induction t rule: lift_v.induct) (simp_all add: lower_lift_k)

lemma lift_lower_v: "lift_v (lower_v t) = t"
  by (induction t rule: lower_v.induct) (simp_all add: lift_lower_k)

lemma lift_bud: "lift_v (Client.bud x) = Graft.grow False x"
  by (simp add: Client.bud_def Graft.grow_def)

lemma fetch_lift: "Graft.fetch False (lift_v t) = Client.read t"
  by (induction t rule: lift_v.induct) (auto simp: fetch_cases read_cases split: knot3.splits)

lemma reject_fallen: "\<not> Graft.fetch False (lift_v Client.fallen)"
  by (simp add: fetch_lift miss)

lemma width_image: "range (\<lambda>t. (2::nat, lift_v t)) = {p. fst p = 2}"
proof
  show "range (\<lambda>t. (2::nat, lift_v t)) \<subseteq> {p. fst p = 2}" by auto
  show "{p. fst p = 2} \<subseteq> range (\<lambda>t. (2::nat, lift_v t))"
  proof
    fix p :: "nat * bool Layers.vine"
    assume "p \<in> {p. fst p = 2}"
    then have inv: "p = (2::nat, lift_v (lower_v (snd p)))"
      by (cases p) (simp add: lift_lower_v)
    show "p \<in> range (\<lambda>t. (2::nat, lift_v t))" by (rule range_eqI, rule inv)
  qed
qed

lemma width_miss: "(3, t) \<notin> range (\<lambda>x. (2::nat, lift_v x))"
  by (simp add: width_image)

lemmas checked_facts =
  vine2.case knot3.case bud_def fallen_def Client.read.simps read_bud read_back hit miss
  rise_selector back_selector read_cases higher_order
  Garden.plant_def Garden.swap_def read_plant read_swap distinct_results
  Sprout.tip_def Sprout.pick.simps read_tip pick_tip pick_rise got
  vine.case knot.case Graft.fetch.simps lift_k.simps lower_k.simps lift_v.simps lower_v.simps
  Graft.grow_def fetch_cases fetch_grow fetch_leaf fetch_back
  lower_lift_k lift_lower_k lower_lift_v lift_lower_v lift_bud fetch_lift reject_fallen width_image width_miss

thm checked_facts
thm_oracles checked_facts

ML_val \<open>
  fun expected p th =
    if Logic.varify_global p aconv Thm.prop_of th then ()
    else error ("Unexpected proposition: " ^ ML_Syntax.print_term (Thm.prop_of th))
  val _ = expected @{prop "Client.bud (x::bool) = Vine.Rise (False, Vine.Load (True, x))"} @{thm bud_def}
  val _ = expected @{prop "Client.read (Client.bud (x::bool)) = x"} @{thm read_bud}
  val _ = expected @{prop "Client.read (Vine.Rise (a, Vine.Back (xs::Vine.vine2 list))) = False"} @{thm read_back}
  val _ = expected @{prop "Client.read (Client.bud True)"} @{thm hit}
  val _ = expected @{prop "Client.fallen = Vine.Rise (True, Vine.Back [Vine.Leaf True])"} @{thm fallen_def}
  val _ = expected @{prop "\<not> Client.read Client.fallen"} @{thm miss}
  val _ = expected @{prop "(case Vine.Rise (p::bool * Vine.knot3) of
    Vine.Leaf _ \<Rightarrow> None | Vine.Rise y \<Rightarrow> Some y) = Some p"} @{thm rise_selector}
  val _ = expected @{prop "(case Vine.Back (xs::Vine.vine2 list) of
    Vine.Load _ \<Rightarrow> None | Vine.Back ys \<Rightarrow> Some ys) = Some xs"} @{thm back_selector}
  val _ = expected @{prop "Client.read (t::Vine.vine2) =
    (case t of Vine.Leaf _ \<Rightarrow> False | Vine.Rise p \<Rightarrow>
      (case snd p of Vine.Load q \<Rightarrow> snd q | Vine.Back _ \<Rightarrow> False))"} @{thm read_cases}
  val _ = expected @{prop "\<forall>f :: Vine.vine2 list \<Rightarrow> bool.
    \<forall>xs. Client.read (Client.bud (f xs)) = f xs"} @{thm higher_order}
  val _ = expected @{prop "Garden.plant (b::bool) = (if b then Client.bud True else Client.fallen)"} @{thm Garden.plant_def}
  val _ = expected @{prop "Garden.swap (b::bool) = (if b then Client.fallen else Client.bud True)"} @{thm Garden.swap_def}
  val _ = expected @{prop "Client.read (Garden.plant (b::bool)) = b"} @{thm read_plant}
  val _ = expected @{prop "Client.read (Garden.swap (b::bool)) = (\<not> b)"} @{thm read_swap}
  val _ = expected @{prop "Garden.plant (b::bool) \<noteq> Garden.swap b"} @{thm distinct_results}
  val _ = expected @{prop "Sprout.tip (x::bool) = Vine.Leaf x"} @{thm Sprout.tip_def}
  val _ = expected @{prop "Client.read (Sprout.tip (x::bool)) = False"} @{thm read_tip}
  val _ = expected @{prop "Sprout.pick (d::bool) (Sprout.tip (x::bool)) = x"} @{thm pick_tip}
  val _ = expected @{prop "Sprout.pick (d::bool) (Vine.Rise (p::bool * Vine.knot3)) = d"} @{thm pick_rise}
  val _ = expected @{prop "Sprout.pick False (Sprout.tip True)"} @{thm got}
  val _ = expected @{prop "Graft.grow (f::'a) x = Layers.Rise0 (f, Layers.Load0 (True, x))"} @{thm Graft.grow_def}
  val _ = expected @{prop "Graft.fetch d (t::'a Layers.vine) =
    (case t of Leaf0 _ \<Rightarrow> d | Rise0 p \<Rightarrow>
      (case snd p of Load0 q \<Rightarrow> snd q | Back0 _ \<Rightarrow> d))"} @{thm fetch_cases}
  val _ = expected @{prop "Graft.fetch d (Graft.grow f (x::'a)) = x"} @{thm fetch_grow}
  val _ = expected @{prop "Graft.fetch d (Layers.Leaf0 (x::'a)) = d"} @{thm fetch_leaf}
  val _ = expected @{prop "Graft.fetch d (Layers.Rise0 (f::'a, Layers.Back0 xs)) = d"} @{thm fetch_back}
  val _ = expected @{prop "lower_k (lift_k k) = k"} @{thm lower_lift_k}
  val _ = expected @{prop "lift_k (lower_k k) = k"} @{thm lift_lower_k}
  val _ = expected @{prop "lower_v (lift_v t) = t"} @{thm lower_lift_v}
  val _ = expected @{prop "lift_v (lower_v t) = t"} @{thm lift_lower_v}
  val _ = expected @{prop "lift_v (Client.bud x) = Graft.grow False x"} @{thm lift_bud}
  val _ = expected @{prop "Graft.fetch False (lift_v t) = Client.read t"} @{thm fetch_lift}
  val _ = expected @{prop "\<not> Graft.fetch False (lift_v Client.fallen)"} @{thm reject_fallen}
  val _ = expected @{prop "range (\<lambda>t. (2::nat, lift_v t)) = {p. fst p = 2}"} @{thm width_image}
  val _ = expected @{prop "(3, t) \<notin> range (\<lambda>x. (2::nat, lift_v x))"} @{thm width_miss}
  fun inspect th =
    let val n = Thm_Name.print (Thm.get_name_hint th)
    in if null (Thm_Deps.all_oracles [th]) andalso null (Thm.hyps_of th) andalso
        null (Thm.extra_shyps th) andalso null (Thm.tpairs_of th) andalso Thm.nprems_of th = 0
      then n ^ " " ^ ML_Syntax.print_term (Thm.full_prop_of th) ^ "\n"
      else error ("Unexpected dependencies in " ^ n)
    end
  (* Keep the original theorem names in the readback. *)
  val facts = @{thms vine2.case knot3.case bud_def fallen_def Client.read.simps read_bud read_back hit miss
    rise_selector back_selector read_cases higher_order
    Garden.plant_def Garden.swap_def read_plant read_swap distinct_results
    Sprout.tip_def Sprout.pick.simps read_tip pick_tip pick_rise got
    vine.case knot.case Graft.fetch.simps lift_k.simps lower_k.simps lift_v.simps lower_v.simps
    Graft.grow_def fetch_cases fetch_grow fetch_leaf fetch_back
    lower_lift_k lift_lower_k lower_lift_v lift_lower_v lift_bud fetch_lift reject_fallen width_image width_miss}
  val _ = File.write (Path.append (Resources.master_directory @{theory}) (Path.ext "txt" (Path.basic "terms")))
    (String.concat (map inspect facts))
\<close>

end
