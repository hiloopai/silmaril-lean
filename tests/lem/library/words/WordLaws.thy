theory WordLaws
imports Lem_word Lem_machine_word
begin

lemma machine_sizes:
  "size_itself (x :: 'a::len itself) = LENGTH('a)"
  "size_test_fn (w :: 'a::len word) = LENGTH('a)"
  by (simp_all add: size_itself_def size_test_fn_def)

lemma accumulator_fold:
  "integerFromBoolListAux a bs = foldl (\<lambda>i b. 2*i + (if b then 1 else 0)) a bs"
  by (induction a bs rule: integerFromBoolListAux.induct) (simp_all add: mult.commute)

fun digits :: "nat \<Rightarrow> bool list" where
  "digits n = (if n = 0 then [] else (n mod 2 = 1) # digits (n div 2))"

declare digits.simps [simp del] boolListFromNatural.simps [simp del]

lemma digit_accumulator:
  "boolListFromNatural a n = rev a @ digits n"
proof (induction a n rule: boolListFromNatural.induct)
  case (1 a n)
  show ?case
    using 1 by (subst boolListFromNatural.simps, subst digits.simps) auto
qed

lemma resize_zero:
  "resizeBitSeq (Some 0) x = cleanBitSeq x"
  by (cases "cleanBitSeq x") (auto simp: resizeBitSeq_def split: option.splits)

lemma complement_involution:
  "bitSeqNot (bitSeqNot x) = x"
  by (cases x) (simp add: comp_def)

lemma constructor_empty:
  "bitSeqFromBoolList xs = None \<longleftrightarrow> xs = []"
  by (cases xs) (auto simp: bitSeqFromBoolList_def split: prod.splits)

definition unsigned :: "bool list \<Rightarrow> int" where
  "unsigned bs = integerFromBoolListAux 0 (rev bs)"

lemma unsigned_cons [simp]:
  "unsigned (b # bs) = 2 * unsigned bs + (if b then 1 else 0)"
  by (simp add: unsigned_def accumulator_fold)

lemma unsigned_digits:
  "unsigned (digits n) = int n"
proof (induction n rule: digits.induct)
  case (1 n)
  have rep: "int n = 2 * int (n div 2) + int (n mod 2)"
    by presburger
  have rem: "int (n mod 2) = (if n mod 2 = 1 then 1 else 0)"
    by presburger
  have zero: "unsigned [] = 0" by (simp add: unsigned_def)
  show ?case
    using 1 rep rem zero by (subst digits.simps) auto
qed

lemma signed_list:
  "integerFromBoolList (s,bs) =
    (if s then - (unsigned (map Not bs) + 1) else unsigned bs)"
  by (simp add: unsigned_def)

declare integerFromBoolList.simps [simp del]

lemma signed_roundtrip:
  "integerFromBoolList (boolListFromInteger i) = i"
  by (cases "i < 0") (auto simp: boolListFromInteger_def signed_list comp_def
                            digit_accumulator unsigned_digits abs_if)

lemma split_tail: "snd (splitWhile_tr p xs a) = List.dropWhile p xs"
  by (induction xs arbitrary: a) auto

lemma drop_while: "Lem_list.dropWhile p xs = List.dropWhile p xs"
  by (simp add: Lem_list.dropWhile_def splitWhile_def split_tail)

lemma trim_signed:
  "integerFromBoolList (s,rev (dropWhile ((=) s) xs)) =
   integerFromBoolList (s,rev xs)"
  by (induction xs) (auto simp: drop_while signed_list unsigned_def accumulator_fold rev_map)

lemma unbounded:
  "integerFromBitSeq (bitSeqFromInteger None i) = i"
proof -
  obtain s bs where e: "boolListFromInteger i = (s,bs)" by (cases "boolListFromInteger i") auto
  have "integerFromBitSeq (bitSeqFromInteger None i) = integerFromBoolList (s,bs)"
    by (simp add: e integerFromBitSeq_def bitSeqFromInteger_def resizeBitSeq_def trim_signed)
  also have "... = i" using e signed_roundtrip by metis
  finally show ?thesis .
qed

lemma write_zero:
  "bitSeqFromInteger (Some 0) i = bitSeqFromInteger None i"
  by (cases "boolListFromInteger i") (simp add: bitSeqFromInteger_def resizeBitSeq_def)

lemma signed_division:
  "a sdiv b = (if b = 0 then 0 else word_of_int (sint a sdiv sint b))"
  for a b :: "'a::len word"
  by (simp add: sdiv_word_def signed_divide_int_def)

lemma extract_bit:
  "bit (Word.slice lo x :: 'b::len word) j \<longleftrightarrow> j < LENGTH('b) \<and> bit x (lo + j)"
  for x :: "'a::len word"
proof (cases "lo \<le> LENGTH('a)")
  case True
  then have "j + LENGTH('a) - (LENGTH('a) - lo) = lo + j" by arith
  then show ?thesis by (auto simp: bit_slice_iff dest: bit_imp_le_length)
next
  case False
  then show ?thesis by (auto simp: bit_slice_iff dest: bit_imp_le_length)
qed

lemma update_bit:
  "bit (Lem.word_update x lo hi y) j \<longleftrightarrow>
    j < LENGTH('a) \<and> (if j < lo then bit x j
     else if j < lo + LENGTH('b) then bit y (j-lo)
     else bit x (hi+1+(j-lo-LENGTH('b))))"
  for x :: "'a::len word" and y :: "'b::len word"
proof (cases "j < LENGTH('a)")
  case False
  then show ?thesis by (auto dest: bit_imp_le_length)
next
  case True
  let ?xs = "rev (to_bl x)"
  let ?ys = "rev (to_bl y)"
  let ?bs = "take lo ?xs @ ?ys @ drop (hi+1) ?xs"
  have eq: "Lem.word_update x lo hi y = of_bl (rev ?bs)"
    unfolding Lem.word_update_def word_size Let_def
    by (simp add: rev_take rev_drop)
  have bits: "bit (Lem.word_update x lo hi y) j \<longleftrightarrow> ?bs ! j \<and> j < length ?bs"
    using True by (simp only: eq bit_of_bl_iff rev_rev_ident length_rev) simp
  have suffix: "bit x (d+k) \<Longrightarrow> drop d ?xs ! k" for d k
    using bit_imp_le_length [of x "d+k"]
    by (auto simp: nth_rev_to_bl)
  show ?thesis
    using True suffix [of "hi+1" "j-lo-LENGTH('b)"]
    by (auto simp: bits nth_append nth_rev_to_bl min_def dest: bit_imp_le_length)
qed

lemma narrow_update:
  "Lem.word_update (0 :: 8 word) 0 1 (255 :: 8 word) = 255"
  by code_simp

lemma casts:
  "(ucast x :: 'b::len word) = word_of_int (uint x) \<and>
   (scast x :: 'b word) = word_of_int (sint x)"
  for x :: "'a::len word"
  by (simp only: ucast_eq scast_eq conjI refl)

lemma cast_agreement:
  "(scast x :: 'b::len word) = ucast x \<longleftrightarrow>
    LENGTH('b) \<le> LENGTH('a) \<or> \<not> bit x (LENGTH('a) - 1)"
  for x :: "'a::len word"
proof
  assume "(scast x :: 'b word) = ucast x"
  then have "bit (scast x :: 'b word) LENGTH('a) = bit (ucast x :: 'b word) LENGTH('a)"
    by simp
  then show "LENGTH('b) \<le> LENGTH('a) \<or> \<not> bit x (LENGTH('a) - 1)"
    by (auto simp: bit_word_scast_iff bit_word_ucast_iff)
next
  assume "LENGTH('b) \<le> LENGTH('a) \<or> \<not> bit x (LENGTH('a) - 1)"
  then show "(scast x :: 'b word) = ucast x"
    by (intro bit_word_eqI) (auto simp: bit_word_scast_iff bit_word_ucast_iff dest: bit_imp_le_length)
qed

lemma resize_byte:
  "word_of_int (integerFromBitSeq (resizeBitSeq (Some 8)
    (bitSeqFromInteger (Some 4) (sint (15 :: 4 word))))) = (255 :: 8 word) \<and>
   (scast (15 :: 4 word) :: 8 word) = 255 \<and>
   (ucast (15 :: 4 word) :: 8 word) = 15"
  by code_simp

lemma narrow_field:
  "(Word.slice 0 (255 :: 8 word) :: 8 word) = 255"
  by code_simp

lemma split_last_aux:
  "dest_init_aux a b xs = (rev a @ butlast (b#xs), last (b#xs))"
  by (induction xs arbitrary: a b) simp_all

lemma split_last:
  "dest_init bs = (if bs = [] then None else Some (butlast bs, last bs))"
  by (cases bs) (simp_all add: split_last_aux)

lemma from_list:
  "bitSeqFromBoolList bs =
    (if bs = [] then None else Some (BitSeq (Some (length bs)) (last bs) (butlast bs)))"
  by (simp add: bitSeqFromBoolList_def split_last)

definition trimmed :: "nat option \<Rightarrow> bool \<Rightarrow> bool list \<Rightarrow> bool list" where
  "trimmed len s bs = rev (List.dropWhile ((=) s)
    (rev (case len of None \<Rightarrow> bs | Some n \<Rightarrow> take (n - 1) bs)))"

declare cleanBitSeq.simps [simp del]

lemma clean_sequence:
  "cleanBitSeq (BitSeq len s bs) = BitSeq len s (trimmed len s bs)"
  by (cases len) (simp_all add: cleanBitSeq.simps trimmed_def drop_while)

lemma shift_sequence:
  "bitSeqArithmeticShiftRight (BitSeq len s bs) n =
    BitSeq len s (trimmed len s (drop n (trimmed len s bs)))"
  by (simp add: bitSeqArithmeticShiftRight_def clean_sequence)

lemma left_sequence:
  "bitSeqShiftLeft (BitSeq len s bs) n =
    BitSeq len s (trimmed len s (replicate n False @ bs))"
  by (simp add: clean_sequence)

lemma logical_sequence:
  "bitSeqLogicalShiftRight (BitSeq len s bs) n =
    (if n = 0 then BitSeq len s (trimmed len s bs)
     else case len of
           None \<Rightarrow> bitSeqArithmeticShiftRight (BitSeq len s bs) n
         | Some k \<Rightarrow> BitSeq len False (trimmed len False (drop n (trimmed len s bs) @ replicate k s)))"
  by (cases len) (simp_all add: bitSeqLogicalShiftRight_def clean_sequence shift_sequence)

lemma logical_difference:
  "integerFromBitSeq (bitSeqLogicalShiftRight (BitSeq (Some 4) True []) 2) = 7 \<and>
   (15 :: 4 word) >> 2 = 3"
  by code_simp

lemma complement:
  "bitSeqNot (BitSeq len s bs) = BitSeq len (\<not>s) (map Not bs)"
  by simp

lemma resize_sequence:
  "resizeBitSeq dst (BitSeq len s bs) =
    (let xs = trimmed len s bs in
     case dst of None \<Rightarrow> BitSeq dst s xs
     | Some n \<Rightarrow>
         if (case len of None \<Rightarrow> False | Some m \<Rightarrow> m \<le> n) then BitSeq dst s xs
         else let ys = take n (xs @ [s]) in
              if ys = [] then BitSeq len s xs else
                BitSeq dst (last ys) (trimmed dst (last ys) (butlast ys)))"
  by (cases dst; cases len) (auto simp: resizeBitSeq_def clean_sequence split_last Let_def)

lemma signed_digits:
  "boolListFromInteger i =
    (if i < 0 then (True,map Not (digits (nat (- (i+1))))) else (False,digits (nat i)))"
  by (cases "i < 0") (auto simp: boolListFromInteger_def digit_accumulator abs_if)

lemma read_sequence:
  "integerFromBitSeq (BitSeq len s bs) = integerFromBoolList (s,trimmed len s bs)"
  by (simp add: integerFromBitSeq_def clean_sequence)

lemma write_sequence:
  "bitSeqFromInteger len i =
    (if i < 0 then resizeBitSeq len (BitSeq None True (map Not (digits (nat (- (i+1))))))
     else resizeBitSeq len (BitSeq None False (digits (nat i))))"
  by (simp add: bitSeqFromInteger_def signed_digits)

declare boolListFrombitSeqAux.simps [simp del]

lemma bits_aux:
  "boolListFrombitSeqAux n s bs = take n bs @ replicate (n - length bs) s"
  by (induction n arbitrary: bs; subst boolListFrombitSeqAux.simps) (auto split: list.splits)

lemma padded_list:
  "boolListFrombitSeq n (BitSeq len s bs) = take n bs @ replicate (n - length bs) s"
  by (simp add: bits_aux)

lemma bits_length:
  "length (boolListFrombitSeq n bs) = n"
  by (cases bs) (auto simp: bits_aux min_def)

fun magnitude :: "bool list \<Rightarrow> nat" where
  "magnitude [] = 0"
| "magnitude (b#bs) = 2 * magnitude bs + (if b then 1 else 0)"

lemma unsigned_magnitude:
  "unsigned bs = int (magnitude bs)"
proof (induction bs)
  case Nil
  show ?case by (simp add: unsigned_def)
qed auto

lemma drop_last:
  "List.dropWhile p (xs @ [b]) =
    (if List.dropWhile p xs = [] \<and> p b then [] else List.dropWhile p xs @ [b])"
  by (induction xs) auto

lemma trim_cons:
  "trimmed None s (b#bs) =
    (if trimmed None s bs = [] \<and> b = s then [] else b # trimmed None s bs)"
  by (auto simp: trimmed_def drop_last)

lemma trim_nil: "trimmed None s [] = []"
  by (simp add: trimmed_def)

lemma digits_nil: "digits n = [] \<longleftrightarrow> n = 0"
  by (subst digits.simps) auto

lemma digits_magnitude:
  "digits (magnitude bs) = trimmed None False bs"
proof (induction bs)
  case Nil
  then show ?case by (simp add: digits_nil trim_nil)
next
  case (Cons b bs)
  show ?case
    by (cases b; subst digits.simps)
       (auto simp: trim_cons Cons.IH[symmetric] digits_nil)
qed

lemma trim_flip:
  "map Not (trimmed None False (map Not bs)) = trimmed None True bs"
  by (induction bs) (auto simp: trim_nil trim_cons)

lemma list_roundtrip:
  "boolListFromInteger (integerFromBoolList (s,bs)) = (s,trimmed None s bs)"
  by (cases s) (auto simp: signed_digits signed_list unsigned_magnitude digits_magnitude trim_flip)

lemma signed_nil: "integerFromBoolList (s,[]) = (if s then -1 else 0)"
  by (simp add: signed_list unsigned_def)

lemma signed_cons:
  "integerFromBoolList (s,b#bs) = 2 * integerFromBoolList (s,bs) + (if b then 1 else 0)"
  by (auto simp: signed_list)

lemma signed_bound:
  "length bs \<le> k \<Longrightarrow>
    - (2 ^ k) \<le> integerFromBoolList (s,bs) \<and> integerFromBoolList (s,bs) < 2 ^ k"
proof (induction k arbitrary: bs)
  case 0
  then show ?case by (simp add: signed_nil)
next
  case (Suc k)
  show ?case
  proof (cases bs)
    case Nil
    have "0 < (2::int) ^ Suc k" by simp
    then show ?thesis unfolding Nil signed_nil by (split if_split; linarith)
  next
    case (Cons b xs)
    then have "length xs \<le> k" using Suc.prems by simp
    from Suc.IH [OF this] show ?thesis by (auto simp: Cons signed_cons power_Suc)
  qed
qed

lemma trimmed_length: "length (trimmed (Some n) s bs) \<le> n - 1"
  using length_dropWhile_le [of "((=) s)" "rev (take (n - 1) bs)"] by (simp add: trimmed_def)

lemma trimmed_short:
  "length bs \<le> n - 1 \<Longrightarrow>
    integerFromBoolList (s,trimmed (Some n) s bs) = integerFromBoolList (s,bs)"
  by (simp add: trimmed_def trim_signed flip: drop_while)

(* Retain at most k+1 bits and read the last one as the new sign. *)
definition cut :: "nat \<Rightarrow> bool \<Rightarrow> bool list \<Rightarrow> int" where
  "cut k s bs = (let ys = take (Suc k) (bs @ [s]) in integerFromBoolList (last ys, butlast ys))"

lemma cut_multiple:
  "\<exists>d. integerFromBoolList (s,bs) = cut k s bs + 2 ^ Suc k * d"
proof (induction k arbitrary: bs)
  case 0
  then show ?case
  proof (cases bs)
    case Nil
    then show ?thesis by (intro exI[of _ 0]) (simp add: cut_def)
  next
    case (Cons b xs)
    then show ?thesis
      by (intro exI[of _ "integerFromBoolList (s,xs) + (if b then 1 else 0)"])
         (auto simp: cut_def signed_nil signed_cons)
  qed
next
  case (Suc k)
  show ?case
  proof (cases bs)
    case Nil
    then show ?thesis by (intro exI[of _ 0]) (simp add: cut_def)
  next
    case (Cons b xs)
    obtain d where eq: "integerFromBoolList (s,xs) = cut k s xs + 2 ^ Suc k * d"
      using Suc.IH by blast
    have "cut (Suc k) s (b#xs) = 2 * cut k s xs + (if b then 1 else 0)"
      by (cases xs) (simp_all add: cut_def Let_def signed_cons)
    then show ?thesis by (intro exI[of _ d]) (simp add: Cons signed_cons eq power_Suc algebra_simps)
  qed
qed

lemma cut_fits:
  "length (butlast (take (Suc k) (bs @ [s]))) \<le> k"
  by simp

lemma read_trimmed:
  "length xs \<le> n - 1 \<Longrightarrow> integerFromBitSeq (BitSeq (Some n) s (trimmed (Some n) s xs)) =
    integerFromBoolList (s,xs)"
  by (metis read_sequence trimmed_short trimmed_length)

lemma resize_multiple:
  "\<exists>d. integerFromBitSeq x = integerFromBitSeq (resizeBitSeq (Some (Suc k)) x) + 2 ^ Suc k * d"
proof (cases x)
  case (BitSeq len s bs)
  let ?xs = "trimmed len s bs"
  show ?thesis
  proof (cases "\<exists>m. len = Some m \<and> m \<le> Suc k")
    case True
    then obtain m where m: "len = Some m" "m \<le> Suc k" by blast
    have "length ?xs \<le> k" using m trimmed_length [of m s bs] by simp
    then show ?thesis by (intro exI[of _ 0]) (simp add: BitSeq resize_sequence read_sequence m trimmed_short)
  next
    case False
    let ?ys = "take (Suc k) (?xs @ [s])"
    have y: "?ys \<noteq> []" by (cases ?xs) auto
    have short: "length (butlast ?ys) \<le> Suc k - 1" by (simp add: cut_fits)
    have "integerFromBitSeq (resizeBitSeq (Some (Suc k)) x) = cut k s ?xs"
      using False y read_trimmed [OF short, of "last ?ys"] by (cases len)
        (auto simp: BitSeq resize_sequence Let_def cut_def)
    then show ?thesis using cut_multiple [of s ?xs k] BitSeq read_sequence by metis
  qed
qed

lemma resize_word:
  "(word_of_int (integerFromBitSeq (resizeBitSeq (Some LENGTH('a)) x)) :: 'a::len word) =
    word_of_int (integerFromBitSeq x)"
proof -
  obtain k where k: "LENGTH('a) = Suc k" by (cases "LENGTH('a)") simp_all
  obtain d where eq: "integerFromBitSeq x =
    integerFromBitSeq (resizeBitSeq (Some LENGTH('a)) x) + 2 ^ LENGTH('a) * d"
    using resize_multiple [of x k] by (simp only: k) blast
  show ?thesis by (simp add: word_of_int_eq_iff take_bit_eq_mod eq)
qed

lemma resized_length:
  "\<exists>s bs. resizeBitSeq (Some (Suc k)) x = BitSeq (Some (Suc k)) s bs"
proof (cases x)
  case (BitSeq len s bs)
  have "take (Suc k) (trimmed len s bs @ [s]) \<noteq> []" by simp
  then show ?thesis by (auto simp: BitSeq resize_sequence Let_def)
qed

lemma signed_width:
  "sint (word_of_int (integerFromBitSeq (BitSeq (Some LENGTH('a)) s bs)) :: 'a::len word) =
   integerFromBitSeq (BitSeq (Some LENGTH('a)) s bs)"
proof -
  let ?i = "integerFromBitSeq (BitSeq (Some LENGTH('a)) s bs)"
  let ?k = "LENGTH('a) - 1"
  have bound: "-(2 ^ ?k) \<le> ?i \<and> ?i < 2 ^ ?k"
    unfolding read_sequence by (rule signed_bound [OF trimmed_length])
  have "2 ^ LENGTH('a) = 2 * (2 :: int) ^ ?k" by (cases "LENGTH('a)") auto
  then have "0 \<le> ?i + 2 ^ ?k" "?i + 2 ^ ?k < 2 ^ LENGTH('a)" using bound by linarith+
  then show ?thesis by (simp add: int_word_sint)
qed

lemma resize_signed:
  "integerFromBitSeq (resizeBitSeq (Some LENGTH('a)) x) =
    sint (word_of_int (integerFromBitSeq x) :: 'a::len word)"
proof -
  obtain k where "LENGTH('a) = Suc k" by (cases "LENGTH('a)") simp_all
  then obtain s bs where "resizeBitSeq (Some LENGTH('a)) x = BitSeq (Some LENGTH('a)) s bs"
    using resized_length [of k x] by metis
  then show ?thesis by (metis signed_width resize_word)
qed

lemma write_signed:
  "integerFromBitSeq (bitSeqFromInteger (Some LENGTH('a)) i) = sint (word_of_int i :: 'a::len word)"
proof -
  obtain s bs where eq: "boolListFromInteger i = (s,bs)" by (cases "boolListFromInteger i") auto
  have "integerFromBitSeq (BitSeq None s bs) = integerFromBoolList (s,bs)"
    by (simp add: read_sequence trimmed_def trim_signed flip: drop_while)
  then show ?thesis using signed_roundtrip [of i]
    by (simp add: bitSeqFromInteger_def eq resize_signed)
qed

lemma resize_cast:
  "(word_of_int (integerFromBitSeq (resizeBitSeq (Some LENGTH('b))
     (bitSeqFromInteger (Some LENGTH('a)) (sint x)))) :: 'b::len word) = scast x"
  for x :: "'a::len word"
  by (simp only: resize_word write_signed scast_eq) simp

lemma resize_unsigned_iff:
  "(word_of_int (integerFromBitSeq (resizeBitSeq (Some LENGTH('b))
     (bitSeqFromInteger (Some LENGTH('a)) (sint x)))) :: 'b::len word) = ucast x \<longleftrightarrow>
    LENGTH('b) \<le> LENGTH('a) \<or> \<not> bit x (LENGTH('a) - 1)"
  for x :: "'a::len word"
  by (simp only: resize_cast cast_agreement)

lemma drop_twice: "List.dropWhile p (List.dropWhile p xs) = List.dropWhile p xs"
  by (induction xs) auto

lemma trimmed_again:
  "trimmed None s (trimmed l s bs) = trimmed l s bs"
  by (simp add: trimmed_def drop_twice)

lemma trimmed_inside:
  "length xs \<le> n - 1 \<Longrightarrow> trimmed (Some n) s xs = trimmed None s xs"
  by (simp add: trimmed_def)

lemma trimmed_twice:
  "trimmed (Some n) s (trimmed (Some n) s bs) = trimmed (Some n) s bs"
  by (metis trimmed_inside trimmed_again trimmed_length)

(* Recover the entire cleaned constructor, including its length and prefix. *)
lemma write_read:
  "bitSeqFromInteger (Some (Suc k)) (integerFromBitSeq (BitSeq (Some (Suc k)) s bs)) =
    cleanBitSeq (BitSeq (Some (Suc k)) s bs)"
proof -
  let ?xs = "trimmed (Some (Suc k)) s bs"
  have "length ?xs \<le> k" using trimmed_length [of "Suc k" s bs] by simp
  then have take: "take (Suc k) (?xs @ [s]) = ?xs @ [s]" by simp
  show ?thesis
    by (simp add: read_sequence bitSeqFromInteger_def list_roundtrip trimmed_again resize_sequence
                  clean_sequence Let_def take trimmed_twice del: take_append)
qed

lemma resize_clean:
  "cleanBitSeq (resizeBitSeq (Some (Suc k)) x) = resizeBitSeq (Some (Suc k)) x"
proof (cases x)
  case (BitSeq len s bs)
  have "take (Suc k) (trimmed len s bs @ [s]) \<noteq> []" by simp
  moreover have "trimmed (Some (Suc k)) s (trimmed (Some m) s bs) = trimmed (Some m) s bs"
    if "m \<le> Suc k" for m
  proof -
    have "length (trimmed (Some m) s bs) \<le> Suc k - 1"
      using trimmed_length [of m s bs] that by arith
    then show ?thesis by (simp only: trimmed_inside trimmed_again)
  qed
  ultimately show ?thesis
    by (cases len) (auto simp: BitSeq clean_sequence resize_sequence Let_def trimmed_twice)
qed

lemma represent_project:
  "bitSeqFromInteger (Some LENGTH('a)) (sint (word_of_int (integerFromBitSeq x) :: 'a::len word)) =
    resizeBitSeq (Some LENGTH('a)) x"
proof -
  obtain k where "LENGTH('a) = Suc k" by (cases "LENGTH('a)") simp_all
  then show ?thesis
    using resized_length [of k x] resize_signed [where 'a='a, of x]
    by (metis write_read resize_clean)
qed

lemma project_represent:
  "word_of_int (integerFromBitSeq (bitSeqFromInteger (Some LENGTH('a)) (sint x))) = x"
  for x :: "'a::len word"
  by (simp add: write_signed)

lemma exact_iff:
  "bitSeqFromInteger (Some LENGTH('a)) (sint (word_of_int (integerFromBitSeq x) :: 'a::len word)) = x
     \<longleftrightarrow> cleanBitSeq x = x \<and> (\<exists>s bs. x = BitSeq (Some LENGTH('a)) s bs)"
proof -
  obtain k where "LENGTH('a) = Suc k" by (cases "LENGTH('a)") simp_all
  then show ?thesis
    unfolding represent_project
    by (intro iffI) (metis resized_length resize_clean, auto simp: resize_sequence clean_sequence)
qed

lemma unary_sequence:
  "bitSeqArithUnaryOp f (BitSeq l s xs) =
    bitSeqFromInteger l (f (integerFromBitSeq (BitSeq l s xs)))"
  by (simp add: bitSeqArithUnaryOp_def)

lemma power_sequence:
  "bitSeqPow (BitSeq l s xs) n =
    bitSeqFromInteger l (integerFromBitSeq (BitSeq l s xs) ^ n)"
  by (simp add: bitSeqPow_def unary_sequence)

lemma binary_sequence:
  "bitSeqArithBinOp f (BitSeq l s xs) (BitSeq r t ys) =
    bitSeqFromInteger (if l = None \<or> r = None then None else Some (max (the l) (the r)))
      (f (integerFromBitSeq (BitSeq l s xs)) (integerFromBitSeq (BitSeq r t ys)))"
  by (cases l; cases r) (simp_all add: bitSeqArithBinOp_def)

lemma binary_signed:
  "max n m = LENGTH('a) \<longrightarrow>
    integerFromBitSeq (bitSeqArithBinOp f (BitSeq (Some n) s xs) (BitSeq (Some m) t ys)) =
      sint (word_of_int (f (integerFromBitSeq (BitSeq (Some n) s xs))
        (integerFromBitSeq (BitSeq (Some m) t ys))) :: 'a::len word)"
  by (simp add: binary_sequence write_signed)

lemma binary_unbounded:
  "l = None \<or> r = None \<or> (l = Some 0 \<and> r = Some 0) \<longrightarrow>
    integerFromBitSeq (bitSeqArithBinOp f (BitSeq l s xs) (BitSeq r t ys)) =
      f (integerFromBitSeq (BitSeq l s xs)) (integerFromBitSeq (BitSeq r t ys))"
  by (auto simp: binary_sequence write_zero unbounded)

lemma division_difference:
  "integerFromBitSeq (bitSeqDiv (bitSeqFromInteger (Some 8) (-11))
     (bitSeqFromInteger (Some 8) 4)) = -3 \<and>
   sint ((-11 :: 8 word) sdiv 4) = -2"
  by code_simp

lemma integer_operators:
  "bitSeqDiv x y = bitSeqArithBinOp (div) x y \<and> bitSeqMod x y = bitSeqArithBinOp (mod) x y"
  by (simp add: bitSeqDiv_def bitSeqMod_def)

lemma div_agrees:
  "j \<noteq> 0 \<longrightarrow>
    ((word_of_int (i div j) :: 'a::len word) = word_of_int (i sdiv j) \<longleftrightarrow>
      j dvd i \<or> (0 \<le> i \<longleftrightarrow> 0 \<le> j))"
  by (subst divide_int_eq_signed_divide_int) (auto simp: sgn_if of_bool_def)

lemma written_length:
  "\<exists>s xs. bitSeqFromInteger (Some LENGTH('a::len)) i = BitSeq (Some LENGTH('a)) s xs"
proof -
  obtain k where e: "LENGTH('a) = Suc k" by (cases "LENGTH('a)") simp_all
  show ?thesis by (cases "boolListFromInteger i") (simp add: bitSeqFromInteger_def e resized_length)
qed

lemma binary_projection:
  "(word_of_int (integerFromBitSeq (bitSeqArithBinOp f
       (bitSeqFromInteger (Some LENGTH('a)) (sint x))
       (bitSeqFromInteger (Some LENGTH('a)) (sint y)))) :: 'a word) =
    word_of_int (f (sint x) (sint y))"
  for x y :: "'a::len word"
proof -
  let ?w = "bitSeqFromInteger (Some LENGTH('a))"
  have pair: "bitSeqArithBinOp f (?w i) (?w j) =
    ?w (f (integerFromBitSeq (?w i)) (integerFromBitSeq (?w j)))" for i j
  proof -
    obtain s xs where a: "?w i = BitSeq (Some LENGTH('a)) s xs" using written_length by blast
    obtain t ys where b: "?w j = BitSeq (Some LENGTH('a)) t ys" using written_length by blast
    show ?thesis by (simp add: a b binary_sequence)
  qed
  show ?thesis by (simp add: pair write_signed)
qed

lemma division_machine_iff:
  "y \<noteq> 0 \<longrightarrow>
   (word_of_int (integerFromBitSeq (bitSeqDiv
     (bitSeqFromInteger (Some LENGTH('a)) (sint x))
     (bitSeqFromInteger (Some LENGTH('a)) (sint y)))) = x sdiv y \<longleftrightarrow>
    sint y dvd sint x \<or> (0 \<le> sint x \<longleftrightarrow> 0 \<le> sint y))"
  for x y :: "'a::len word"
  by (simp add: bitSeqDiv_def binary_projection signed_division div_agrees)

lemma division_machine_zero:
  "word_of_int (integerFromBitSeq (bitSeqDiv
    (bitSeqFromInteger (Some LENGTH('a)) (sint x))
    (bitSeqFromInteger (Some LENGTH('a)) (sint (0 :: 'a word))))) = x sdiv 0"
  for x :: "'a::len word"
  by (simp only: bitSeqDiv_def binary_projection signed_division) simp

lemma paired_bits:
  "bitSeqBinopAux f s xs t ys =
    map2 f (xs @ replicate (length ys - length xs) s)
           (ys @ replicate (length xs - length ys) t)"
  by (induction f s xs t ys rule: bitSeqBinopAux.induct) simp_all

lemma bitwise_sequence:
  "cleanBitSeq x = BitSeq l s xs \<and> cleanBitSeq y = BitSeq r t ys \<longrightarrow>
    bitSeqBinop f x y =
      cleanBitSeq (BitSeq (if l = None \<or> r = None then None else Some (max (the l) (the r)))
        (f s t) (map2 f (xs @ replicate (length ys - length xs) s)
                         (ys @ replicate (length xs - length ys) t)))"
  by (cases l; cases r) (simp_all add: bitSeqBinop_def paired_bits)

lemma bitwise_operators:
  "bitSeqAnd = bitSeqBinop (\<and>) \<and> bitSeqOr = bitSeqBinop (\<or>) \<and>
   bitSeqXor = bitSeqBinop (\<lambda>a b. a \<noteq> b)"
  by (simp add: bitSeqAnd_def bitSeqOr_def bitSeqXor_def)

ML \<open>
  val laws = @{thms machine_sizes accumulator_fold digit_accumulator resize_zero complement_involution
    from_list clean_sequence shift_sequence complement resize_sequence
    signed_digits read_sequence write_sequence constructor_empty signed_list
    signed_roundtrip unbounded write_zero signed_division narrow_field
    left_sequence logical_sequence logical_difference padded_list bits_aux
    bits_length list_roundtrip extract_bit casts cast_agreement resize_byte update_bit narrow_update
    resize_multiple resize_word resize_signed write_signed resize_cast resize_unsigned_iff
    project_represent represent_project exact_iff
    unary_sequence power_sequence binary_sequence binary_signed binary_unbounded division_difference
    integer_operators binary_projection division_machine_iff division_machine_zero
    paired_bits bitwise_sequence bitwise_operators}
  val _ = if forall (fn th => null (Thm.hyps_of th) andalso Thm.nprems_of th = 0) laws
             andalso null (Thm_Deps.all_oracles laws)
          then () else error "open assumption or oracle in Word laws"
\<close>

end
