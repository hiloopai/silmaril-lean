theory WordLaws
imports Lem_word Lem_machine_word
begin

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

ML \<open>
  val laws = @{thms accumulator_fold digit_accumulator resize_zero complement_involution
    from_list clean_sequence shift_sequence complement resize_sequence
    signed_digits read_sequence write_sequence constructor_empty signed_list
    signed_roundtrip unbounded write_zero signed_division narrow_field
    left_sequence logical_sequence logical_difference padded_list bits_aux
    bits_length list_roundtrip extract_bit casts cast_agreement resize_byte update_bit narrow_update}
  val _ = if forall (fn th => null (Thm.hyps_of th) andalso Thm.nprems_of th = 0) laws
             andalso null (Thm_Deps.all_oracles laws)
          then () else error "open assumption or oracle in Word laws"
\<close>

end
