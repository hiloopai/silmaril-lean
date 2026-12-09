(type $bytes (array (mut i8)))
(type $b2 (array (mut i8)))
(type $ws (array (mut i16)))
(type $chars (array i8))
(type (func (result (ref $bytes))))
(type (func (result (ref $ws))))
(type (func (result (ref $chars))))
(func $a (result (ref $bytes))
  i32.const 97
  i32.const 98
  array.new_fixed $b2 2
)
(func $b (result (ref $ws))
  i32.const 104
  i32.const 233
  i32.const 55357
  i32.const 56832
  array.new_fixed $ws 4
)
(func $c (result (ref $chars))
  i32.const 120
  array.new_fixed $chars 1
)
(func $d (result (ref $bytes))
  i32.const 120
  array.new_fixed $b2 1
)
(func $e (result (ref $ws))
  i32.const 122
  array.new_fixed $ws 1
)
(func $f (result (ref $chars))
  i32.const 113
  array.new_fixed $chars 1
)
