(module
  (func (export "i32ops") (param i32 i32) (result i32)
    local.get 0 local.get 1 i32.add
    local.get 1 i32.sub local.get 0 i32.mul
    local.get 1 i32.div_s local.get 1 i32.div_u
    local.get 1 i32.rem_s local.get 1 i32.rem_u
    local.get 1 i32.and local.get 1 i32.or local.get 1 i32.xor
    local.get 1 i32.shl local.get 1 i32.shr_s local.get 1 i32.shr_u
    local.get 1 i32.rotl local.get 1 i32.rotr
    i32.clz i32.ctz i32.popcnt i32.extend8_s i32.extend16_s i32.eqz
    local.get 0 i32.eq local.get 0 i32.ne local.get 0 i32.lt_s local.get 0 i32.lt_u
    local.get 0 i32.gt_s local.get 0 i32.gt_u local.get 0 i32.le_s local.get 0 i32.le_u
    local.get 0 i32.ge_s local.get 0 i32.ge_u)
  (func (export "i64ops") (param i64 i64) (result i64)
    local.get 0 local.get 1 i64.add i64.const -9223372036854775808 i64.sub
    i64.const 9223372036854775807 i64.mul local.get 1 i64.rotl
    i64.extend32_s i64.extend8_s i64.clz
    i64.const 0 i64.eq i64.extend_i32_u
    i64.const 4294967296 i64.xor)
  (func (export "floats") (param f32 f64) (result f64)
    local.get 0 f32.const -0x0p+0 f32.add f32.const nan:0x200000 f32.mul
    f32.const inf f32.min f32.const -inf f32.max f32.const 0x1p-149 f32.copysign
    f32.abs f32.neg f32.sqrt f32.ceil f32.floor f32.trunc f32.nearest
    f64.promote_f32 local.get 1 f64.div f64.const -nan:0x8000000000001 f64.sub
    f64.const 0x1.fffffffffffffp+1023 f64.add
    f32.const 1.5 f32.neg f64.promote_f32 f64.add)
  (func (export "conv") (param i32 i64 f32 f64) (result i32)
    local.get 1 i32.wrap_i64
    local.get 0 i64.extend_i32_s i32.wrap_i64 i32.add
    local.get 2 i32.trunc_f32_s i32.add local.get 3 i32.trunc_f64_u i32.add
    local.get 2 i32.trunc_sat_f32_u i32.add local.get 3 i64.trunc_sat_f64_s i32.wrap_i64 i32.add
    local.get 0 f32.convert_i32_u i32.reinterpret_f32 i32.add
    local.get 1 f64.convert_i64_s f32.demote_f64 i32.trunc_f32_s i32.add
    local.get 1 f64.reinterpret_i64 i64.reinterpret_f64 i64.eqz i32.add
    local.get 0 f32.reinterpret_i32 f32.const 0 f32.gt i32.add
    i64.const 3 i32.wrap_i64 i64.extend_i32_s i32.wrap_i64 i32.add
    i32.const -2147483648 i32.add i32.const 2147483647 i32.add)
)
