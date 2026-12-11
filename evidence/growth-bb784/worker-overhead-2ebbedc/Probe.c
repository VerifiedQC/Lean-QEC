// Lean compiler output
// Module: Probe
// Imports: public import Init public meta import Init public import LeanQEC.Stabilizer.GrowthSearchSparseSplit
#include <lean/lean.h>
#if defined(__clang__)
#pragma clang diagnostic ignored "-Wunused-parameter"
#pragma clang diagnostic ignored "-Wunused-label"
#elif defined(__GNUC__) && !defined(__CLANG__)
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef __cplusplus
extern "C" {
#endif
lean_object* l_List_finRange(lean_object*);
lean_object* lean_nat_pow(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_BitVec_ofNat(lean_object*, lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_GrowthSearchSparse_runLimited(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_GrowthSearchSparse_rootState___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_GrowthSearchSparse_splitJobs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_List_all___redArg(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
lean_object* lp_mathlib_IO_println___at___00printNameHashMap_spec__1(lean_object*);
uint8_t l_GrowthSearchSparse_splitWorker___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_io_mono_ms_now();
LEAN_EXPORT lean_object* l_tables___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_tables___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_tables___lam__1(lean_object*);
LEAN_EXPORT lean_object* l_tables___lam__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_tables___lam__2(lean_object*);
LEAN_EXPORT lean_object* l_tables___lam__2___boxed(lean_object*);
LEAN_EXPORT lean_object* l_tables___lam__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_tables___lam__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_tables___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_tables___lam__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_tables___lam__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_tables___lam__5___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_tables___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_tables___lam__1___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_tables___closed__0 = (const lean_object*)&l_tables___closed__0_value;
static const lean_closure_object l_tables___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_tables___lam__2___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_tables___closed__1 = (const lean_object*)&l_tables___closed__1_value;
static const lean_closure_object l_tables___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_tables___lam__3___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))} };
static const lean_object* l_tables___closed__2 = (const lean_object*)&l_tables___closed__2_value;
static const lean_closure_object l_tables___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_tables___lam__5___boxed, .m_arity = 3, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1))} };
static const lean_object* l_tables___closed__3 = (const lean_object*)&l_tables___closed__3_value;
LEAN_EXPORT lean_object* l_tables(lean_object*);
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00basis_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00basis_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00basis_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_basis(lean_object*);
static lean_once_cell_t l_job___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_job___closed__0;
LEAN_EXPORT lean_object* l_job(lean_object*);
LEAN_EXPORT lean_object* l_indexed___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_indexed___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_indexed___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_indexed___lam__0___boxed, .m_arity = 3, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1))} };
static const lean_object* l_indexed___closed__0 = (const lean_object*)&l_indexed___closed__0_value;
static lean_once_cell_t l_indexed___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_indexed___closed__1;
LEAN_EXPORT uint8_t l_indexed(lean_object*);
LEAN_EXPORT lean_object* l_indexed___boxed(lean_object*);
LEAN_EXPORT uint8_t l_sequential___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_sequential___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_sequential(lean_object*);
LEAN_EXPORT lean_object* l_sequential___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_List_forIn_x27_loop___at___00main_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(100) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_forIn_x27_loop___at___00main_spec__1___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00main_spec__1___redArg___closed__0_value;
static const lean_string_object l_List_forIn_x27_loop___at___00main_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "method="};
static const lean_object* l_List_forIn_x27_loop___at___00main_spec__1___redArg___closed__1 = (const lean_object*)&l_List_forIn_x27_loop___at___00main_spec__1___redArg___closed__1_value;
static const lean_string_object l_List_forIn_x27_loop___at___00main_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = " repetitions=100 accepted="};
static const lean_object* l_List_forIn_x27_loop___at___00main_spec__1___redArg___closed__2 = (const lean_object*)&l_List_forIn_x27_loop___at___00main_spec__1___redArg___closed__2_value;
static const lean_string_object l_List_forIn_x27_loop___at___00main_spec__1___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = " elapsed_ms="};
static const lean_object* l_List_forIn_x27_loop___at___00main_spec__1___redArg___closed__3 = (const lean_object*)&l_List_forIn_x27_loop___at___00main_spec__1___redArg___closed__3_value;
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "n="};
static const lean_object* l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__0_value;
static const lean_string_object l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = " jobs="};
static const lean_object* l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__1 = (const lean_object*)&l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__1_value;
static const lean_string_object l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "indexed"};
static const lean_object* l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__2 = (const lean_object*)&l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__2_value;
static const lean_closure_object l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_indexed___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__3 = (const lean_object*)&l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__3_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__2_value),((lean_object*)&l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__3_value)}};
static const lean_object* l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__4 = (const lean_object*)&l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__4_value;
static const lean_string_object l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "sequential"};
static const lean_object* l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__5 = (const lean_object*)&l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__5_value;
static const lean_closure_object l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_sequential___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__6 = (const lean_object*)&l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__6_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__5_value),((lean_object*)&l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__6_value)}};
static const lean_object* l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__7 = (const lean_object*)&l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__7_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__7_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__8 = (const lean_object*)&l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__8_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__4_value),((lean_object*)&l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__8_value)}};
static const lean_object* l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__9 = (const lean_object*)&l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__9_value;
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_main___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1024) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_main___closed__0 = (const lean_object*)&l_main___closed__0_value;
static const lean_ctor_object l_main___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(512) << 1) | 1)),((lean_object*)&l_main___closed__0_value)}};
static const lean_object* l_main___closed__1 = (const lean_object*)&l_main___closed__1_value;
static const lean_ctor_object l_main___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(256) << 1) | 1)),((lean_object*)&l_main___closed__1_value)}};
static const lean_object* l_main___closed__2 = (const lean_object*)&l_main___closed__2_value;
static const lean_ctor_object l_main___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(128) << 1) | 1)),((lean_object*)&l_main___closed__2_value)}};
static const lean_object* l_main___closed__3 = (const lean_object*)&l_main___closed__3_value;
LEAN_EXPORT lean_object* _lean_main();
LEAN_EXPORT lean_object* l_main___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_tables___lam__0(lean_object* v_n_1_, lean_object* v_x_2_){
_start:
{
lean_object* v___x_3_; 
v___x_3_ = l_List_finRange(v_n_1_);
return v___x_3_;
}
}
LEAN_EXPORT lean_object* l_tables___lam__0___boxed(lean_object* v_n_4_, lean_object* v_x_5_){
_start:
{
lean_object* v_res_6_; 
v_res_6_ = l_tables___lam__0(v_n_4_, v_x_5_);
lean_dec(v_x_5_);
return v_res_6_;
}
}
LEAN_EXPORT lean_object* l_tables___lam__1(lean_object* v_x_7_){
_start:
{
lean_object* v___x_8_; 
v___x_8_ = lean_box(0);
return v___x_8_;
}
}
LEAN_EXPORT lean_object* l_tables___lam__1___boxed(lean_object* v_x_9_){
_start:
{
lean_object* v_res_10_; 
v_res_10_ = l_tables___lam__1(v_x_9_);
lean_dec(v_x_9_);
return v_res_10_;
}
}
LEAN_EXPORT lean_object* l_tables___lam__2(lean_object* v___y_11_){
_start:
{
lean_internal_panic_unreachable();
}
}
LEAN_EXPORT lean_object* l_tables___lam__2___boxed(lean_object* v___y_12_){
_start:
{
lean_object* v_res_13_; 
v_res_13_ = l_tables___lam__2(v___y_12_);
lean_dec(v___y_12_);
return v_res_13_;
}
}
LEAN_EXPORT lean_object* l_tables___lam__4(lean_object* v_n_14_, lean_object* v___x_15_, lean_object* v_x_16_){
_start:
{
lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; lean_object* v___x_20_; 
v___x_17_ = lean_unsigned_to_nat(2u);
v___x_18_ = lean_nat_pow(v___x_17_, v_n_14_);
v___x_19_ = lean_nat_sub(v___x_18_, v___x_15_);
lean_dec(v___x_18_);
v___x_20_ = l_BitVec_ofNat(v_n_14_, v___x_19_);
lean_dec(v___x_19_);
return v___x_20_;
}
}
LEAN_EXPORT lean_object* l_tables___lam__4___boxed(lean_object* v_n_21_, lean_object* v___x_22_, lean_object* v_x_23_){
_start:
{
lean_object* v_res_24_; 
v_res_24_ = l_tables___lam__4(v_n_21_, v___x_22_, v_x_23_);
lean_dec(v_x_23_);
lean_dec(v___x_22_);
lean_dec(v_n_21_);
return v_res_24_;
}
}
LEAN_EXPORT lean_object* l_tables___lam__3(lean_object* v___x_25_, lean_object* v_x_26_){
_start:
{
lean_object* v___x_27_; 
v___x_27_ = l_BitVec_ofNat(v___x_25_, v___x_25_);
return v___x_27_;
}
}
LEAN_EXPORT lean_object* l_tables___lam__3___boxed(lean_object* v___x_28_, lean_object* v_x_29_){
_start:
{
lean_object* v_res_30_; 
v_res_30_ = l_tables___lam__3(v___x_28_, v_x_29_);
lean_dec(v_x_29_);
lean_dec(v___x_28_);
return v_res_30_;
}
}
LEAN_EXPORT lean_object* l_tables___lam__5(lean_object* v___x_31_, lean_object* v___x_32_, lean_object* v_x_33_){
_start:
{
lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; 
v___x_34_ = lean_nat_mod(v___x_31_, v___x_32_);
v___x_35_ = lean_box(0);
v___x_36_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_36_, 0, v___x_34_);
lean_ctor_set(v___x_36_, 1, v___x_35_);
return v___x_36_;
}
}
LEAN_EXPORT lean_object* l_tables___lam__5___boxed(lean_object* v___x_37_, lean_object* v___x_38_, lean_object* v_x_39_){
_start:
{
lean_object* v_res_40_; 
v_res_40_ = l_tables___lam__5(v___x_37_, v___x_38_, v_x_39_);
lean_dec(v_x_39_);
lean_dec(v___x_38_);
lean_dec(v___x_37_);
return v_res_40_;
}
}
LEAN_EXPORT lean_object* l_tables(lean_object* v_n_48_){
_start:
{
lean_object* v___f_49_; lean_object* v___f_50_; lean_object* v___f_51_; lean_object* v___x_52_; lean_object* v___f_53_; lean_object* v___f_54_; lean_object* v___f_55_; lean_object* v___x_56_; 
lean_inc(v_n_48_);
v___f_49_ = lean_alloc_closure((void*)(l_tables___lam__0___boxed), 2, 1);
lean_closure_set(v___f_49_, 0, v_n_48_);
v___f_50_ = ((lean_object*)(l_tables___closed__0));
v___f_51_ = ((lean_object*)(l_tables___closed__1));
v___x_52_ = lean_unsigned_to_nat(1u);
v___f_53_ = lean_alloc_closure((void*)(l_tables___lam__4___boxed), 3, 2);
lean_closure_set(v___f_53_, 0, v_n_48_);
lean_closure_set(v___f_53_, 1, v___x_52_);
v___f_54_ = ((lean_object*)(l_tables___closed__2));
v___f_55_ = ((lean_object*)(l_tables___closed__3));
v___x_56_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_56_, 0, v___f_53_);
lean_ctor_set(v___x_56_, 1, v___f_51_);
lean_ctor_set(v___x_56_, 2, v___f_54_);
lean_ctor_set(v___x_56_, 3, v___f_49_);
lean_ctor_set(v___x_56_, 4, v___f_55_);
lean_ctor_set(v___x_56_, 5, v___f_50_);
lean_ctor_set(v___x_56_, 6, v___f_51_);
return v___x_56_;
}
}
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00basis_spec__0(lean_object* v_a_57_, lean_object* v_a_58_){
_start:
{
if (lean_obj_tag(v_a_57_) == 0)
{
lean_object* v___x_59_; 
v___x_59_ = l_List_reverse___redArg(v_a_58_);
return v___x_59_;
}
else
{
lean_object* v_head_60_; lean_object* v_tail_61_; lean_object* v___x_63_; uint8_t v_isShared_64_; uint8_t v_isSharedCheck_72_; 
v_head_60_ = lean_ctor_get(v_a_57_, 0);
v_tail_61_ = lean_ctor_get(v_a_57_, 1);
v_isSharedCheck_72_ = !lean_is_exclusive(v_a_57_);
if (v_isSharedCheck_72_ == 0)
{
v___x_63_ = v_a_57_;
v_isShared_64_ = v_isSharedCheck_72_;
goto v_resetjp_62_;
}
else
{
lean_inc(v_tail_61_);
lean_inc(v_head_60_);
lean_dec(v_a_57_);
v___x_63_ = lean_box(0);
v_isShared_64_ = v_isSharedCheck_72_;
goto v_resetjp_62_;
}
v_resetjp_62_:
{
lean_object* v___x_65_; uint8_t v___x_66_; 
v___x_65_ = lean_unsigned_to_nat(0u);
v___x_66_ = lean_nat_dec_eq(v_head_60_, v___x_65_);
if (v___x_66_ == 0)
{
lean_object* v___x_68_; 
if (v_isShared_64_ == 0)
{
lean_ctor_set(v___x_63_, 1, v_a_58_);
v___x_68_ = v___x_63_;
goto v_reusejp_67_;
}
else
{
lean_object* v_reuseFailAlloc_70_; 
v_reuseFailAlloc_70_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_70_, 0, v_head_60_);
lean_ctor_set(v_reuseFailAlloc_70_, 1, v_a_58_);
v___x_68_ = v_reuseFailAlloc_70_;
goto v_reusejp_67_;
}
v_reusejp_67_:
{
v_a_57_ = v_tail_61_;
v_a_58_ = v___x_68_;
goto _start;
}
}
else
{
lean_del_object(v___x_63_);
lean_dec(v_head_60_);
v_a_57_ = v_tail_61_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00basis_spec__1(lean_object* v_n_73_, lean_object* v_a_74_, lean_object* v_a_75_){
_start:
{
if (lean_obj_tag(v_a_74_) == 0)
{
lean_object* v___x_76_; 
v___x_76_ = l_List_reverse___redArg(v_a_75_);
return v___x_76_;
}
else
{
lean_object* v_head_77_; lean_object* v_tail_78_; lean_object* v___x_80_; uint8_t v_isShared_81_; uint8_t v_isSharedCheck_92_; 
v_head_77_ = lean_ctor_get(v_a_74_, 0);
v_tail_78_ = lean_ctor_get(v_a_74_, 1);
v_isSharedCheck_92_ = !lean_is_exclusive(v_a_74_);
if (v_isSharedCheck_92_ == 0)
{
v___x_80_ = v_a_74_;
v_isShared_81_ = v_isSharedCheck_92_;
goto v_resetjp_79_;
}
else
{
lean_inc(v_tail_78_);
lean_inc(v_head_77_);
lean_dec(v_a_74_);
v___x_80_ = lean_box(0);
v_isShared_81_ = v_isSharedCheck_92_;
goto v_resetjp_79_;
}
v_resetjp_79_:
{
lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_89_; 
v___x_82_ = lean_unsigned_to_nat(2u);
v___x_83_ = lean_nat_pow(v___x_82_, v_head_77_);
v___x_84_ = lean_unsigned_to_nat(1u);
v___x_85_ = lean_nat_add(v___x_83_, v___x_84_);
lean_dec(v___x_83_);
v___x_86_ = l_BitVec_ofNat(v_n_73_, v___x_85_);
lean_dec(v___x_85_);
v___x_87_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_87_, 0, v_head_77_);
lean_ctor_set(v___x_87_, 1, v___x_86_);
if (v_isShared_81_ == 0)
{
lean_ctor_set(v___x_80_, 1, v_a_75_);
lean_ctor_set(v___x_80_, 0, v___x_87_);
v___x_89_ = v___x_80_;
goto v_reusejp_88_;
}
else
{
lean_object* v_reuseFailAlloc_91_; 
v_reuseFailAlloc_91_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_91_, 0, v___x_87_);
lean_ctor_set(v_reuseFailAlloc_91_, 1, v_a_75_);
v___x_89_ = v_reuseFailAlloc_91_;
goto v_reusejp_88_;
}
v_reusejp_88_:
{
v_a_74_ = v_tail_78_;
v_a_75_ = v___x_89_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00basis_spec__1___boxed(lean_object* v_n_93_, lean_object* v_a_94_, lean_object* v_a_95_){
_start:
{
lean_object* v_res_96_; 
v_res_96_ = l_List_mapTR_loop___at___00basis_spec__1(v_n_93_, v_a_94_, v_a_95_);
lean_dec(v_n_93_);
return v_res_96_;
}
}
LEAN_EXPORT lean_object* l_basis(lean_object* v_n_97_){
_start:
{
lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; 
lean_inc(v_n_97_);
v___x_98_ = l_List_finRange(v_n_97_);
v___x_99_ = lean_box(0);
v___x_100_ = l_List_filterTR_loop___at___00basis_spec__0(v___x_98_, v___x_99_);
v___x_101_ = l_List_reverse___redArg(v___x_100_);
v___x_102_ = l_List_mapTR_loop___at___00basis_spec__1(v_n_97_, v___x_101_, v___x_99_);
lean_dec(v_n_97_);
return v___x_102_;
}
}
static lean_object* _init_l_job___closed__0(void){
_start:
{
lean_object* v___x_103_; lean_object* v___x_104_; 
v___x_103_ = lean_unsigned_to_nat(1u);
v___x_104_ = l_BitVec_ofNat(v___x_103_, v___x_103_);
return v___x_104_;
}
}
LEAN_EXPORT lean_object* l_job(lean_object* v_n_105_){
_start:
{
lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; 
v___x_106_ = lean_unsigned_to_nat(2u);
v___x_107_ = lean_unsigned_to_nat(1u);
v___x_108_ = lean_unsigned_to_nat(0u);
lean_inc(v_n_105_);
v___x_109_ = l_tables(v_n_105_);
v___x_110_ = l_BitVec_ofNat(v_n_105_, v___x_107_);
v___x_111_ = l_BitVec_ofNat(v_n_105_, v___x_108_);
v___x_112_ = lean_obj_once(&l_job___closed__0, &l_job___closed__0_once, _init_l_job___closed__0);
v___x_113_ = l_GrowthSearchSparse_rootState___redArg(v_n_105_, v___x_108_, v___x_109_, v___x_110_, v___x_111_, v___x_112_);
v___x_114_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_114_, 0, v___x_106_);
lean_ctor_set(v___x_114_, 1, v___x_113_);
return v___x_114_;
}
}
LEAN_EXPORT lean_object* l_indexed___lam__0(lean_object* v___x_115_, lean_object* v___x_116_, lean_object* v_x_117_){
_start:
{
lean_object* v___x_118_; 
v___x_118_ = lean_nat_mod(v___x_115_, v___x_116_);
return v___x_118_;
}
}
LEAN_EXPORT lean_object* l_indexed___lam__0___boxed(lean_object* v___x_119_, lean_object* v___x_120_, lean_object* v_x_121_){
_start:
{
lean_object* v_res_122_; 
v_res_122_ = l_indexed___lam__0(v___x_119_, v___x_120_, v_x_121_);
lean_dec(v_x_121_);
lean_dec(v___x_120_);
lean_dec(v___x_119_);
return v_res_122_;
}
}
static lean_object* _init_l_indexed___closed__1(void){
_start:
{
lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; 
v___x_126_ = lean_unsigned_to_nat(1u);
v___x_127_ = lean_unsigned_to_nat(0u);
v___x_128_ = lean_nat_mod(v___x_127_, v___x_126_);
return v___x_128_;
}
}
LEAN_EXPORT uint8_t l_indexed(lean_object* v_n_129_){
_start:
{
lean_object* v___x_130_; lean_object* v___x_131_; lean_object* v___f_132_; lean_object* v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v___x_136_; lean_object* v___x_137_; uint8_t v___x_138_; 
v___x_130_ = lean_unsigned_to_nat(1u);
v___x_131_ = lean_unsigned_to_nat(0u);
v___f_132_ = ((lean_object*)(l_indexed___closed__0));
lean_inc_n(v_n_129_, 3);
v___x_133_ = l_tables(v_n_129_);
v___x_134_ = l_basis(v_n_129_);
v___x_135_ = lean_unsigned_to_nat(2u);
v___x_136_ = l_job(v_n_129_);
v___x_137_ = lean_obj_once(&l_indexed___closed__1, &l_indexed___closed__1_once, _init_l_indexed___closed__1);
v___x_138_ = l_GrowthSearchSparse_splitWorker___redArg(v_n_129_, v___x_130_, v___x_131_, v___x_133_, v___x_134_, v___x_135_, v___x_130_, v___x_136_, v___f_132_, v___x_137_, v___x_130_);
return v___x_138_;
}
}
LEAN_EXPORT lean_object* l_indexed___boxed(lean_object* v_n_139_){
_start:
{
uint8_t v_res_140_; lean_object* v_r_141_; 
v_res_140_ = l_indexed(v_n_139_);
v_r_141_ = lean_box(v_res_140_);
return v_r_141_;
}
}
LEAN_EXPORT uint8_t l_sequential___lam__0(lean_object* v_n_142_, lean_object* v___x_143_, lean_object* v___x_144_, lean_object* v___x_145_, lean_object* v___x_146_, lean_object* v___x_147_, lean_object* v_a_148_){
_start:
{
lean_object* v_fst_149_; lean_object* v_snd_150_; lean_object* v___x_151_; 
v_fst_149_ = lean_ctor_get(v_a_148_, 0);
lean_inc(v_fst_149_);
v_snd_150_ = lean_ctor_get(v_a_148_, 1);
lean_inc(v_snd_150_);
lean_dec_ref(v_a_148_);
lean_inc(v___x_143_);
v___x_151_ = l_GrowthSearchSparse_runLimited(v_n_142_, v___x_143_, v___x_144_, v___x_145_, v___x_146_, v___x_147_, v_fst_149_, v___x_143_, v_snd_150_);
lean_dec(v_fst_149_);
lean_dec(v___x_143_);
if (lean_obj_tag(v___x_151_) == 1)
{
lean_object* v_val_152_; lean_object* v_fst_153_; uint8_t v___x_154_; 
v_val_152_ = lean_ctor_get(v___x_151_, 0);
lean_inc(v_val_152_);
lean_dec_ref(v___x_151_);
v_fst_153_ = lean_ctor_get(v_val_152_, 0);
lean_inc(v_fst_153_);
lean_dec(v_val_152_);
v___x_154_ = lean_unbox(v_fst_153_);
if (v___x_154_ == 1)
{
uint8_t v___x_155_; 
v___x_155_ = lean_unbox(v_fst_153_);
lean_dec(v_fst_153_);
return v___x_155_;
}
else
{
uint8_t v___x_156_; 
lean_dec(v_fst_153_);
v___x_156_ = 0;
return v___x_156_;
}
}
else
{
uint8_t v___x_157_; 
lean_dec(v___x_151_);
v___x_157_ = 0;
return v___x_157_;
}
}
}
LEAN_EXPORT lean_object* l_sequential___lam__0___boxed(lean_object* v_n_158_, lean_object* v___x_159_, lean_object* v___x_160_, lean_object* v___x_161_, lean_object* v___x_162_, lean_object* v___x_163_, lean_object* v_a_164_){
_start:
{
uint8_t v_res_165_; lean_object* v_r_166_; 
v_res_165_ = l_sequential___lam__0(v_n_158_, v___x_159_, v___x_160_, v___x_161_, v___x_162_, v___x_163_, v_a_164_);
v_r_166_ = lean_box(v_res_165_);
return v_r_166_;
}
}
LEAN_EXPORT uint8_t l_sequential(lean_object* v_n_167_){
_start:
{
lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___f_173_; lean_object* v___x_174_; lean_object* v_jobs_175_; uint8_t v___x_176_; 
v___x_168_ = lean_unsigned_to_nat(1u);
v___x_169_ = lean_unsigned_to_nat(0u);
lean_inc_n(v_n_167_, 4);
v___x_170_ = l_tables(v_n_167_);
v___x_171_ = l_basis(v_n_167_);
v___x_172_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_171_);
lean_inc_ref(v___x_170_);
v___f_173_ = lean_alloc_closure((void*)(l_sequential___lam__0___boxed), 7, 6);
lean_closure_set(v___f_173_, 0, v_n_167_);
lean_closure_set(v___f_173_, 1, v___x_168_);
lean_closure_set(v___f_173_, 2, v___x_169_);
lean_closure_set(v___f_173_, 3, v___x_170_);
lean_closure_set(v___f_173_, 4, v___x_171_);
lean_closure_set(v___f_173_, 5, v___x_172_);
v___x_174_ = l_job(v_n_167_);
v_jobs_175_ = l_GrowthSearchSparse_splitJobs(v_n_167_, v___x_168_, v___x_169_, v___x_170_, v___x_171_, v___x_172_, v___x_168_, v___x_174_);
lean_dec(v___x_171_);
lean_dec(v_n_167_);
v___x_176_ = l_List_all___redArg(v_jobs_175_, v___f_173_);
return v___x_176_;
}
}
LEAN_EXPORT lean_object* l_sequential___boxed(lean_object* v_n_177_){
_start:
{
uint8_t v_res_178_; lean_object* v_r_179_; 
v_res_178_ = l_sequential(v_n_177_);
v_r_179_ = lean_box(v_res_178_);
return v_r_179_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg(lean_object* v_snd_180_, lean_object* v_a_181_, lean_object* v_range_182_, lean_object* v_b_183_, lean_object* v_i_184_){
_start:
{
lean_object* v_stop_186_; lean_object* v_step_187_; lean_object* v_a_189_; uint8_t v___x_192_; 
v_stop_186_ = lean_ctor_get(v_range_182_, 1);
v_step_187_ = lean_ctor_get(v_range_182_, 2);
v___x_192_ = lean_nat_dec_lt(v_i_184_, v_stop_186_);
if (v___x_192_ == 0)
{
lean_object* v___x_193_; 
lean_dec(v_i_184_);
lean_dec(v_a_181_);
lean_dec_ref(v_snd_180_);
v___x_193_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_193_, 0, v_b_183_);
return v___x_193_;
}
else
{
lean_object* v___x_194_; uint8_t v___x_195_; 
lean_inc_ref(v_snd_180_);
lean_inc(v_a_181_);
v___x_194_ = lean_apply_1(v_snd_180_, v_a_181_);
v___x_195_ = lean_unbox(v___x_194_);
if (v___x_195_ == 0)
{
v_a_189_ = v_b_183_;
goto v___jp_188_;
}
else
{
lean_object* v___x_196_; lean_object* v___x_197_; 
v___x_196_ = lean_unsigned_to_nat(1u);
v___x_197_ = lean_nat_add(v_b_183_, v___x_196_);
lean_dec(v_b_183_);
v_a_189_ = v___x_197_;
goto v___jp_188_;
}
}
v___jp_188_:
{
lean_object* v___x_190_; 
v___x_190_ = lean_nat_add(v_i_184_, v_step_187_);
lean_dec(v_i_184_);
v_b_183_ = v_a_189_;
v_i_184_ = v___x_190_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg___boxed(lean_object* v_snd_198_, lean_object* v_a_199_, lean_object* v_range_200_, lean_object* v_b_201_, lean_object* v_i_202_, lean_object* v___y_203_){
_start:
{
lean_object* v_res_204_; 
v_res_204_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg(v_snd_198_, v_a_199_, v_range_200_, v_b_201_, v_i_202_);
lean_dec_ref(v_range_200_);
return v_res_204_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__1___redArg(lean_object* v_a_212_, lean_object* v_as_x27_213_, lean_object* v_b_214_){
_start:
{
if (lean_obj_tag(v_as_x27_213_) == 0)
{
lean_object* v___x_216_; 
lean_dec(v_a_212_);
v___x_216_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_216_, 0, v_b_214_);
return v___x_216_;
}
else
{
lean_object* v_head_217_; lean_object* v_tail_218_; lean_object* v_fst_219_; lean_object* v_snd_220_; lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v_a_225_; lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; 
v_head_217_ = lean_ctor_get(v_as_x27_213_, 0);
lean_inc(v_head_217_);
v_tail_218_ = lean_ctor_get(v_as_x27_213_, 1);
lean_inc(v_tail_218_);
lean_dec_ref(v_as_x27_213_);
v_fst_219_ = lean_ctor_get(v_head_217_, 0);
lean_inc(v_fst_219_);
v_snd_220_ = lean_ctor_get(v_head_217_, 1);
lean_inc(v_snd_220_);
lean_dec(v_head_217_);
v___x_221_ = lean_io_mono_ms_now();
v___x_222_ = lean_unsigned_to_nat(0u);
v___x_223_ = ((lean_object*)(l_List_forIn_x27_loop___at___00main_spec__1___redArg___closed__0));
lean_inc(v_a_212_);
v___x_224_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg(v_snd_220_, v_a_212_, v___x_223_, v___x_222_, v___x_222_);
v_a_225_ = lean_ctor_get(v___x_224_, 0);
lean_inc(v_a_225_);
lean_dec_ref(v___x_224_);
v___x_226_ = lean_io_mono_ms_now();
v___x_227_ = ((lean_object*)(l_List_forIn_x27_loop___at___00main_spec__1___redArg___closed__1));
v___x_228_ = lean_string_append(v___x_227_, v_fst_219_);
lean_dec(v_fst_219_);
v___x_229_ = ((lean_object*)(l_List_forIn_x27_loop___at___00main_spec__1___redArg___closed__2));
v___x_230_ = lean_string_append(v___x_228_, v___x_229_);
v___x_231_ = l_Nat_reprFast(v_a_225_);
v___x_232_ = lean_string_append(v___x_230_, v___x_231_);
lean_dec_ref(v___x_231_);
v___x_233_ = ((lean_object*)(l_List_forIn_x27_loop___at___00main_spec__1___redArg___closed__3));
v___x_234_ = lean_string_append(v___x_232_, v___x_233_);
v___x_235_ = lean_nat_sub(v___x_226_, v___x_221_);
lean_dec(v___x_221_);
lean_dec(v___x_226_);
v___x_236_ = l_Nat_reprFast(v___x_235_);
v___x_237_ = lean_string_append(v___x_234_, v___x_236_);
lean_dec_ref(v___x_236_);
v___x_238_ = lp_mathlib_IO_println___at___00printNameHashMap_spec__1(v___x_237_);
if (lean_obj_tag(v___x_238_) == 0)
{
lean_object* v___x_239_; 
lean_dec_ref(v___x_238_);
v___x_239_ = lean_box(0);
v_as_x27_213_ = v_tail_218_;
v_b_214_ = v___x_239_;
goto _start;
}
else
{
lean_dec(v_tail_218_);
lean_dec(v_a_212_);
return v___x_238_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__1___redArg___boxed(lean_object* v_a_241_, lean_object* v_as_x27_242_, lean_object* v_b_243_, lean_object* v___y_244_){
_start:
{
lean_object* v_res_245_; 
v_res_245_ = l_List_forIn_x27_loop___at___00main_spec__1___redArg(v_a_241_, v_as_x27_242_, v_b_243_);
return v_res_245_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2___redArg(lean_object* v_as_x27_264_, lean_object* v_b_265_){
_start:
{
if (lean_obj_tag(v_as_x27_264_) == 0)
{
lean_object* v___x_267_; 
v___x_267_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_267_, 0, v_b_265_);
return v___x_267_;
}
else
{
lean_object* v_head_268_; lean_object* v_tail_269_; lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; 
v_head_268_ = lean_ctor_get(v_as_x27_264_, 0);
lean_inc_n(v_head_268_, 5);
v_tail_269_ = lean_ctor_get(v_as_x27_264_, 1);
lean_inc(v_tail_269_);
lean_dec_ref(v_as_x27_264_);
v___x_270_ = lean_unsigned_to_nat(1u);
v___x_271_ = lean_unsigned_to_nat(0u);
v___x_272_ = l_tables(v_head_268_);
v___x_273_ = l_basis(v_head_268_);
v___x_274_ = lean_unsigned_to_nat(2u);
v___x_275_ = l_job(v_head_268_);
v___x_276_ = l_GrowthSearchSparse_splitJobs(v_head_268_, v___x_270_, v___x_271_, v___x_272_, v___x_273_, v___x_274_, v___x_270_, v___x_275_);
lean_dec(v___x_273_);
v___x_277_ = ((lean_object*)(l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__0));
v___x_278_ = l_Nat_reprFast(v_head_268_);
v___x_279_ = lean_string_append(v___x_277_, v___x_278_);
lean_dec_ref(v___x_278_);
v___x_280_ = ((lean_object*)(l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__1));
v___x_281_ = lean_string_append(v___x_279_, v___x_280_);
v___x_282_ = l_List_lengthTR___redArg(v___x_276_);
lean_dec(v___x_276_);
v___x_283_ = l_Nat_reprFast(v___x_282_);
v___x_284_ = lean_string_append(v___x_281_, v___x_283_);
lean_dec_ref(v___x_283_);
v___x_285_ = lp_mathlib_IO_println___at___00printNameHashMap_spec__1(v___x_284_);
if (lean_obj_tag(v___x_285_) == 0)
{
lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; 
lean_dec_ref(v___x_285_);
v___x_286_ = lean_box(0);
v___x_287_ = ((lean_object*)(l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__9));
v___x_288_ = l_List_forIn_x27_loop___at___00main_spec__1___redArg(v_head_268_, v___x_287_, v___x_286_);
if (lean_obj_tag(v___x_288_) == 0)
{
lean_dec_ref(v___x_288_);
v_as_x27_264_ = v_tail_269_;
v_b_265_ = v___x_286_;
goto _start;
}
else
{
lean_dec(v_tail_269_);
return v___x_288_;
}
}
else
{
lean_dec(v_tail_269_);
lean_dec(v_head_268_);
return v___x_285_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2___redArg___boxed(lean_object* v_as_x27_290_, lean_object* v_b_291_, lean_object* v___y_292_){
_start:
{
lean_object* v_res_293_; 
v_res_293_ = l_List_forIn_x27_loop___at___00main_spec__2___redArg(v_as_x27_290_, v_b_291_);
return v_res_293_;
}
}
LEAN_EXPORT lean_object* _lean_main(){
_start:
{
lean_object* v___x_307_; lean_object* v___x_308_; lean_object* v___x_309_; 
v___x_307_ = ((lean_object*)(l_main___closed__3));
v___x_308_ = lean_box(0);
v___x_309_ = l_List_forIn_x27_loop___at___00main_spec__2___redArg(v___x_307_, v___x_308_);
if (lean_obj_tag(v___x_309_) == 0)
{
lean_object* v___x_311_; uint8_t v_isShared_312_; uint8_t v_isSharedCheck_316_; 
v_isSharedCheck_316_ = !lean_is_exclusive(v___x_309_);
if (v_isSharedCheck_316_ == 0)
{
lean_object* v_unused_317_; 
v_unused_317_ = lean_ctor_get(v___x_309_, 0);
lean_dec(v_unused_317_);
v___x_311_ = v___x_309_;
v_isShared_312_ = v_isSharedCheck_316_;
goto v_resetjp_310_;
}
else
{
lean_dec(v___x_309_);
v___x_311_ = lean_box(0);
v_isShared_312_ = v_isSharedCheck_316_;
goto v_resetjp_310_;
}
v_resetjp_310_:
{
lean_object* v___x_314_; 
if (v_isShared_312_ == 0)
{
lean_ctor_set(v___x_311_, 0, v___x_308_);
v___x_314_ = v___x_311_;
goto v_reusejp_313_;
}
else
{
lean_object* v_reuseFailAlloc_315_; 
v_reuseFailAlloc_315_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_315_, 0, v___x_308_);
v___x_314_ = v_reuseFailAlloc_315_;
goto v_reusejp_313_;
}
v_reusejp_313_:
{
return v___x_314_;
}
}
}
else
{
return v___x_309_;
}
}
}
LEAN_EXPORT lean_object* l_main___boxed(lean_object* v_a_318_){
_start:
{
lean_object* v_res_319_; 
v_res_319_ = _lean_main();
return v_res_319_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0(lean_object* v_snd_320_, lean_object* v_a_321_, lean_object* v_range_322_, lean_object* v_b_323_, lean_object* v_i_324_, lean_object* v_hs_325_, lean_object* v_hl_326_){
_start:
{
lean_object* v___x_328_; 
v___x_328_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___redArg(v_snd_320_, v_a_321_, v_range_322_, v_b_323_, v_i_324_);
return v___x_328_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0___boxed(lean_object* v_snd_329_, lean_object* v_a_330_, lean_object* v_range_331_, lean_object* v_b_332_, lean_object* v_i_333_, lean_object* v_hs_334_, lean_object* v_hl_335_, lean_object* v___y_336_){
_start:
{
lean_object* v_res_337_; 
v_res_337_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__0(v_snd_329_, v_a_330_, v_range_331_, v_b_332_, v_i_333_, v_hs_334_, v_hl_335_);
lean_dec_ref(v_range_331_);
return v_res_337_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__1(lean_object* v_a_338_, lean_object* v_as_339_, lean_object* v_as_x27_340_, lean_object* v_b_341_, lean_object* v_a_342_){
_start:
{
lean_object* v___x_344_; 
v___x_344_ = l_List_forIn_x27_loop___at___00main_spec__1___redArg(v_a_338_, v_as_x27_340_, v_b_341_);
return v___x_344_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__1___boxed(lean_object* v_a_345_, lean_object* v_as_346_, lean_object* v_as_x27_347_, lean_object* v_b_348_, lean_object* v_a_349_, lean_object* v___y_350_){
_start:
{
lean_object* v_res_351_; 
v_res_351_ = l_List_forIn_x27_loop___at___00main_spec__1(v_a_345_, v_as_346_, v_as_x27_347_, v_b_348_, v_a_349_);
lean_dec(v_as_346_);
return v_res_351_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2(lean_object* v_as_352_, lean_object* v_as_x27_353_, lean_object* v_b_354_, lean_object* v_a_355_){
_start:
{
lean_object* v___x_357_; 
v___x_357_ = l_List_forIn_x27_loop___at___00main_spec__2___redArg(v_as_x27_353_, v_b_354_);
return v___x_357_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2___boxed(lean_object* v_as_358_, lean_object* v_as_x27_359_, lean_object* v_b_360_, lean_object* v_a_361_, lean_object* v___y_362_){
_start:
{
lean_object* v_res_363_; 
v_res_363_ = l_List_forIn_x27_loop___at___00main_spec__2(v_as_358_, v_as_x27_359_, v_b_360_, v_a_361_);
lean_dec(v_as_358_);
return v_res_363_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_LeanQEC_Stabilizer_GrowthSearchSparseSplit(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Probe(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_LeanQEC_Stabilizer_GrowthSearchSparseSplit(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
char ** lean_setup_args(int argc, char ** argv);
void lean_initialize();
#if defined(WIN32) || defined(_WIN32)
#include <windows.h>
#endif
lean_object* run_main(int argc, char ** argv) {
    return _lean_main();
}
int main(int argc, char ** argv) {
#if defined(WIN32) || defined(_WIN32)
  SetErrorMode(SEM_FAILCRITICALERRORS);
  SetConsoleOutputCP(CP_UTF8);
#endif
  lean_object* res;
  argv = lean_setup_args(argc, argv);
  lean_initialize();
  res = initialize_Probe(1 /* builtin */);
  lean_io_mark_end_initialization();
  if (lean_io_result_is_ok(res)) {
    lean_dec_ref(res);
    lean_init_task_manager();
    res = lean_run_main(&run_main, argc, argv);
  }
  lean_finalize_task_manager();
  if (lean_io_result_is_ok(res)) {
    int ret = 0;
    lean_dec_ref(res);
    return ret;
  } else {
    lean_io_result_show_error(res);
    lean_dec_ref(res);
    return 1;
  }
}
#ifdef __cplusplus
}
#endif
