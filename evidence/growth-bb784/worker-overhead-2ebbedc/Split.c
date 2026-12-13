// Lean compiler output
// Module: LeanQEC.Stabilizer.GrowthSearchSparseSplit
// Imports: public import Init public meta import Init public import LeanQEC.Stabilizer.GrowthSearchSparseLimit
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
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_GrowthSearchSparse_analyze(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_GrowthSearchSparse_branches___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_foldl___at___00Array_appendList_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_List_get___redArg(lean_object*, lean_object*);
lean_object* l_GrowthSearchSparse_runLimited(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
lean_object* l_List_finRange(lean_object*);
uint8_t l_List_all___redArg(lean_object*, lean_object*);
static const lean_array_object l_GrowthSearchSparse_splitJobs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_GrowthSearchSparse_splitJobs___closed__0 = (const lean_object*)&l_GrowthSearchSparse_splitJobs___closed__0_value;
LEAN_EXPORT lean_object* l_GrowthSearchSparse_splitJobs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00GrowthSearchSparse_splitJobs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00GrowthSearchSparse_splitJobs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_GrowthSearchSparse_splitJobs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanQEC_Stabilizer_GrowthSearchSparseSplit_0__GrowthSearchSparse_splitJobs_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanQEC_Stabilizer_GrowthSearchSparseSplit_0__GrowthSearchSparse_splitJobs_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanQEC_Stabilizer_GrowthSearchSparseSplit_0__GrowthSearchSparse_splitJobs_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanQEC_Stabilizer_GrowthSearchSparseSplit_0__GrowthSearchSparse_splitJobs_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_GrowthSearchSparse_splitWorker___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_GrowthSearchSparse_splitWorker___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_GrowthSearchSparse_splitWorker___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_GrowthSearchSparse_splitWorker___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_GrowthSearchSparse_splitWorker(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_GrowthSearchSparse_splitWorker___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanQEC_Stabilizer_GrowthSearchSparseSplit_0__GrowthSearchSparse_splitWorker_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_LeanQEC_Stabilizer_GrowthSearchSparseSplit_0__GrowthSearchSparse_splitWorker_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_GrowthSearchSparse_splitJobs(lean_object* v_n_3_, lean_object* v_r_4_, lean_object* v_t_5_, lean_object* v_d_6_, lean_object* v_basis_7_, lean_object* v_budget_8_, lean_object* v_x_9_, lean_object* v_x_10_){
_start:
{
lean_object* v_zero_11_; uint8_t v_isZero_12_; 
v_zero_11_ = lean_unsigned_to_nat(0u);
v_isZero_12_ = lean_nat_dec_eq(v_x_9_, v_zero_11_);
if (v_isZero_12_ == 1)
{
lean_object* v___x_13_; lean_object* v___x_14_; 
lean_dec_ref(v_d_6_);
lean_dec(v_t_5_);
lean_dec(v_r_4_);
v___x_13_ = lean_box(0);
v___x_14_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_14_, 0, v_x_10_);
lean_ctor_set(v___x_14_, 1, v___x_13_);
return v___x_14_;
}
else
{
lean_object* v_fst_15_; lean_object* v_snd_16_; lean_object* v___x_18_; uint8_t v_isShared_19_; uint8_t v_isSharedCheck_50_; 
v_fst_15_ = lean_ctor_get(v_x_10_, 0);
v_snd_16_ = lean_ctor_get(v_x_10_, 1);
v_isSharedCheck_50_ = !lean_is_exclusive(v_x_10_);
if (v_isSharedCheck_50_ == 0)
{
v___x_18_ = v_x_10_;
v_isShared_19_ = v_isSharedCheck_50_;
goto v_resetjp_17_;
}
else
{
lean_inc(v_snd_16_);
lean_inc(v_fst_15_);
lean_dec(v_x_10_);
v___x_18_ = lean_box(0);
v_isShared_19_ = v_isSharedCheck_50_;
goto v_resetjp_17_;
}
v_resetjp_17_:
{
uint8_t v_isZero_20_; 
v_isZero_20_ = lean_nat_dec_eq(v_fst_15_, v_zero_11_);
if (v_isZero_20_ == 1)
{
lean_object* v___x_22_; 
lean_dec(v_fst_15_);
lean_dec_ref(v_d_6_);
lean_dec(v_t_5_);
lean_dec(v_r_4_);
if (v_isShared_19_ == 0)
{
lean_ctor_set(v___x_18_, 0, v_zero_11_);
v___x_22_ = v___x_18_;
goto v_reusejp_21_;
}
else
{
lean_object* v_reuseFailAlloc_25_; 
v_reuseFailAlloc_25_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_25_, 0, v_zero_11_);
lean_ctor_set(v_reuseFailAlloc_25_, 1, v_snd_16_);
v___x_22_ = v_reuseFailAlloc_25_;
goto v_reusejp_21_;
}
v_reusejp_21_:
{
lean_object* v___x_23_; lean_object* v___x_24_; 
v___x_23_ = lean_box(0);
v___x_24_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_24_, 0, v___x_22_);
lean_ctor_set(v___x_24_, 1, v___x_23_);
return v___x_24_;
}
}
else
{
lean_object* v_info_26_; lean_object* v_fst_27_; lean_object* v_snd_28_; lean_object* v___x_30_; uint8_t v_isShared_31_; uint8_t v_isSharedCheck_49_; 
lean_del_object(v___x_18_);
lean_inc(v_snd_16_);
lean_inc_ref(v_d_6_);
lean_inc(v_r_4_);
v_info_26_ = l_GrowthSearchSparse_analyze(v_n_3_, v_r_4_, v_t_5_, v_d_6_, v_basis_7_, v_budget_8_, v_snd_16_);
v_fst_27_ = lean_ctor_get(v_info_26_, 0);
v_snd_28_ = lean_ctor_get(v_info_26_, 1);
v_isSharedCheck_49_ = !lean_is_exclusive(v_info_26_);
if (v_isSharedCheck_49_ == 0)
{
v___x_30_ = v_info_26_;
v_isShared_31_ = v_isSharedCheck_49_;
goto v_resetjp_29_;
}
else
{
lean_inc(v_snd_28_);
lean_inc(v_fst_27_);
lean_dec(v_info_26_);
v___x_30_ = lean_box(0);
v_isShared_31_ = v_isSharedCheck_49_;
goto v_resetjp_29_;
}
v_resetjp_29_:
{
lean_object* v_one_32_; lean_object* v_n_33_; uint8_t v___x_41_; 
v_one_32_ = lean_unsigned_to_nat(1u);
v_n_33_ = lean_nat_sub(v_fst_15_, v_one_32_);
lean_dec(v_fst_15_);
v___x_41_ = lean_unbox(v_fst_27_);
lean_dec(v_fst_27_);
if (v___x_41_ == 0)
{
lean_object* v_fst_42_; uint8_t v___x_43_; 
v_fst_42_ = lean_ctor_get(v_snd_28_, 0);
v___x_43_ = lean_unbox(v_fst_42_);
if (v___x_43_ == 0)
{
lean_object* v_snd_44_; lean_object* v_n_45_; lean_object* v___x_46_; lean_object* v___x_47_; lean_object* v___x_48_; 
lean_del_object(v___x_30_);
v_snd_44_ = lean_ctor_get(v_snd_28_, 1);
lean_inc(v_snd_44_);
lean_dec(v_snd_28_);
v_n_45_ = lean_nat_sub(v_x_9_, v_one_32_);
lean_inc_ref(v_d_6_);
lean_inc(v_t_5_);
v___x_46_ = l_GrowthSearchSparse_branches___redArg(v_n_3_, v_t_5_, v_d_6_, v_snd_16_, v_snd_44_);
v___x_47_ = ((lean_object*)(l_GrowthSearchSparse_splitJobs___closed__0));
v___x_48_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00GrowthSearchSparse_splitJobs_spec__0(v_n_33_, v_n_3_, v_r_4_, v_t_5_, v_d_6_, v_basis_7_, v_budget_8_, v_n_45_, v___x_46_, v___x_47_);
lean_dec(v_n_45_);
return v___x_48_;
}
else
{
lean_dec(v_snd_28_);
lean_dec_ref(v_d_6_);
lean_dec(v_t_5_);
lean_dec(v_r_4_);
goto v___jp_34_;
}
}
else
{
lean_dec(v_snd_28_);
lean_dec_ref(v_d_6_);
lean_dec(v_t_5_);
lean_dec(v_r_4_);
goto v___jp_34_;
}
v___jp_34_:
{
lean_object* v___x_35_; lean_object* v___x_37_; 
v___x_35_ = lean_nat_add(v_n_33_, v_one_32_);
lean_dec(v_n_33_);
if (v_isShared_31_ == 0)
{
lean_ctor_set(v___x_30_, 1, v_snd_16_);
lean_ctor_set(v___x_30_, 0, v___x_35_);
v___x_37_ = v___x_30_;
goto v_reusejp_36_;
}
else
{
lean_object* v_reuseFailAlloc_40_; 
v_reuseFailAlloc_40_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_40_, 0, v___x_35_);
lean_ctor_set(v_reuseFailAlloc_40_, 1, v_snd_16_);
v___x_37_ = v_reuseFailAlloc_40_;
goto v_reusejp_36_;
}
v_reusejp_36_:
{
lean_object* v___x_38_; lean_object* v___x_39_; 
v___x_38_ = lean_box(0);
v___x_39_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_39_, 0, v___x_37_);
lean_ctor_set(v___x_39_, 1, v___x_38_);
return v___x_39_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00GrowthSearchSparse_splitJobs_spec__0(lean_object* v_n_51_, lean_object* v_n_52_, lean_object* v_r_53_, lean_object* v_t_54_, lean_object* v_d_55_, lean_object* v_basis_56_, lean_object* v_budget_57_, lean_object* v_n_58_, lean_object* v_a_59_, lean_object* v_a_60_){
_start:
{
if (lean_obj_tag(v_a_59_) == 0)
{
lean_object* v___x_61_; 
lean_dec_ref(v_d_55_);
lean_dec(v_t_54_);
lean_dec(v_r_53_);
lean_dec(v_n_51_);
v___x_61_ = lean_array_to_list(v_a_60_);
return v___x_61_;
}
else
{
lean_object* v_head_62_; lean_object* v_tail_63_; lean_object* v___x_65_; uint8_t v_isShared_66_; uint8_t v_isSharedCheck_73_; 
v_head_62_ = lean_ctor_get(v_a_59_, 0);
v_tail_63_ = lean_ctor_get(v_a_59_, 1);
v_isSharedCheck_73_ = !lean_is_exclusive(v_a_59_);
if (v_isSharedCheck_73_ == 0)
{
v___x_65_ = v_a_59_;
v_isShared_66_ = v_isSharedCheck_73_;
goto v_resetjp_64_;
}
else
{
lean_inc(v_tail_63_);
lean_inc(v_head_62_);
lean_dec(v_a_59_);
v___x_65_ = lean_box(0);
v_isShared_66_ = v_isSharedCheck_73_;
goto v_resetjp_64_;
}
v_resetjp_64_:
{
lean_object* v___x_68_; 
lean_inc(v_n_51_);
if (v_isShared_66_ == 0)
{
lean_ctor_set_tag(v___x_65_, 0);
lean_ctor_set(v___x_65_, 1, v_head_62_);
lean_ctor_set(v___x_65_, 0, v_n_51_);
v___x_68_ = v___x_65_;
goto v_reusejp_67_;
}
else
{
lean_object* v_reuseFailAlloc_72_; 
v_reuseFailAlloc_72_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_72_, 0, v_n_51_);
lean_ctor_set(v_reuseFailAlloc_72_, 1, v_head_62_);
v___x_68_ = v_reuseFailAlloc_72_;
goto v_reusejp_67_;
}
v_reusejp_67_:
{
lean_object* v___x_69_; lean_object* v___x_70_; 
lean_inc_ref(v_d_55_);
lean_inc(v_t_54_);
lean_inc(v_r_53_);
v___x_69_ = l_GrowthSearchSparse_splitJobs(v_n_52_, v_r_53_, v_t_54_, v_d_55_, v_basis_56_, v_budget_57_, v_n_58_, v___x_68_);
v___x_70_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_a_60_, v___x_69_);
v_a_59_ = v_tail_63_;
v_a_60_ = v___x_70_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00GrowthSearchSparse_splitJobs_spec__0___boxed(lean_object* v_n_74_, lean_object* v_n_75_, lean_object* v_r_76_, lean_object* v_t_77_, lean_object* v_d_78_, lean_object* v_basis_79_, lean_object* v_budget_80_, lean_object* v_n_81_, lean_object* v_a_82_, lean_object* v_a_83_){
_start:
{
lean_object* v_res_84_; 
v_res_84_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00GrowthSearchSparse_splitJobs_spec__0(v_n_74_, v_n_75_, v_r_76_, v_t_77_, v_d_78_, v_basis_79_, v_budget_80_, v_n_81_, v_a_82_, v_a_83_);
lean_dec(v_n_81_);
lean_dec(v_budget_80_);
lean_dec(v_basis_79_);
lean_dec(v_n_75_);
return v_res_84_;
}
}
LEAN_EXPORT lean_object* l_GrowthSearchSparse_splitJobs___boxed(lean_object* v_n_85_, lean_object* v_r_86_, lean_object* v_t_87_, lean_object* v_d_88_, lean_object* v_basis_89_, lean_object* v_budget_90_, lean_object* v_x_91_, lean_object* v_x_92_){
_start:
{
lean_object* v_res_93_; 
v_res_93_ = l_GrowthSearchSparse_splitJobs(v_n_85_, v_r_86_, v_t_87_, v_d_88_, v_basis_89_, v_budget_90_, v_x_91_, v_x_92_);
lean_dec(v_x_91_);
lean_dec(v_budget_90_);
lean_dec(v_basis_89_);
lean_dec(v_n_85_);
return v_res_93_;
}
}
LEAN_EXPORT lean_object* l___private_LeanQEC_Stabilizer_GrowthSearchSparseSplit_0__GrowthSearchSparse_splitJobs_match__1_splitter___redArg(lean_object* v_x_94_, lean_object* v_x_95_, lean_object* v_h__1_96_, lean_object* v_h__2_97_, lean_object* v_h__3_98_){
_start:
{
lean_object* v_zero_99_; uint8_t v_isZero_100_; 
v_zero_99_ = lean_unsigned_to_nat(0u);
v_isZero_100_ = lean_nat_dec_eq(v_x_94_, v_zero_99_);
if (v_isZero_100_ == 1)
{
lean_object* v___x_101_; 
lean_dec(v_h__3_98_);
lean_dec(v_h__2_97_);
v___x_101_ = lean_apply_1(v_h__1_96_, v_x_95_);
return v___x_101_;
}
else
{
lean_object* v_fst_102_; lean_object* v_snd_103_; lean_object* v_one_104_; lean_object* v_n_105_; uint8_t v_isZero_106_; 
lean_dec(v_h__1_96_);
v_fst_102_ = lean_ctor_get(v_x_95_, 0);
lean_inc(v_fst_102_);
v_snd_103_ = lean_ctor_get(v_x_95_, 1);
lean_inc(v_snd_103_);
lean_dec_ref(v_x_95_);
v_one_104_ = lean_unsigned_to_nat(1u);
v_n_105_ = lean_nat_sub(v_x_94_, v_one_104_);
v_isZero_106_ = lean_nat_dec_eq(v_fst_102_, v_zero_99_);
if (v_isZero_106_ == 1)
{
lean_object* v___x_107_; 
lean_dec(v_fst_102_);
lean_dec(v_h__3_98_);
v___x_107_ = lean_apply_2(v_h__2_97_, v_n_105_, v_snd_103_);
return v___x_107_;
}
else
{
lean_object* v_n_108_; lean_object* v___x_109_; 
lean_dec(v_h__2_97_);
v_n_108_ = lean_nat_sub(v_fst_102_, v_one_104_);
lean_dec(v_fst_102_);
v___x_109_ = lean_apply_3(v_h__3_98_, v_n_105_, v_n_108_, v_snd_103_);
return v___x_109_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanQEC_Stabilizer_GrowthSearchSparseSplit_0__GrowthSearchSparse_splitJobs_match__1_splitter___redArg___boxed(lean_object* v_x_110_, lean_object* v_x_111_, lean_object* v_h__1_112_, lean_object* v_h__2_113_, lean_object* v_h__3_114_){
_start:
{
lean_object* v_res_115_; 
v_res_115_ = l___private_LeanQEC_Stabilizer_GrowthSearchSparseSplit_0__GrowthSearchSparse_splitJobs_match__1_splitter___redArg(v_x_110_, v_x_111_, v_h__1_112_, v_h__2_113_, v_h__3_114_);
lean_dec(v_x_110_);
return v_res_115_;
}
}
LEAN_EXPORT lean_object* l___private_LeanQEC_Stabilizer_GrowthSearchSparseSplit_0__GrowthSearchSparse_splitJobs_match__1_splitter(lean_object* v_n_116_, lean_object* v_r_117_, lean_object* v_t_118_, lean_object* v_motive_119_, lean_object* v_x_120_, lean_object* v_x_121_, lean_object* v_h__1_122_, lean_object* v_h__2_123_, lean_object* v_h__3_124_){
_start:
{
lean_object* v_zero_125_; uint8_t v_isZero_126_; 
v_zero_125_ = lean_unsigned_to_nat(0u);
v_isZero_126_ = lean_nat_dec_eq(v_x_120_, v_zero_125_);
if (v_isZero_126_ == 1)
{
lean_object* v___x_127_; 
lean_dec(v_h__3_124_);
lean_dec(v_h__2_123_);
v___x_127_ = lean_apply_1(v_h__1_122_, v_x_121_);
return v___x_127_;
}
else
{
lean_object* v_fst_128_; lean_object* v_snd_129_; lean_object* v_one_130_; lean_object* v_n_131_; uint8_t v_isZero_132_; 
lean_dec(v_h__1_122_);
v_fst_128_ = lean_ctor_get(v_x_121_, 0);
lean_inc(v_fst_128_);
v_snd_129_ = lean_ctor_get(v_x_121_, 1);
lean_inc(v_snd_129_);
lean_dec_ref(v_x_121_);
v_one_130_ = lean_unsigned_to_nat(1u);
v_n_131_ = lean_nat_sub(v_x_120_, v_one_130_);
v_isZero_132_ = lean_nat_dec_eq(v_fst_128_, v_zero_125_);
if (v_isZero_132_ == 1)
{
lean_object* v___x_133_; 
lean_dec(v_fst_128_);
lean_dec(v_h__3_124_);
v___x_133_ = lean_apply_2(v_h__2_123_, v_n_131_, v_snd_129_);
return v___x_133_;
}
else
{
lean_object* v_n_134_; lean_object* v___x_135_; 
lean_dec(v_h__2_123_);
v_n_134_ = lean_nat_sub(v_fst_128_, v_one_130_);
lean_dec(v_fst_128_);
v___x_135_ = lean_apply_3(v_h__3_124_, v_n_131_, v_n_134_, v_snd_129_);
return v___x_135_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_LeanQEC_Stabilizer_GrowthSearchSparseSplit_0__GrowthSearchSparse_splitJobs_match__1_splitter___boxed(lean_object* v_n_136_, lean_object* v_r_137_, lean_object* v_t_138_, lean_object* v_motive_139_, lean_object* v_x_140_, lean_object* v_x_141_, lean_object* v_h__1_142_, lean_object* v_h__2_143_, lean_object* v_h__3_144_){
_start:
{
lean_object* v_res_145_; 
v_res_145_ = l___private_LeanQEC_Stabilizer_GrowthSearchSparseSplit_0__GrowthSearchSparse_splitJobs_match__1_splitter(v_n_136_, v_r_137_, v_t_138_, v_motive_139_, v_x_140_, v_x_141_, v_h__1_142_, v_h__2_143_, v_h__3_144_);
lean_dec(v_x_140_);
lean_dec(v_t_138_);
lean_dec(v_r_137_);
lean_dec(v_n_136_);
return v_res_145_;
}
}
LEAN_EXPORT uint8_t l_GrowthSearchSparse_splitWorker___redArg___lam__0(lean_object* v_owner_146_, lean_object* v_w_147_, lean_object* v___x_148_, lean_object* v_n_149_, lean_object* v_r_150_, lean_object* v_t_151_, lean_object* v_d_152_, lean_object* v_basis_153_, lean_object* v_budget_154_, lean_object* v_cap_155_, lean_object* v_i_156_){
_start:
{
lean_object* v___x_157_; uint8_t v___x_158_; 
lean_inc(v_i_156_);
v___x_157_ = lean_apply_1(v_owner_146_, v_i_156_);
v___x_158_ = lean_nat_dec_eq(v___x_157_, v_w_147_);
lean_dec(v___x_157_);
if (v___x_158_ == 0)
{
uint8_t v___x_159_; 
lean_dec(v_i_156_);
lean_dec(v_budget_154_);
lean_dec(v_basis_153_);
lean_dec_ref(v_d_152_);
lean_dec(v_t_151_);
lean_dec(v_r_150_);
lean_dec(v_n_149_);
v___x_159_ = 1;
return v___x_159_;
}
else
{
lean_object* v_a_160_; lean_object* v_fst_161_; lean_object* v_snd_162_; lean_object* v___x_163_; 
v_a_160_ = l_List_get___redArg(v___x_148_, v_i_156_);
v_fst_161_ = lean_ctor_get(v_a_160_, 0);
lean_inc(v_fst_161_);
v_snd_162_ = lean_ctor_get(v_a_160_, 1);
lean_inc(v_snd_162_);
lean_dec(v_a_160_);
v___x_163_ = l_GrowthSearchSparse_runLimited(v_n_149_, v_r_150_, v_t_151_, v_d_152_, v_basis_153_, v_budget_154_, v_fst_161_, v_cap_155_, v_snd_162_);
lean_dec(v_fst_161_);
if (lean_obj_tag(v___x_163_) == 1)
{
lean_object* v_val_164_; lean_object* v_fst_165_; uint8_t v___x_166_; 
v_val_164_ = lean_ctor_get(v___x_163_, 0);
lean_inc(v_val_164_);
lean_dec_ref(v___x_163_);
v_fst_165_ = lean_ctor_get(v_val_164_, 0);
lean_inc(v_fst_165_);
lean_dec(v_val_164_);
v___x_166_ = lean_unbox(v_fst_165_);
if (v___x_166_ == 1)
{
uint8_t v___x_167_; 
v___x_167_ = lean_unbox(v_fst_165_);
lean_dec(v_fst_165_);
return v___x_167_;
}
else
{
uint8_t v___x_168_; 
lean_dec(v_fst_165_);
v___x_168_ = 0;
return v___x_168_;
}
}
else
{
uint8_t v___x_169_; 
lean_dec(v___x_163_);
v___x_169_ = 0;
return v___x_169_;
}
}
}
}
LEAN_EXPORT lean_object* l_GrowthSearchSparse_splitWorker___redArg___lam__0___boxed(lean_object* v_owner_170_, lean_object* v_w_171_, lean_object* v___x_172_, lean_object* v_n_173_, lean_object* v_r_174_, lean_object* v_t_175_, lean_object* v_d_176_, lean_object* v_basis_177_, lean_object* v_budget_178_, lean_object* v_cap_179_, lean_object* v_i_180_){
_start:
{
uint8_t v_res_181_; lean_object* v_r_182_; 
v_res_181_ = l_GrowthSearchSparse_splitWorker___redArg___lam__0(v_owner_170_, v_w_171_, v___x_172_, v_n_173_, v_r_174_, v_t_175_, v_d_176_, v_basis_177_, v_budget_178_, v_cap_179_, v_i_180_);
lean_dec(v_cap_179_);
lean_dec(v___x_172_);
lean_dec(v_w_171_);
v_r_182_ = lean_box(v_res_181_);
return v_r_182_;
}
}
LEAN_EXPORT uint8_t l_GrowthSearchSparse_splitWorker___redArg(lean_object* v_n_183_, lean_object* v_r_184_, lean_object* v_t_185_, lean_object* v_d_186_, lean_object* v_basis_187_, lean_object* v_budget_188_, lean_object* v_depth_189_, lean_object* v_job_190_, lean_object* v_owner_191_, lean_object* v_w_192_, lean_object* v_cap_193_){
_start:
{
lean_object* v___x_194_; lean_object* v___f_195_; lean_object* v___x_196_; lean_object* v___x_197_; uint8_t v___x_198_; 
lean_inc_ref(v_d_186_);
lean_inc(v_t_185_);
lean_inc(v_r_184_);
v___x_194_ = l_GrowthSearchSparse_splitJobs(v_n_183_, v_r_184_, v_t_185_, v_d_186_, v_basis_187_, v_budget_188_, v_depth_189_, v_job_190_);
lean_inc(v___x_194_);
v___f_195_ = lean_alloc_closure((void*)(l_GrowthSearchSparse_splitWorker___redArg___lam__0___boxed), 11, 10);
lean_closure_set(v___f_195_, 0, v_owner_191_);
lean_closure_set(v___f_195_, 1, v_w_192_);
lean_closure_set(v___f_195_, 2, v___x_194_);
lean_closure_set(v___f_195_, 3, v_n_183_);
lean_closure_set(v___f_195_, 4, v_r_184_);
lean_closure_set(v___f_195_, 5, v_t_185_);
lean_closure_set(v___f_195_, 6, v_d_186_);
lean_closure_set(v___f_195_, 7, v_basis_187_);
lean_closure_set(v___f_195_, 8, v_budget_188_);
lean_closure_set(v___f_195_, 9, v_cap_193_);
v___x_196_ = l_List_lengthTR___redArg(v___x_194_);
lean_dec(v___x_194_);
v___x_197_ = l_List_finRange(v___x_196_);
v___x_198_ = l_List_all___redArg(v___x_197_, v___f_195_);
return v___x_198_;
}
}
LEAN_EXPORT lean_object* l_GrowthSearchSparse_splitWorker___redArg___boxed(lean_object* v_n_199_, lean_object* v_r_200_, lean_object* v_t_201_, lean_object* v_d_202_, lean_object* v_basis_203_, lean_object* v_budget_204_, lean_object* v_depth_205_, lean_object* v_job_206_, lean_object* v_owner_207_, lean_object* v_w_208_, lean_object* v_cap_209_){
_start:
{
uint8_t v_res_210_; lean_object* v_r_211_; 
v_res_210_ = l_GrowthSearchSparse_splitWorker___redArg(v_n_199_, v_r_200_, v_t_201_, v_d_202_, v_basis_203_, v_budget_204_, v_depth_205_, v_job_206_, v_owner_207_, v_w_208_, v_cap_209_);
lean_dec(v_depth_205_);
v_r_211_ = lean_box(v_res_210_);
return v_r_211_;
}
}
LEAN_EXPORT uint8_t l_GrowthSearchSparse_splitWorker(lean_object* v_n_212_, lean_object* v_r_213_, lean_object* v_t_214_, lean_object* v_d_215_, lean_object* v_basis_216_, lean_object* v_budget_217_, lean_object* v_depth_218_, lean_object* v_job_219_, lean_object* v_workers_220_, lean_object* v_owner_221_, lean_object* v_w_222_, lean_object* v_cap_223_){
_start:
{
uint8_t v___x_224_; 
v___x_224_ = l_GrowthSearchSparse_splitWorker___redArg(v_n_212_, v_r_213_, v_t_214_, v_d_215_, v_basis_216_, v_budget_217_, v_depth_218_, v_job_219_, v_owner_221_, v_w_222_, v_cap_223_);
return v___x_224_;
}
}
LEAN_EXPORT lean_object* l_GrowthSearchSparse_splitWorker___boxed(lean_object* v_n_225_, lean_object* v_r_226_, lean_object* v_t_227_, lean_object* v_d_228_, lean_object* v_basis_229_, lean_object* v_budget_230_, lean_object* v_depth_231_, lean_object* v_job_232_, lean_object* v_workers_233_, lean_object* v_owner_234_, lean_object* v_w_235_, lean_object* v_cap_236_){
_start:
{
uint8_t v_res_237_; lean_object* v_r_238_; 
v_res_237_ = l_GrowthSearchSparse_splitWorker(v_n_225_, v_r_226_, v_t_227_, v_d_228_, v_basis_229_, v_budget_230_, v_depth_231_, v_job_232_, v_workers_233_, v_owner_234_, v_w_235_, v_cap_236_);
lean_dec(v_workers_233_);
lean_dec(v_depth_231_);
v_r_238_ = lean_box(v_res_237_);
return v_r_238_;
}
}
LEAN_EXPORT lean_object* l___private_LeanQEC_Stabilizer_GrowthSearchSparseSplit_0__GrowthSearchSparse_splitWorker_match__1_splitter___redArg(lean_object* v_x_239_, lean_object* v_h__1_240_, lean_object* v_h__2_241_){
_start:
{
if (lean_obj_tag(v_x_239_) == 1)
{
lean_object* v_val_242_; lean_object* v_fst_243_; uint8_t v___x_244_; 
v_val_242_ = lean_ctor_get(v_x_239_, 0);
v_fst_243_ = lean_ctor_get(v_val_242_, 0);
v___x_244_ = lean_unbox(v_fst_243_);
if (v___x_244_ == 1)
{
lean_object* v_snd_245_; lean_object* v___x_246_; 
lean_inc(v_val_242_);
lean_dec_ref(v_x_239_);
lean_dec(v_h__2_241_);
v_snd_245_ = lean_ctor_get(v_val_242_, 1);
lean_inc(v_snd_245_);
lean_dec(v_val_242_);
v___x_246_ = lean_apply_1(v_h__1_240_, v_snd_245_);
return v___x_246_;
}
else
{
lean_object* v___x_247_; 
lean_dec(v_h__1_240_);
v___x_247_ = lean_apply_2(v_h__2_241_, v_x_239_, lean_box(0));
return v___x_247_;
}
}
else
{
lean_object* v___x_248_; 
lean_dec(v_h__1_240_);
v___x_248_ = lean_apply_2(v_h__2_241_, v_x_239_, lean_box(0));
return v___x_248_;
}
}
}
LEAN_EXPORT lean_object* l___private_LeanQEC_Stabilizer_GrowthSearchSparseSplit_0__GrowthSearchSparse_splitWorker_match__1_splitter(lean_object* v_motive_249_, lean_object* v_x_250_, lean_object* v_h__1_251_, lean_object* v_h__2_252_){
_start:
{
if (lean_obj_tag(v_x_250_) == 1)
{
lean_object* v_val_253_; lean_object* v_fst_254_; uint8_t v___x_255_; 
v_val_253_ = lean_ctor_get(v_x_250_, 0);
v_fst_254_ = lean_ctor_get(v_val_253_, 0);
v___x_255_ = lean_unbox(v_fst_254_);
if (v___x_255_ == 1)
{
lean_object* v_snd_256_; lean_object* v___x_257_; 
lean_inc(v_val_253_);
lean_dec_ref(v_x_250_);
lean_dec(v_h__2_252_);
v_snd_256_ = lean_ctor_get(v_val_253_, 1);
lean_inc(v_snd_256_);
lean_dec(v_val_253_);
v___x_257_ = lean_apply_1(v_h__1_251_, v_snd_256_);
return v___x_257_;
}
else
{
lean_object* v___x_258_; 
lean_dec(v_h__1_251_);
v___x_258_ = lean_apply_2(v_h__2_252_, v_x_250_, lean_box(0));
return v___x_258_;
}
}
else
{
lean_object* v___x_259_; 
lean_dec(v_h__1_251_);
v___x_259_ = lean_apply_2(v_h__2_252_, v_x_250_, lean_box(0));
return v___x_259_;
}
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_LeanQEC_Stabilizer_GrowthSearchSparseLimit(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_LeanQEC_Stabilizer_GrowthSearchSparseSplit(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_LeanQEC_Stabilizer_GrowthSearchSparseLimit(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
