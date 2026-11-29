import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (589824) (589824) (65536) (65536) (720896) (753664) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨87,94⟩ ⟨0,0⟩ ⟨128,0⟩ 3) .skip) .skip))
private theorem c_1 : checkTwoVarTree true (720896) (557056) (65536) (32768) (688128) (737280) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨45,44⟩ ⟨0,0⟩ ⟨96,-6⟩ 4)) .skip) .skip)
private theorem c_2 : checkTwoVarTree true (688128) (622592) (32768) (32768) (688128) (737280) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨64,83⟩ ⟨0,0⟩ ⟨112,8⟩ 5) (.leaf ⟨62,67⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitY2 (.leaf ⟨31,34⟩ ⟨0,0⟩ ⟨64,0⟩ 5) (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) (.leafQ3 2)))))
private theorem c_3 : checkTwoVarTree true (753664) (622592) (32768) (32768) (671744) (737280) (16384) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨64,67⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitX2 (.leafQ3 3) (.leafQ3 5))) (.splitY2 .skip (.splitX2 .skip (.leafQ3 3))))
private theorem c_4 : checkTwoVarTree true (753664) (622592) (32768) (32768) (704512) (737280) (16384) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (753664) (622592) (32768) (32768) (688128) (737280) (32768) (16384) t_5 = true := combine_splitX3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitX2 t_2 t_5
private theorem c_6 : checkTwoVarTree true (720896) (622592) (65536) (32768) (688128) (737280) (32768) (16384) t_6 = true := combine_splitX2 (by decide) c_2 c_5
private def t_7 : TwoVarTree := .splitY2 t_1 t_6
private theorem c_7 : checkTwoVarTree true (720896) (589824) (65536) (65536) (688128) (737280) (32768) (16384) t_7 = true := combine_splitY2 (by decide) c_1 c_6
private def t_8 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 3)) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 .skip (.splitX2 .skip (.leafQ3 2)))) (.splitY3 (.splitY2 .skip (.leafQ3 4)) .skip))))
private theorem c_8 : checkTwoVarTree true (720896) (589824) (65536) (65536) (688128) (770048) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY3 t_7 t_8
private theorem c_9 : checkTwoVarTree true (720896) (589824) (65536) (65536) (688128) (753664) (32768) (32768) t_9 = true := combine_splitY3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leafQ3 2))) .skip) .skip))) .skip)
private theorem c_10 : checkTwoVarTree true (720896) (589824) (65536) (65536) (753664) (753664) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (720896) (589824) (65536) (65536) (720896) (753664) (65536) (32768) t_11 = true := combine_splitX3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitX2 t_0 t_11
private theorem c_12 : checkTwoVarTree true (655360) (589824) (131072) (65536) (720896) (753664) (65536) (32768) t_12 = true := combine_splitX2 (by decide) c_0 c_11
private def t_13 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨37,40⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) .skip) .skip))
private theorem c_13 : checkTwoVarTree true (589824) (688128) (65536) (32768) (688128) (737280) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 3)) .skip) .skip)
private theorem c_14 : checkTwoVarTree true (557056) (753664) (32768) (32768) (688128) (737280) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_15 : checkTwoVarTree true (622592) (753664) (32768) (32768) (671744) (737280) (16384) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.splitY2 .skip (.leafQ3 3)))
private theorem c_16 : checkTwoVarTree true (622592) (753664) (32768) (32768) (704512) (737280) (16384) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX3 t_15 t_16
private theorem c_17 : checkTwoVarTree true (622592) (753664) (32768) (32768) (688128) (737280) (32768) (16384) t_17 = true := combine_splitX3 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .splitX2 t_14 t_17
private theorem c_18 : checkTwoVarTree true (589824) (753664) (65536) (32768) (688128) (737280) (32768) (16384) t_18 = true := combine_splitX2 (by decide) c_14 c_17
private def t_19 : TwoVarTree := .splitY2 t_13 t_18
private theorem c_19 : checkTwoVarTree true (589824) (720896) (65536) (65536) (688128) (737280) (32768) (16384) t_19 = true := combine_splitY2 (by decide) c_13 c_18
private def t_20 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4)) (.splitY3 (.leafQ3 3) .skip))))
private theorem c_20 : checkTwoVarTree true (589824) (720896) (65536) (65536) (688128) (770048) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitY3 t_19 t_20
private theorem c_21 : checkTwoVarTree true (589824) (720896) (65536) (65536) (688128) (753664) (32768) (32768) t_21 = true := combine_splitY3 (by decide) c_19 c_20
private def t_22 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 4) .skip) .skip))) .skip)
private theorem c_22 : checkTwoVarTree true (589824) (720896) (65536) (65536) (753664) (753664) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX3 t_21 t_22
private theorem c_23 : checkTwoVarTree true (589824) (720896) (65536) (65536) (720896) (753664) (65536) (32768) t_23 = true := combine_splitX3 (by decide) c_21 c_22
private def t_24 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 4)) (.splitX2 (.leafQ3 3) (.leaf ⟨39,47⟩ ⟨112,8⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitX2 .skip (.leafQ3 3)) (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_24 : checkTwoVarTree true (688128) (688128) (32768) (32768) (671744) (737280) (16384) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 .skip (.leafQ3 4)))
private theorem c_25 : checkTwoVarTree true (688128) (688128) (32768) (32768) (704512) (737280) (16384) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (688128) (688128) (32768) (32768) (688128) (737280) (32768) (16384) t_26 = true := combine_splitX3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨49,41⟩ ⟨96,-4⟩ ⟨0,0⟩ 2) (.leaf ⟨71,65⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨41,39⟩ ⟨92,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX2 (.leafQ3 4) (.leaf ⟨47,41⟩ ⟨100,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨41,39⟩ ⟨110,0⟩ ⟨0,0⟩ 2) (.leaf ⟨47,43⟩ ⟨112,0⟩ ⟨0,0⟩ 1))))
private theorem c_27 : checkTwoVarTree true (753664) (688128) (32768) (32768) (671744) (737280) (16384) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨42,37⟩ ⟨84,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leafQ3 5) (.leaf ⟨14,13⟩ ⟨32,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leafQ3 5))))
private theorem c_28 : checkTwoVarTree true (753664) (688128) (32768) (32768) (704512) (737280) (16384) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX3 t_27 t_28
private theorem c_29 : checkTwoVarTree true (753664) (688128) (32768) (32768) (688128) (737280) (32768) (16384) t_29 = true := combine_splitX3 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitX2 t_26 t_29
private theorem c_30 : checkTwoVarTree true (720896) (688128) (65536) (32768) (688128) (737280) (32768) (16384) t_30 = true := combine_splitX2 (by decide) c_26 c_29
private def t_31 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) (.leaf ⟨39,44⟩ ⟨120,4⟩ ⟨0,0⟩ 1)) (.leaf ⟨21,23⟩ ⟨76,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 4)) (.splitX2 (.leafQ3 3) (.leaf ⟨22,23⟩ ⟨96,0⟩ ⟨0,0⟩ 1))))
private theorem c_31 : checkTwoVarTree true (688128) (753664) (32768) (32768) (671744) (737280) (16384) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leafQ3 5))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_32 : checkTwoVarTree true (688128) (753664) (32768) (32768) (704512) (737280) (16384) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX3 t_31 t_32
private theorem c_33 : checkTwoVarTree true (688128) (753664) (32768) (32768) (688128) (737280) (32768) (16384) t_33 = true := combine_splitX3 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 1)) (.splitY2 (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2)))
private theorem c_34 : checkTwoVarTree true (753664) (753664) (32768) (32768) (671744) (737280) (16384) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨45,45⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))
private theorem c_35 : checkTwoVarTree true (753664) (753664) (32768) (32768) (704512) (737280) (16384) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX3 t_34 t_35
private theorem c_36 : checkTwoVarTree true (753664) (753664) (32768) (32768) (688128) (737280) (32768) (16384) t_36 = true := combine_splitX3 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .splitX2 t_33 t_36
private theorem c_37 : checkTwoVarTree true (720896) (753664) (65536) (32768) (688128) (737280) (32768) (16384) t_37 = true := combine_splitX2 (by decide) c_33 c_36
private def t_38 : TwoVarTree := .splitY2 t_30 t_37
private theorem c_38 : checkTwoVarTree true (720896) (720896) (65536) (65536) (688128) (737280) (32768) (16384) t_38 = true := combine_splitY2 (by decide) c_30 c_37
private def t_39 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leafQ3 2))) (.splitY2 .skip (.leafQ3 3))) .skip)
private theorem c_39 : checkTwoVarTree true (688128) (688128) (32768) (32768) (688128) (770048) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 4)) (.splitX2 (.leafQ3 3) (.leaf ⟨47,43⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_40 : checkTwoVarTree true (753664) (688128) (32768) (32768) (671744) (770048) (16384) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 (.leafQ3 3) (.leafQ3 4)))
private theorem c_41 : checkTwoVarTree true (753664) (688128) (32768) (32768) (704512) (770048) (16384) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX3 t_40 t_41
private theorem c_42 : checkTwoVarTree true (753664) (688128) (32768) (32768) (688128) (770048) (32768) (16384) t_42 = true := combine_splitX3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitX2 t_39 t_42
private theorem c_43 : checkTwoVarTree true (720896) (688128) (65536) (32768) (688128) (770048) (32768) (16384) t_43 = true := combine_splitX2 (by decide) c_39 c_42
private def t_44 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_44 : checkTwoVarTree true (688128) (753664) (32768) (32768) (671744) (770048) (16384) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 5)) (.splitY2 (.leafQ3 3) (.leafQ3 3)))
private theorem c_45 : checkTwoVarTree true (688128) (753664) (32768) (32768) (704512) (770048) (16384) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitX3 t_44 t_45
private theorem c_46 : checkTwoVarTree true (688128) (753664) (32768) (32768) (688128) (770048) (32768) (16384) t_46 = true := combine_splitX3 (by decide) c_44 c_45
private def t_47 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 4)) (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_47 : checkTwoVarTree true (753664) (753664) (32768) (32768) (671744) (770048) (16384) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 3) .skip)) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) .skip)))
private theorem c_48 : checkTwoVarTree true (753664) (753664) (32768) (32768) (704512) (770048) (16384) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX3 t_47 t_48
private theorem c_49 : checkTwoVarTree true (753664) (753664) (32768) (32768) (688128) (770048) (32768) (16384) t_49 = true := combine_splitX3 (by decide) c_47 c_48
private def t_50 : TwoVarTree := .splitX2 t_46 t_49
private theorem c_50 : checkTwoVarTree true (720896) (753664) (65536) (32768) (688128) (770048) (32768) (16384) t_50 = true := combine_splitX2 (by decide) c_46 c_49
private def t_51 : TwoVarTree := .splitY2 t_43 t_50
private theorem c_51 : checkTwoVarTree true (720896) (720896) (65536) (65536) (688128) (770048) (32768) (16384) t_51 = true := combine_splitY2 (by decide) c_43 c_50
private def t_52 : TwoVarTree := .splitY3 t_38 t_51
private theorem c_52 : checkTwoVarTree true (720896) (720896) (65536) (65536) (688128) (753664) (32768) (32768) t_52 = true := combine_splitY3 (by decide) c_38 c_51
private def t_53 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 3)) .skip) .skip)
private theorem c_53 : checkTwoVarTree true (688128) (688128) (32768) (32768) (753664) (737280) (32768) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 (.leafQ3 5) (.leaf ⟨45,46⟩ ⟨7,1⟩ ⟨128,0⟩ 8))) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) .skip))
private theorem c_54 : checkTwoVarTree true (753664) (688128) (32768) (32768) (753664) (737280) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitX2 t_53 t_54
private theorem c_55 : checkTwoVarTree true (720896) (688128) (65536) (32768) (753664) (737280) (32768) (16384) t_55 = true := combine_splitX2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.leafQ3 3) (.leafQ3 3))) (.splitY3 (.leaf ⟨11,11⟩ ⟨0,0⟩ ⟨144,0⟩ 3) .skip))
private theorem c_56 : checkTwoVarTree true (688128) (753664) (32768) (32768) (753664) (737280) (32768) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 5)) (.splitX2 (.leafQ3 3) .skip)) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 2) .skip))) (.splitY3 (.splitY2 (.leaf ⟨11,11⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.splitX2 (.leafQ3 2) .skip)) .skip))
private theorem c_57 : checkTwoVarTree true (753664) (753664) (32768) (32768) (753664) (737280) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX2 t_56 t_57
private theorem c_58 : checkTwoVarTree true (720896) (753664) (65536) (32768) (753664) (737280) (32768) (16384) t_58 = true := combine_splitX2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitY2 t_55 t_58
private theorem c_59 : checkTwoVarTree true (720896) (720896) (65536) (65536) (753664) (737280) (32768) (16384) t_59 = true := combine_splitY2 (by decide) c_55 c_58
private def t_60 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) .skip) .skip)) (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) .skip) .skip) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 5) (.splitX2 (.leafQ3 2) .skip)) .skip) .skip)))
private theorem c_60 : checkTwoVarTree true (720896) (720896) (65536) (65536) (753664) (770048) (32768) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitY3 t_59 t_60
private theorem c_61 : checkTwoVarTree true (720896) (720896) (65536) (65536) (753664) (753664) (32768) (32768) t_61 = true := combine_splitY3 (by decide) c_59 c_60
private def t_62 : TwoVarTree := .splitX3 t_52 t_61
private theorem c_62 : checkTwoVarTree true (720896) (720896) (65536) (65536) (720896) (753664) (65536) (32768) t_62 = true := combine_splitX3 (by decide) c_52 c_61
private def t_63 : TwoVarTree := .splitX2 t_23 t_62
private theorem c_63 : checkTwoVarTree true (655360) (720896) (131072) (65536) (720896) (753664) (65536) (32768) t_63 = true := combine_splitX2 (by decide) c_23 c_62
private def t_64 : TwoVarTree := .splitY2 t_12 t_63
private theorem c_64 : checkTwoVarTree true (655360) (655360) (131072) (131072) (720896) (753664) (65536) (32768) t_64 = true := combine_splitY2 (by decide) c_12 c_63

def s3_tree_387 : TwoVarTree := t_64
theorem s3_cert_387 : checkTwoVarTree true (655360) (655360) (131072) (131072) (720896) (753664) (65536) (32768) s3_tree_387 = true := c_64

end DualSmale
