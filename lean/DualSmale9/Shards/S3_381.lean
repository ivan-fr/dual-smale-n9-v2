import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 4) .skip) .skip))
private theorem c_0 : checkTwoVarTree true (327680) (819200) (65536) (32768) (688128) (671744) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 5)) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 6)) (.splitY3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_1 : checkTwoVarTree true (327680) (884736) (65536) (32768) (688128) (671744) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY2 t_0 t_1
private theorem c_2 : checkTwoVarTree true (327680) (851968) (65536) (65536) (688128) (671744) (32768) (16384) t_2 = true := combine_splitY2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 6))))
private theorem c_3 : checkTwoVarTree true (327680) (851968) (65536) (65536) (688128) (704512) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY3 t_2 t_3
private theorem c_4 : checkTwoVarTree true (327680) (851968) (65536) (65536) (688128) (688128) (32768) (32768) t_4 = true := combine_splitY3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) .skip))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leafQ3 3) .skip))))
private theorem c_5 : checkTwoVarTree true (327680) (851968) (65536) (65536) (753664) (688128) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX3 t_4 t_5
private theorem c_6 : checkTwoVarTree true (327680) (851968) (65536) (65536) (720896) (688128) (65536) (32768) t_6 = true := combine_splitX3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨21,30⟩ ⟨0,0⟩ ⟨104,14⟩ 4) (.splitY2 (.leafQ3 3) (.leafQ3 3))) (.splitY3 (.splitY2 .skip (.leafQ3 3)) (.leafQ3 3)))
private theorem c_7 : checkTwoVarTree true (425984) (819200) (32768) (32768) (688128) (671744) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨37,36⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.splitX2 (.leafQ3 3) (.leaf ⟨14,25⟩ ⟨72,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.leaf ⟨21,29⟩ ⟨0,0⟩ ⟨96,6⟩ 2) (.leaf ⟨21,21⟩ ⟨0,0⟩ ⟨92,-2⟩ 4)))
private theorem c_8 : checkTwoVarTree true (491520) (819200) (32768) (32768) (671744) (671744) (16384) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.leaf ⟨11,10⟩ ⟨0,0⟩ ⟨44,0⟩ 4)) (.splitY2 (.leafQ3 3) (.leafQ3 4)))
private theorem c_9 : checkTwoVarTree true (491520) (819200) (32768) (32768) (704512) (671744) (16384) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX3 t_8 t_9
private theorem c_10 : checkTwoVarTree true (491520) (819200) (32768) (32768) (688128) (671744) (32768) (16384) t_10 = true := combine_splitX3 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitX2 t_7 t_10
private theorem c_11 : checkTwoVarTree true (458752) (819200) (65536) (32768) (688128) (671744) (32768) (16384) t_11 = true := combine_splitX2 (by decide) c_7 c_10
private def t_12 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leaf ⟨10,25⟩ ⟨88,2⟩ ⟨0,0⟩ 3))) (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_12 : checkTwoVarTree true (425984) (884736) (32768) (32768) (671744) (671744) (16384) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.splitY2 (.leafQ3 2) (.leafQ3 3)))
private theorem c_13 : checkTwoVarTree true (425984) (884736) (32768) (32768) (704512) (671744) (16384) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX3 t_12 t_13
private theorem c_14 : checkTwoVarTree true (425984) (884736) (32768) (32768) (688128) (671744) (32768) (16384) t_14 = true := combine_splitX3 (by decide) c_12 c_13
private def t_15 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨5,14⟩ ⟨42,8⟩ ⟨0,0⟩ 3) (.leaf ⟨5,9⟩ ⟨32,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.leaf ⟨5,9⟩ ⟨36,0⟩ ⟨0,0⟩ 2)))
private theorem c_15 : checkTwoVarTree true (491520) (884736) (32768) (32768) (671744) (671744) (16384) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.leaf ⟨15,27⟩ ⟨104,0⟩ ⟨0,0⟩ 7)) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_16 : checkTwoVarTree true (491520) (884736) (32768) (32768) (704512) (671744) (16384) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX3 t_15 t_16
private theorem c_17 : checkTwoVarTree true (491520) (884736) (32768) (32768) (688128) (671744) (32768) (16384) t_17 = true := combine_splitX3 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .splitX2 t_14 t_17
private theorem c_18 : checkTwoVarTree true (458752) (884736) (65536) (32768) (688128) (671744) (32768) (16384) t_18 = true := combine_splitX2 (by decide) c_14 c_17
private def t_19 : TwoVarTree := .splitY2 t_11 t_18
private theorem c_19 : checkTwoVarTree true (458752) (851968) (65536) (65536) (688128) (671744) (32768) (16384) t_19 = true := combine_splitY2 (by decide) c_11 c_18
private def t_20 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 5) (.leafQ3 3)) .skip)
private theorem c_20 : checkTwoVarTree true (425984) (819200) (32768) (32768) (688128) (704512) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.leafQ3 3) (.leafQ3 3))) (.splitY3 (.splitY2 .skip (.leafQ3 3)) (.leafQ3 3)))
private theorem c_21 : checkTwoVarTree true (491520) (819200) (32768) (32768) (688128) (704512) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (458752) (819200) (65536) (32768) (688128) (704512) (32768) (16384) t_22 = true := combine_splitX2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.splitY2 (.leafQ3 2) (.leafQ3 3))) (.splitY3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_23 : checkTwoVarTree true (425984) (884736) (32768) (32768) (688128) (704512) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.leaf ⟨5,9⟩ ⟨40,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leafQ3 5) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_24 : checkTwoVarTree true (491520) (884736) (32768) (32768) (671744) (704512) (16384) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.splitY2 (.leafQ3 2) (.leafQ3 3)))
private theorem c_25 : checkTwoVarTree true (491520) (884736) (32768) (32768) (704512) (704512) (16384) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (491520) (884736) (32768) (32768) (688128) (704512) (32768) (16384) t_26 = true := combine_splitX3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitX2 t_23 t_26
private theorem c_27 : checkTwoVarTree true (458752) (884736) (65536) (32768) (688128) (704512) (32768) (16384) t_27 = true := combine_splitX2 (by decide) c_23 c_26
private def t_28 : TwoVarTree := .splitY2 t_22 t_27
private theorem c_28 : checkTwoVarTree true (458752) (851968) (65536) (65536) (688128) (704512) (32768) (16384) t_28 = true := combine_splitY2 (by decide) c_22 c_27
private def t_29 : TwoVarTree := .splitY3 t_19 t_28
private theorem c_29 : checkTwoVarTree true (458752) (851968) (65536) (65536) (688128) (688128) (32768) (32768) t_29 = true := combine_splitY3 (by decide) c_19 c_28
private def t_30 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 3)) (.leafQ3 4)) (.splitY3 (.leafQ3 3) .skip)))
private theorem c_30 : checkTwoVarTree true (458752) (819200) (65536) (32768) (753664) (671744) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_31 : checkTwoVarTree true (425984) (884736) (32768) (32768) (753664) (671744) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 6)) (.splitY2 (.leafQ3 3) (.leafQ3 3))) (.splitY3 (.leafQ3 4) (.leafQ3 3)))
private theorem c_32 : checkTwoVarTree true (491520) (884736) (32768) (32768) (753664) (671744) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (458752) (884736) (65536) (32768) (753664) (671744) (32768) (16384) t_33 = true := combine_splitX2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitY2 t_30 t_33
private theorem c_34 : checkTwoVarTree true (458752) (851968) (65536) (65536) (753664) (671744) (32768) (16384) t_34 = true := combine_splitY2 (by decide) c_30 c_33
private def t_35 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 3) .skip) .skip)) (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitY3 (.leafQ3 2) (.leafQ3 2)))))
private theorem c_35 : checkTwoVarTree true (458752) (851968) (65536) (65536) (753664) (704512) (32768) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitY3 t_34 t_35
private theorem c_36 : checkTwoVarTree true (458752) (851968) (65536) (65536) (753664) (688128) (32768) (32768) t_36 = true := combine_splitY3 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .splitX3 t_29 t_36
private theorem c_37 : checkTwoVarTree true (458752) (851968) (65536) (65536) (720896) (688128) (65536) (32768) t_37 = true := combine_splitX3 (by decide) c_29 c_36
private def t_38 : TwoVarTree := .splitX2 t_6 t_37
private theorem c_38 : checkTwoVarTree true (393216) (851968) (131072) (65536) (720896) (688128) (65536) (32768) t_38 = true := combine_splitX2 (by decide) c_6 c_37
private def t_39 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)) (.splitY3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_39 : checkTwoVarTree true (294912) (950272) (32768) (32768) (688128) (671744) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 2) (.leaf ⟨14,47⟩ ⟨144,-2⟩ ⟨43,24⟩ 3))) (.splitY2 (.leafQ3 3) (.leafQ3 3))) (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 3)))
private theorem c_40 : checkTwoVarTree true (360448) (950272) (32768) (32768) (688128) (671744) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitX2 t_39 t_40
private theorem c_41 : checkTwoVarTree true (327680) (950272) (65536) (32768) (688128) (671744) (32768) (16384) t_41 = true := combine_splitX2 (by decide) c_39 c_40
private def t_42 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.splitY2 (.leafQ3 2) .skip)) (.splitY3 (.leafQ3 3) (.leafQ3 3))) (.splitX3 (.splitY2 (.splitX2 (.leafQ3 4) (.leaf ⟨6,27⟩ ⟨106,2⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.splitY2 (.leafQ3 2) .skip))))
private theorem c_42 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (688128) (671744) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitY2 t_41 t_42
private theorem c_43 : checkTwoVarTree true (327680) (983040) (65536) (65536) (688128) (671744) (32768) (16384) t_43 = true := combine_splitY2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_44 : checkTwoVarTree true (327680) (950272) (65536) (32768) (688128) (704512) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.leafQ3 2) (.leafQ3 2))) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.splitY2 (.leafQ3 2) .skip)) (.splitY3 (.leafQ3 4) (.leafQ3 3))))
private theorem c_45 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (688128) (704512) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY2 t_44 t_45
private theorem c_46 : checkTwoVarTree true (327680) (983040) (65536) (65536) (688128) (704512) (32768) (16384) t_46 = true := combine_splitY2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitY3 t_43 t_46
private theorem c_47 : checkTwoVarTree true (327680) (983040) (65536) (65536) (688128) (688128) (32768) (32768) t_47 = true := combine_splitY3 (by decide) c_43 c_46
private def t_48 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 3)))
private theorem c_48 : checkTwoVarTree true (327680) (950272) (65536) (32768) (753664) (671744) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitY3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_49 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (753664) (671744) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY2 t_48 t_49
private theorem c_50 : checkTwoVarTree true (327680) (983040) (65536) (65536) (753664) (671744) (32768) (16384) t_50 = true := combine_splitY2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_51 : checkTwoVarTree true (327680) (950272) (65536) (32768) (753664) (704512) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)))
private theorem c_52 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (753664) (704512) (32768) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitY2 t_51 t_52
private theorem c_53 : checkTwoVarTree true (327680) (983040) (65536) (65536) (753664) (704512) (32768) (16384) t_53 = true := combine_splitY2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitY3 t_50 t_53
private theorem c_54 : checkTwoVarTree true (327680) (983040) (65536) (65536) (753664) (688128) (32768) (32768) t_54 = true := combine_splitY3 (by decide) c_50 c_53
private def t_55 : TwoVarTree := .splitX3 t_47 t_54
private theorem c_55 : checkTwoVarTree true (327680) (983040) (65536) (65536) (720896) (688128) (65536) (32768) t_55 = true := combine_splitX3 (by decide) c_47 c_54
private def t_56 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨7,41⟩ ⟨136,20⟩ ⟨0,0⟩ 4) (.leafQ3 2)) (.leaf ⟨9,26⟩ ⟨112,16⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨9,27⟩ ⟨112,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨5,13⟩ ⟨176,16⟩ ⟨0,0⟩ 2)))
private theorem c_56 : checkTwoVarTree true (425984) (950272) (32768) (32768) (671744) (671744) (16384) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leaf ⟨10,27⟩ ⟨128,8⟩ ⟨0,0⟩ 2))) (.splitY2 (.leafQ3 3) (.leafQ3 5)))
private theorem c_57 : checkTwoVarTree true (425984) (950272) (32768) (32768) (704512) (671744) (16384) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX3 t_56 t_57
private theorem c_58 : checkTwoVarTree true (425984) (950272) (32768) (32768) (688128) (671744) (32768) (16384) t_58 = true := combine_splitX3 (by decide) c_56 c_57
private def t_59 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨11,26⟩ ⟨112,8⟩ ⟨0,0⟩ 3) (.leaf ⟨5,13⟩ ⟨144,16⟩ ⟨0,0⟩ 3)) (.leaf ⟨7,13⟩ ⟨176,0⟩ ⟨0,0⟩ 3)) .skip)
private theorem c_59 : checkTwoVarTree true (491520) (950272) (32768) (32768) (688128) (671744) (32768) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX2 t_58 t_59
private theorem c_60 : checkTwoVarTree true (458752) (950272) (65536) (32768) (688128) (671744) (32768) (16384) t_60 = true := combine_splitX2 (by decide) c_58 c_59
private def t_61 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leaf ⟨9,26⟩ ⟨128,16⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨3,9⟩ ⟨44,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5))) (.splitY2 (.leafQ3 3) (.leafQ3 4)))
private theorem c_61 : checkTwoVarTree true (425984) (950272) (32768) (32768) (671744) (704512) (16384) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 4))
private theorem c_62 : checkTwoVarTree true (425984) (950272) (32768) (32768) (704512) (704512) (16384) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitX3 t_61 t_62
private theorem c_63 : checkTwoVarTree true (425984) (950272) (32768) (32768) (688128) (704512) (32768) (16384) t_63 = true := combine_splitX3 (by decide) c_61 c_62
private def t_64 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨7,14⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitY3 (.splitX2 (.leafQ3 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leafQ3 3))) .skip)
private theorem c_64 : checkTwoVarTree true (491520) (950272) (32768) (32768) (688128) (704512) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX2 t_63 t_64
private theorem c_65 : checkTwoVarTree true (458752) (950272) (65536) (32768) (688128) (704512) (32768) (16384) t_65 = true := combine_splitX2 (by decide) c_63 c_64
private def t_66 : TwoVarTree := .splitY3 t_60 t_65
private theorem c_66 : checkTwoVarTree true (458752) (950272) (65536) (32768) (688128) (688128) (32768) (32768) t_66 = true := combine_splitY3 (by decide) c_60 c_65
private def t_67 : TwoVarTree := .skip
private theorem c_67 : checkTwoVarTree true (458752) (1015808) (65536) (32768) (688128) (688128) (32768) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY2 t_66 t_67
private theorem c_68 : checkTwoVarTree true (458752) (983040) (65536) (65536) (688128) (688128) (32768) (32768) t_68 = true := combine_splitY2 (by decide) c_66 c_67
private def t_69 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 4)) (.splitY3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_69 : checkTwoVarTree true (425984) (950272) (32768) (32768) (753664) (671744) (32768) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leaf ⟨7,13⟩ ⟨176,0⟩ ⟨0,0⟩ 3)) .skip) (.splitY2 (.leafQ3 4) .skip)) (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.leafQ3 5)))
private theorem c_70 : checkTwoVarTree true (491520) (950272) (32768) (32768) (753664) (671744) (32768) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitX2 t_69 t_70
private theorem c_71 : checkTwoVarTree true (458752) (950272) (65536) (32768) (753664) (671744) (32768) (16384) t_71 = true := combine_splitX2 (by decide) c_69 c_70
private def t_72 : TwoVarTree := .skip
private theorem c_72 : checkTwoVarTree true (458752) (1015808) (65536) (32768) (753664) (671744) (32768) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitY2 t_71 t_72
private theorem c_73 : checkTwoVarTree true (458752) (983040) (65536) (65536) (753664) (671744) (32768) (16384) t_73 = true := combine_splitY2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 4)) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.leafQ3 5)) (.splitY3 (.leafQ3 3) (.leafQ3 2)))) .skip)
private theorem c_74 : checkTwoVarTree true (458752) (983040) (65536) (65536) (753664) (704512) (32768) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitY3 t_73 t_74
private theorem c_75 : checkTwoVarTree true (458752) (983040) (65536) (65536) (753664) (688128) (32768) (32768) t_75 = true := combine_splitY3 (by decide) c_73 c_74
private def t_76 : TwoVarTree := .splitX3 t_68 t_75
private theorem c_76 : checkTwoVarTree true (458752) (983040) (65536) (65536) (720896) (688128) (65536) (32768) t_76 = true := combine_splitX3 (by decide) c_68 c_75
private def t_77 : TwoVarTree := .splitX2 t_55 t_76
private theorem c_77 : checkTwoVarTree true (393216) (983040) (131072) (65536) (720896) (688128) (65536) (32768) t_77 = true := combine_splitX2 (by decide) c_55 c_76
private def t_78 : TwoVarTree := .splitY2 t_38 t_77
private theorem c_78 : checkTwoVarTree true (393216) (917504) (131072) (131072) (720896) (688128) (65536) (32768) t_78 = true := combine_splitY2 (by decide) c_38 c_77
private def t_79 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 4) (.leafQ3 2)))) .skip) .skip)
private theorem c_79 : checkTwoVarTree true (327680) (851968) (65536) (65536) (720896) (753664) (65536) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 5) (.leafQ3 3)) (.splitY3 (.leafQ3 3) .skip)))
private theorem c_80 : checkTwoVarTree true (458752) (819200) (65536) (32768) (688128) (737280) (32768) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_81 : checkTwoVarTree true (425984) (884736) (32768) (32768) (688128) (737280) (32768) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.splitY2 (.leafQ3 2) (.leafQ3 3))) (.splitY3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_82 : checkTwoVarTree true (491520) (884736) (32768) (32768) (688128) (737280) (32768) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitX2 t_81 t_82
private theorem c_83 : checkTwoVarTree true (458752) (884736) (65536) (32768) (688128) (737280) (32768) (16384) t_83 = true := combine_splitX2 (by decide) c_81 c_82
private def t_84 : TwoVarTree := .splitY2 t_80 t_83
private theorem c_84 : checkTwoVarTree true (458752) (851968) (65536) (65536) (688128) (737280) (32768) (16384) t_84 = true := combine_splitY2 (by decide) c_80 c_83
private def t_85 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 2) .skip) .skip)) (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY3 (.leafQ3 2) (.leafQ3 2)))))
private theorem c_85 : checkTwoVarTree true (458752) (851968) (65536) (65536) (688128) (770048) (32768) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitY3 t_84 t_85
private theorem c_86 : checkTwoVarTree true (458752) (851968) (65536) (65536) (688128) (753664) (32768) (32768) t_86 = true := combine_splitY3 (by decide) c_84 c_85
private def t_87 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) .skip) (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leafQ3 3) .skip))))
private theorem c_87 : checkTwoVarTree true (458752) (851968) (65536) (65536) (753664) (753664) (32768) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitX3 t_86 t_87
private theorem c_88 : checkTwoVarTree true (458752) (851968) (65536) (65536) (720896) (753664) (65536) (32768) t_88 = true := combine_splitX3 (by decide) c_86 c_87
private def t_89 : TwoVarTree := .splitX2 t_79 t_88
private theorem c_89 : checkTwoVarTree true (393216) (851968) (131072) (65536) (720896) (753664) (65536) (32768) t_89 = true := combine_splitX2 (by decide) c_79 c_88
private def t_90 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 3)))
private theorem c_90 : checkTwoVarTree true (327680) (950272) (65536) (32768) (688128) (737280) (32768) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_91 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (688128) (737280) (32768) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitY2 t_90 t_91
private theorem c_92 : checkTwoVarTree true (327680) (983040) (65536) (65536) (688128) (737280) (32768) (16384) t_92 = true := combine_splitY2 (by decide) c_90 c_91
private def t_93 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_93 : checkTwoVarTree true (327680) (950272) (65536) (32768) (688128) (770048) (32768) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)))
private theorem c_94 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (688128) (770048) (32768) (16384) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitY2 t_93 t_94
private theorem c_95 : checkTwoVarTree true (327680) (983040) (65536) (65536) (688128) (770048) (32768) (16384) t_95 = true := combine_splitY2 (by decide) c_93 c_94
private def t_96 : TwoVarTree := .splitY3 t_92 t_95
private theorem c_96 : checkTwoVarTree true (327680) (983040) (65536) (65536) (688128) (753664) (32768) (32768) t_96 = true := combine_splitY3 (by decide) c_92 c_95
private def t_97 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_97 : checkTwoVarTree true (327680) (983040) (65536) (65536) (753664) (737280) (32768) (16384) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 2) .skip)) (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) .skip)))
private theorem c_98 : checkTwoVarTree true (327680) (983040) (65536) (65536) (753664) (770048) (32768) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitY3 t_97 t_98
private theorem c_99 : checkTwoVarTree true (327680) (983040) (65536) (65536) (753664) (753664) (32768) (32768) t_99 = true := combine_splitY3 (by decide) c_97 c_98
private def t_100 : TwoVarTree := .splitX3 t_96 t_99
private theorem c_100 : checkTwoVarTree true (327680) (983040) (65536) (65536) (720896) (753664) (65536) (32768) t_100 = true := combine_splitX3 (by decide) c_96 c_99
private def t_101 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_101 : checkTwoVarTree true (425984) (950272) (32768) (32768) (688128) (737280) (32768) (16384) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨7,14⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip) (.splitY2 (.leafQ3 3) .skip)) (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.leafQ3 4)))
private theorem c_102 : checkTwoVarTree true (491520) (950272) (32768) (32768) (688128) (737280) (32768) (16384) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitX2 t_101 t_102
private theorem c_103 : checkTwoVarTree true (458752) (950272) (65536) (32768) (688128) (737280) (32768) (16384) t_103 = true := combine_splitX2 (by decide) c_101 c_102
private def t_104 : TwoVarTree := .skip
private theorem c_104 : checkTwoVarTree true (458752) (1015808) (65536) (32768) (688128) (737280) (32768) (16384) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitY2 t_103 t_104
private theorem c_105 : checkTwoVarTree true (458752) (983040) (65536) (65536) (688128) (737280) (32768) (16384) t_105 = true := combine_splitY2 (by decide) c_103 c_104
private def t_106 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 3)) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) .skip) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 2)))) .skip)
private theorem c_106 : checkTwoVarTree true (458752) (983040) (65536) (65536) (688128) (770048) (32768) (16384) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitY3 t_105 t_106
private theorem c_107 : checkTwoVarTree true (458752) (983040) (65536) (65536) (688128) (753664) (32768) (32768) t_107 = true := combine_splitY3 (by decide) c_105 c_106
private def t_108 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 4))) .skip) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 4) .skip)) .skip))
private theorem c_108 : checkTwoVarTree true (458752) (983040) (65536) (65536) (753664) (753664) (32768) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitX3 t_107 t_108
private theorem c_109 : checkTwoVarTree true (458752) (983040) (65536) (65536) (720896) (753664) (65536) (32768) t_109 = true := combine_splitX3 (by decide) c_107 c_108
private def t_110 : TwoVarTree := .splitX2 t_100 t_109
private theorem c_110 : checkTwoVarTree true (393216) (983040) (131072) (65536) (720896) (753664) (65536) (32768) t_110 = true := combine_splitX2 (by decide) c_100 c_109
private def t_111 : TwoVarTree := .splitY2 t_89 t_110
private theorem c_111 : checkTwoVarTree true (393216) (917504) (131072) (131072) (720896) (753664) (65536) (32768) t_111 = true := combine_splitY2 (by decide) c_89 c_110
private def t_112 : TwoVarTree := .splitY3 t_78 t_111
private theorem c_112 : checkTwoVarTree true (393216) (917504) (131072) (131072) (720896) (720896) (65536) (65536) t_112 = true := combine_splitY3 (by decide) c_78 c_111

def s3_tree_381 : TwoVarTree := t_112
theorem s3_cert_381 : checkTwoVarTree true (393216) (917504) (131072) (131072) (720896) (720896) (65536) (65536) s3_tree_381 = true := c_112

end DualSmale
