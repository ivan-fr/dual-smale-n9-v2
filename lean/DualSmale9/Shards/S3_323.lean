import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.leaf ⟨148,-10⟩ ⟨0,0⟩ ⟨1,-1⟩ 3) (.splitY3 (.leaf ⟨148,0⟩ ⟨2,-1⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨148,0⟩ ⟨0,0⟩ ⟨1,-1⟩ 2))))
private theorem c_0 : checkTwoVarTree true (655360) (589824) (131072) (65536) (851968) (327680) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨148,2⟩ ⟨1,-2⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))))
private theorem c_1 : checkTwoVarTree true (655360) (720896) (131072) (65536) (851968) (327680) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY2 t_0 t_1
private theorem c_2 : checkTwoVarTree true (655360) (655360) (131072) (131072) (851968) (327680) (65536) (65536) t_2 = true := combine_splitY2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨200,-20⟩ ⟨0,0⟩ ⟨3,-2⟩ 2) (.leaf ⟨200,-4⟩ ⟨0,0⟩ ⟨7,-3⟩ 4)) (.splitY3 .skip .skip)))
private theorem c_3 : checkTwoVarTree true (655360) (589824) (131072) (65536) (983040) (294912) (65536) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX3 (.leaf ⟨200,-8⟩ ⟨0,0⟩ ⟨7,-3⟩ 3) (.splitY3 .skip .skip))
private theorem c_4 : checkTwoVarTree true (589824) (720896) (65536) (65536) (983040) (294912) (65536) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitY2 (.leaf ⟨64,0⟩ ⟨46,-45⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨4,5⟩ ⟨88,8⟩ ⟨0,0⟩ 8) .skip)) (.splitY3 .skip (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨128,0⟩ ⟨89,-92⟩ ⟨0,0⟩ 1) .skip))))))
private theorem c_5 : checkTwoVarTree true (720896) (720896) (65536) (65536) (950272) (278528) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.leaf ⟨200,-4⟩ ⟨0,0⟩ ⟨7,-3⟩ 3)
private theorem c_6 : checkTwoVarTree true (720896) (688128) (65536) (32768) (950272) (311296) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_7 : checkTwoVarTree true (688128) (753664) (32768) (32768) (950272) (311296) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2))) (.splitX2 (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 4) .skip))
private theorem c_8 : checkTwoVarTree true (753664) (753664) (32768) (32768) (933888) (311296) (16384) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨38,0⟩ ⟨89,-92⟩ ⟨0,0⟩ 5) .skip)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitX3 (.leaf ⟨9,10⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leafQ3 2)) .skip)))
private theorem c_9 : checkTwoVarTree true (753664) (753664) (32768) (32768) (966656) (311296) (16384) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX3 t_8 t_9
private theorem c_10 : checkTwoVarTree true (753664) (753664) (32768) (32768) (950272) (311296) (32768) (16384) t_10 = true := combine_splitX3 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitX2 t_7 t_10
private theorem c_11 : checkTwoVarTree true (720896) (753664) (65536) (32768) (950272) (311296) (32768) (16384) t_11 = true := combine_splitX2 (by decide) c_7 c_10
private def t_12 : TwoVarTree := .splitY2 t_6 t_11
private theorem c_12 : checkTwoVarTree true (720896) (720896) (65536) (65536) (950272) (311296) (32768) (16384) t_12 = true := combine_splitY2 (by decide) c_6 c_11
private def t_13 : TwoVarTree := .splitY3 t_5 t_12
private theorem c_13 : checkTwoVarTree true (720896) (720896) (65536) (65536) (950272) (294912) (32768) (32768) t_13 = true := combine_splitY3 (by decide) c_5 c_12
private def t_14 : TwoVarTree := (.splitY3 .skip (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,-5⟩ 2) .skip)) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) (.splitX3 (.splitY3 .skip (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) .skip)) (.splitX2 (.leafQ3 5) .skip))) .skip))))
private theorem c_14 : checkTwoVarTree true (720896) (720896) (65536) (65536) (1015808) (294912) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX3 t_13 t_14
private theorem c_15 : checkTwoVarTree true (720896) (720896) (65536) (65536) (983040) (294912) (65536) (32768) t_15 = true := combine_splitX3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitX2 t_4 t_15
private theorem c_16 : checkTwoVarTree true (655360) (720896) (131072) (65536) (983040) (294912) (65536) (32768) t_16 = true := combine_splitX2 (by decide) c_4 c_15
private def t_17 : TwoVarTree := .splitY2 t_3 t_16
private theorem c_17 : checkTwoVarTree true (655360) (655360) (131072) (131072) (983040) (294912) (65536) (32768) t_17 = true := combine_splitY2 (by decide) c_3 c_16
private def t_18 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨200,-4⟩ ⟨0,0⟩ ⟨6,-3⟩ 4) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨200,-4⟩ ⟨0,0⟩ ⟨6,-3⟩ 2))) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨120,0⟩ ⟨0,0⟩ ⟨7,-3⟩ 3)))) .skip))
private theorem c_18 : checkTwoVarTree true (655360) (589824) (131072) (65536) (983040) (360448) (65536) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨200,-4⟩ ⟨0,0⟩ ⟨6,-3⟩ 3) (.splitY2 .skip (.leaf ⟨120,0⟩ ⟨0,0⟩ ⟨7,-3⟩ 4))) .skip)
private theorem c_19 : checkTwoVarTree true (589824) (720896) (65536) (65536) (983040) (360448) (65536) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_20 : checkTwoVarTree true (720896) (688128) (65536) (32768) (950272) (344064) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_21 : checkTwoVarTree true (688128) (753664) (32768) (32768) (950272) (344064) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 3) .skip)))
private theorem c_22 : checkTwoVarTree true (753664) (753664) (32768) (32768) (933888) (344064) (16384) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2) (.leafQ3 3))) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) .skip))
private theorem c_23 : checkTwoVarTree true (753664) (753664) (32768) (32768) (966656) (335872) (16384) (8192) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2) (.leafQ3 3))) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) .skip))
private theorem c_24 : checkTwoVarTree true (753664) (753664) (32768) (32768) (966656) (352256) (16384) (8192) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY3 t_23 t_24
private theorem c_25 : checkTwoVarTree true (753664) (753664) (32768) (32768) (966656) (344064) (16384) (16384) t_25 = true := combine_splitY3 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitX3 t_22 t_25
private theorem c_26 : checkTwoVarTree true (753664) (753664) (32768) (32768) (950272) (344064) (32768) (16384) t_26 = true := combine_splitX3 (by decide) c_22 c_25
private def t_27 : TwoVarTree := .splitX2 t_21 t_26
private theorem c_27 : checkTwoVarTree true (720896) (753664) (65536) (32768) (950272) (344064) (32768) (16384) t_27 = true := combine_splitX2 (by decide) c_21 c_26
private def t_28 : TwoVarTree := .splitY2 t_20 t_27
private theorem c_28 : checkTwoVarTree true (720896) (720896) (65536) (65536) (950272) (344064) (32768) (16384) t_28 = true := combine_splitY2 (by decide) c_20 c_27
private def t_29 : TwoVarTree := (.splitX2 (.leaf ⟨120,0⟩ ⟨0,0⟩ ⟨7,-3⟩ 2) (.leaf ⟨120,0⟩ ⟨0,0⟩ ⟨7,-3⟩ 3))
private theorem c_29 : checkTwoVarTree true (720896) (688128) (65536) (32768) (950272) (376832) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.leaf ⟨120,0⟩ ⟨0,0⟩ ⟨7,-3⟩ 2)
private theorem c_30 : checkTwoVarTree true (688128) (753664) (32768) (32768) (950272) (376832) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 3) .skip)))
private theorem c_31 : checkTwoVarTree true (753664) (753664) (32768) (32768) (933888) (376832) (16384) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leafQ3 4) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) .skip))
private theorem c_32 : checkTwoVarTree true (753664) (753664) (32768) (32768) (966656) (368640) (16384) (8192) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) .skip))
private theorem c_33 : checkTwoVarTree true (753664) (753664) (32768) (32768) (966656) (385024) (16384) (8192) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY3 t_32 t_33
private theorem c_34 : checkTwoVarTree true (753664) (753664) (32768) (32768) (966656) (376832) (16384) (16384) t_34 = true := combine_splitY3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitX3 t_31 t_34
private theorem c_35 : checkTwoVarTree true (753664) (753664) (32768) (32768) (950272) (376832) (32768) (16384) t_35 = true := combine_splitX3 (by decide) c_31 c_34
private def t_36 : TwoVarTree := .splitX2 t_30 t_35
private theorem c_36 : checkTwoVarTree true (720896) (753664) (65536) (32768) (950272) (376832) (32768) (16384) t_36 = true := combine_splitX2 (by decide) c_30 c_35
private def t_37 : TwoVarTree := .splitY2 t_29 t_36
private theorem c_37 : checkTwoVarTree true (720896) (720896) (65536) (65536) (950272) (376832) (32768) (16384) t_37 = true := combine_splitY2 (by decide) c_29 c_36
private def t_38 : TwoVarTree := .splitY3 t_28 t_37
private theorem c_38 : checkTwoVarTree true (720896) (720896) (65536) (65536) (950272) (360448) (32768) (32768) t_38 = true := combine_splitY3 (by decide) c_28 c_37
private def t_39 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨56,0⟩ ⟨0,0⟩ ⟨121,-41⟩ 4) (.leaf ⟨14,5⟩ ⟨0,0⟩ ⟨144,0⟩ 4)) .skip))
private theorem c_39 : checkTwoVarTree true (720896) (688128) (65536) (32768) (1015808) (344064) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨15,5⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨14,5⟩ ⟨0,0⟩ ⟨144,0⟩ 3)) .skip) (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) .skip)) (.splitX2 (.leafQ3 3) .skip)) (.splitY2 (.leaf ⟨14,5⟩ ⟨0,0⟩ ⟨144,0⟩ 3) (.splitX2 (.leafQ3 3) .skip))) .skip))
private theorem c_40 : checkTwoVarTree true (720896) (753664) (65536) (32768) (1015808) (344064) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY2 t_39 t_40
private theorem c_41 : checkTwoVarTree true (720896) (720896) (65536) (65536) (1015808) (344064) (32768) (16384) t_41 = true := combine_splitY2 (by decide) c_39 c_40
private def t_42 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨12,5⟩ ⟨0,0⟩ ⟨176,0⟩ 6) .skip)) (.splitX2 (.splitX3 (.leaf ⟨12,5⟩ ⟨0,0⟩ ⟨176,0⟩ 3) .skip) (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨7,-3⟩ ⟨112,0⟩ 3) (.splitX2 (.leafQ3 3) .skip)) .skip) .skip)))
private theorem c_42 : checkTwoVarTree true (720896) (720896) (65536) (65536) (1015808) (376832) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitY3 t_41 t_42
private theorem c_43 : checkTwoVarTree true (720896) (720896) (65536) (65536) (1015808) (360448) (32768) (32768) t_43 = true := combine_splitY3 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .splitX3 t_38 t_43
private theorem c_44 : checkTwoVarTree true (720896) (720896) (65536) (65536) (983040) (360448) (65536) (32768) t_44 = true := combine_splitX3 (by decide) c_38 c_43
private def t_45 : TwoVarTree := .splitX2 t_19 t_44
private theorem c_45 : checkTwoVarTree true (655360) (720896) (131072) (65536) (983040) (360448) (65536) (32768) t_45 = true := combine_splitX2 (by decide) c_19 c_44
private def t_46 : TwoVarTree := .splitY2 t_18 t_45
private theorem c_46 : checkTwoVarTree true (655360) (655360) (131072) (131072) (983040) (360448) (65536) (32768) t_46 = true := combine_splitY2 (by decide) c_18 c_45
private def t_47 : TwoVarTree := .splitY3 t_17 t_46
private theorem c_47 : checkTwoVarTree true (655360) (655360) (131072) (131072) (983040) (327680) (65536) (65536) t_47 = true := combine_splitY3 (by decide) c_17 c_46
private def t_48 : TwoVarTree := .splitX3 t_2 t_47
private theorem c_48 : checkTwoVarTree true (655360) (655360) (131072) (131072) (917504) (327680) (131072) (65536) t_48 = true := combine_splitX3 (by decide) c_2 c_47
private def t_49 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY2 (.leaf ⟨184,0⟩ ⟨11,-8⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨64,0⟩ ⟨53,-36⟩ ⟨0,0⟩ 2) .skip)))))
private theorem c_49 : checkTwoVarTree true (851968) (589824) (65536) (65536) (851968) (327680) (65536) (65536) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨13,-8⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨105,-73⟩ ⟨0,0⟩ 2) .skip) .skip)))
private theorem c_50 : checkTwoVarTree true (851968) (589824) (65536) (65536) (950272) (278528) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitX2 (.leaf ⟨200,-4⟩ ⟨0,0⟩ ⟨7,-3⟩ 2) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7)))
private theorem c_51 : checkTwoVarTree true (851968) (557056) (65536) (32768) (950272) (311296) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitX2 (.leaf ⟨176,0⟩ ⟨12,-9⟩ ⟨0,0⟩ 4) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 2) (.splitY3 (.splitX3 (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 2) (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨13,9⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.splitY2 (.leaf ⟨13,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨13,9⟩ ⟨176,0⟩ ⟨0,0⟩ 2)))))) .skip) .skip))
private theorem c_52 : checkTwoVarTree true (851968) (622592) (65536) (32768) (950272) (311296) (32768) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitY2 t_51 t_52
private theorem c_53 : checkTwoVarTree true (851968) (589824) (65536) (65536) (950272) (311296) (32768) (16384) t_53 = true := combine_splitY2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitY3 t_50 t_53
private theorem c_54 : checkTwoVarTree true (851968) (589824) (65536) (65536) (950272) (294912) (32768) (32768) t_54 = true := combine_splitY3 (by decide) c_50 c_53
private def t_55 : TwoVarTree := (.splitY3 .skip (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,-5⟩ 2) .skip) (.splitX3 (.splitY3 .skip (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨122,-39⟩ 3) (.splitX3 (.splitY3 .skip (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leafQ3 2) .skip))) .skip)) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨122,-39⟩ 5) (.splitX3 (.splitY3 .skip (.splitY2 (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 5) .skip)) .skip)))) .skip)) (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,-5⟩ 3) .skip) (.splitX3 (.splitY3 .skip (.splitY2 (.splitX2 (.splitX3 (.splitY3 .skip (.leafQ3 8)) .skip) .skip) .skip)) .skip))))
private theorem c_55 : checkTwoVarTree true (851968) (589824) (65536) (65536) (1015808) (294912) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitX3 t_54 t_55
private theorem c_56 : checkTwoVarTree true (851968) (589824) (65536) (65536) (983040) (294912) (65536) (32768) t_56 = true := combine_splitX3 (by decide) c_54 c_55
private def t_57 : TwoVarTree := (.splitX2 (.leaf ⟨192,-4⟩ ⟨0,0⟩ ⟨6,-3⟩ 4) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨128,0⟩ ⟨13,-8⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨144,0⟩ ⟨13,-8⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨13,8⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.splitY3 (.splitY2 (.leaf ⟨13,8⟩ ⟨176,0⟩ ⟨0,0⟩ 2) .skip) (.splitY2 (.leaf ⟨13,8⟩ ⟨176,0⟩ ⟨0,0⟩ 3) .skip))))))))
private theorem c_57 : checkTwoVarTree true (851968) (557056) (65536) (32768) (950272) (344064) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)))
private theorem c_58 : checkTwoVarTree true (819200) (622592) (32768) (32768) (950272) (344064) (32768) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 2) .skip) .skip)
private theorem c_59 : checkTwoVarTree true (884736) (622592) (32768) (32768) (933888) (344064) (16384) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 2) (.splitY3 (.splitY2 (.leaf ⟨13,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨13,9⟩ ⟨176,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leafQ3 2) .skip) (.leaf ⟨13,9⟩ ⟨176,0⟩ ⟨0,0⟩ 2)))) .skip) .skip)
private theorem c_60 : checkTwoVarTree true (884736) (622592) (32768) (32768) (966656) (335872) (16384) (8192) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 3) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) .skip) (.leaf ⟨13,9⟩ ⟨176,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.leafQ3 4) (.leafQ3 5)))) .skip) .skip)
private theorem c_61 : checkTwoVarTree true (884736) (622592) (32768) (32768) (966656) (352256) (16384) (8192) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitY3 t_60 t_61
private theorem c_62 : checkTwoVarTree true (884736) (622592) (32768) (32768) (966656) (344064) (16384) (16384) t_62 = true := combine_splitY3 (by decide) c_60 c_61
private def t_63 : TwoVarTree := .splitX3 t_59 t_62
private theorem c_63 : checkTwoVarTree true (884736) (622592) (32768) (32768) (950272) (344064) (32768) (16384) t_63 = true := combine_splitX3 (by decide) c_59 c_62
private def t_64 : TwoVarTree := .splitX2 t_58 t_63
private theorem c_64 : checkTwoVarTree true (851968) (622592) (65536) (32768) (950272) (344064) (32768) (16384) t_64 = true := combine_splitX2 (by decide) c_58 c_63
private def t_65 : TwoVarTree := .splitY2 t_57 t_64
private theorem c_65 : checkTwoVarTree true (851968) (589824) (65536) (65536) (950272) (344064) (32768) (16384) t_65 = true := combine_splitY2 (by decide) c_57 c_64
private def t_66 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨7,-3⟩ 3))
private theorem c_66 : checkTwoVarTree true (819200) (557056) (32768) (32768) (950272) (376832) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_67 : checkTwoVarTree true (884736) (557056) (32768) (32768) (933888) (376832) (16384) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitY2 (.leaf ⟨144,0⟩ ⟨13,-8⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨13,8⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.splitY3 (.splitY2 (.leaf ⟨13,8⟩ ⟨176,0⟩ ⟨0,0⟩ 4) .skip) (.splitY2 (.leaf ⟨13,8⟩ ⟨176,0⟩ ⟨0,0⟩ 4) .skip)))))
private theorem c_68 : checkTwoVarTree true (884736) (557056) (32768) (32768) (966656) (368640) (16384) (8192) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitY2 (.leaf ⟨96,0⟩ ⟨0,0⟩ ⟨7,-3⟩ 3) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨13,8⟩ ⟨176,0⟩ ⟨0,0⟩ 8) (.splitY3 (.splitY2 (.leafQ3 7) .skip) (.splitY2 (.leafQ3 4) .skip)))))
private theorem c_69 : checkTwoVarTree true (884736) (557056) (32768) (32768) (966656) (385024) (16384) (8192) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitY3 t_68 t_69
private theorem c_70 : checkTwoVarTree true (884736) (557056) (32768) (32768) (966656) (376832) (16384) (16384) t_70 = true := combine_splitY3 (by decide) c_68 c_69
private def t_71 : TwoVarTree := .splitX3 t_67 t_70
private theorem c_71 : checkTwoVarTree true (884736) (557056) (32768) (32768) (950272) (376832) (32768) (16384) t_71 = true := combine_splitX3 (by decide) c_67 c_70
private def t_72 : TwoVarTree := .splitX2 t_66 t_71
private theorem c_72 : checkTwoVarTree true (851968) (557056) (65536) (32768) (950272) (376832) (32768) (16384) t_72 = true := combine_splitX2 (by decide) c_66 c_71
private def t_73 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨7,-3⟩ 3))
private theorem c_73 : checkTwoVarTree true (819200) (622592) (32768) (32768) (950272) (376832) (32768) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 3) .skip)) .skip)
private theorem c_74 : checkTwoVarTree true (884736) (622592) (32768) (32768) (933888) (376832) (16384) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨13,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨13,9⟩ ⟨176,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4))) .skip) .skip)
private theorem c_75 : checkTwoVarTree true (884736) (622592) (32768) (32768) (966656) (368640) (16384) (8192) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨13,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨13,9⟩ ⟨176,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.leafQ3 8) (.leaf ⟨13,9⟩ ⟨176,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leafQ3 3) (.leafQ3 3))) .skip) .skip)
private theorem c_76 : checkTwoVarTree true (884736) (622592) (32768) (32768) (966656) (385024) (16384) (8192) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitY3 t_75 t_76
private theorem c_77 : checkTwoVarTree true (884736) (622592) (32768) (32768) (966656) (376832) (16384) (16384) t_77 = true := combine_splitY3 (by decide) c_75 c_76
private def t_78 : TwoVarTree := .splitX3 t_74 t_77
private theorem c_78 : checkTwoVarTree true (884736) (622592) (32768) (32768) (950272) (376832) (32768) (16384) t_78 = true := combine_splitX3 (by decide) c_74 c_77
private def t_79 : TwoVarTree := .splitX2 t_73 t_78
private theorem c_79 : checkTwoVarTree true (851968) (622592) (65536) (32768) (950272) (376832) (32768) (16384) t_79 = true := combine_splitX2 (by decide) c_73 c_78
private def t_80 : TwoVarTree := .splitY2 t_72 t_79
private theorem c_80 : checkTwoVarTree true (851968) (589824) (65536) (65536) (950272) (376832) (32768) (16384) t_80 = true := combine_splitY2 (by decide) c_72 c_79
private def t_81 : TwoVarTree := .splitY3 t_65 t_80
private theorem c_81 : checkTwoVarTree true (851968) (589824) (65536) (65536) (950272) (360448) (32768) (32768) t_81 = true := combine_splitY3 (by decide) c_65 c_80
private def t_82 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨121,-41⟩ 4) .skip) .skip)
private theorem c_82 : checkTwoVarTree true (819200) (557056) (32768) (32768) (1015808) (344064) (32768) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨121,-41⟩ 3) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 2) .skip)) (.splitY2 (.leafQ3 3) (.leafQ3 4))) .skip)) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) .skip) .skip) (.splitY2 (.leafQ3 6) .skip)) .skip)))
private theorem c_83 : checkTwoVarTree true (884736) (557056) (32768) (32768) (999424) (335872) (16384) (8192) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨14,5⟩ ⟨0,0⟩ ⟨144,0⟩ 5) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4)) .skip)) (.splitX2 (.splitX3 (.leafQ3 4) .skip) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.splitY2 (.leafQ3 3) .skip)) .skip)))
private theorem c_84 : checkTwoVarTree true (884736) (557056) (32768) (32768) (999424) (352256) (16384) (8192) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitY3 t_83 t_84
private theorem c_85 : checkTwoVarTree true (884736) (557056) (32768) (32768) (999424) (344064) (16384) (16384) t_85 = true := combine_splitY3 (by decide) c_83 c_84
private def t_86 : TwoVarTree := .skip
private theorem c_86 : checkTwoVarTree true (884736) (557056) (32768) (32768) (1032192) (344064) (16384) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitX3 t_85 t_86
private theorem c_87 : checkTwoVarTree true (884736) (557056) (32768) (32768) (1015808) (344064) (32768) (16384) t_87 = true := combine_splitX3 (by decide) c_85 c_86
private def t_88 : TwoVarTree := .splitX2 t_82 t_87
private theorem c_88 : checkTwoVarTree true (851968) (557056) (65536) (32768) (1015808) (344064) (32768) (16384) t_88 = true := combine_splitX2 (by decide) c_82 c_87
private def t_89 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨121,-41⟩ 3) (.splitX2 (.leaf ⟨15,5⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitX3 (.leafQ3 3) .skip))) (.splitY2 (.splitX2 .skip (.leaf ⟨14,5⟩ ⟨0,0⟩ ⟨144,0⟩ 3)) (.splitX2 (.leaf ⟨14,5⟩ ⟨0,0⟩ ⟨144,0⟩ 2) (.leaf ⟨0,0⟩ ⟨15,-5⟩ ⟨128,0⟩ 4)))) .skip)
private theorem c_89 : checkTwoVarTree true (819200) (622592) (32768) (32768) (1015808) (344064) (32768) (16384) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) .skip) .skip) .skip) (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) .skip) .skip) .skip)) .skip)
private theorem c_90 : checkTwoVarTree true (884736) (622592) (32768) (32768) (1015808) (344064) (32768) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitX2 t_89 t_90
private theorem c_91 : checkTwoVarTree true (851968) (622592) (65536) (32768) (1015808) (344064) (32768) (16384) t_91 = true := combine_splitX2 (by decide) c_89 c_90
private def t_92 : TwoVarTree := .splitY2 t_88 t_91
private theorem c_92 : checkTwoVarTree true (851968) (589824) (65536) (65536) (1015808) (344064) (32768) (16384) t_92 = true := combine_splitY2 (by decide) c_88 c_91
private def t_93 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨15,-3⟩ ⟨176,0⟩ 4)) (.splitX2 (.leaf ⟨14,5⟩ ⟨0,0⟩ ⟨176,0⟩ 3) (.splitX3 (.splitY3 (.leafQ3 4) .skip) .skip))) .skip) .skip)) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨14,5⟩ ⟨0,0⟩ ⟨128,0⟩ 8) .skip) .skip) (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨15,-4⟩ ⟨128,0⟩ 3) .skip) .skip) .skip) .skip)))
private theorem c_93 : checkTwoVarTree true (851968) (589824) (65536) (65536) (1015808) (376832) (32768) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitY3 t_92 t_93
private theorem c_94 : checkTwoVarTree true (851968) (589824) (65536) (65536) (1015808) (360448) (32768) (32768) t_94 = true := combine_splitY3 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .splitX3 t_81 t_94
private theorem c_95 : checkTwoVarTree true (851968) (589824) (65536) (65536) (983040) (360448) (65536) (32768) t_95 = true := combine_splitX3 (by decide) c_81 c_94
private def t_96 : TwoVarTree := .splitY3 t_56 t_95
private theorem c_96 : checkTwoVarTree true (851968) (589824) (65536) (65536) (983040) (327680) (65536) (65536) t_96 = true := combine_splitY3 (by decide) c_56 c_95
private def t_97 : TwoVarTree := .splitX3 t_49 t_96
private theorem c_97 : checkTwoVarTree true (851968) (589824) (65536) (65536) (917504) (327680) (131072) (65536) t_97 = true := combine_splitX3 (by decide) c_49 c_96
private def t_98 : TwoVarTree := .skip
private theorem c_98 : checkTwoVarTree true (983040) (589824) (65536) (65536) (917504) (327680) (131072) (65536) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitX2 t_97 t_98
private theorem c_99 : checkTwoVarTree true (917504) (589824) (131072) (65536) (917504) (327680) (131072) (65536) t_99 = true := combine_splitX2 (by decide) c_97 c_98
private def t_100 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨99,-81⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 1) (.leaf ⟨128,0⟩ ⟨99,-81⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨128,0⟩ ⟨97,-83⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨97,-83⟩ ⟨0,0⟩ 3))) .skip)
private theorem c_100 : checkTwoVarTree true (851968) (688128) (65536) (32768) (851968) (327680) (65536) (65536) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨128,0⟩ ⟨99,-81⟩ ⟨0,0⟩ 2) (.leaf ⟨6,5⟩ ⟨136,0⟩ ⟨0,0⟩ 3)) (.splitY3 .skip (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.splitX2 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 2) .skip))))
private theorem c_101 : checkTwoVarTree true (819200) (688128) (32768) (32768) (950272) (278528) (32768) (16384) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.leaf ⟨6,5⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.splitX2 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 4) .skip))))
private theorem c_102 : checkTwoVarTree true (819200) (688128) (32768) (32768) (950272) (311296) (32768) (16384) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitY3 t_101 t_102
private theorem c_103 : checkTwoVarTree true (819200) (688128) (32768) (32768) (950272) (294912) (32768) (32768) t_103 = true := combine_splitY3 (by decide) c_101 c_102
private def t_104 : TwoVarTree := .skip
private theorem c_104 : checkTwoVarTree true (884736) (688128) (32768) (32768) (950272) (294912) (32768) (32768) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitX2 t_103 t_104
private theorem c_105 : checkTwoVarTree true (851968) (688128) (65536) (32768) (950272) (294912) (32768) (32768) t_105 = true := combine_splitX2 (by decide) c_103 c_104
private def t_106 : TwoVarTree := (.splitY3 .skip (.splitX2 (.splitX3 (.splitY3 .skip (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) .skip) .skip) (.splitX2 (.splitX3 (.leafQ3 3) .skip) .skip))) .skip) .skip))
private theorem c_106 : checkTwoVarTree true (851968) (688128) (65536) (32768) (1015808) (294912) (32768) (32768) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitX3 t_105 t_106
private theorem c_107 : checkTwoVarTree true (851968) (688128) (65536) (32768) (983040) (294912) (65536) (32768) t_107 = true := combine_splitX3 (by decide) c_105 c_106
private def t_108 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip)) (.splitX2 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 2) .skip))
private theorem c_108 : checkTwoVarTree true (819200) (688128) (32768) (32768) (933888) (344064) (16384) (16384) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.splitX3 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 4)) .skip)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.splitX3 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.leafQ3 4)) .skip)))
private theorem c_109 : checkTwoVarTree true (819200) (688128) (32768) (32768) (966656) (344064) (16384) (16384) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitX3 t_108 t_109
private theorem c_110 : checkTwoVarTree true (819200) (688128) (32768) (32768) (950272) (344064) (32768) (16384) t_110 = true := combine_splitX3 (by decide) c_108 c_109
private def t_111 : TwoVarTree := .skip
private theorem c_111 : checkTwoVarTree true (884736) (688128) (32768) (32768) (950272) (344064) (32768) (16384) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := .splitX2 t_110 t_111
private theorem c_112 : checkTwoVarTree true (851968) (688128) (65536) (32768) (950272) (344064) (32768) (16384) t_112 = true := combine_splitX2 (by decide) c_110 c_111
private def t_113 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.splitX2 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.splitX2 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 2) .skip)))
private theorem c_113 : checkTwoVarTree true (819200) (688128) (32768) (32768) (933888) (376832) (16384) (16384) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.splitX3 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 3) (.leafQ3 3)) .skip)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.splitX3 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 5) (.leafQ3 3)) .skip)))
private theorem c_114 : checkTwoVarTree true (819200) (688128) (32768) (32768) (966656) (376832) (16384) (16384) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := .splitX3 t_113 t_114
private theorem c_115 : checkTwoVarTree true (819200) (688128) (32768) (32768) (950272) (376832) (32768) (16384) t_115 = true := combine_splitX3 (by decide) c_113 c_114
private def t_116 : TwoVarTree := .skip
private theorem c_116 : checkTwoVarTree true (884736) (688128) (32768) (32768) (950272) (376832) (32768) (16384) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := .splitX2 t_115 t_116
private theorem c_117 : checkTwoVarTree true (851968) (688128) (65536) (32768) (950272) (376832) (32768) (16384) t_117 = true := combine_splitX2 (by decide) c_115 c_116
private def t_118 : TwoVarTree := .splitY3 t_112 t_117
private theorem c_118 : checkTwoVarTree true (851968) (688128) (65536) (32768) (950272) (360448) (32768) (32768) t_118 = true := combine_splitY3 (by decide) c_112 c_117
private def t_119 : TwoVarTree := (.splitY3 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨15,5⟩ ⟨0,0⟩ ⟨128,0⟩ 6) .skip) (.splitX2 (.splitX3 (.leafQ3 3) .skip) .skip)) (.splitY2 (.splitX2 (.leaf ⟨14,5⟩ ⟨0,0⟩ ⟨144,0⟩ 3) .skip) (.splitX2 (.splitX3 (.leafQ3 2) .skip) .skip))) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨14,5⟩ ⟨0,0⟩ ⟨176,0⟩ 4) (.splitX2 (.splitX3 (.leafQ3 2) .skip) .skip)) .skip) .skip) .skip))
private theorem c_119 : checkTwoVarTree true (851968) (688128) (65536) (32768) (1015808) (360448) (32768) (32768) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := .splitX3 t_118 t_119
private theorem c_120 : checkTwoVarTree true (851968) (688128) (65536) (32768) (983040) (360448) (65536) (32768) t_120 = true := combine_splitX3 (by decide) c_118 c_119
private def t_121 : TwoVarTree := .splitY3 t_107 t_120
private theorem c_121 : checkTwoVarTree true (851968) (688128) (65536) (32768) (983040) (327680) (65536) (65536) t_121 = true := combine_splitY3 (by decide) c_107 c_120
private def t_122 : TwoVarTree := .splitX3 t_100 t_121
private theorem c_122 : checkTwoVarTree true (851968) (688128) (65536) (32768) (917504) (327680) (131072) (65536) t_122 = true := combine_splitX3 (by decide) c_100 c_121
private def t_123 : TwoVarTree := .skip
private theorem c_123 : checkTwoVarTree true (851968) (753664) (65536) (32768) (917504) (327680) (131072) (65536) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := .splitY2 t_122 t_123
private theorem c_124 : checkTwoVarTree true (851968) (720896) (65536) (65536) (917504) (327680) (131072) (65536) t_124 = true := combine_splitY2 (by decide) c_122 c_123
private def t_125 : TwoVarTree := .skip
private theorem c_125 : checkTwoVarTree true (983040) (720896) (65536) (65536) (917504) (327680) (131072) (65536) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := .splitX2 t_124 t_125
private theorem c_126 : checkTwoVarTree true (917504) (720896) (131072) (65536) (917504) (327680) (131072) (65536) t_126 = true := combine_splitX2 (by decide) c_124 c_125
private def t_127 : TwoVarTree := .splitY2 t_99 t_126
private theorem c_127 : checkTwoVarTree true (917504) (655360) (131072) (131072) (917504) (327680) (131072) (65536) t_127 = true := combine_splitY2 (by decide) c_99 c_126
private def t_128 : TwoVarTree := .splitX2 t_48 t_127
private theorem c_128 : checkTwoVarTree true (786432) (655360) (262144) (131072) (917504) (327680) (131072) (65536) t_128 = true := combine_splitX2 (by decide) c_48 c_127

def s3_tree_323 : TwoVarTree := t_128
theorem s3_cert_323 : checkTwoVarTree true (786432) (655360) (262144) (131072) (917504) (327680) (131072) (65536) s3_tree_323 = true := c_128

end DualSmale
