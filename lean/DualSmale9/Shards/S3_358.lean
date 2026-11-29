import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (589824) (589824) (65536) (65536) (327680) (983040) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree true (688128) (557056) (32768) (32768) (294912) (950272) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨14,12⟩ ⟨60,2⟩ ⟨6,-5⟩ 5)) .skip) (.splitX3 (.splitX2 .skip (.leaf ⟨24,19⟩ ⟨120,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨24,21⟩ ⟨104,0⟩ ⟨12,-9⟩ 8)))))
private theorem c_2 : checkTwoVarTree true (753664) (540672) (32768) (16384) (294912) (933888) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX3 (.splitX2 .skip (.leaf ⟨23,18⟩ ⟨136,0⟩ ⟨0,0⟩ 2)) .skip)) (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨23,21⟩ ⟨128,2⟩ ⟨0,0⟩ 2) (.leaf ⟨24,19⟩ ⟨106,0⟩ ⟨12,-9⟩ 4)) (.splitX2 .skip (.leaf ⟨24,21⟩ ⟨128,4⟩ ⟨0,0⟩ 2))) (.splitX3 (.leaf ⟨12,9⟩ ⟨64,-2⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨23,22⟩ ⟨136,4⟩ ⟨0,0⟩ 2) (.leaf ⟨12,9⟩ ⟨54,0⟩ ⟨7,-5⟩ 4)))))
private theorem c_3 : checkTwoVarTree true (753664) (573440) (32768) (16384) (294912) (933888) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (753664) (557056) (32768) (32768) (294912) (933888) (32768) (16384) t_4 = true := combine_splitY2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .skip
private theorem c_5 : checkTwoVarTree true (753664) (557056) (32768) (32768) (294912) (966656) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY3 t_4 t_5
private theorem c_6 : checkTwoVarTree true (753664) (557056) (32768) (32768) (294912) (950272) (32768) (32768) t_6 = true := combine_splitY3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitX2 t_1 t_6
private theorem c_7 : checkTwoVarTree true (720896) (557056) (65536) (32768) (294912) (950272) (32768) (32768) t_7 = true := combine_splitX2 (by decide) c_1 c_6
private def t_8 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨11,9⟩ ⟨80,0⟩ ⟨0,0⟩ 2)) .skip) (.splitX3 (.splitX2 (.leaf ⟨10,9⟩ ⟨80,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,9⟩ ⟨78,-6⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨19,21⟩ ⟨136,10⟩ ⟨17,-7⟩ 4)))))) .skip)
private theorem c_8 : checkTwoVarTree true (688128) (622592) (32768) (32768) (294912) (950272) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨11,10⟩ ⟨72,0⟩ ⟨0,0⟩ 3) (.leaf ⟨23,22⟩ ⟨126,2⟩ ⟨14,-9⟩ 5)) (.splitX2 .skip (.leaf ⟨11,9⟩ ⟨68,0⟩ ⟨0,0⟩ 4))) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨11,9⟩ ⟨72,-2⟩ ⟨0,0⟩ 2) (.leaf ⟨21,19⟩ ⟨116,0⟩ ⟨13,-9⟩ 3)) (.splitX2 (.leaf ⟨11,11⟩ ⟨76,0⟩ ⟨0,0⟩ 4) (.leaf ⟨11,9⟩ ⟨70,0⟩ ⟨0,0⟩ 2))) .skip))
private theorem c_9 : checkTwoVarTree true (737280) (606208) (16384) (16384) (294912) (950272) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨12,11⟩ ⟨60,2⟩ ⟨7,-5⟩ 4) (.leaf ⟨22,19⟩ ⟨112,4⟩ ⟨13,-8⟩ 4)) (.splitX3 (.splitX2 .skip (.leaf ⟨11,9⟩ ⟨88,0⟩ ⟨0,0⟩ 3)) .skip)) (.splitY3 (.leaf ⟨11,9⟩ ⟨68,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨11,9⟩ ⟨94,0⟩ ⟨0,0⟩ 3) (.leaf ⟨11,9⟩ ⟨90,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨11,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))))
private theorem c_10 : checkTwoVarTree true (770048) (606208) (16384) (16384) (294912) (950272) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (753664) (606208) (32768) (16384) (294912) (950272) (32768) (32768) t_11 = true := combine_splitX2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨11,9⟩ ⟨68,-8⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨11,9⟩ ⟨76,0⟩ ⟨0,0⟩ 2) (.leaf ⟨15,13⟩ ⟨82,0⟩ ⟨13,-8⟩ 7))) (.splitX3 (.splitX2 .skip (.leaf ⟨11,9⟩ ⟨100,0⟩ ⟨0,0⟩ 6)) .skip))
private theorem c_12 : checkTwoVarTree true (737280) (630784) (16384) (8192) (294912) (950272) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨11,9⟩ ⟨76,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,9⟩ ⟨76,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨11,11⟩ ⟨110,2⟩ ⟨0,0⟩ 6) (.leaf ⟨11,11⟩ ⟨104,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨11,9⟩ ⟨128,0⟩ ⟨0,0⟩ 6))))
private theorem c_13 : checkTwoVarTree true (737280) (647168) (16384) (8192) (294912) (950272) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (737280) (638976) (16384) (16384) (294912) (950272) (32768) (32768) t_14 = true := combine_splitY2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨11,9⟩ ⟨70,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨11,9⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨11,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨11,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨11,9⟩ ⟨72,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨11,9⟩ ⟨94,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,9⟩ ⟨128,0⟩ ⟨0,0⟩ 6))))
private theorem c_15 : checkTwoVarTree true (770048) (638976) (16384) (16384) (294912) (950272) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX2 t_14 t_15
private theorem c_16 : checkTwoVarTree true (753664) (638976) (32768) (16384) (294912) (950272) (32768) (32768) t_16 = true := combine_splitX2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitY2 t_11 t_16
private theorem c_17 : checkTwoVarTree true (753664) (622592) (32768) (32768) (294912) (950272) (32768) (32768) t_17 = true := combine_splitY2 (by decide) c_11 c_16
private def t_18 : TwoVarTree := .splitX2 t_8 t_17
private theorem c_18 : checkTwoVarTree true (720896) (622592) (65536) (32768) (294912) (950272) (32768) (32768) t_18 = true := combine_splitX2 (by decide) c_8 c_17
private def t_19 : TwoVarTree := .splitY2 t_7 t_18
private theorem c_19 : checkTwoVarTree true (720896) (589824) (65536) (65536) (294912) (950272) (32768) (32768) t_19 = true := combine_splitY2 (by decide) c_7 c_18
private def t_20 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨12,9⟩ ⟨56,0⟩ ⟨7,-5⟩ 3))))) .skip) .skip))
private theorem c_20 : checkTwoVarTree true (720896) (557056) (65536) (32768) (360448) (950272) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨11,9⟩ ⟨56,-2⟩ ⟨14,-7⟩ 4) .skip)))))) .skip) .skip)
private theorem c_21 : checkTwoVarTree true (688128) (622592) (32768) (32768) (360448) (950272) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY3 (.splitX2 (.splitY2 .skip (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨11,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) .skip)) (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨25,24⟩ ⟨132,6⟩ ⟨19,-10⟩ 5) (.leaf ⟨25,23⟩ ⟨128,4⟩ ⟨13,-8⟩ 2)) (.splitX2 (.leaf ⟨25,20⟩ ⟨134,-4⟩ ⟨13,-8⟩ 2) (.leaf ⟨15,13⟩ ⟨70,0⟩ ⟨13,-8⟩ 4))) (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨12,11⟩ ⟨50,2⟩ ⟨10,-5⟩ 2) .skip)) (.splitX2 (.splitY3 (.leaf ⟨25,24⟩ ⟨128,4⟩ ⟨13,-7⟩ 2) .skip) (.leaf ⟨25,22⟩ ⟨136,0⟩ ⟨13,-7⟩ 2))))) .skip)
private theorem c_22 : checkTwoVarTree true (753664) (606208) (32768) (16384) (360448) (950272) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨11,9⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨11,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.splitY3 (.leaf ⟨24,21⟩ ⟨128,0⟩ ⟨15,-7⟩ 2) .skip))) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨11,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨12,10⟩ ⟨66,0⟩ ⟨13,-7⟩ 5)) (.splitX2 (.splitY3 (.leaf ⟨11,12⟩ ⟨58,4⟩ ⟨18,-7⟩ 4) .skip) (.leaf ⟨12,10⟩ ⟨68,0⟩ ⟨13,-7⟩ 3))) .skip))
private theorem c_23 : checkTwoVarTree true (737280) (638976) (16384) (16384) (360448) (950272) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨11,9⟩ ⟨70,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,9⟩ ⟨72,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨12,10⟩ ⟨62,0⟩ ⟨13,-7⟩ 5) (.leaf ⟨12,10⟩ ⟨58,0⟩ ⟨13,-7⟩ 3)) (.leaf ⟨12,10⟩ ⟨62,0⟩ ⟨14,-7⟩ 4)))
private theorem c_24 : checkTwoVarTree true (770048) (638976) (16384) (16384) (360448) (933888) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.leaf ⟨11,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨11,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨12,10⟩ ⟨88,0⟩ ⟨13,-7⟩ 4)) (.leaf ⟨12,10⟩ ⟨82,0⟩ ⟨13,-8⟩ 4))) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨12,10⟩ ⟨78,0⟩ ⟨13,-7⟩ 2))))
private theorem c_25 : checkTwoVarTree true (770048) (638976) (16384) (16384) (360448) (966656) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (770048) (638976) (16384) (16384) (360448) (950272) (32768) (32768) t_26 = true := combine_splitY3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitX2 t_23 t_26
private theorem c_27 : checkTwoVarTree true (753664) (638976) (32768) (16384) (360448) (950272) (32768) (32768) t_27 = true := combine_splitX2 (by decide) c_23 c_26
private def t_28 : TwoVarTree := .splitY2 t_22 t_27
private theorem c_28 : checkTwoVarTree true (753664) (622592) (32768) (32768) (360448) (950272) (32768) (32768) t_28 = true := combine_splitY2 (by decide) c_22 c_27
private def t_29 : TwoVarTree := .splitX2 t_21 t_28
private theorem c_29 : checkTwoVarTree true (720896) (622592) (65536) (32768) (360448) (950272) (32768) (32768) t_29 = true := combine_splitX2 (by decide) c_21 c_28
private def t_30 : TwoVarTree := .splitY2 t_20 t_29
private theorem c_30 : checkTwoVarTree true (720896) (589824) (65536) (65536) (360448) (950272) (32768) (32768) t_30 = true := combine_splitY2 (by decide) c_20 c_29
private def t_31 : TwoVarTree := .splitX3 t_19 t_30
private theorem c_31 : checkTwoVarTree true (720896) (589824) (65536) (65536) (327680) (950272) (65536) (32768) t_31 = true := combine_splitX3 (by decide) c_19 c_30
private def t_32 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨6,5⟩ ⟨54,0⟩ ⟨6,-4⟩ 5)) .skip) .skip)))))) .skip)
private theorem c_32 : checkTwoVarTree true (720896) (589824) (65536) (65536) (327680) (1015808) (65536) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY3 t_31 t_32
private theorem c_33 : checkTwoVarTree true (720896) (589824) (65536) (65536) (327680) (983040) (65536) (65536) t_33 = true := combine_splitY3 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitX2 t_0 t_33
private theorem c_34 : checkTwoVarTree true (655360) (589824) (131072) (65536) (327680) (983040) (65536) (65536) t_34 = true := combine_splitX2 (by decide) c_0 c_33
private def t_35 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨5,5⟩ ⟨52,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨9,10⟩ ⟨104,0⟩ ⟨0,0⟩ 2) (.leaf ⟨5,5⟩ ⟨64,0⟩ ⟨0,0⟩ 2))))) (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨5,5⟩ ⟨64,0⟩ ⟨0,0⟩ 3)))))) .skip))
private theorem c_35 : checkTwoVarTree true (589824) (688128) (65536) (32768) (294912) (950272) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨9,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2))))) .skip)
private theorem c_36 : checkTwoVarTree true (557056) (737280) (32768) (16384) (294912) (933888) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY2 .skip (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨9,13⟩ ⟨112,4⟩ ⟨50,-13⟩ 3) .skip)) (.splitY3 (.leaf ⟨8,11⟩ ⟨98,0⟩ ⟨34,-10⟩ 3) .skip)) (.splitY3 (.splitX3 (.leaf ⟨4,8⟩ ⟨48,4⟩ ⟨35,-8⟩ 5) .skip) .skip)))
private theorem c_37 : checkTwoVarTree true (540672) (770048) (16384) (16384) (294912) (933888) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨9,11⟩ ⟨124,-6⟩ ⟨16,-6⟩ 3)) (.leaf ⟨9,11⟩ ⟨116,0⟩ ⟨18,-6⟩ 5)) (.leaf ⟨9,12⟩ ⟨136,0⟩ ⟨14,-5⟩ 3)) (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨5,7⟩ ⟨54,2⟩ ⟨19,-5⟩ 3) .skip)) (.splitX2 (.splitY3 (.leaf ⟨9,11⟩ ⟨74,0⟩ ⟨56,-17⟩ 6) .skip) (.leaf ⟨9,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2))))
private theorem c_38 : checkTwoVarTree true (573440) (770048) (16384) (16384) (294912) (933888) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitX2 t_37 t_38
private theorem c_39 : checkTwoVarTree true (557056) (770048) (32768) (16384) (294912) (933888) (32768) (16384) t_39 = true := combine_splitX2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitY2 t_36 t_39
private theorem c_40 : checkTwoVarTree true (557056) (753664) (32768) (32768) (294912) (933888) (32768) (16384) t_40 = true := combine_splitY2 (by decide) c_36 c_39
private def t_41 : TwoVarTree := .skip
private theorem c_41 : checkTwoVarTree true (557056) (753664) (32768) (32768) (294912) (966656) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY3 t_40 t_41
private theorem c_42 : checkTwoVarTree true (557056) (753664) (32768) (32768) (294912) (950272) (32768) (32768) t_42 = true := combine_splitY3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨9,11⟩ ⟨122,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨9,11⟩ ⟨116,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨9,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨9,11⟩ ⟨108,-4⟩ ⟨14,-6⟩ 6) (.leaf ⟨9,11⟩ ⟨104,0⟩ ⟨14,-6⟩ 3)) (.splitX2 (.leaf ⟨10,12⟩ ⟨122,0⟩ ⟨14,-5⟩ 6) (.leaf ⟨10,12⟩ ⟨116,0⟩ ⟨14,-5⟩ 3))) .skip))
private theorem c_43 : checkTwoVarTree true (606208) (737280) (16384) (16384) (294912) (950272) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨9,11⟩ ⟨108,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨9,11⟩ ⟨94,2⟩ ⟨16,-6⟩ 7) (.leaf ⟨5,6⟩ ⟨50,0⟩ ⟨7,-3⟩ 3))) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨10,11⟩ ⟨140,0⟩ ⟨0,0⟩ 2))) .skip))
private theorem c_44 : checkTwoVarTree true (638976) (729088) (16384) (8192) (294912) (950272) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨9,11⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.leaf ⟨9,11⟩ ⟨112,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨9,11⟩ ⟨126,0⟩ ⟨14,-6⟩ 4)) (.leaf ⟨5,6⟩ ⟨68,0⟩ ⟨7,-3⟩ 3)) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨5,6⟩ ⟨64,0⟩ ⟨9,-3⟩ 3)))))
private theorem c_45 : checkTwoVarTree true (638976) (745472) (16384) (8192) (294912) (950272) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY2 t_44 t_45
private theorem c_46 : checkTwoVarTree true (638976) (737280) (16384) (16384) (294912) (950272) (32768) (32768) t_46 = true := combine_splitY2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitX2 t_43 t_46
private theorem c_47 : checkTwoVarTree true (622592) (737280) (32768) (16384) (294912) (950272) (32768) (32768) t_47 = true := combine_splitX2 (by decide) c_43 c_46
private def t_48 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨5,6⟩ ⟨62,0⟩ ⟨7,-3⟩ 3) (.splitX2 (.leaf ⟨9,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨10,12⟩ ⟨104,0⟩ ⟨30,-11⟩ 4))) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨9,11⟩ ⟨108,0⟩ ⟨29,-13⟩ 3) .skip))) .skip))
private theorem c_48 : checkTwoVarTree true (606208) (761856) (16384) (8192) (294912) (950272) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY3 (.leaf ⟨9,11⟩ ⟨132,0⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨36,0⟩ ⟨7,-3⟩ 4) .skip) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 5)) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 5)) (.splitX2 .skip (.splitY3 (.leaf ⟨10,12⟩ ⟨124,0⟩ ⟨30,-11⟩ 2) .skip))))
private theorem c_49 : checkTwoVarTree true (606208) (778240) (16384) (8192) (294912) (950272) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY2 t_48 t_49
private theorem c_50 : checkTwoVarTree true (606208) (770048) (16384) (16384) (294912) (950272) (32768) (32768) t_50 = true := combine_splitY2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.splitY3 (.leaf ⟨9,11⟩ ⟨120,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨9,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨5,6⟩ ⟨70,0⟩ ⟨7,-3⟩ 2)) (.splitX2 (.splitY2 .skip (.leaf ⟨9,11⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitY3 (.leaf ⟨10,11⟩ ⟨100,0⟩ ⟨33,-13⟩ 3) (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))))
private theorem c_51 : checkTwoVarTree true (638976) (761856) (16384) (8192) (294912) (950272) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY3 (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 4) (.splitX2 (.leaf ⟨10,12⟩ ⟨132,0⟩ ⟨29,-11⟩ 3) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨15,-6⟩ 6))))
private theorem c_52 : checkTwoVarTree true (638976) (778240) (16384) (8192) (294912) (950272) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitY2 t_51 t_52
private theorem c_53 : checkTwoVarTree true (638976) (770048) (16384) (16384) (294912) (950272) (32768) (32768) t_53 = true := combine_splitY2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitX2 t_50 t_53
private theorem c_54 : checkTwoVarTree true (622592) (770048) (32768) (16384) (294912) (950272) (32768) (32768) t_54 = true := combine_splitX2 (by decide) c_50 c_53
private def t_55 : TwoVarTree := .splitY2 t_47 t_54
private theorem c_55 : checkTwoVarTree true (622592) (753664) (32768) (32768) (294912) (950272) (32768) (32768) t_55 = true := combine_splitY2 (by decide) c_47 c_54
private def t_56 : TwoVarTree := .splitX2 t_42 t_55
private theorem c_56 : checkTwoVarTree true (589824) (753664) (65536) (32768) (294912) (950272) (32768) (32768) t_56 = true := combine_splitX2 (by decide) c_42 c_55
private def t_57 : TwoVarTree := .splitY2 t_35 t_56
private theorem c_57 : checkTwoVarTree true (589824) (720896) (65536) (65536) (294912) (950272) (32768) (32768) t_57 = true := combine_splitY2 (by decide) c_35 c_56
private def t_58 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.leaf ⟨5,5⟩ ⟨64,0⟩ ⟨0,0⟩ 2) .skip))))) .skip) .skip))
private theorem c_58 : checkTwoVarTree true (589824) (688128) (65536) (32768) (360448) (950272) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨13,19⟩ ⟨78,0⟩ ⟨108,-32⟩ 4) (.leaf ⟨12,17⟩ ⟨80,0⟩ ⟨93,-27⟩ 6)) (.splitY3 (.leaf ⟨5,17⟩ ⟨43,13⟩ ⟨96,0⟩ 3) .skip)))) .skip) .skip)
private theorem c_59 : checkTwoVarTree true (557056) (753664) (32768) (32768) (360448) (933888) (32768) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY3 (.leaf ⟨9,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip))) .skip) (.splitX3 (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨9,11⟩ ⟨68,0⟩ ⟨30,-11⟩ 8) .skip) (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨9,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨10,12⟩ ⟨88,0⟩ ⟨30,-11⟩ 4))) (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip)) (.splitX2 (.splitY3 (.leaf ⟨18,27⟩ ⟨116,8⟩ ⟨113,-29⟩ 5) .skip) (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))))
private theorem c_60 : checkTwoVarTree true (622592) (737280) (32768) (16384) (360448) (933888) (32768) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨9,11⟩ ⟨114,0⟩ ⟨0,0⟩ 2) (.leaf ⟨13,17⟩ ⟨66,0⟩ ⟨104,-33⟩ 6)) (.splitY2 (.splitX2 .skip (.leaf ⟨9,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨13,17⟩ ⟨124,0⟩ ⟨103,-36⟩ 3) (.leaf ⟨4,25⟩ ⟨77,37⟩ ⟨136,18⟩ 4)))) (.splitY2 (.leaf ⟨9,11⟩ ⟨116,0⟩ ⟨0,0⟩ 2) (.leaf ⟨9,11⟩ ⟨120,0⟩ ⟨0,0⟩ 2)))
private theorem c_61 : checkTwoVarTree true (622592) (770048) (32768) (16384) (344064) (933888) (16384) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY3 (.splitX2 (.splitX3 (.leaf ⟨3,15⟩ ⟨28,15⟩ ⟨88,16⟩ 8) (.leafQ3 7)) (.leaf ⟨9,11⟩ ⟨108,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨6,30⟩ ⟨66,31⟩ ⟨180,24⟩ 4) .skip) .skip) (.splitX3 (.leaf ⟨9,11⟩ ⟨50,0⟩ ⟨61,-20⟩ 4) (.splitY3 (.leaf ⟨6,30⟩ ⟨65,30⟩ ⟨160,24⟩ 3) (.leaf ⟨6,30⟩ ⟨59,31⟩ ⟨176,32⟩ 4)))))
private theorem c_62 : checkTwoVarTree true (622592) (770048) (32768) (16384) (376832) (933888) (16384) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitX3 t_61 t_62
private theorem c_63 : checkTwoVarTree true (622592) (770048) (32768) (16384) (360448) (933888) (32768) (16384) t_63 = true := combine_splitX3 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitY2 t_60 t_63
private theorem c_64 : checkTwoVarTree true (622592) (753664) (32768) (32768) (360448) (933888) (32768) (16384) t_64 = true := combine_splitY2 (by decide) c_60 c_63
private def t_65 : TwoVarTree := .splitX2 t_59 t_64
private theorem c_65 : checkTwoVarTree true (589824) (753664) (65536) (32768) (360448) (933888) (32768) (16384) t_65 = true := combine_splitX2 (by decide) c_59 c_64
private def t_66 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX3 (.splitX2 .skip (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip)) (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨53,-19⟩ 5) .skip) (.splitY3 (.leaf ⟨7,8⟩ ⟨68,0⟩ ⟨27,-10⟩ 2) (.splitX3 (.leaf ⟨10,12⟩ ⟨92,0⟩ ⟨57,-22⟩ 3) .skip))))) (.splitY3 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨6,15⟩ ⟨55,19⟩ ⟨88,0⟩ 5) .skip) (.splitY3 (.leaf ⟨5,27⟩ ⟨59,33⟩ ⟨160,32⟩ 5) .skip))) .skip))))
private theorem c_66 : checkTwoVarTree true (589824) (753664) (65536) (32768) (360448) (966656) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY3 t_65 t_66
private theorem c_67 : checkTwoVarTree true (589824) (753664) (65536) (32768) (360448) (950272) (32768) (32768) t_67 = true := combine_splitY3 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .splitY2 t_58 t_67
private theorem c_68 : checkTwoVarTree true (589824) (720896) (65536) (65536) (360448) (950272) (32768) (32768) t_68 = true := combine_splitY2 (by decide) c_58 c_67
private def t_69 : TwoVarTree := .splitX3 t_57 t_68
private theorem c_69 : checkTwoVarTree true (589824) (720896) (65536) (65536) (327680) (950272) (65536) (32768) t_69 = true := combine_splitX3 (by decide) c_57 c_68
private def t_70 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 4)) .skip) .skip)))))) .skip)
private theorem c_70 : checkTwoVarTree true (589824) (720896) (65536) (65536) (327680) (1015808) (65536) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitY3 t_69 t_70
private theorem c_71 : checkTwoVarTree true (589824) (720896) (65536) (65536) (327680) (983040) (65536) (65536) t_71 = true := combine_splitY3 (by decide) c_69 c_70
private def t_72 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨5,5⟩ ⟨44,0⟩ ⟨0,0⟩ 2)) .skip) (.splitX3 (.splitX2 (.leaf ⟨5,5⟩ ⟨48,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,1⟩ ⟨9,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨5,5⟩ ⟨64,0⟩ ⟨0,0⟩ 3)))) .skip)
private theorem c_72 : checkTwoVarTree true (671744) (671744) (16384) (16384) (294912) (950272) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨5,5⟩ ⟨41,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨5,5⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.leaf ⟨5,5⟩ ⟨42,0⟩ ⟨0,0⟩ 2) (.leaf ⟨5,5⟩ ⟨42,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨5,5⟩ ⟨54,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨11,11⟩ ⟨102,0⟩ ⟨13,-7⟩ 5))))))
private theorem c_73 : checkTwoVarTree true (704512) (671744) (16384) (16384) (294912) (950272) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitX2 t_72 t_73
private theorem c_74 : checkTwoVarTree true (688128) (671744) (32768) (16384) (294912) (950272) (32768) (32768) t_74 = true := combine_splitX2 (by decide) c_72 c_73
private def t_75 : TwoVarTree := (.splitY3 (.splitX2 .skip (.splitX3 (.splitY2 (.splitX2 .skip (.leaf ⟨5,5⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨6,6⟩ ⟨44,0⟩ ⟨7,-3⟩ 4) (.leaf ⟨11,11⟩ ⟨74,0⟩ ⟨14,-7⟩ 3))) (.splitY2 .skip (.splitX2 .skip (.splitY3 (.leaf ⟨23,22⟩ ⟨136,0⟩ ⟨29,-13⟩ 2) .skip))))) .skip)
private theorem c_75 : checkTwoVarTree true (688128) (671744) (32768) (16384) (360448) (950272) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitX3 t_74 t_75
private theorem c_76 : checkTwoVarTree true (688128) (671744) (32768) (16384) (327680) (950272) (65536) (32768) t_76 = true := combine_splitX3 (by decide) c_74 c_75
private def t_77 : TwoVarTree := .skip
private theorem c_77 : checkTwoVarTree true (688128) (671744) (32768) (16384) (327680) (1015808) (65536) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitY3 t_76 t_77
private theorem c_78 : checkTwoVarTree true (688128) (671744) (32768) (16384) (327680) (983040) (65536) (65536) t_78 = true := combine_splitY3 (by decide) c_76 c_77
private def t_79 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨5,5⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨5,5⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨11,11⟩ ⟨86,0⟩ ⟨14,-7⟩ 4))) .skip) (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨10,0⟩ ⟨0,0⟩ 2) (.leaf ⟨6,6⟩ ⟨52,0⟩ ⟨7,-3⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨5,5⟩ ⟨64,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨11,11⟩ ⟨120,0⟩ ⟨13,-6⟩ 3))))))
private theorem c_79 : checkTwoVarTree true (671744) (704512) (16384) (16384) (294912) (950272) (32768) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitY3 (.leaf ⟨1,1⟩ ⟨9,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨5,5⟩ ⟨57,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,11⟩ ⟨104,0⟩ ⟨13,-7⟩ 4)) (.splitX2 (.splitY2 .skip (.leaf ⟨5,5⟩ ⟨64,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨11,11⟩ ⟨104,0⟩ ⟨13,-7⟩ 3))))
private theorem c_80 : checkTwoVarTree true (704512) (696320) (16384) (8192) (294912) (950272) (32768) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitY3 (.leaf ⟨5,5⟩ ⟨46,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨11,11⟩ ⟨112,0⟩ ⟨13,-7⟩ 4) (.splitX2 (.leaf ⟨11,11⟩ ⟨112,0⟩ ⟨15,-7⟩ 4) (.leaf ⟨5,5⟩ ⟨48,0⟩ ⟨8,-4⟩ 3))))
private theorem c_81 : checkTwoVarTree true (704512) (712704) (16384) (8192) (294912) (950272) (32768) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitY2 t_80 t_81
private theorem c_82 : checkTwoVarTree true (704512) (704512) (16384) (16384) (294912) (950272) (32768) (32768) t_82 = true := combine_splitY2 (by decide) c_80 c_81
private def t_83 : TwoVarTree := .splitX2 t_79 t_82
private theorem c_83 : checkTwoVarTree true (688128) (704512) (32768) (16384) (294912) (950272) (32768) (32768) t_83 = true := combine_splitX2 (by decide) c_79 c_82
private def t_84 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨6,6⟩ ⟨48,0⟩ ⟨7,-3⟩ 3)) .skip) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨5,6⟩ ⟨46,0⟩ ⟨7,-3⟩ 3) (.leaf ⟨5,5⟩ ⟨64,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.splitY3 (.leaf ⟨22,23⟩ ⟨136,0⟩ ⟨53,-21⟩ 3) .skip))) .skip))
private theorem c_84 : checkTwoVarTree true (671744) (704512) (16384) (16384) (360448) (950272) (32768) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨5,5⟩ ⟨44,0⟩ ⟨0,0⟩ 6) (.splitX2 (.splitY3 (.leaf ⟨5,5⟩ ⟨64,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨5,5⟩ ⟨64,0⟩ ⟨0,0⟩ 2))) (.splitX3 (.splitX2 .skip (.splitY3 (.leaf ⟨11,11⟩ ⟨90,0⟩ ⟨16,-7⟩ 3) .skip)) .skip))
private theorem c_85 : checkTwoVarTree true (704512) (696320) (16384) (8192) (360448) (950272) (32768) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨9,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨5,5⟩ ⟨64,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,1⟩ ⟨9,0⟩ ⟨0,0⟩ 2))) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨6,6⟩ ⟨62,0⟩ ⟨7,-3⟩ 2)) (.leaf ⟨6,6⟩ ⟨60,0⟩ ⟨7,-3⟩ 2)) (.splitX2 .skip (.leaf ⟨5,5⟩ ⟨64,0⟩ ⟨0,0⟩ 3))))
private theorem c_86 : checkTwoVarTree true (704512) (712704) (16384) (8192) (360448) (950272) (32768) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitY2 t_85 t_86
private theorem c_87 : checkTwoVarTree true (704512) (704512) (16384) (16384) (360448) (950272) (32768) (32768) t_87 = true := combine_splitY2 (by decide) c_85 c_86
private def t_88 : TwoVarTree := .splitX2 t_84 t_87
private theorem c_88 : checkTwoVarTree true (688128) (704512) (32768) (16384) (360448) (950272) (32768) (32768) t_88 = true := combine_splitX2 (by decide) c_84 c_87
private def t_89 : TwoVarTree := .splitX3 t_83 t_88
private theorem c_89 : checkTwoVarTree true (688128) (704512) (32768) (16384) (327680) (950272) (65536) (32768) t_89 = true := combine_splitX3 (by decide) c_83 c_88
private def t_90 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨11,11⟩ ⟨136,0⟩ ⟨13,-7⟩ 3)) .skip) .skip))) .skip)
private theorem c_90 : checkTwoVarTree true (688128) (704512) (32768) (16384) (327680) (1015808) (65536) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitY3 t_89 t_90
private theorem c_91 : checkTwoVarTree true (688128) (704512) (32768) (16384) (327680) (983040) (65536) (65536) t_91 = true := combine_splitY3 (by decide) c_89 c_90
private def t_92 : TwoVarTree := .splitY2 t_78 t_91
private theorem c_92 : checkTwoVarTree true (688128) (688128) (32768) (32768) (327680) (983040) (65536) (65536) t_92 = true := combine_splitY2 (by decide) c_78 c_91
private def t_93 : TwoVarTree := (.splitY3 (.leaf ⟨11,10⟩ ⟨82,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨11,10⟩ ⟨108,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 .skip (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 2))))
private theorem c_93 : checkTwoVarTree true (737280) (663552) (16384) (8192) (294912) (950272) (32768) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := (.splitY3 (.leaf ⟨11,10⟩ ⟨84,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨11,10⟩ ⟨94,0⟩ ⟨13,-7⟩ 8) (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 2))))
private theorem c_94 : checkTwoVarTree true (737280) (679936) (16384) (8192) (294912) (950272) (32768) (32768) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitY2 t_93 t_94
private theorem c_95 : checkTwoVarTree true (737280) (671744) (16384) (16384) (294912) (950272) (32768) (32768) t_95 = true := combine_splitY2 (by decide) c_93 c_94
private def t_96 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨11,10⟩ ⟨74,0⟩ ⟨0,0⟩ 1) (.leaf ⟨11,10⟩ ⟨100,0⟩ ⟨0,0⟩ 7)) (.leaf ⟨11,10⟩ ⟨100,0⟩ ⟨0,0⟩ 3))
private theorem c_96 : checkTwoVarTree true (770048) (671744) (16384) (16384) (294912) (950272) (32768) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitX2 t_95 t_96
private theorem c_97 : checkTwoVarTree true (753664) (671744) (32768) (16384) (294912) (950272) (32768) (32768) t_97 = true := combine_splitX2 (by decide) c_95 c_96
private def t_98 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨11,10⟩ ⟨82,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨11,10⟩ ⟨68,0⟩ ⟨14,-7⟩ 4) (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨11,10⟩ ⟨88,0⟩ ⟨14,-7⟩ 4))) .skip))
private theorem c_98 : checkTwoVarTree true (737280) (663552) (16384) (8192) (360448) (950272) (32768) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨11,10⟩ ⟨84,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,10⟩ ⟨84,0⟩ ⟨0,0⟩ 2))) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨11,10⟩ ⟨94,0⟩ ⟨15,-7⟩ 4)) (.leaf ⟨11,10⟩ ⟨90,0⟩ ⟨13,-7⟩ 3)) (.splitX2 .skip (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_99 : checkTwoVarTree true (737280) (679936) (16384) (8192) (360448) (950272) (32768) (32768) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitY2 t_98 t_99
private theorem c_100 : checkTwoVarTree true (737280) (671744) (16384) (16384) (360448) (950272) (32768) (32768) t_100 = true := combine_splitY2 (by decide) c_98 c_99
private def t_101 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨11,10⟩ ⟨78,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨11,10⟩ ⟨84,0⟩ ⟨13,-7⟩ 3) (.leaf ⟨12,10⟩ ⟨84,0⟩ ⟨13,-8⟩ 2)) (.splitX2 (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨11,10⟩ ⟨80,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨11,10⟩ ⟨100,0⟩ ⟨0,0⟩ 3) (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_101 : checkTwoVarTree true (770048) (671744) (16384) (16384) (360448) (950272) (32768) (32768) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitX2 t_100 t_101
private theorem c_102 : checkTwoVarTree true (753664) (671744) (32768) (16384) (360448) (950272) (32768) (32768) t_102 = true := combine_splitX2 (by decide) c_100 c_101
private def t_103 : TwoVarTree := .splitX3 t_97 t_102
private theorem c_103 : checkTwoVarTree true (753664) (671744) (32768) (16384) (327680) (950272) (65536) (32768) t_103 = true := combine_splitX3 (by decide) c_97 c_102
private def t_104 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨11,10⟩ ⟨112,0⟩ ⟨13,-8⟩ 6)) .skip) .skip)) (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨6,5⟩ ⟨58,0⟩ ⟨6,-4⟩ 4) (.leaf ⟨11,10⟩ ⟨100,0⟩ ⟨13,-9⟩ 4)) (.splitX2 .skip (.leaf ⟨11,10⟩ ⟨94,0⟩ ⟨13,-8⟩ 3))) .skip) (.splitY3 (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip))) (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 .skip (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) .skip) .skip)))
private theorem c_104 : checkTwoVarTree true (753664) (671744) (32768) (16384) (327680) (1015808) (65536) (32768) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitY3 t_103 t_104
private theorem c_105 : checkTwoVarTree true (753664) (671744) (32768) (16384) (327680) (983040) (65536) (65536) t_105 = true := combine_splitY3 (by decide) c_103 c_104
private def t_106 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨11,10⟩ ⟨88,0⟩ ⟨0,0⟩ 1) (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_106 : checkTwoVarTree true (753664) (704512) (32768) (16384) (294912) (950272) (32768) (32768) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨11,10⟩ ⟨92,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨11,11⟩ ⟨98,0⟩ ⟨15,-7⟩ 3) (.leaf ⟨11,10⟩ ⟨92,0⟩ ⟨14,-7⟩ 2)) (.splitX2 (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨7,6⟩ ⟨48,0⟩ ⟨14,-7⟩ 4)))) (.splitY3 (.leaf ⟨11,10⟩ ⟨92,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨11,10⟩ ⟨120,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_107 : checkTwoVarTree true (737280) (704512) (16384) (16384) (360448) (950272) (32768) (32768) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := (.splitY2 (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_108 : checkTwoVarTree true (770048) (704512) (16384) (16384) (360448) (950272) (32768) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitX2 t_107 t_108
private theorem c_109 : checkTwoVarTree true (753664) (704512) (32768) (16384) (360448) (950272) (32768) (32768) t_109 = true := combine_splitX2 (by decide) c_107 c_108
private def t_110 : TwoVarTree := .splitX3 t_106 t_109
private theorem c_110 : checkTwoVarTree true (753664) (704512) (32768) (16384) (327680) (950272) (65536) (32768) t_110 = true := combine_splitX3 (by decide) c_106 c_109
private def t_111 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨11,11⟩ ⟨124,0⟩ ⟨15,-8⟩ 3)) (.leaf ⟨11,10⟩ ⟨116,0⟩ ⟨13,-8⟩ 3)) (.splitX2 .skip (.leaf ⟨11,10⟩ ⟨102,2⟩ ⟨19,-10⟩ 4))) .skip) (.splitY3 (.splitX3 (.leaf ⟨11,11⟩ ⟨124,0⟩ ⟨13,-8⟩ 3) (.leaf ⟨11,11⟩ ⟨120,0⟩ ⟨13,-7⟩ 2)) .skip)) (.splitY3 (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 5) .skip))
private theorem c_111 : checkTwoVarTree true (753664) (704512) (32768) (16384) (294912) (1015808) (32768) (32768) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.splitY2 .skip (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) .skip) .skip) (.splitY3 (.splitX3 (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) .skip))
private theorem c_112 : checkTwoVarTree true (753664) (704512) (32768) (16384) (360448) (1015808) (32768) (32768) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := .splitX3 t_111 t_112
private theorem c_113 : checkTwoVarTree true (753664) (704512) (32768) (16384) (327680) (1015808) (65536) (32768) t_113 = true := combine_splitX3 (by decide) c_111 c_112
private def t_114 : TwoVarTree := .splitY3 t_110 t_113
private theorem c_114 : checkTwoVarTree true (753664) (704512) (32768) (16384) (327680) (983040) (65536) (65536) t_114 = true := combine_splitY3 (by decide) c_110 c_113
private def t_115 : TwoVarTree := .splitY2 t_105 t_114
private theorem c_115 : checkTwoVarTree true (753664) (688128) (32768) (32768) (327680) (983040) (65536) (65536) t_115 = true := combine_splitY2 (by decide) c_105 c_114
private def t_116 : TwoVarTree := .splitX2 t_92 t_115
private theorem c_116 : checkTwoVarTree true (720896) (688128) (65536) (32768) (327680) (983040) (65536) (65536) t_116 = true := combine_splitX2 (by decide) c_92 c_115
private def t_117 : TwoVarTree := (.splitY3 (.leaf ⟨10,11⟩ ⟨108,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨10,11⟩ ⟨112,0⟩ ⟨14,-7⟩ 3)) (.splitX2 (.splitY2 .skip (.leaf ⟨5,6⟩ ⟨62,0⟩ ⟨7,-3⟩ 3)) (.leaf ⟨10,11⟩ ⟨112,0⟩ ⟨14,-6⟩ 3))))
private theorem c_117 : checkTwoVarTree true (671744) (729088) (16384) (8192) (294912) (950272) (32768) (32768) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := (.splitY3 (.leaf ⟨10,11⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨10,11⟩ ⟨120,0⟩ ⟨14,-7⟩ 3) (.splitX2 (.leaf ⟨5,6⟩ ⟨64,0⟩ ⟨7,-3⟩ 2) (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2))))
private theorem c_118 : checkTwoVarTree true (671744) (745472) (16384) (8192) (294912) (950272) (32768) (32768) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := .splitY2 t_117 t_118
private theorem c_119 : checkTwoVarTree true (671744) (737280) (16384) (16384) (294912) (950272) (32768) (32768) t_119 = true := combine_splitY2 (by decide) c_117 c_118
private def t_120 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨10,11⟩ ⟨100,0⟩ ⟨0,0⟩ 2) (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_120 : checkTwoVarTree true (704512) (737280) (16384) (16384) (294912) (950272) (32768) (32768) t_120 = true := by decide +kernel
private def t_121 : TwoVarTree := .splitX2 t_119 t_120
private theorem c_121 : checkTwoVarTree true (688128) (737280) (32768) (16384) (294912) (950272) (32768) (32768) t_121 = true := combine_splitX2 (by decide) c_119 c_120
private def t_122 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨10,11⟩ ⟨104,0⟩ ⟨0,0⟩ 5) (.leaf ⟨10,11⟩ ⟨108,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_122 : checkTwoVarTree true (671744) (737280) (16384) (16384) (360448) (933888) (32768) (16384) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨11,11⟩ ⟨92,0⟩ ⟨29,-12⟩ 4) .skip)) (.splitX2 (.splitY3 (.leaf ⟨10,11⟩ ⟨86,0⟩ ⟨35,-14⟩ 5) .skip) (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_123 : checkTwoVarTree true (671744) (737280) (16384) (16384) (360448) (966656) (32768) (16384) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := .splitY3 t_122 t_123
private theorem c_124 : checkTwoVarTree true (671744) (737280) (16384) (16384) (360448) (950272) (32768) (32768) t_124 = true := combine_splitY3 (by decide) c_122 c_123
private def t_125 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨10,11⟩ ⟨100,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨10,11⟩ ⟨104,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨11,11⟩ ⟨104,0⟩ ⟨29,-13⟩ 7) (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_125 : checkTwoVarTree true (704512) (737280) (16384) (16384) (360448) (950272) (32768) (32768) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := .splitX2 t_124 t_125
private theorem c_126 : checkTwoVarTree true (688128) (737280) (32768) (16384) (360448) (950272) (32768) (32768) t_126 = true := combine_splitX2 (by decide) c_124 c_125
private def t_127 : TwoVarTree := .splitX3 t_121 t_126
private theorem c_127 : checkTwoVarTree true (688128) (737280) (32768) (16384) (327680) (950272) (65536) (32768) t_127 = true := combine_splitX3 (by decide) c_121 c_126
private def t_128 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨10,11⟩ ⟨116,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨14,-7⟩ 2) (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨10,11⟩ ⟨120,0⟩ ⟨0,0⟩ 1) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 3))) (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_128 : checkTwoVarTree true (688128) (770048) (32768) (16384) (294912) (950272) (32768) (32768) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := (.splitY3 (.leaf ⟨10,11⟩ ⟨116,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨10,11⟩ ⟨104,0⟩ ⟨33,-12⟩ 6) (.leaf ⟨10,11⟩ ⟨104,0⟩ ⟨29,-12⟩ 3)) (.splitX2 (.splitY3 (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨53,-20⟩ 5))))
private theorem c_129 : checkTwoVarTree true (671744) (761856) (16384) (8192) (360448) (950272) (32768) (32768) t_129 = true := by decide +kernel
private def t_130 : TwoVarTree := (.splitY3 (.leaf ⟨10,11⟩ ⟨120,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 3) (.splitY3 (.leaf ⟨10,11⟩ ⟨96,0⟩ ⟨30,-11⟩ 2) (.splitX3 (.leaf ⟨10,12⟩ ⟨80,0⟩ ⟨89,-32⟩ 3) (.leaf ⟨10,12⟩ ⟨80,0⟩ ⟨137,-50⟩ 3)))))
private theorem c_130 : checkTwoVarTree true (671744) (778240) (16384) (8192) (360448) (950272) (32768) (32768) t_130 = true := by decide +kernel
private def t_131 : TwoVarTree := .splitY2 t_129 t_130
private theorem c_131 : checkTwoVarTree true (671744) (770048) (16384) (16384) (360448) (950272) (32768) (32768) t_131 = true := combine_splitY2 (by decide) c_129 c_130
private def t_132 : TwoVarTree := (.splitY2 (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_132 : checkTwoVarTree true (704512) (770048) (16384) (16384) (360448) (950272) (32768) (32768) t_132 = true := by decide +kernel
private def t_133 : TwoVarTree := .splitX2 t_131 t_132
private theorem c_133 : checkTwoVarTree true (688128) (770048) (32768) (16384) (360448) (950272) (32768) (32768) t_133 = true := combine_splitX2 (by decide) c_131 c_132
private def t_134 : TwoVarTree := .splitX3 t_128 t_133
private theorem c_134 : checkTwoVarTree true (688128) (770048) (32768) (16384) (327680) (950272) (65536) (32768) t_134 = true := combine_splitX3 (by decide) c_128 c_133
private def t_135 : TwoVarTree := .splitY2 t_127 t_134
private theorem c_135 : checkTwoVarTree true (688128) (753664) (32768) (32768) (327680) (950272) (65536) (32768) t_135 = true := combine_splitY2 (by decide) c_127 c_134
private def t_136 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨13,-7⟩ 3))) .skip) .skip)) (.splitY3 (.splitY2 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨13,-7⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨13,-7⟩ 3)) (.splitX2 .skip (.leaf ⟨11,11⟩ ⟨124,0⟩ ⟨19,-9⟩ 2))) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨13,-7⟩ 4) (.splitX2 (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨14,-7⟩ 4)))) .skip))
private theorem c_136 : checkTwoVarTree true (688128) (737280) (32768) (16384) (294912) (1015808) (32768) (32768) t_136 = true := by decide +kernel
private def t_137 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨13,-6⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-7⟩ 3)) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 3)) (.splitY2 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨28,-13⟩ 5)) (.leaf ⟨10,11⟩ ⟨124,0⟩ ⟨35,-15⟩ 4))) .skip) (.splitY3 (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-7⟩ 3) (.leaf ⟨11,11⟩ ⟨120,0⟩ ⟨29,-14⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-7⟩ 2)) .skip))
private theorem c_137 : checkTwoVarTree true (688128) (770048) (32768) (16384) (294912) (1015808) (32768) (32768) t_137 = true := by decide +kernel
private def t_138 : TwoVarTree := .splitY2 t_136 t_137
private theorem c_138 : checkTwoVarTree true (688128) (753664) (32768) (32768) (294912) (1015808) (32768) (32768) t_138 = true := combine_splitY2 (by decide) c_136 c_137
private def t_139 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) .skip) .skip)) (.splitX2 (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨52,-21⟩ 3))) .skip) .skip) (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨10,11⟩ ⟨80,0⟩ ⟨53,-22⟩ 4)) (.splitY2 (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨119,-47⟩ 5))) .skip)))
private theorem c_139 : checkTwoVarTree true (688128) (753664) (32768) (32768) (360448) (1015808) (32768) (32768) t_139 = true := by decide +kernel
private def t_140 : TwoVarTree := .splitX3 t_138 t_139
private theorem c_140 : checkTwoVarTree true (688128) (753664) (32768) (32768) (327680) (1015808) (65536) (32768) t_140 = true := combine_splitX3 (by decide) c_138 c_139
private def t_141 : TwoVarTree := .splitY3 t_135 t_140
private theorem c_141 : checkTwoVarTree true (688128) (753664) (32768) (32768) (327680) (983040) (65536) (65536) t_141 = true := combine_splitY3 (by decide) c_135 c_140
private def t_142 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2)))
private theorem c_142 : checkTwoVarTree true (753664) (737280) (32768) (16384) (327680) (950272) (65536) (32768) t_142 = true := by decide +kernel
private def t_143 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.splitY2 (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨13,-7⟩ 3) (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨14,-7⟩ 2)) .skip) (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨14,-7⟩ 6) (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) .skip) (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_143 : checkTwoVarTree true (753664) (737280) (32768) (16384) (327680) (1015808) (65536) (32768) t_143 = true := by decide +kernel
private def t_144 : TwoVarTree := .splitY3 t_142 t_143
private theorem c_144 : checkTwoVarTree true (753664) (737280) (32768) (16384) (327680) (983040) (65536) (65536) t_144 = true := combine_splitY3 (by decide) c_142 c_143
private def t_145 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2) .skip)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-7⟩ 3) .skip) .skip) (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 2) .skip) .skip)))
private theorem c_145 : checkTwoVarTree true (753664) (770048) (32768) (16384) (327680) (983040) (65536) (65536) t_145 = true := by decide +kernel
private def t_146 : TwoVarTree := .splitY2 t_144 t_145
private theorem c_146 : checkTwoVarTree true (753664) (753664) (32768) (32768) (327680) (983040) (65536) (65536) t_146 = true := combine_splitY2 (by decide) c_144 c_145
private def t_147 : TwoVarTree := .splitX2 t_141 t_146
private theorem c_147 : checkTwoVarTree true (720896) (753664) (65536) (32768) (327680) (983040) (65536) (65536) t_147 = true := combine_splitX2 (by decide) c_141 c_146
private def t_148 : TwoVarTree := .splitY2 t_116 t_147
private theorem c_148 : checkTwoVarTree true (720896) (720896) (65536) (65536) (327680) (983040) (65536) (65536) t_148 = true := combine_splitY2 (by decide) c_116 c_147
private def t_149 : TwoVarTree := .splitX2 t_71 t_148
private theorem c_149 : checkTwoVarTree true (655360) (720896) (131072) (65536) (327680) (983040) (65536) (65536) t_149 = true := combine_splitX2 (by decide) c_71 c_148
private def t_150 : TwoVarTree := .splitY2 t_34 t_149
private theorem c_150 : checkTwoVarTree true (655360) (655360) (131072) (131072) (327680) (983040) (65536) (65536) t_150 = true := combine_splitY2 (by decide) c_34 c_149

def s3_tree_358 : TwoVarTree := t_150
theorem s3_cert_358 : checkTwoVarTree true (655360) (655360) (131072) (131072) (327680) (983040) (65536) (65536) s3_tree_358 = true := c_150

end DualSmale
