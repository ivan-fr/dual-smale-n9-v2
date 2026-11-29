import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_0 : checkTwoVarTree true (851968) (327680) (65536) (65536) (-458752) (819200) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)) (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨5,5⟩ ⟨72,8⟩ ⟨0,0⟩ 3)) .skip)) (.splitY2 (.splitY3 (.leaf ⟨7,3⟩ ⟨184,-32⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨7,2⟩ ⟨200,-36⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨11,10⟩ ⟨176,0⟩ ⟨0,0⟩ 3))))))))
private theorem c_1 : checkTwoVarTree true (851968) (327680) (65536) (65536) (-491520) (884736) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.splitY3 (.leaf ⟨112,0⟩ ⟨82,-51⟩ ⟨0,0⟩ 1) (.splitX3 .skip (.leaf ⟨5,5⟩ ⟨56,8⟩ ⟨0,0⟩ 4)))) (.leaf ⟨9,4⟩ ⟨200,-32⟩ ⟨0,0⟩ 8)))))
private theorem c_2 : checkTwoVarTree true (851968) (327680) (65536) (65536) (-425984) (884736) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (851968) (327680) (65536) (65536) (-458752) (884736) (65536) (32768) t_3 = true := combine_splitX3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitY3 t_0 t_3
private theorem c_4 : checkTwoVarTree true (851968) (327680) (65536) (65536) (-458752) (851968) (65536) (65536) t_4 = true := combine_splitY3 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_5 : checkTwoVarTree true (851968) (327680) (65536) (65536) (-327680) (851968) (65536) (65536) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX3 t_4 t_5
private theorem c_6 : checkTwoVarTree true (851968) (327680) (65536) (65536) (-393216) (851968) (131072) (65536) t_6 = true := combine_splitX3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) .skip))))))) .skip)
private theorem c_7 : checkTwoVarTree true (851968) (327680) (65536) (65536) (-458752) (983040) (65536) (65536) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) .skip)) (.splitX2 .skip (.splitY2 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 6) .skip))) (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨6,5⟩ ⟨200,16⟩ ⟨0,0⟩ 4) .skip) (.splitY3 (.leaf ⟨6,5⟩ ⟨120,0⟩ ⟨0,0⟩ 2) .skip))))))
private theorem c_8 : checkTwoVarTree true (851968) (327680) (65536) (65536) (-360448) (950272) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitX2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip))
private theorem c_9 : checkTwoVarTree true (851968) (294912) (65536) (32768) (-294912) (950272) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .skip
private theorem c_10 : checkTwoVarTree true (819200) (360448) (32768) (32768) (-294912) (950272) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.splitY3 (.leaf ⟨28,11⟩ ⟨144,-20⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨110,-65⟩ ⟨0,0⟩ 3)))))
private theorem c_11 : checkTwoVarTree true (884736) (344064) (32768) (16384) (-294912) (950272) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨64,0⟩ ⟨52,-37⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.splitY3 (.leaf ⟨28,11⟩ ⟨160,-16⟩ ⟨0,0⟩ 1) (.splitX3 .skip (.leaf ⟨12,9⟩ ⟨160,12⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨7,3⟩ ⟨38,-4⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨6,5⟩ ⟨136,0⟩ ⟨0,0⟩ 2)))))
private theorem c_12 : checkTwoVarTree true (884736) (376832) (32768) (16384) (-294912) (950272) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitY2 t_11 t_12
private theorem c_13 : checkTwoVarTree true (884736) (360448) (32768) (32768) (-294912) (950272) (32768) (32768) t_13 = true := combine_splitY2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitX2 t_10 t_13
private theorem c_14 : checkTwoVarTree true (851968) (360448) (65536) (32768) (-294912) (950272) (32768) (32768) t_14 = true := combine_splitX2 (by decide) c_10 c_13
private def t_15 : TwoVarTree := .splitY2 t_9 t_14
private theorem c_15 : checkTwoVarTree true (851968) (327680) (65536) (65536) (-294912) (950272) (32768) (32768) t_15 = true := combine_splitY2 (by decide) c_9 c_14
private def t_16 : TwoVarTree := .splitX3 t_8 t_15
private theorem c_16 : checkTwoVarTree true (851968) (327680) (65536) (65536) (-327680) (950272) (65536) (32768) t_16 = true := combine_splitX3 (by decide) c_8 c_15
private def t_17 : TwoVarTree := .skip
private theorem c_17 : checkTwoVarTree true (851968) (327680) (65536) (65536) (-327680) (1015808) (65536) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitY3 t_16 t_17
private theorem c_18 : checkTwoVarTree true (851968) (327680) (65536) (65536) (-327680) (983040) (65536) (65536) t_18 = true := combine_splitY3 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitX3 t_7 t_18
private theorem c_19 : checkTwoVarTree true (851968) (327680) (65536) (65536) (-393216) (983040) (131072) (65536) t_19 = true := combine_splitX3 (by decide) c_7 c_18
private def t_20 : TwoVarTree := .splitY3 t_6 t_19
private theorem c_20 : checkTwoVarTree true (851968) (327680) (65536) (65536) (-393216) (917504) (131072) (131072) t_20 = true := combine_splitY3 (by decide) c_6 c_19
private def t_21 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨64,-4⟩ ⟨7,-3⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.leaf ⟨14,7⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨29,9⟩ ⟨92,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨48,6⟩ ⟨76,-19⟩ ⟨0,0⟩ 2)))) (.leaf ⟨128,0⟩ ⟨122,-37⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_21 : checkTwoVarTree true (983040) (294912) (65536) (32768) (-393216) (851968) (131072) (65536) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨7,2⟩ ⟨50,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨16,0⟩ ⟨77,-24⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨14,5⟩ ⟨92,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨128,0⟩ ⟨115,-56⟩ ⟨0,0⟩ 6) (.leaf ⟨29,9⟩ ⟨152,0⟩ ⟨0,0⟩ 2))) .skip)) (.splitY2 .skip (.leaf ⟨11,4⟩ ⟨176,0⟩ ⟨0,0⟩ 2)))
private theorem c_22 : checkTwoVarTree true (983040) (294912) (65536) (32768) (-458752) (983040) (65536) (65536) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨16,0⟩ ⟨61,-20⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨7,2⟩ ⟨92,0⟩ ⟨0,0⟩ 2))))
private theorem c_23 : checkTwoVarTree true (950272) (278528) (32768) (16384) (-327680) (983040) (65536) (65536) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨64,0⟩ ⟨58,-27⟩ ⟨0,0⟩ 3) (.leaf ⟨14,7⟩ ⟨184,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨29,9⟩ ⟨124,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨14,5⟩ ⟨160,-16⟩ ⟨0,0⟩ 5) (.leaf ⟨80,0⟩ ⟨154,-49⟩ ⟨0,0⟩ 1))) (.splitX3 (.splitX2 .skip (.leaf ⟨14,5⟩ ⟨184,-16⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨14,5⟩ ⟨152,0⟩ ⟨0,0⟩ 2))))
private theorem c_24 : checkTwoVarTree true (950272) (311296) (32768) (16384) (-327680) (983040) (65536) (65536) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY2 t_23 t_24
private theorem c_25 : checkTwoVarTree true (950272) (294912) (32768) (32768) (-327680) (983040) (65536) (65536) t_25 = true := combine_splitY2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.splitY2 .skip (.leaf ⟨11,4⟩ ⟨176,0⟩ ⟨0,0⟩ 2))
private theorem c_26 : checkTwoVarTree true (1015808) (294912) (32768) (32768) (-327680) (983040) (65536) (65536) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX2 t_25 t_26
private theorem c_27 : checkTwoVarTree true (983040) (294912) (65536) (32768) (-327680) (983040) (65536) (65536) t_27 = true := combine_splitX2 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitX3 t_22 t_27
private theorem c_28 : checkTwoVarTree true (983040) (294912) (65536) (32768) (-393216) (983040) (131072) (65536) t_28 = true := combine_splitX3 (by decide) c_22 c_27
private def t_29 : TwoVarTree := .splitY3 t_21 t_28
private theorem c_29 : checkTwoVarTree true (983040) (294912) (65536) (32768) (-393216) (917504) (131072) (131072) t_29 = true := combine_splitY3 (by decide) c_21 c_28
private def t_30 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨27,10⟩ ⟨16,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.leaf ⟨6,3⟩ ⟨200,-28⟩ ⟨0,0⟩ 3) (.leaf ⟨29,10⟩ ⟨104,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨52,19⟩ ⟨116,-2⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨119,47⟩ ⟨120,-2⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.leaf ⟨7,3⟩ ⟨128,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨29,11⟩ ⟨128,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨29,13⟩ ⟨80,2⟩ ⟨0,0⟩ 2))))
private theorem c_30 : checkTwoVarTree true (950272) (360448) (32768) (32768) (-458752) (851968) (65536) (65536) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.leaf ⟨12,5⟩ ⟨184,0⟩ ⟨0,0⟩ 4)
private theorem c_31 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (-458752) (851968) (65536) (65536) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (983040) (360448) (65536) (32768) (-458752) (851968) (65536) (65536) t_32 = true := combine_splitX2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitX2 (.leaf ⟨69,0⟩ ⟨44,-18⟩ ⟨0,0⟩ 3) (.leaf ⟨12,5⟩ ⟨184,0⟩ ⟨0,0⟩ 2))
private theorem c_33 : checkTwoVarTree true (983040) (360448) (65536) (32768) (-327680) (851968) (65536) (65536) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX3 t_32 t_33
private theorem c_34 : checkTwoVarTree true (983040) (360448) (65536) (32768) (-393216) (851968) (131072) (65536) t_34 = true := combine_splitX3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨14,5⟩ ⟨96,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 (.leaf ⟨8,5⟩ ⟨200,8⟩ ⟨0,0⟩ 3) (.leaf ⟨5,3⟩ ⟨200,-4⟩ ⟨0,0⟩ 3)) (.leaf ⟨14,5⟩ ⟨84,0⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨3,2⟩ ⟨204,0⟩ ⟨0,0⟩ 3) (.leaf ⟨7,3⟩ ⟨56,0⟩ ⟨0,0⟩ 1)) (.splitX2 (.leaf ⟨1,1⟩ ⟨148,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨7,3⟩ ⟨48,0⟩ ⟨0,0⟩ 1))) .skip))
private theorem c_35 : checkTwoVarTree true (950272) (360448) (32768) (32768) (-458752) (983040) (65536) (65536) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.leaf ⟨14,5⟩ ⟨128,0⟩ ⟨0,0⟩ 5)
private theorem c_36 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (-458752) (983040) (65536) (65536) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX2 t_35 t_36
private theorem c_37 : checkTwoVarTree true (983040) (360448) (65536) (32768) (-458752) (983040) (65536) (65536) t_37 = true := combine_splitX2 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨6,3⟩ ⟨200,-4⟩ ⟨0,0⟩ 4) (.leaf ⟨2,1⟩ ⟨200,-4⟩ ⟨0,0⟩ 3)) (.leaf ⟨14,5⟩ ⟨72,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨14,5⟩ ⟨152,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨45,10⟩ ⟨112,-16⟩ ⟨0,0⟩ 1))) (.splitX3 (.splitX2 .skip (.leaf ⟨14,5⟩ ⟨176,-12⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨14,5⟩ ⟨144,0⟩ ⟨0,0⟩ 2))))
private theorem c_38 : checkTwoVarTree true (950272) (344064) (32768) (16384) (-327680) (983040) (65536) (65536) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨3,1⟩ ⟨148,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨7,3⟩ ⟨40,0⟩ ⟨0,0⟩ 1)) (.splitX2 (.leaf ⟨7,3⟩ ⟨65,0⟩ ⟨0,0⟩ 2) (.leaf ⟨29,11⟩ ⟨96,0⟩ ⟨0,0⟩ 1))) (.splitX3 (.splitX2 .skip (.leaf ⟨7,3⟩ ⟨80,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨2,1⟩ ⟨204,36⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨2,1⟩ ⟨204,-4⟩ ⟨0,0⟩ 3)) (.leaf ⟨7,3⟩ ⟨64,0⟩ ⟨0,0⟩ 2))))
private theorem c_39 : checkTwoVarTree true (950272) (376832) (32768) (16384) (-327680) (983040) (65536) (65536) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitY2 t_38 t_39
private theorem c_40 : checkTwoVarTree true (950272) (360448) (32768) (32768) (-327680) (983040) (65536) (65536) t_40 = true := combine_splitY2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := (.splitY2 (.leaf ⟨11,5⟩ ⟨176,8⟩ ⟨0,0⟩ 2) (.leaf ⟨6,3⟩ ⟨200,4⟩ ⟨0,0⟩ 2))
private theorem c_41 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (-327680) (983040) (65536) (65536) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX2 t_40 t_41
private theorem c_42 : checkTwoVarTree true (983040) (360448) (65536) (32768) (-327680) (983040) (65536) (65536) t_42 = true := combine_splitX2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitX3 t_37 t_42
private theorem c_43 : checkTwoVarTree true (983040) (360448) (65536) (32768) (-393216) (983040) (131072) (65536) t_43 = true := combine_splitX3 (by decide) c_37 c_42
private def t_44 : TwoVarTree := .splitY3 t_34 t_43
private theorem c_44 : checkTwoVarTree true (983040) (360448) (65536) (32768) (-393216) (917504) (131072) (131072) t_44 = true := combine_splitY3 (by decide) c_34 c_43
private def t_45 : TwoVarTree := .splitY2 t_29 t_44
private theorem c_45 : checkTwoVarTree true (983040) (327680) (65536) (65536) (-393216) (917504) (131072) (131072) t_45 = true := combine_splitY2 (by decide) c_29 c_44
private def t_46 : TwoVarTree := .splitX2 t_20 t_45
private theorem c_46 : checkTwoVarTree true (917504) (327680) (131072) (65536) (-393216) (917504) (131072) (131072) t_46 = true := combine_splitX2 (by decide) c_20 c_45
private def t_47 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨17,0⟩ ⟨27,-26⟩ ⟨0,0⟩ 1) (.leaf ⟨128,0⟩ ⟨85,-96⟩ ⟨0,0⟩ 3))) (.leaf ⟨128,0⟩ ⟨92,-89⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_47 : checkTwoVarTree true (819200) (425984) (32768) (32768) (-458752) (819200) (65536) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX3 .skip (.leaf ⟨3,5⟩ ⟨30,2⟩ ⟨0,0⟩ 3))))) .skip) (.splitY2 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨92,0⟩ ⟨26,-17⟩ ⟨0,0⟩ 1) .skip) (.splitY3 (.leaf ⟨9,11⟩ ⟨80,10⟩ ⟨0,0⟩ 3) .skip))) (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨38,12⟩ ⟨165,-99⟩ ⟨0,0⟩ 2)) .skip)) (.splitY2 (.splitY3 (.leaf ⟨6,9⟩ ⟨68,8⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨3,5⟩ ⟨40,5⟩ ⟨0,0⟩ 2) .skip)))))
private theorem c_48 : checkTwoVarTree true (819200) (425984) (32768) (32768) (-458752) (884736) (65536) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitY3 t_47 t_48
private theorem c_49 : checkTwoVarTree true (819200) (425984) (32768) (32768) (-458752) (851968) (65536) (65536) t_49 = true := combine_splitY3 (by decide) c_47 c_48
private def t_50 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨110,-65⟩ ⟨0,0⟩ 4) (.leaf ⟨104,-8⟩ ⟨118,-81⟩ ⟨0,0⟩ 1))
private theorem c_50 : checkTwoVarTree true (884736) (409600) (32768) (16384) (-458752) (819200) (65536) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨6,5⟩ ⟨76,0⟩ ⟨0,0⟩ 2)) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨10,11⟩ ⟨152,0⟩ ⟨0,0⟩ 2)) .skip)) (.splitY2 (.splitY3 (.leaf ⟨13,6⟩ ⟨212,-32⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨11,11⟩ ⟨200,0⟩ ⟨0,0⟩ 2))) (.leaf ⟨6,5⟩ ⟨212,0⟩ ⟨0,0⟩ 5)))
private theorem c_51 : checkTwoVarTree true (884736) (409600) (32768) (16384) (-491520) (884736) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨16,0⟩ ⟨79,-57⟩ ⟨0,0⟩ 1) (.splitX3 .skip (.leaf ⟨5,5⟩ ⟨58,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨13,6⟩ ⟨104,-8⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))) (.leaf ⟨13,6⟩ ⟨160,-12⟩ ⟨0,0⟩ 2))
private theorem c_52 : checkTwoVarTree true (884736) (409600) (32768) (16384) (-425984) (884736) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX3 t_51 t_52
private theorem c_53 : checkTwoVarTree true (884736) (409600) (32768) (16384) (-458752) (884736) (65536) (32768) t_53 = true := combine_splitX3 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitY3 t_50 t_53
private theorem c_54 : checkTwoVarTree true (884736) (409600) (32768) (16384) (-458752) (851968) (65536) (65536) t_54 = true := combine_splitY3 (by decide) c_50 c_53
private def t_55 : TwoVarTree := (.splitX3 (.leaf ⟨32,0⟩ ⟨25,-20⟩ ⟨0,0⟩ 4) (.leaf ⟨32,0⟩ ⟨51,-28⟩ ⟨0,0⟩ 1))
private theorem c_55 : checkTwoVarTree true (884736) (442368) (32768) (16384) (-458752) (819200) (65536) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨5,6⟩ ⟨136,0⟩ ⟨0,0⟩ 5) .skip) (.splitY3 (.leaf ⟨5,6⟩ ⟨204,0⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨148,24⟩ ⟨0,0⟩ 2))))) (.splitY2 (.leaf ⟨1,2⟩ ⟨148,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,2⟩ ⟨148,0⟩ ⟨0,0⟩ 2)))
private theorem c_56 : checkTwoVarTree true (884736) (442368) (32768) (16384) (-491520) (884736) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨13,8⟩ ⟨104,4⟩ ⟨0,0⟩ 1) (.leaf ⟨5,6⟩ ⟨64,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨3,4⟩ ⟨204,-12⟩ ⟨0,0⟩ 4)) (.leaf ⟨13,6⟩ ⟨120,-16⟩ ⟨0,0⟩ 2))
private theorem c_57 : checkTwoVarTree true (884736) (442368) (32768) (16384) (-425984) (884736) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX3 t_56 t_57
private theorem c_58 : checkTwoVarTree true (884736) (442368) (32768) (16384) (-458752) (884736) (65536) (32768) t_58 = true := combine_splitX3 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitY3 t_55 t_58
private theorem c_59 : checkTwoVarTree true (884736) (442368) (32768) (16384) (-458752) (851968) (65536) (65536) t_59 = true := combine_splitY3 (by decide) c_55 c_58
private def t_60 : TwoVarTree := .splitY2 t_54 t_59
private theorem c_60 : checkTwoVarTree true (884736) (425984) (32768) (32768) (-458752) (851968) (65536) (65536) t_60 = true := combine_splitY2 (by decide) c_54 c_59
private def t_61 : TwoVarTree := .splitX2 t_49 t_60
private theorem c_61 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-458752) (851968) (65536) (65536) t_61 = true := combine_splitX2 (by decide) c_49 c_60
private def t_62 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨13,-9⟩ ⟨0,0⟩ 2))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_62 : checkTwoVarTree true (819200) (409600) (32768) (16384) (-327680) (851968) (65536) (65536) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.splitY3 (.leaf ⟨5,5⟩ ⟨32,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.leaf ⟨7,10⟩ ⟨64,8⟩ ⟨0,0⟩ 6) (.leaf ⟨3,5⟩ ⟨72,8⟩ ⟨0,0⟩ 5))) (.splitX2 (.leaf ⟨76,16⟩ ⟨119,-76⟩ ⟨0,0⟩ 4) (.leaf ⟨26,13⟩ ⟨136,-16⟩ ⟨0,0⟩ 2))))
private theorem c_63 : checkTwoVarTree true (819200) (442368) (32768) (16384) (-327680) (851968) (65536) (65536) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitY2 t_62 t_63
private theorem c_64 : checkTwoVarTree true (819200) (425984) (32768) (32768) (-327680) (851968) (65536) (65536) t_64 = true := combine_splitY2 (by decide) c_62 c_63
private def t_65 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨160,-4⟩ ⟨49,-29⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.leaf ⟨13,6⟩ ⟨112,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨7,3⟩ ⟨26,-1⟩ ⟨0,0⟩ 1)) (.leaf ⟨49,26⟩ ⟨108,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨60,0⟩ ⟨43,-24⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.leaf ⟨13,8⟩ ⟨106,4⟩ ⟨0,0⟩ 2) (.leaf ⟨28,13⟩ ⟨118,-4⟩ ⟨0,0⟩ 1)) (.leaf ⟨49,24⟩ ⟨128,-8⟩ ⟨0,0⟩ 2))))
private theorem c_65 : checkTwoVarTree true (884736) (425984) (32768) (32768) (-327680) (851968) (65536) (65536) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitX2 t_64 t_65
private theorem c_66 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-327680) (851968) (65536) (65536) t_66 = true := combine_splitX2 (by decide) c_64 c_65
private def t_67 : TwoVarTree := .splitX3 t_61 t_66
private theorem c_67 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-393216) (851968) (131072) (65536) t_67 = true := combine_splitX3 (by decide) c_61 c_66
private def t_68 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,2⟩ ⟨150,2⟩ ⟨0,-2⟩ 6))))) (.splitX2 .skip (.splitY2 (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨11,9⟩ ⟨200,0⟩ ⟨0,-2⟩ 4)) .skip) (.splitY3 (.splitX3 (.leaf ⟨5,5⟩ ⟨204,0⟩ ⟨0,-2⟩ 5) (.leaf ⟨5,5⟩ ⟨212,0⟩ ⟨0,0⟩ 2)) .skip))) (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨6,5⟩ ⟨216,4⟩ ⟨0,-2⟩ 4) .skip) (.leaf ⟨1,2⟩ ⟨148,0⟩ ⟨0,0⟩ 3)))))) .skip)
private theorem c_68 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-458752) (983040) (65536) (65536) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .skip
private theorem c_69 : checkTwoVarTree true (819200) (425984) (32768) (32768) (-360448) (950272) (32768) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨102,-77⟩ ⟨0,0⟩ 5)) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨10,11⟩ ⟨176,0⟩ ⟨0,0⟩ 4)) .skip)) (.splitY2 (.splitY3 (.leaf ⟨7,4⟩ ⟨204,-52⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨13,6⟩ ⟨200,-64⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))))
private theorem c_70 : checkTwoVarTree true (884736) (409600) (32768) (16384) (-360448) (950272) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨5,6⟩ ⟨136,0⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.splitX3 (.leaf ⟨7,12⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,1⟩ ⟨53,1⟩ ⟨0,0⟩ 2)) .skip)) (.splitY2 (.splitY3 (.leaf ⟨13,6⟩ ⟨204,-48⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨2,1⟩ ⟨208,-4⟩ ⟨0,-2⟩ 5) (.leaf ⟨3,1⟩ ⟨214,2⟩ ⟨0,-2⟩ 4))) (.leaf ⟨0,1⟩ ⟨208,-4⟩ ⟨0,0⟩ 3)))
private theorem c_71 : checkTwoVarTree true (884736) (442368) (32768) (16384) (-360448) (950272) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitY2 t_70 t_71
private theorem c_72 : checkTwoVarTree true (884736) (425984) (32768) (32768) (-360448) (950272) (32768) (32768) t_72 = true := combine_splitY2 (by decide) c_70 c_71
private def t_73 : TwoVarTree := .splitX2 t_69 t_72
private theorem c_73 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-360448) (950272) (32768) (32768) t_73 = true := combine_splitX2 (by decide) c_69 c_72
private def t_74 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX3 .skip (.leaf ⟨7,10⟩ ⟨56,6⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨4,7⟩ ⟨200,32⟩ ⟨0,0⟩ 2)) (.leaf ⟨6,11⟩ ⟨144,24⟩ ⟨0,0⟩ 3))))) .skip)
private theorem c_74 : checkTwoVarTree true (819200) (425984) (32768) (32768) (-294912) (950272) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨11,10⟩ ⟨108,0⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨13,6⟩ ⟨128,-48⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.splitY3 (.leaf ⟨13,6⟩ ⟨80,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨9,8⟩ ⟨206,0⟩ ⟨0,-2⟩ 4) (.leaf ⟨7,4⟩ ⟨204,-56⟩ ⟨0,0⟩ 2))) (.leaf ⟨3,3⟩ ⟨212,-4⟩ ⟨0,0⟩ 4)))
private theorem c_75 : checkTwoVarTree true (884736) (409600) (32768) (16384) (-294912) (950272) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨13,6⟩ ⟨176,-44⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨13,7⟩ ⟨184,-16⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨3,7⟩ ⟨204,28⟩ ⟨0,-2⟩ 2)) (.splitX2 .skip (.leaf ⟨2,3⟩ ⟨204,28⟩ ⟨0,0⟩ 2))))) (.leaf ⟨3,3⟩ ⟨106,14⟩ ⟨0,0⟩ 5))
private theorem c_76 : checkTwoVarTree true (884736) (442368) (32768) (16384) (-294912) (950272) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitY2 t_75 t_76
private theorem c_77 : checkTwoVarTree true (884736) (425984) (32768) (32768) (-294912) (950272) (32768) (32768) t_77 = true := combine_splitY2 (by decide) c_75 c_76
private def t_78 : TwoVarTree := .splitX2 t_74 t_77
private theorem c_78 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-294912) (950272) (32768) (32768) t_78 = true := combine_splitX2 (by decide) c_74 c_77
private def t_79 : TwoVarTree := .splitX3 t_73 t_78
private theorem c_79 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-327680) (950272) (65536) (32768) t_79 = true := combine_splitX3 (by decide) c_73 c_78
private def t_80 : TwoVarTree := (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨2,3⟩ ⟨212,48⟩ ⟨0,-2⟩ 4)) .skip))))))
private theorem c_80 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-327680) (1015808) (65536) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitY3 t_79 t_80
private theorem c_81 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-327680) (983040) (65536) (65536) t_81 = true := combine_splitY3 (by decide) c_79 c_80
private def t_82 : TwoVarTree := .splitX3 t_68 t_81
private theorem c_82 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-393216) (983040) (131072) (65536) t_82 = true := combine_splitX3 (by decide) c_68 c_81
private def t_83 : TwoVarTree := .splitY3 t_67 t_82
private theorem c_83 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-393216) (917504) (131072) (131072) t_83 = true := combine_splitY3 (by decide) c_67 c_82
private def t_84 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨38,0⟩ ⟨99,-109⟩ ⟨0,0⟩ 2) (.leaf ⟨54,0⟩ ⟨145,-181⟩ ⟨0,0⟩ 5)) (.splitY3 (.leaf ⟨12,7⟩ ⟨84,-10⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨16,15⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨9,7⟩ ⟨74,-16⟩ ⟨0,0⟩ 3)))) (.leaf ⟨12,7⟩ ⟨144,-32⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨25,30⟩ ⟨152,16⟩ ⟨0,0⟩ 2) (.leaf ⟨60,0⟩ ⟨151,-117⟩ ⟨0,0⟩ 1)))
private theorem c_84 : checkTwoVarTree true (819200) (475136) (32768) (16384) (-458752) (819200) (65536) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨5,9⟩ ⟨176,16⟩ ⟨0,0⟩ 4)) .skip) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨1,3⟩ ⟨52,8⟩ ⟨0,0⟩ 2)) (.leaf ⟨5,8⟩ ⟨192,8⟩ ⟨0,0⟩ 3)) .skip)))
private theorem c_85 : checkTwoVarTree true (819200) (475136) (32768) (16384) (-491520) (884736) (32768) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨44,0⟩ ⟨154,-179⟩ ⟨0,0⟩ 2)) .skip) (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨83,-97⟩ ⟨0,0⟩ 4) (.leaf ⟨9,7⟩ ⟨70,-16⟩ ⟨0,0⟩ 2)) .skip)) (.splitY2 (.splitY3 (.leaf ⟨12,7⟩ ⟨152,-44⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨5,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨12,7⟩ ⟨144,-32⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨5,12⟩ ⟨188,24⟩ ⟨0,0⟩ 2)) (.leaf ⟨5,12⟩ ⟨212,32⟩ ⟨0,0⟩ 3)))))
private theorem c_86 : checkTwoVarTree true (819200) (475136) (32768) (16384) (-425984) (884736) (32768) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitX3 t_85 t_86
private theorem c_87 : checkTwoVarTree true (819200) (475136) (32768) (16384) (-458752) (884736) (65536) (32768) t_87 = true := combine_splitX3 (by decide) c_85 c_86
private def t_88 : TwoVarTree := .splitY3 t_84 t_87
private theorem c_88 : checkTwoVarTree true (819200) (475136) (32768) (16384) (-458752) (851968) (65536) (65536) t_88 = true := combine_splitY3 (by decide) c_84 c_87
private def t_89 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨12,7⟩ ⟨104,-4⟩ ⟨0,0⟩ 2) (.leaf ⟨9,21⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.splitY3 (.leaf ⟨6,5⟩ ⟨46,1⟩ ⟨0,0⟩ 2) (.leaf ⟨12,8⟩ ⟨154,-16⟩ ⟨0,-1⟩ 3))) (.leaf ⟨12,7⟩ ⟨136,-16⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨86,-95⟩ ⟨0,0⟩ 4))
private theorem c_89 : checkTwoVarTree true (819200) (507904) (32768) (16384) (-458752) (819200) (65536) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨12,13⟩ ⟨128,0⟩ ⟨0,0⟩ 6))) .skip) (.splitY2 (.splitY3 (.leaf ⟨4,13⟩ ⟨180,32⟩ ⟨0,0⟩ 5) .skip) (.splitY3 (.leaf ⟨9,10⟩ ⟨188,-64⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨3,14⟩ ⟨184,12⟩ ⟨0,0⟩ 2))))))
private theorem c_90 : checkTwoVarTree true (819200) (507904) (32768) (16384) (-491520) (884736) (32768) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨9,8⟩ ⟨128,0⟩ ⟨0,0⟩ 5) .skip) (.splitY3 (.leaf ⟨7,6⟩ ⟨112,-24⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨2,9⟩ ⟨108,20⟩ ⟨0,0⟩ 2))))) (.splitY2 (.splitY3 (.leaf ⟨12,7⟩ ⟨164,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨4,13⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨5,5⟩ ⟨96,-34⟩ ⟨0,0⟩ 3)))
private theorem c_91 : checkTwoVarTree true (819200) (507904) (32768) (16384) (-425984) (884736) (32768) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitX3 t_90 t_91
private theorem c_92 : checkTwoVarTree true (819200) (507904) (32768) (16384) (-458752) (884736) (65536) (32768) t_92 = true := combine_splitX3 (by decide) c_90 c_91
private def t_93 : TwoVarTree := .splitY3 t_89 t_92
private theorem c_93 : checkTwoVarTree true (819200) (507904) (32768) (16384) (-458752) (851968) (65536) (65536) t_93 = true := combine_splitY3 (by decide) c_89 c_92
private def t_94 : TwoVarTree := .splitY2 t_88 t_93
private theorem c_94 : checkTwoVarTree true (819200) (491520) (32768) (32768) (-458752) (851968) (65536) (65536) t_94 = true := combine_splitY2 (by decide) c_88 c_93
private def t_95 : TwoVarTree := (.splitX3 (.leaf ⟨13,7⟩ ⟨72,0⟩ ⟨0,0⟩ 4) (.leaf ⟨49,28⟩ ⟨124,0⟩ ⟨0,0⟩ 1))
private theorem c_95 : checkTwoVarTree true (884736) (475136) (32768) (16384) (-458752) (819200) (65536) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨3,4⟩ ⟨148,16⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨6,13⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨3,3⟩ ⟨106,-6⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨5,13⟩ ⟨218,32⟩ ⟨0,-2⟩ 7) (.leaf ⟨1,9⟩ ⟨208,52⟩ ⟨0,0⟩ 3)))) (.leaf ⟨2,1⟩ ⟨212,-20⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨2,2⟩ ⟨53,-1⟩ ⟨0,0⟩ 8) (.leaf ⟨13,7⟩ ⟨136,0⟩ ⟨0,0⟩ 1)))
private theorem c_96 : checkTwoVarTree true (884736) (475136) (32768) (16384) (-458752) (884736) (65536) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitY3 t_95 t_96
private theorem c_97 : checkTwoVarTree true (884736) (475136) (32768) (16384) (-458752) (851968) (65536) (65536) t_97 = true := combine_splitY3 (by decide) c_95 c_96
private def t_98 : TwoVarTree := (.splitY3 (.leaf ⟨13,7⟩ ⟨72,-2⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨2,7⟩ ⟨128,24⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨200,24⟩ ⟨0,0⟩ 3)) (.leaf ⟨8,5⟩ ⟨200,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨7,5⟩ ⟨168,24⟩ ⟨0,0⟩ 2) (.leaf ⟨13,7⟩ ⟨128,0⟩ ⟨0,0⟩ 1))))
private theorem c_98 : checkTwoVarTree true (884736) (507904) (32768) (16384) (-458752) (851968) (65536) (65536) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitY2 t_97 t_98
private theorem c_99 : checkTwoVarTree true (884736) (491520) (32768) (32768) (-458752) (851968) (65536) (65536) t_99 = true := combine_splitY2 (by decide) c_97 c_98
private def t_100 : TwoVarTree := .splitX2 t_94 t_99
private theorem c_100 : checkTwoVarTree true (851968) (491520) (65536) (32768) (-458752) (851968) (65536) (65536) t_100 = true := combine_splitX2 (by decide) c_94 c_99
private def t_101 : TwoVarTree := (.leaf ⟨59,44⟩ ⟨140,0⟩ ⟨0,0⟩ 2)
private theorem c_101 : checkTwoVarTree true (819200) (475136) (32768) (16384) (-327680) (819200) (65536) (32768) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨12,7⟩ ⟨66,-16⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨52,0⟩ ⟨147,-178⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨12,7⟩ ⟨104,-8⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨7,17⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨10,7⟩ ⟨84,-32⟩ ⟨0,0⟩ 3)))) (.splitY2 (.leaf ⟨12,7⟩ ⟨176,-46⟩ ⟨0,0⟩ 3) (.leaf ⟨12,7⟩ ⟨144,-32⟩ ⟨0,0⟩ 2)))
private theorem c_102 : checkTwoVarTree true (819200) (475136) (32768) (16384) (-360448) (884736) (32768) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨88,-93⟩ ⟨0,0⟩ 3) (.leaf ⟨13,7⟩ ⟨67,-8⟩ ⟨0,0⟩ 2))
private theorem c_103 : checkTwoVarTree true (819200) (475136) (32768) (16384) (-294912) (884736) (32768) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitX3 t_102 t_103
private theorem c_104 : checkTwoVarTree true (819200) (475136) (32768) (16384) (-327680) (884736) (65536) (32768) t_104 = true := combine_splitX3 (by decide) c_102 c_103
private def t_105 : TwoVarTree := .splitY3 t_101 t_104
private theorem c_105 : checkTwoVarTree true (819200) (475136) (32768) (16384) (-327680) (851968) (65536) (65536) t_105 = true := combine_splitY3 (by decide) c_101 c_104
private def t_106 : TwoVarTree := (.splitY3 (.leaf ⟨45,32⟩ ⟨130,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨12,7⟩ ⟨92,-8⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨3,8⟩ ⟨98,12⟩ ⟨0,0⟩ 5) (.leaf ⟨5,4⟩ ⟨76,-11⟩ ⟨0,0⟩ 3))) (.leaf ⟨7,6⟩ ⟨112,-24⟩ ⟨0,0⟩ 4)) (.leaf ⟨12,7⟩ ⟨144,-16⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨12,9⟩ ⟨122,4⟩ ⟨0,0⟩ 3) (.leaf ⟨12,7⟩ ⟨72,0⟩ ⟨0,0⟩ 1))))
private theorem c_106 : checkTwoVarTree true (819200) (507904) (32768) (16384) (-327680) (851968) (65536) (65536) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitY2 t_105 t_106
private theorem c_107 : checkTwoVarTree true (819200) (491520) (32768) (32768) (-327680) (851968) (65536) (65536) t_107 = true := combine_splitY2 (by decide) c_105 c_106
private def t_108 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨112,-4⟩ ⟨111,-70⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.leaf ⟨13,7⟩ ⟨86,-8⟩ ⟨0,0⟩ 1) (.leaf ⟨14,7⟩ ⟨66,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨27,14⟩ ⟨86,-4⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨49,28⟩ ⟨86,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨13,7⟩ ⟨78,0⟩ ⟨0,0⟩ 3) (.leaf ⟨9,5⟩ ⟨34,0⟩ ⟨0,0⟩ 1))))
private theorem c_108 : checkTwoVarTree true (884736) (491520) (32768) (32768) (-327680) (851968) (65536) (65536) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitX2 t_107 t_108
private theorem c_109 : checkTwoVarTree true (851968) (491520) (65536) (32768) (-327680) (851968) (65536) (65536) t_109 = true := combine_splitX2 (by decide) c_107 c_108
private def t_110 : TwoVarTree := .splitX3 t_100 t_109
private theorem c_110 : checkTwoVarTree true (851968) (491520) (65536) (32768) (-393216) (851968) (131072) (65536) t_110 = true := combine_splitX3 (by decide) c_100 c_109
private def t_111 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨1,5⟩ ⟨64,0⟩ ⟨0,0⟩ 2))) .skip))))) .skip)
private theorem c_111 : checkTwoVarTree true (819200) (491520) (32768) (32768) (-458752) (983040) (65536) (65536) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨200,8⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨2,7⟩ ⟨204,44⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨3,12⟩ ⟨214,56⟩ ⟨0,-2⟩ 2)) (.leaf ⟨3,12⟩ ⟨212,56⟩ ⟨0,-2⟩ 4)) .skip)) (.leaf ⟨2,3⟩ ⟨212,40⟩ ⟨0,0⟩ 4))) .skip)
private theorem c_112 : checkTwoVarTree true (884736) (475136) (32768) (16384) (-458752) (983040) (65536) (65536) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨5,6⟩ ⟨112,-56⟩ ⟨0,0⟩ 4)) (.leaf ⟨4,3⟩ ⟨212,-8⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨7,9⟩ ⟨200,-72⟩ ⟨0,0⟩ 6) .skip) (.leaf ⟨4,5⟩ ⟨192,-76⟩ ⟨0,0⟩ 6)) (.leaf ⟨2,1⟩ ⟨200,-8⟩ ⟨0,0⟩ 2))) .skip)
private theorem c_113 : checkTwoVarTree true (884736) (507904) (32768) (16384) (-458752) (983040) (65536) (65536) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := .splitY2 t_112 t_113
private theorem c_114 : checkTwoVarTree true (884736) (491520) (32768) (32768) (-458752) (983040) (65536) (65536) t_114 = true := combine_splitY2 (by decide) c_112 c_113
private def t_115 : TwoVarTree := .splitX2 t_111 t_114
private theorem c_115 : checkTwoVarTree true (851968) (491520) (65536) (32768) (-458752) (983040) (65536) (65536) t_115 = true := combine_splitX2 (by decide) c_111 c_114
private def t_116 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitY2 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨34,4⟩ ⟨0,0⟩ 2))) (.splitX3 .skip (.leaf ⟨5,13⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))) (.splitX2 .skip (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨2,7⟩ ⟨88,16⟩ ⟨0,0⟩ 2)) (.leaf ⟨4,13⟩ ⟨184,32⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,5⟩ ⟨64,7⟩ ⟨0,0⟩ 4)))) .skip)
private theorem c_116 : checkTwoVarTree true (819200) (491520) (32768) (32768) (-360448) (950272) (32768) (32768) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 .skip (.splitX3 .skip (.splitX2 .skip (.leaf ⟨5,10⟩ ⟨126,14⟩ ⟨0,0⟩ 2)))) .skip) (.splitY2 (.splitY3 (.leaf ⟨3,6⟩ ⟨64,0⟩ ⟨0,0⟩ 7) .skip) (.splitY3 (.leaf ⟨11,8⟩ ⟨200,-56⟩ ⟨0,0⟩ 3) .skip)))
private theorem c_117 : checkTwoVarTree true (819200) (475136) (32768) (16384) (-294912) (950272) (32768) (32768) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨3,9⟩ ⟨140,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,3⟩ ⟨32,8⟩ ⟨0,0⟩ 4)) .skip) (.splitY3 (.splitX3 (.leaf ⟨6,7⟩ ⟨104,-32⟩ ⟨0,0⟩ 4) (.leaf ⟨7,7⟩ ⟨104,-16⟩ ⟨0,0⟩ 2)) .skip))
private theorem c_118 : checkTwoVarTree true (802816) (507904) (16384) (16384) (-294912) (950272) (32768) (32768) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨7,10⟩ ⟨170,28⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6)))) (.splitY3 (.leaf ⟨7,9⟩ ⟨148,28⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨2,3⟩ ⟨176,-28⟩ ⟨0,-2⟩ 2)) (.leaf ⟨7,8⟩ ⟨160,-72⟩ ⟨0,0⟩ 5))))
private theorem c_119 : checkTwoVarTree true (835584) (507904) (16384) (16384) (-294912) (950272) (32768) (32768) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := .splitX2 t_118 t_119
private theorem c_120 : checkTwoVarTree true (819200) (507904) (32768) (16384) (-294912) (950272) (32768) (32768) t_120 = true := combine_splitX2 (by decide) c_118 c_119
private def t_121 : TwoVarTree := .splitY2 t_117 t_120
private theorem c_121 : checkTwoVarTree true (819200) (491520) (32768) (32768) (-294912) (950272) (32768) (32768) t_121 = true := combine_splitY2 (by decide) c_117 c_120
private def t_122 : TwoVarTree := .splitX3 t_116 t_121
private theorem c_122 : checkTwoVarTree true (819200) (491520) (32768) (32768) (-327680) (950272) (65536) (32768) t_122 = true := combine_splitX3 (by decide) c_116 c_121
private def t_123 : TwoVarTree := .skip
private theorem c_123 : checkTwoVarTree true (819200) (491520) (32768) (32768) (-327680) (1015808) (65536) (32768) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := .splitY3 t_122 t_123
private theorem c_124 : checkTwoVarTree true (819200) (491520) (32768) (32768) (-327680) (983040) (65536) (65536) t_124 = true := combine_splitY3 (by decide) c_122 c_123
private def t_125 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨2,5⟩ ⟨204,44⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨3,5⟩ ⟨148,26⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))) (.leaf ⟨4,3⟩ ⟨212,8⟩ ⟨0,0⟩ 5))
private theorem c_125 : checkTwoVarTree true (884736) (475136) (32768) (16384) (-360448) (950272) (32768) (32768) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨13,7⟩ ⟨148,-16⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨1,4⟩ ⟨204,36⟩ ⟨0,0⟩ 2)) (.leaf ⟨3,7⟩ ⟨200,20⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨13,7⟩ ⟨132,-16⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨3,7⟩ ⟨120,8⟩ ⟨0,0⟩ 3) (.leaf ⟨3,7⟩ ⟨148,36⟩ ⟨0,0⟩ 2)))) (.leaf ⟨8,5⟩ ⟨168,16⟩ ⟨0,0⟩ 2))
private theorem c_126 : checkTwoVarTree true (884736) (475136) (32768) (16384) (-294912) (950272) (32768) (32768) t_126 = true := by decide +kernel
private def t_127 : TwoVarTree := .splitX3 t_125 t_126
private theorem c_127 : checkTwoVarTree true (884736) (475136) (32768) (16384) (-327680) (950272) (65536) (32768) t_127 = true := combine_splitX3 (by decide) c_125 c_126
private def t_128 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨192,-72⟩ ⟨0,0⟩ 3))) (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨200,-72⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨3,5⟩ ⟨152,44⟩ ⟨0,-2⟩ 4))))
private theorem c_128 : checkTwoVarTree true (884736) (475136) (32768) (16384) (-327680) (1015808) (65536) (32768) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := .splitY3 t_127 t_128
private theorem c_129 : checkTwoVarTree true (884736) (475136) (32768) (16384) (-327680) (983040) (65536) (65536) t_129 = true := combine_splitY3 (by decide) c_127 c_128
private def t_130 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨7,5⟩ ⟨204,-26⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨7,9⟩ ⟨196,34⟩ ⟨0,0⟩ 2) (.leaf ⟨0,1⟩ ⟨200,8⟩ ⟨0,0⟩ 6))) (.leaf ⟨8,5⟩ ⟨212,-4⟩ ⟨0,0⟩ 2))
private theorem c_130 : checkTwoVarTree true (884736) (507904) (32768) (16384) (-360448) (950272) (32768) (32768) t_130 = true := by decide +kernel
private def t_131 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨5,14⟩ ⟨214,60⟩ ⟨0,0⟩ 3) (.leaf ⟨7,9⟩ ⟨212,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨13,7⟩ ⟨176,-12⟩ ⟨0,0⟩ 2))
private theorem c_131 : checkTwoVarTree true (884736) (507904) (32768) (16384) (-294912) (950272) (32768) (32768) t_131 = true := by decide +kernel
private def t_132 : TwoVarTree := .splitX3 t_130 t_131
private theorem c_132 : checkTwoVarTree true (884736) (507904) (32768) (16384) (-327680) (950272) (65536) (32768) t_132 = true := combine_splitX3 (by decide) c_130 c_131
private def t_133 : TwoVarTree := (.splitX3 (.splitX2 .skip (.leaf ⟨2,3⟩ ⟨212,24⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) .skip)) (.leaf ⟨4,5⟩ ⟨212,28⟩ ⟨0,0⟩ 3)))
private theorem c_133 : checkTwoVarTree true (884736) (507904) (32768) (16384) (-327680) (1015808) (65536) (32768) t_133 = true := by decide +kernel
private def t_134 : TwoVarTree := .splitY3 t_132 t_133
private theorem c_134 : checkTwoVarTree true (884736) (507904) (32768) (16384) (-327680) (983040) (65536) (65536) t_134 = true := combine_splitY3 (by decide) c_132 c_133
private def t_135 : TwoVarTree := .splitY2 t_129 t_134
private theorem c_135 : checkTwoVarTree true (884736) (491520) (32768) (32768) (-327680) (983040) (65536) (65536) t_135 = true := combine_splitY2 (by decide) c_129 c_134
private def t_136 : TwoVarTree := .splitX2 t_124 t_135
private theorem c_136 : checkTwoVarTree true (851968) (491520) (65536) (32768) (-327680) (983040) (65536) (65536) t_136 = true := combine_splitX2 (by decide) c_124 c_135
private def t_137 : TwoVarTree := .splitX3 t_115 t_136
private theorem c_137 : checkTwoVarTree true (851968) (491520) (65536) (32768) (-393216) (983040) (131072) (65536) t_137 = true := combine_splitX3 (by decide) c_115 c_136
private def t_138 : TwoVarTree := .splitY3 t_110 t_137
private theorem c_138 : checkTwoVarTree true (851968) (491520) (65536) (32768) (-393216) (917504) (131072) (131072) t_138 = true := combine_splitY3 (by decide) c_110 c_137
private def t_139 : TwoVarTree := .splitY2 t_83 t_138
private theorem c_139 : checkTwoVarTree true (851968) (458752) (65536) (65536) (-393216) (917504) (131072) (131072) t_139 = true := combine_splitY2 (by decide) c_83 c_138
private def t_140 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨68,29⟩ ⟨96,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.leaf ⟨7,3⟩ ⟨96,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨29,12⟩ ⟨100,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨58,27⟩ ⟨128,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨7,3⟩ ⟨64,0⟩ ⟨0,0⟩ 5) (.leaf ⟨29,13⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))) .skip) (.splitX2 (.leaf ⟨29,13⟩ ⟨44,0⟩ ⟨0,0⟩ 5) .skip))
private theorem c_140 : checkTwoVarTree true (983040) (425984) (65536) (32768) (-393216) (851968) (131072) (65536) t_140 = true := by decide +kernel
private def t_141 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨5,3⟩ ⟨152,-24⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨7,3⟩ ⟨148,-28⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 1)) (.splitX2 (.leaf ⟨9,8⟩ ⟨184,28⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 1))) .skip)) .skip)
private theorem c_141 : checkTwoVarTree true (983040) (425984) (65536) (32768) (-458752) (983040) (65536) (65536) t_141 = true := by decide +kernel
private def t_142 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨7,3⟩ ⟨112,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨7,3⟩ ⟨56,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) (.splitX3 (.splitX2 (.leaf ⟨2,1⟩ ⟨148,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨1,2⟩ ⟨208,44⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))
private theorem c_142 : checkTwoVarTree true (950272) (409600) (32768) (16384) (-327680) (983040) (65536) (65536) t_142 = true := by decide +kernel
private def t_143 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨9,8⟩ ⟨160,44⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨7,3⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨3,2⟩ ⟨212,48⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨5,4⟩ ⟨200,40⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))
private theorem c_143 : checkTwoVarTree true (950272) (442368) (32768) (16384) (-327680) (983040) (65536) (65536) t_143 = true := by decide +kernel
private def t_144 : TwoVarTree := .splitY2 t_142 t_143
private theorem c_144 : checkTwoVarTree true (950272) (425984) (32768) (32768) (-327680) (983040) (65536) (65536) t_144 = true := combine_splitY2 (by decide) c_142 c_143
private def t_145 : TwoVarTree := .skip
private theorem c_145 : checkTwoVarTree true (1015808) (425984) (32768) (32768) (-327680) (983040) (65536) (65536) t_145 = true := by decide +kernel
private def t_146 : TwoVarTree := .splitX2 t_144 t_145
private theorem c_146 : checkTwoVarTree true (983040) (425984) (65536) (32768) (-327680) (983040) (65536) (65536) t_146 = true := combine_splitX2 (by decide) c_144 c_145
private def t_147 : TwoVarTree := .splitX3 t_141 t_146
private theorem c_147 : checkTwoVarTree true (983040) (425984) (65536) (32768) (-393216) (983040) (131072) (65536) t_147 = true := combine_splitX3 (by decide) c_141 c_146
private def t_148 : TwoVarTree := .splitY3 t_140 t_147
private theorem c_148 : checkTwoVarTree true (983040) (425984) (65536) (32768) (-393216) (917504) (131072) (131072) t_148 = true := combine_splitY3 (by decide) c_140 c_147
private def t_149 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨14,7⟩ ⟨176,0⟩ ⟨0,0⟩ 1) (.leaf ⟨14,7⟩ ⟨176,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨12,7⟩ ⟨184,0⟩ ⟨0,0⟩ 3)) .skip) (.splitX2 (.leaf ⟨12,7⟩ ⟨176,0⟩ ⟨0,0⟩ 3) .skip))
private theorem c_149 : checkTwoVarTree true (983040) (491520) (65536) (32768) (-393216) (851968) (131072) (65536) t_149 = true := by decide +kernel
private def t_150 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨14,7⟩ ⟨176,0⟩ ⟨0,0⟩ 3) (.leaf ⟨14,7⟩ ⟨176,0⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.leaf ⟨12,7⟩ ⟨184,0⟩ ⟨0,0⟩ 3) .skip)) .skip)
private theorem c_150 : checkTwoVarTree true (983040) (491520) (65536) (32768) (-458752) (983040) (65536) (65536) t_150 = true := by decide +kernel
private def t_151 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨14,7⟩ ⟨176,0⟩ ⟨0,0⟩ 3) (.leaf ⟨14,7⟩ ⟨176,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨8,5⟩ ⟨208,16⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨8,5⟩ ⟨184,24⟩ ⟨0,0⟩ 2) .skip))) (.splitY3 (.leaf ⟨12,7⟩ ⟨176,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨14,7⟩ ⟨184,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨12,7⟩ ⟨176,0⟩ ⟨0,0⟩ 3)))) .skip)
private theorem c_151 : checkTwoVarTree true (983040) (491520) (65536) (32768) (-327680) (983040) (65536) (65536) t_151 = true := by decide +kernel
private def t_152 : TwoVarTree := .splitX3 t_150 t_151
private theorem c_152 : checkTwoVarTree true (983040) (491520) (65536) (32768) (-393216) (983040) (131072) (65536) t_152 = true := combine_splitX3 (by decide) c_150 c_151
private def t_153 : TwoVarTree := .splitY3 t_149 t_152
private theorem c_153 : checkTwoVarTree true (983040) (491520) (65536) (32768) (-393216) (917504) (131072) (131072) t_153 = true := combine_splitY3 (by decide) c_149 c_152
private def t_154 : TwoVarTree := .splitY2 t_148 t_153
private theorem c_154 : checkTwoVarTree true (983040) (458752) (65536) (65536) (-393216) (917504) (131072) (131072) t_154 = true := combine_splitY2 (by decide) c_148 c_153
private def t_155 : TwoVarTree := .splitX2 t_139 t_154
private theorem c_155 : checkTwoVarTree true (917504) (458752) (131072) (65536) (-393216) (917504) (131072) (131072) t_155 = true := combine_splitX2 (by decide) c_139 c_154
private def t_156 : TwoVarTree := .splitY2 t_46 t_155
private theorem c_156 : checkTwoVarTree true (917504) (393216) (131072) (131072) (-393216) (917504) (131072) (131072) t_156 = true := combine_splitY2 (by decide) c_46 c_155

def s3_tree_162 : TwoVarTree := t_156
theorem s3_cert_162 : checkTwoVarTree true (917504) (393216) (131072) (131072) (-393216) (917504) (131072) (131072) s3_tree_162 = true := c_156

end DualSmale
