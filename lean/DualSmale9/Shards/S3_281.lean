import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (131072) (851968) (131072) (65536) (-458752) (983040) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-458752) (983040) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨65,0⟩ ⟨0,0⟩ 8)) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,2⟩ ⟨214,2⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨208,0⟩ ⟨3,-3⟩ 3)) .skip)) (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) .skip) (.splitY3 (.leaf ⟨0,2⟩ ⟨212,-4⟩ ⟨0,-1⟩ 6) .skip)))) .skip)
private theorem c_2 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-458752) (983040) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨107,-4⟩ ⟨4,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨176,32⟩ ⟨13,-7⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨218,-12⟩ ⟨7,-9⟩ 4) (.leaf ⟨0,0⟩ ⟨168,-24⟩ ⟨7,-5⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨214,-68⟩ ⟨3,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨204,-4⟩ ⟨2,-1⟩ 6))) .skip)
private theorem c_3 : checkTwoVarTree true (32768) (1032192) (32768) (16384) (-458752) (983040) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (32768) (1015808) (32768) (32768) (-458752) (983040) (65536) (65536) t_4 = true := combine_splitY2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,2⟩ ⟨148,-32⟩ ⟨1,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨208,72⟩ ⟨1,-2⟩ 3)) .skip)) (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) .skip) (.splitY3 (.leaf ⟨0,1⟩ ⟨66,-3⟩ ⟨0,0⟩ 4) .skip)))) .skip)
private theorem c_5 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-458752) (983040) (65536) (65536) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨212,4⟩ ⟨7,-11⟩ 4) (.leaf ⟨0,0⟩ ⟨208,-48⟩ ⟨7,-9⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨208,0⟩ ⟨7,-13⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨212,28⟩ ⟨2,-1⟩ 5) (.splitY2 (.leaf ⟨0,0⟩ ⟨212,54⟩ ⟨4,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)))) .skip)
private theorem c_6 : checkTwoVarTree true (98304) (1032192) (32768) (16384) (-458752) (983040) (65536) (65536) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (98304) (1015808) (32768) (32768) (-458752) (983040) (65536) (65536) t_7 = true := combine_splitY2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitX2 t_4 t_7
private theorem c_8 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-458752) (983040) (65536) (65536) t_8 = true := combine_splitX2 (by decide) c_4 c_7
private def t_9 : TwoVarTree := .splitY2 t_1 t_8
private theorem c_9 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-458752) (983040) (65536) (65536) t_9 = true := combine_splitY2 (by decide) c_1 c_8
private def t_10 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨72,8⟩ ⟨0,-3⟩ 6) (.leaf ⟨0,0⟩ ⟨132,0⟩ ⟨-1,-5⟩ 4))) .skip)))) .skip)) (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨112,56⟩ ⟨1,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨112,44⟩ ⟨1,-5⟩ 3))) .skip)) (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-6⟩ 6))) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨85,-15⟩ ⟨0,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨112,4⟩ ⟨1,-5⟩ 4)) (.leaf ⟨0,0⟩ ⟨68,24⟩ ⟨1,-3⟩ 4)) .skip)))) .skip)))
private theorem c_10 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-458752) (983040) (65536) (65536) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨140,20⟩ ⟨2,-5⟩ 5) .skip)) (.splitY2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨154,20⟩ ⟨3,-6⟩ 4) .skip)))
private theorem c_11 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-491520) (950272) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨34,3⟩ ⟨0,-2⟩ 3)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 5)) .skip) (.splitY3 (.leaf ⟨0,0⟩ ⟨144,72⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨204,76⟩ ⟨5,-8⟩ 4))) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨68,1⟩ ⟨0,-4⟩ 5) (.leaf ⟨0,0⟩ ⟨39,4⟩ ⟨0,-1⟩ 4)) .skip) (.leaf ⟨0,0⟩ ⟨68,-2⟩ ⟨0,-1⟩ 5)))
private theorem c_12 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-425984) (950272) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX3 t_11 t_12
private theorem c_13 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-458752) (950272) (65536) (32768) t_13 = true := combine_splitX3 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .skip
private theorem c_14 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-458752) (1015808) (65536) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitY3 t_13 t_14
private theorem c_15 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-458752) (983040) (65536) (65536) t_15 = true := combine_splitY3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨214,6⟩ ⟨6,-9⟩ 3) (.leaf ⟨0,0⟩ ⟨104,-8⟩ ⟨3,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨116,-14⟩ ⟨3,-5⟩ 5)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨200,78⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨212,66⟩ ⟨7,-6⟩ 7))) .skip)
private theorem c_16 : checkTwoVarTree true (163840) (1032192) (32768) (16384) (-458752) (983040) (65536) (65536) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (163840) (1015808) (32768) (32768) (-458752) (983040) (65536) (65536) t_17 = true := combine_splitY2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨144,-34⟩ ⟨2,-7⟩ 8)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨48,8⟩ ⟨1,-2⟩ 4)) .skip) (.leaf ⟨0,0⟩ ⟨138,-36⟩ ⟨2,-7⟩ 5)))
private theorem c_18 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-491520) (950272) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨79,-2⟩ ⟨0,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨70,7⟩ ⟨0,-2⟩ 3)) .skip) (.leaf ⟨0,0⟩ ⟨65,-2⟩ ⟨0,-1⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨88,24⟩ ⟨1,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨208,-16⟩ ⟨2,-9⟩ 4)) (.leaf ⟨0,0⟩ ⟨200,-26⟩ ⟨1,-4⟩ 3)))
private theorem c_19 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-425984) (950272) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX3 t_18 t_19
private theorem c_20 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-458752) (950272) (65536) (32768) t_20 = true := combine_splitX3 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .skip
private theorem c_21 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-458752) (1015808) (65536) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY3 t_20 t_21
private theorem c_22 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-458752) (983040) (65536) (65536) t_22 = true := combine_splitY3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨122,-20⟩ ⟨3,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨184,-16⟩ ⟨5,-6⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨154,2⟩ ⟨3,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨150,-8⟩ ⟨3,-3⟩ 3))) .skip)
private theorem c_23 : checkTwoVarTree true (229376) (1032192) (32768) (16384) (-458752) (983040) (65536) (65536) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (229376) (1015808) (32768) (32768) (-458752) (983040) (65536) (65536) t_24 = true := combine_splitY2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitX2 t_17 t_24
private theorem c_25 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (-458752) (983040) (65536) (65536) t_25 = true := combine_splitX2 (by decide) c_17 c_24
private def t_26 : TwoVarTree := .splitY2 t_10 t_25
private theorem c_26 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-458752) (983040) (65536) (65536) t_26 = true := combine_splitY2 (by decide) c_10 c_25
private def t_27 : TwoVarTree := .splitX2 t_9 t_26
private theorem c_27 : checkTwoVarTree true (131072) (983040) (131072) (65536) (-458752) (983040) (65536) (65536) t_27 = true := combine_splitX2 (by decide) c_9 c_26
private def t_28 : TwoVarTree := .splitY2 t_0 t_27
private theorem c_28 : checkTwoVarTree true (131072) (917504) (131072) (131072) (-458752) (983040) (65536) (65536) t_28 = true := combine_splitY2 (by decide) c_0 c_27
private def t_29 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-5,11⟩ ⟨132,28⟩ ⟨0,0⟩ 4))))))) .skip)))) .skip))
private theorem c_29 : checkTwoVarTree true (131072) (851968) (131072) (65536) (-327680) (983040) (65536) (65536) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨0,2⟩ ⟨204,20⟩ ⟨1,0⟩ 4))) (.splitY2 .skip (.splitX3 .skip (.leaf ⟨0,2⟩ ⟨204,20⟩ ⟨1,-1⟩ 4))))) .skip)
private theorem c_30 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-360448) (950272) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨35,-2⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4))) (.splitY2 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨30,0⟩ ⟨0,0⟩ 6))) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨34,-2⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨35,-2⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4))))) .skip)
private theorem c_31 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-360448) (950272) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-360448) (950272) (32768) (32768) t_32 = true := combine_splitX2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨65,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,2⟩ ⟨152,-2⟩ ⟨5,-1⟩ 4)) (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨1,-1⟩ 4)) (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,2⟩ ⟨150,-12⟩ ⟨1,-1⟩ 4)) (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨1,-1⟩ 4)))) .skip)
private theorem c_33 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-294912) (950272) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,2⟩ ⟨61,0⟩ ⟨0,0⟩ 4)))) (.splitY2 .skip (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨30,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,2⟩ ⟨61,0⟩ ⟨0,0⟩ 4)))))
private theorem c_34 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-294912) (933888) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨66,-1⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,2⟩ ⟨204,4⟩ ⟨2,-1⟩ 4)) (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,2⟩ ⟨148,0⟩ ⟨2,-1⟩ 4)))
private theorem c_35 : checkTwoVarTree true (98304) (966656) (32768) (16384) (-294912) (933888) (32768) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitY2 t_34 t_35
private theorem c_36 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-294912) (933888) (32768) (16384) t_36 = true := combine_splitY2 (by decide) c_34 c_35
private def t_37 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨66,-1⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 6)))))
private theorem c_37 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-294912) (966656) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY3 t_36 t_37
private theorem c_38 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-294912) (950272) (32768) (32768) t_38 = true := combine_splitY3 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitX2 t_33 t_38
private theorem c_39 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-294912) (950272) (32768) (32768) t_39 = true := combine_splitX2 (by decide) c_33 c_38
private def t_40 : TwoVarTree := .splitX3 t_32 t_39
private theorem c_40 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-327680) (950272) (65536) (32768) t_40 = true := combine_splitX3 (by decide) c_32 c_39
private def t_41 : TwoVarTree := .skip
private theorem c_41 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-327680) (1015808) (65536) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY3 t_40 t_41
private theorem c_42 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-327680) (983040) (65536) (65536) t_42 = true := combine_splitY3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨1,-1⟩ 5) .skip) (.splitY3 (.leaf ⟨0,0⟩ ⟨150,16⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨1,0⟩ 4))) (.splitY2 (.splitY3 (.leaf ⟨0,2⟩ ⟨204,20⟩ ⟨2,-1⟩ 5) .skip) (.splitY3 (.leaf ⟨0,0⟩ ⟨148,50⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨1,-1⟩ 4))))
private theorem c_43 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-360448) (950272) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨13,-5⟩ 4) (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨4,-1⟩ 2)) (.leaf ⟨0,0⟩ ⟨204,8⟩ ⟨13,-4⟩ 4))) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨204,0⟩ ⟨2,-1⟩ 3) (.splitX3 (.leaf ⟨0,2⟩ ⟨208,-24⟩ ⟨4,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨1,-1⟩ 3))) (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨1,-1⟩ 4)))
private theorem c_44 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-294912) (950272) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitX3 t_43 t_44
private theorem c_45 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-327680) (950272) (65536) (32768) t_45 = true := combine_splitX3 (by decide) c_43 c_44
private def t_46 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitX3 .skip (.splitY3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨2,-1⟩ 2))) .skip)) .skip))
private theorem c_46 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-327680) (1015808) (65536) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitY3 t_45 t_46
private theorem c_47 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-327680) (983040) (65536) (65536) t_47 = true := combine_splitY3 (by decide) c_45 c_46
private def t_48 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨150,8⟩ ⟨3,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨148,42⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨7,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨6,-3⟩ 4)))
private theorem c_48 : checkTwoVarTree true (32768) (1032192) (32768) (16384) (-327680) (950272) (65536) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨84,0⟩ ⟨14,-5⟩ 5) .skip) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨136,2⟩ ⟨29,-12⟩ 4))) (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨30,-9⟩ 6) .skip) (.splitY3 (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨14,-5⟩ 5) .skip)))
private theorem c_49 : checkTwoVarTree true (32768) (1032192) (32768) (16384) (-327680) (1015808) (65536) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY3 t_48 t_49
private theorem c_50 : checkTwoVarTree true (32768) (1032192) (32768) (16384) (-327680) (983040) (65536) (65536) t_50 = true := combine_splitY3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitY2 t_47 t_50
private theorem c_51 : checkTwoVarTree true (32768) (1015808) (32768) (32768) (-327680) (983040) (65536) (65536) t_51 = true := combine_splitY2 (by decide) c_47 c_50
private def t_52 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,4⟩ ⟨212,-52⟩ ⟨2,-3⟩ 6) .skip) (.splitY3 (.leaf ⟨0,0⟩ ⟨204,84⟩ ⟨2,-1⟩ 3) (.leaf ⟨0,2⟩ ⟨212,-60⟩ ⟨1,-2⟩ 4))) (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨67,-3⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨212,-46⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,2⟩ ⟨212,-4⟩ ⟨0,-1⟩ 4))))
private theorem c_52 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-360448) (950272) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨150,-8⟩ ⟨3,-1⟩ 3) (.splitX3 (.leaf ⟨0,2⟩ ⟨148,0⟩ ⟨4,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨212,0⟩ ⟨3,-2⟩ 3))) (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨1,0⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨0,4⟩ ⟨212,8⟩ ⟨7,-3⟩ 5) (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨1,-1⟩ 3))) (.leaf ⟨0,0⟩ ⟨204,16⟩ ⟨0,-1⟩ 4)))
private theorem c_53 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-294912) (950272) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitX3 t_52 t_53
private theorem c_54 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-327680) (950272) (65536) (32768) t_54 = true := combine_splitX3 (by decide) c_52 c_53
private def t_55 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨208,0⟩ ⟨2,-1⟩ 4) .skip)) (.splitY2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨208,4⟩ ⟨2,-1⟩ 3) .skip))))
private theorem c_55 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-327680) (1015808) (65536) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitY3 t_54 t_55
private theorem c_56 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-327680) (983040) (65536) (65536) t_56 = true := combine_splitY3 (by decide) c_54 c_55
private def t_57 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨204,76⟩ ⟨2,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨210,-52⟩ ⟨2,-1⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨7,-3⟩ 5) (.leaf ⟨0,0⟩ ⟨136,8⟩ ⟨7,-3⟩ 6)))
private theorem c_57 : checkTwoVarTree true (98304) (1032192) (32768) (16384) (-327680) (950272) (65536) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨144,16⟩ ⟨13,-6⟩ 4) (.leaf ⟨0,0⟩ ⟨50,0⟩ ⟨7,-3⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨160,32⟩ ⟨13,-6⟩ 4) (.leaf ⟨0,0⟩ ⟨120,0⟩ ⟨13,-6⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 5) (.leaf ⟨0,0⟩ ⟨72,0⟩ ⟨14,-5⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨7,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨48,0⟩ ⟨7,-3⟩ 4))))
private theorem c_58 : checkTwoVarTree true (98304) (1032192) (32768) (16384) (-327680) (1015808) (65536) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitY3 t_57 t_58
private theorem c_59 : checkTwoVarTree true (98304) (1032192) (32768) (16384) (-327680) (983040) (65536) (65536) t_59 = true := combine_splitY3 (by decide) c_57 c_58
private def t_60 : TwoVarTree := .splitY2 t_56 t_59
private theorem c_60 : checkTwoVarTree true (98304) (1015808) (32768) (32768) (-327680) (983040) (65536) (65536) t_60 = true := combine_splitY2 (by decide) c_56 c_59
private def t_61 : TwoVarTree := .splitX2 t_51 t_60
private theorem c_61 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-327680) (983040) (65536) (65536) t_61 = true := combine_splitX2 (by decide) c_51 c_60
private def t_62 : TwoVarTree := .splitY2 t_42 t_61
private theorem c_62 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-327680) (983040) (65536) (65536) t_62 = true := combine_splitY2 (by decide) c_42 c_61
private def t_63 : TwoVarTree := .skip
private theorem c_63 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-360448) (933888) (32768) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨28,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,6⟩ ⟨140,-24⟩ ⟨1,-3⟩ 4))) (.splitX3 (.splitX2 (.leaf ⟨0,6⟩ ⟨202,-18⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,1⟩ ⟨50,-4⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)))
private theorem c_64 : checkTwoVarTree true (147456) (966656) (16384) (16384) (-360448) (933888) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨132,-16⟩ ⟨-1,-6⟩ 3))) (.splitX2 (.leaf ⟨0,2⟩ ⟨55,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,2⟩ ⟨55,0⟩ ⟨0,0⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨0,4⟩ ⟨176,-40⟩ ⟨-1,-4⟩ 3) (.leaf ⟨0,2⟩ ⟨146,-18⟩ ⟨-1,-4⟩ 3)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)))
private theorem c_65 : checkTwoVarTree true (180224) (966656) (16384) (16384) (-360448) (933888) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitX2 t_64 t_65
private theorem c_66 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-360448) (933888) (32768) (16384) t_66 = true := combine_splitX2 (by decide) c_64 c_65
private def t_67 : TwoVarTree := .splitY2 t_63 t_66
private theorem c_67 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-360448) (933888) (32768) (16384) t_67 = true := combine_splitY2 (by decide) c_63 c_66
private def t_68 : TwoVarTree := .skip
private theorem c_68 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-360448) (966656) (32768) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitY3 t_67 t_68
private theorem c_69 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-360448) (950272) (32768) (32768) t_69 = true := combine_splitY3 (by decide) c_67 c_68
private def t_70 : TwoVarTree := (.splitY3 (.splitX2 (.splitY2 .skip (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨19,-1⟩ ⟨0,0⟩ 3))))) (.splitY2 .skip (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨128,-16⟩ ⟨-2,-7⟩ 3))) (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨160,0⟩ ⟨-2,-9⟩ 3)) (.leaf ⟨0,0⟩ ⟨80,2⟩ ⟨-1,-4⟩ 4))))) .skip)
private theorem c_70 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-360448) (950272) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨81,6⟩ ⟨0,-4⟩ 3)) (.leaf ⟨0,0⟩ ⟨136,16⟩ ⟨-1,-7⟩ 4)) (.splitX2 (.leaf ⟨0,1⟩ ⟨28,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨31,0⟩ ⟨0,0⟩ 3))) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨164,66⟩ ⟨1,-6⟩ 4) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨34,-1⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨33,-1⟩ ⟨0,0⟩ 4)))))
private theorem c_71 : checkTwoVarTree true (212992) (966656) (16384) (16384) (-360448) (950272) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨19,3⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨39,3⟩ ⟨0,-2⟩ 3)) (.leaf ⟨0,1⟩ ⟨32,0⟩ ⟨0,0⟩ 4)) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨59,5⟩ ⟨0,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6)) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨73,-2⟩ ⟨0,-4⟩ 3)) (.splitX2 (.leaf ⟨0,1⟩ ⟨68,8⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨74,6⟩ ⟨0,-2⟩ 3)))))
private theorem c_72 : checkTwoVarTree true (245760) (966656) (16384) (16384) (-360448) (950272) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitX2 t_71 t_72
private theorem c_73 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-360448) (950272) (32768) (32768) t_73 = true := combine_splitX2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitY2 t_70 t_73
private theorem c_74 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-360448) (950272) (32768) (32768) t_74 = true := combine_splitY2 (by decide) c_70 c_73
private def t_75 : TwoVarTree := .splitX2 t_69 t_74
private theorem c_75 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-360448) (950272) (32768) (32768) t_75 = true := combine_splitX2 (by decide) c_69 c_74
private def t_76 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨55,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨0,1⟩ ⟨29,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,2⟩ ⟨55,0⟩ ⟨0,0⟩ 3)))) (.splitY2 (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨35,-4⟩ ⟨0,0⟩ 3)))) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨55,0⟩ ⟨0,0⟩ 3)) (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨55,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨0,2⟩ ⟨55,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨28,0⟩ ⟨0,0⟩ 3)))))
private theorem c_76 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-294912) (933888) (32768) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,1⟩ ⟨67,-2⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,2⟩ ⟨212,0⟩ ⟨1,-1⟩ 3)) (.splitY2 (.splitX3 (.leaf ⟨0,1⟩ ⟨35,-2⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨140,64⟩ ⟨0,-1⟩ 3)))
private theorem c_77 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-294912) (933888) (32768) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitY2 t_76 t_77
private theorem c_78 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-294912) (933888) (32768) (16384) t_78 = true := combine_splitY2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨-2,4⟩ ⟨176,80⟩ ⟨2,-1⟩ 4))) (.splitY2 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3))))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitX2 .skip (.leaf ⟨0,2⟩ ⟨59,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4)))))
private theorem c_79 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-294912) (966656) (32768) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitY3 t_78 t_79
private theorem c_80 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-294912) (950272) (32768) (32768) t_80 = true := combine_splitY3 (by decide) c_78 c_79
private def t_81 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨19,-2⟩ ⟨0,0⟩ 3)) (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨19,-2⟩ ⟨0,0⟩ 3)))) (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨55,2⟩ ⟨0,0⟩ 4) (.leaf ⟨0,8⟩ ⟨204,-16⟩ ⟨0,-1⟩ 4)) (.leaf ⟨0,1⟩ ⟨32,1⟩ ⟨0,0⟩ 5)))
private theorem c_81 : checkTwoVarTree true (212992) (933888) (16384) (16384) (-294912) (933888) (32768) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,6⟩ ⟨200,0⟩ ⟨-1,-6⟩ 4)) (.splitY2 .skip (.leaf ⟨0,4⟩ ⟨144,-8⟩ ⟨-1,-5⟩ 3))) (.splitX2 (.leaf ⟨-5,11⟩ ⟨176,36⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨18,-1⟩ ⟨0,0⟩ 4))) (.splitX3 (.splitX2 (.leaf ⟨0,4⟩ ⟨200,-8⟩ ⟨-1,-3⟩ 3) (.leaf ⟨0,2⟩ ⟨160,-28⟩ ⟨-2,-3⟩ 3)) (.leaf ⟨0,1⟩ ⟨34,-2⟩ ⟨0,0⟩ 3)))
private theorem c_82 : checkTwoVarTree true (245760) (933888) (16384) (16384) (-294912) (933888) (32768) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitX2 t_81 t_82
private theorem c_83 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-294912) (933888) (32768) (16384) t_83 = true := combine_splitX2 (by decide) c_81 c_82
private def t_84 : TwoVarTree := (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨65,-2⟩ ⟨0,-2⟩ 4))))))
private theorem c_84 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-294912) (966656) (32768) (16384) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitY3 t_83 t_84
private theorem c_85 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-294912) (950272) (32768) (32768) t_85 = true := combine_splitY3 (by decide) c_83 c_84
private def t_86 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨-1,4⟩ ⟨200,24⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨32,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,2⟩ ⟨67,-2⟩ ⟨0,0⟩ 4)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨148,48⟩ ⟨1,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3))))
private theorem c_86 : checkTwoVarTree true (212992) (966656) (16384) (16384) (-294912) (950272) (32768) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,4⟩ ⟨184,0⟩ ⟨0,-3⟩ 3)) (.leaf ⟨0,1⟩ ⟨72,4⟩ ⟨0,-2⟩ 6)) (.splitX2 (.leaf ⟨0,1⟩ ⟨33,-1⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨34,-1⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,4⟩ ⟨216,30⟩ ⟨4,-3⟩ 3))))
private theorem c_87 : checkTwoVarTree true (245760) (966656) (16384) (16384) (-294912) (950272) (32768) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitX2 t_86 t_87
private theorem c_88 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-294912) (950272) (32768) (32768) t_88 = true := combine_splitX2 (by decide) c_86 c_87
private def t_89 : TwoVarTree := .splitY2 t_85 t_88
private theorem c_89 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-294912) (950272) (32768) (32768) t_89 = true := combine_splitY2 (by decide) c_85 c_88
private def t_90 : TwoVarTree := .splitX2 t_80 t_89
private theorem c_90 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-294912) (950272) (32768) (32768) t_90 = true := combine_splitX2 (by decide) c_80 c_89
private def t_91 : TwoVarTree := .splitX3 t_75 t_90
private theorem c_91 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-327680) (950272) (65536) (32768) t_91 = true := combine_splitX3 (by decide) c_75 c_90
private def t_92 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨66,-2⟩ ⟨0,-1⟩ 3))) .skip))))))
private theorem c_92 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-327680) (1015808) (65536) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitY3 t_91 t_92
private theorem c_93 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-327680) (983040) (65536) (65536) t_93 = true := combine_splitY3 (by decide) c_91 c_92
private def t_94 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,2⟩ ⟨212,56⟩ ⟨1,-1⟩ 4) (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,4⟩ ⟨208,-40⟩ ⟨0,-1⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6) (.leaf ⟨0,2⟩ ⟨154,6⟩ ⟨3,-3⟩ 4)))
private theorem c_94 : checkTwoVarTree true (147456) (999424) (16384) (16384) (-360448) (950272) (32768) (32768) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,2⟩ ⟨204,52⟩ ⟨1,-2⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨33,0⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨204,72⟩ ⟨1,-2⟩ 3)))
private theorem c_95 : checkTwoVarTree true (180224) (999424) (16384) (16384) (-360448) (950272) (32768) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitX2 t_94 t_95
private theorem c_96 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-360448) (950272) (32768) (32768) t_96 = true := combine_splitX2 (by decide) c_94 c_95
private def t_97 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,2⟩ ⟨212,0⟩ ⟨1,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨0,-1⟩ 3)) (.splitY2 (.leaf ⟨0,1⟩ ⟨65,0⟩ ⟨0,0⟩ 8) (.leaf ⟨0,0⟩ ⟨204,-60⟩ ⟨0,-1⟩ 3)))
private theorem c_97 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-294912) (950272) (32768) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := .splitX3 t_96 t_97
private theorem c_98 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-327680) (950272) (65536) (32768) t_98 = true := combine_splitX3 (by decide) c_96 c_97
private def t_99 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨212,-44⟩ ⟨3,-2⟩ 4)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,4⟩ ⟨208,-22⟩ ⟨5,-5⟩ 5)) .skip) (.leaf ⟨0,0⟩ ⟨52,-13⟩ ⟨1,-1⟩ 4))))
private theorem c_99 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-327680) (1015808) (65536) (32768) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitY3 t_98 t_99
private theorem c_100 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-327680) (983040) (65536) (65536) t_100 = true := combine_splitY3 (by decide) c_98 c_99
private def t_101 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨208,8⟩ ⟨2,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨212,76⟩ ⟨4,-1⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨184,84⟩ ⟨4,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨184,84⟩ ⟨4,-1⟩ 3)))
private theorem c_101 : checkTwoVarTree true (163840) (1032192) (32768) (16384) (-327680) (950272) (65536) (32768) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨176,30⟩ ⟨13,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨13,-7⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨178,-36⟩ ⟨8,-9⟩ 3) (.leaf ⟨0,0⟩ ⟨144,12⟩ ⟨13,-7⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨96,12⟩ ⟨7,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨200,40⟩ ⟨14,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨14,-7⟩ 3))))
private theorem c_102 : checkTwoVarTree true (163840) (1032192) (32768) (16384) (-327680) (1015808) (65536) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitY3 t_101 t_102
private theorem c_103 : checkTwoVarTree true (163840) (1032192) (32768) (16384) (-327680) (983040) (65536) (65536) t_103 = true := combine_splitY3 (by decide) c_101 c_102
private def t_104 : TwoVarTree := .splitY2 t_100 t_103
private theorem c_104 : checkTwoVarTree true (163840) (1015808) (32768) (32768) (-327680) (983040) (65536) (65536) t_104 = true := combine_splitY2 (by decide) c_100 c_103
private def t_105 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨214,68⟩ ⟨2,-5⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨212,84⟩ ⟨3,-8⟩ 4) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨0,0⟩ ⟨214,84⟩ ⟨3,-5⟩ 5)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨204,38⟩ ⟨0,-1⟩ 2) (.leaf ⟨0,1⟩ ⟨67,-3⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨214,56⟩ ⟨3,-7⟩ 4)))
private theorem c_105 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-360448) (950272) (32768) (32768) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,2⟩ ⟨212,72⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨204,-12⟩ ⟨0,-1⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨204,56⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)))
private theorem c_106 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-294912) (950272) (32768) (32768) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitX3 t_105 t_106
private theorem c_107 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-327680) (950272) (65536) (32768) t_107 = true := combine_splitX3 (by decide) c_105 c_106
private def t_108 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨218,-2⟩ ⟨7,-9⟩ 4)) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨202,-12⟩ ⟨7,-9⟩ 3))) (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,2⟩ ⟨208,-20⟩ ⟨1,-2⟩ 3)) .skip) (.leaf ⟨0,0⟩ ⟨204,-52⟩ ⟨4,-5⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨204,-4⟩ ⟨1,-2⟩ 6) (.leaf ⟨0,0⟩ ⟨208,-32⟩ ⟨4,-3⟩ 3))))
private theorem c_108 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-327680) (1015808) (65536) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitY3 t_107 t_108
private theorem c_109 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-327680) (983040) (65536) (65536) t_109 = true := combine_splitY3 (by decide) c_107 c_108
private def t_110 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨208,64⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨216,80⟩ ⟨5,-2⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨204,-44⟩ ⟨6,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨204,-4⟩ ⟨2,-1⟩ 2))) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨152,-52⟩ ⟨7,-9⟩ 5) (.leaf ⟨0,0⟩ ⟨160,-20⟩ ⟨7,-5⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨184,20⟩ ⟨14,-7⟩ 6) (.leaf ⟨0,0⟩ ⟨168,-72⟩ ⟨8,-11⟩ 4))))
private theorem c_110 : checkTwoVarTree true (229376) (1032192) (32768) (16384) (-327680) (983040) (65536) (65536) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := .splitY2 t_109 t_110
private theorem c_111 : checkTwoVarTree true (229376) (1015808) (32768) (32768) (-327680) (983040) (65536) (65536) t_111 = true := combine_splitY2 (by decide) c_109 c_110
private def t_112 : TwoVarTree := .splitX2 t_104 t_111
private theorem c_112 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (-327680) (983040) (65536) (65536) t_112 = true := combine_splitX2 (by decide) c_104 c_111
private def t_113 : TwoVarTree := .splitY2 t_93 t_112
private theorem c_113 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-327680) (983040) (65536) (65536) t_113 = true := combine_splitY2 (by decide) c_93 c_112
private def t_114 : TwoVarTree := .splitX2 t_62 t_113
private theorem c_114 : checkTwoVarTree true (131072) (983040) (131072) (65536) (-327680) (983040) (65536) (65536) t_114 = true := combine_splitX2 (by decide) c_62 c_113
private def t_115 : TwoVarTree := .splitY2 t_29 t_114
private theorem c_115 : checkTwoVarTree true (131072) (917504) (131072) (131072) (-327680) (983040) (65536) (65536) t_115 = true := combine_splitY2 (by decide) c_29 c_114
private def t_116 : TwoVarTree := .splitX3 t_28 t_115
private theorem c_116 : checkTwoVarTree true (131072) (917504) (131072) (131072) (-393216) (983040) (131072) (65536) t_116 = true := combine_splitX3 (by decide) c_28 c_115

def s3_tree_281 : TwoVarTree := t_116
theorem s3_cert_281 : checkTwoVarTree true (131072) (917504) (131072) (131072) (-393216) (983040) (131072) (65536) s3_tree_281 = true := c_116

end DualSmale
