import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨148,-10⟩ ⟨0,0⟩ ⟨1,-1⟩ 7)))) .skip))
private theorem c_0 : checkTwoVarTree true (262144) (655360) (262144) (131072) (917504) (327680) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.leaf ⟨148,-10⟩ ⟨0,0⟩ ⟨1,-1⟩ 4) (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨128,8⟩ ⟨0,-8⟩ ⟨1,-1⟩ 3) (.leaf ⟨51,0⟩ ⟨0,-4⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨64,0⟩ ⟨0,-3⟩ ⟨0,0⟩ 2) (.leaf ⟨140,-18⟩ ⟨0,-10⟩ ⟨1,-1⟩ 3)) (.splitX2 (.leaf ⟨144,0⟩ ⟨1,-14⟩ ⟨0,0⟩ 3) (.leaf ⟨58,0⟩ ⟨1,-7⟩ ⟨0,0⟩ 5)))))
private theorem c_1 : checkTwoVarTree true (131072) (917504) (131072) (131072) (851968) (294912) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leafQ3 2) .skip))))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) .skip) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip))))))
private theorem c_2 : checkTwoVarTree true (131072) (851968) (131072) (65536) (851968) (360448) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_3 : checkTwoVarTree true (65536) (983040) (65536) (65536) (819200) (360448) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨47,8⟩ ⟨0,-4⟩ ⟨0,0⟩ 4) (.leaf ⟨140,0⟩ ⟨-1,-14⟩ ⟨0,0⟩ 5)))
private theorem c_4 : checkTwoVarTree true (65536) (983040) (65536) (65536) (884736) (344064) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_5 : checkTwoVarTree true (65536) (983040) (65536) (65536) (884736) (376832) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY3 t_4 t_5
private theorem c_6 : checkTwoVarTree true (65536) (983040) (65536) (65536) (884736) (360448) (32768) (32768) t_6 = true := combine_splitY3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitX3 t_3 t_6
private theorem c_7 : checkTwoVarTree true (65536) (983040) (65536) (65536) (851968) (360448) (65536) (32768) t_7 = true := combine_splitX3 (by decide) c_3 c_6
private def t_8 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_8 : checkTwoVarTree true (196608) (983040) (65536) (65536) (819200) (360448) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,-13⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨1,-13⟩ ⟨0,0⟩ 4)))
private theorem c_9 : checkTwoVarTree true (196608) (983040) (65536) (65536) (884736) (344064) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leaf ⟨118,0⟩ ⟨1,-14⟩ ⟨0,0⟩ 3) (.leafQ3 3))) (.splitX2 (.splitX3 (.leafQ3 6) (.leafQ3 2)) (.splitX3 (.leaf ⟨138,0⟩ ⟨2,-27⟩ ⟨39,-22⟩ 4) (.leafQ3 3))))
private theorem c_10 : checkTwoVarTree true (196608) (983040) (65536) (65536) (884736) (376832) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (196608) (983040) (65536) (65536) (884736) (360448) (32768) (32768) t_11 = true := combine_splitY3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitX3 t_8 t_11
private theorem c_12 : checkTwoVarTree true (196608) (983040) (65536) (65536) (851968) (360448) (65536) (32768) t_12 = true := combine_splitX3 (by decide) c_8 c_11
private def t_13 : TwoVarTree := .splitX2 t_7 t_12
private theorem c_13 : checkTwoVarTree true (131072) (983040) (131072) (65536) (851968) (360448) (65536) (32768) t_13 = true := combine_splitX2 (by decide) c_7 c_12
private def t_14 : TwoVarTree := .splitY2 t_2 t_13
private theorem c_14 : checkTwoVarTree true (131072) (917504) (131072) (131072) (851968) (360448) (65536) (32768) t_14 = true := combine_splitY2 (by decide) c_2 c_13
private def t_15 : TwoVarTree := .splitY3 t_1 t_14
private theorem c_15 : checkTwoVarTree true (131072) (917504) (131072) (131072) (851968) (327680) (65536) (65536) t_15 = true := combine_splitY3 (by decide) c_1 c_14
private def t_16 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) .skip))
private theorem c_16 : checkTwoVarTree true (131072) (851968) (131072) (65536) (983040) (294912) (65536) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨14,-5⟩ 5)) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 1) .skip) (.splitX3 (.leafQ3 2) .skip)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 1)) (.splitX3 (.leafQ3 2) (.leafQ3 1)))))
private theorem c_17 : checkTwoVarTree true (65536) (983040) (65536) (65536) (950272) (294912) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY3 .skip (.leaf ⟨38,0⟩ ⟨0,0⟩ ⟨138,-39⟩ 4))
private theorem c_18 : checkTwoVarTree true (65536) (983040) (65536) (65536) (1015808) (294912) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX3 t_17 t_18
private theorem c_19 : checkTwoVarTree true (65536) (983040) (65536) (65536) (983040) (294912) (65536) (32768) t_19 = true := combine_splitX3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_20 : checkTwoVarTree true (196608) (983040) (65536) (65536) (950272) (278528) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_21 : checkTwoVarTree true (196608) (983040) (65536) (65536) (950272) (311296) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY3 t_20 t_21
private theorem c_22 : checkTwoVarTree true (196608) (983040) (65536) (65536) (950272) (294912) (32768) (32768) t_22 = true := combine_splitY3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitY3 .skip (.splitY2 .skip (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨61,-19⟩ 5)))
private theorem c_23 : checkTwoVarTree true (196608) (983040) (65536) (65536) (1015808) (294912) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX3 t_22 t_23
private theorem c_24 : checkTwoVarTree true (196608) (983040) (65536) (65536) (983040) (294912) (65536) (32768) t_24 = true := combine_splitX3 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitX2 t_19 t_24
private theorem c_25 : checkTwoVarTree true (131072) (983040) (131072) (65536) (983040) (294912) (65536) (32768) t_25 = true := combine_splitX2 (by decide) c_19 c_24
private def t_26 : TwoVarTree := .splitY2 t_16 t_25
private theorem c_26 : checkTwoVarTree true (131072) (917504) (131072) (131072) (983040) (294912) (65536) (32768) t_26 = true := combine_splitY2 (by decide) c_16 c_25
private def t_27 : TwoVarTree := .skip
private theorem c_27 : checkTwoVarTree true (131072) (851968) (131072) (65536) (983040) (360448) (65536) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 4) (.splitX3 (.leafQ3 2) .skip)) (.splitX2 (.splitX3 (.leafQ3 1) (.leafQ3 1)) (.splitX3 (.leafQ3 2) (.leafQ3 1))))
private theorem c_28 : checkTwoVarTree true (65536) (983040) (65536) (65536) (950272) (344064) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 1) .skip)) (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) (.leafQ3 1))))
private theorem c_29 : checkTwoVarTree true (65536) (983040) (65536) (65536) (950272) (376832) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY3 t_28 t_29
private theorem c_30 : checkTwoVarTree true (65536) (983040) (65536) (65536) (950272) (360448) (32768) (32768) t_30 = true := combine_splitY3 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitY3 (.leaf ⟨15,5⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨6,3⟩ ⟨0,0⟩ ⟨192,4⟩ 3))
private theorem c_31 : checkTwoVarTree true (65536) (983040) (65536) (65536) (1015808) (360448) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX3 t_30 t_31
private theorem c_32 : checkTwoVarTree true (65536) (983040) (65536) (65536) (983040) (360448) (65536) (32768) t_32 = true := combine_splitX3 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_33 : checkTwoVarTree true (196608) (983040) (65536) (65536) (950272) (344064) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 1)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_34 : checkTwoVarTree true (196608) (983040) (65536) (65536) (950272) (376832) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitY3 t_33 t_34
private theorem c_35 : checkTwoVarTree true (196608) (983040) (65536) (65536) (950272) (360448) (32768) (32768) t_35 = true := combine_splitY3 (by decide) c_33 c_34
private def t_36 : TwoVarTree := (.splitY3 (.splitY2 .skip (.leaf ⟨38,0⟩ ⟨0,0⟩ ⟨191,-62⟩ 5)) (.splitY2 .skip (.leaf ⟨6,3⟩ ⟨0,0⟩ ⟨192,4⟩ 4)))
private theorem c_36 : checkTwoVarTree true (196608) (983040) (65536) (65536) (1015808) (360448) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX3 t_35 t_36
private theorem c_37 : checkTwoVarTree true (196608) (983040) (65536) (65536) (983040) (360448) (65536) (32768) t_37 = true := combine_splitX3 (by decide) c_35 c_36
private def t_38 : TwoVarTree := .splitX2 t_32 t_37
private theorem c_38 : checkTwoVarTree true (131072) (983040) (131072) (65536) (983040) (360448) (65536) (32768) t_38 = true := combine_splitX2 (by decide) c_32 c_37
private def t_39 : TwoVarTree := .splitY2 t_27 t_38
private theorem c_39 : checkTwoVarTree true (131072) (917504) (131072) (131072) (983040) (360448) (65536) (32768) t_39 = true := combine_splitY2 (by decide) c_27 c_38
private def t_40 : TwoVarTree := .splitY3 t_26 t_39
private theorem c_40 : checkTwoVarTree true (131072) (917504) (131072) (131072) (983040) (327680) (65536) (65536) t_40 = true := combine_splitY3 (by decide) c_26 c_39
private def t_41 : TwoVarTree := .splitX3 t_15 t_40
private theorem c_41 : checkTwoVarTree true (131072) (917504) (131072) (131072) (917504) (327680) (131072) (65536) t_41 = true := combine_splitX3 (by decide) c_15 c_40
private def t_42 : TwoVarTree := (.splitX2 (.leaf ⟨208,-16⟩ ⟨0,0⟩ ⟨1,-1⟩ 2) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_42 : checkTwoVarTree true (393216) (851968) (131072) (65536) (851968) (294912) (65536) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨140,0⟩ ⟨3,-14⟩ ⟨0,0⟩ 3) (.leaf ⟨51,0⟩ ⟨2,-7⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨82,-2⟩ ⟨2,-13⟩ ⟨0,0⟩ 4) (.leaf ⟨128,-8⟩ ⟨5,-27⟩ ⟨0,0⟩ 5))) (.splitY2 (.splitX2 (.leaf ⟨144,-16⟩ ⟨8,-23⟩ ⟨0,0⟩ 3) (.leaf ⟨64,0⟩ ⟨5,-13⟩ ⟨0,0⟩ 2)) .skip))
private theorem c_43 : checkTwoVarTree true (393216) (983040) (131072) (65536) (851968) (294912) (65536) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitY2 t_42 t_43
private theorem c_44 : checkTwoVarTree true (393216) (917504) (131072) (131072) (851968) (294912) (65536) (32768) t_44 = true := combine_splitY2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨46,0⟩ ⟨0,0⟩ ⟨14,-7⟩ 3) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leafQ3 6)) (.splitX3 (.leaf ⟨48,0⟩ ⟨2,-7⟩ ⟨0,0⟩ 4) (.leaf ⟨54,-2⟩ ⟨2,-7⟩ ⟨15,-8⟩ 5))))))
private theorem c_45 : checkTwoVarTree true (327680) (851968) (65536) (65536) (851968) (360448) (65536) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨2,-1⟩ 3) (.splitX2 (.splitX3 (.leaf ⟨168,0⟩ ⟨11,-28⟩ ⟨0,0⟩ 2) (.leaf ⟨136,-4⟩ ⟨5,-13⟩ ⟨29,-14⟩ 2)) (.splitX3 (.leaf ⟨112,-4⟩ ⟨6,-13⟩ ⟨0,0⟩ 1) (.leaf ⟨72,-8⟩ ⟨5,-13⟩ ⟨0,0⟩ 2))))))
private theorem c_46 : checkTwoVarTree true (458752) (851968) (65536) (65536) (851968) (360448) (65536) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX2 t_45 t_46
private theorem c_47 : checkTwoVarTree true (393216) (851968) (131072) (65536) (851968) (360448) (65536) (32768) t_47 = true := combine_splitX2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := (.splitY2 (.leaf ⟨64,0⟩ ⟨2,-7⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨4,-27⟩ ⟨0,0⟩ 4))
private theorem c_48 : checkTwoVarTree true (327680) (983040) (65536) (65536) (819200) (360448) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨3,-14⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨4,-13⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitX3 (.leaf ⟨72,0⟩ ⟨2,-13⟩ ⟨0,0⟩ 2) (.leaf ⟨72,4⟩ ⟨2,-13⟩ ⟨0,0⟩ 4)) (.leaf ⟨64,0⟩ ⟨3,-13⟩ ⟨0,0⟩ 3)))
private theorem c_49 : checkTwoVarTree true (327680) (983040) (65536) (65536) (884736) (344064) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨90,0⟩ ⟨3,-14⟩ ⟨0,0⟩ 5) (.leaf ⟨110,49⟩ ⟨11,-12⟩ ⟨110,0⟩ 3)) (.splitX3 (.leaf ⟨128,4⟩ ⟨7,-28⟩ ⟨14,-6⟩ 4) (.leaf ⟨118,49⟩ ⟨0,0⟩ ⟨128,0⟩ 3)))
private theorem c_50 : checkTwoVarTree true (327680) (950272) (65536) (32768) (884736) (376832) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨108,2⟩ ⟨4,-27⟩ ⟨0,0⟩ 6) (.splitY3 (.leafQ3 3) (.leafQ3 2))) (.splitX3 (.leaf ⟨144,8⟩ ⟨11,-47⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨44,-8⟩ ⟨2,-13⟩ ⟨26,-17⟩ 3) (.leaf ⟨86,41⟩ ⟨22,-23⟩ ⟨96,0⟩ 4))))
private theorem c_51 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (884736) (376832) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitY2 t_50 t_51
private theorem c_52 : checkTwoVarTree true (327680) (983040) (65536) (65536) (884736) (376832) (32768) (16384) t_52 = true := combine_splitY2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := .splitY3 t_49 t_52
private theorem c_53 : checkTwoVarTree true (327680) (983040) (65536) (65536) (884736) (360448) (32768) (32768) t_53 = true := combine_splitY3 (by decide) c_49 c_52
private def t_54 : TwoVarTree := .splitX3 t_48 t_53
private theorem c_54 : checkTwoVarTree true (327680) (983040) (65536) (65536) (851968) (360448) (65536) (32768) t_54 = true := combine_splitX3 (by decide) c_48 c_53
private def t_55 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨96,-16⟩ ⟨8,-27⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨128,0⟩ ⟨9,-27⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨88,8⟩ ⟨9,-26⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨7,-26⟩ ⟨0,0⟩ 5)))) (.splitX3 (.leaf ⟨81,157⟩ ⟨112,0⟩ ⟨0,0⟩ 4) (.splitY2 (.splitX2 (.leaf ⟨42,-4⟩ ⟨4,-13⟩ ⟨0,0⟩ 3) (.leaf ⟨100,-8⟩ ⟨16,-37⟩ ⟨0,0⟩ 3)) .skip))) .skip)
private theorem c_55 : checkTwoVarTree true (458752) (983040) (65536) (65536) (851968) (360448) (65536) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitX2 t_54 t_55
private theorem c_56 : checkTwoVarTree true (393216) (983040) (131072) (65536) (851968) (360448) (65536) (32768) t_56 = true := combine_splitX2 (by decide) c_54 c_55
private def t_57 : TwoVarTree := .splitY2 t_47 t_56
private theorem c_57 : checkTwoVarTree true (393216) (917504) (131072) (131072) (851968) (360448) (65536) (32768) t_57 = true := combine_splitY2 (by decide) c_47 c_56
private def t_58 : TwoVarTree := .splitY3 t_44 t_57
private theorem c_58 : checkTwoVarTree true (393216) (917504) (131072) (131072) (851968) (327680) (65536) (65536) t_58 = true := combine_splitY3 (by decide) c_44 c_57
private def t_59 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 .skip (.leaf ⟨90,0⟩ ⟨0,0⟩ ⟨14,-5⟩ 8))) .skip) (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨200,-8⟩ ⟨0,0⟩ ⟨6,-3⟩ 3) (.leaf ⟨184,0⟩ ⟨8,-13⟩ ⟨0,0⟩ 4)))) (.splitY3 .skip (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leafQ3 7) .skip))))))
private theorem c_59 : checkTwoVarTree true (393216) (851968) (131072) (65536) (983040) (294912) (65536) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitY2 (.leaf ⟨144,0⟩ ⟨0,0⟩ ⟨15,-5⟩ 3) (.splitX2 (.splitX3 (.leaf ⟨27,-5⟩ ⟨0,-2⟩ ⟨0,0⟩ 1) (.leafQ3 2)) (.leaf ⟨104,4⟩ ⟨3,-13⟩ ⟨0,0⟩ 5)))
private theorem c_60 : checkTwoVarTree true (327680) (983040) (65536) (65536) (950272) (278528) (32768) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 2)) (.splitX3 (.leaf ⟨70,0⟩ ⟨2,-7⟩ ⟨0,0⟩ 2) (.leafQ3 3))) (.splitX2 (.splitX3 (.leaf ⟨106,0⟩ ⟨2,-13⟩ ⟨0,0⟩ 3) (.leafQ3 2)) (.splitX3 (.leaf ⟨80,6⟩ ⟨3,-13⟩ ⟨0,0⟩ 3) (.leafQ3 4))))
private theorem c_61 : checkTwoVarTree true (327680) (983040) (65536) (65536) (950272) (311296) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitY3 t_60 t_61
private theorem c_62 : checkTwoVarTree true (327680) (983040) (65536) (65536) (950272) (294912) (32768) (32768) t_62 = true := combine_splitY3 (by decide) c_60 c_61
private def t_63 : TwoVarTree := (.splitY3 .skip (.splitY2 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨61,-19⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨121,-41⟩ 8)))
private theorem c_63 : checkTwoVarTree true (327680) (983040) (65536) (65536) (1015808) (294912) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitX3 t_62 t_63
private theorem c_64 : checkTwoVarTree true (327680) (983040) (65536) (65536) (983040) (294912) (65536) (32768) t_64 = true := combine_splitX3 (by decide) c_62 c_63
private def t_65 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨7,-13⟩ ⟨0,0⟩ 2)) .skip) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨128,-8⟩ ⟨5,-13⟩ ⟨0,0⟩ 1) (.leaf ⟨128,-8⟩ ⟨5,-13⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨128,0⟩ ⟨11,-26⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨14,-5⟩ 3))) .skip)) (.splitY3 .skip (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) .skip) (.splitX3 (.leaf ⟨128,0⟩ ⟨7,-13⟩ ⟨0,0⟩ 3) .skip)) .skip)))
private theorem c_65 : checkTwoVarTree true (458752) (983040) (65536) (65536) (983040) (294912) (65536) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitX2 t_64 t_65
private theorem c_66 : checkTwoVarTree true (393216) (983040) (131072) (65536) (983040) (294912) (65536) (32768) t_66 = true := combine_splitX2 (by decide) c_64 c_65
private def t_67 : TwoVarTree := .splitY2 t_59 t_66
private theorem c_67 : checkTwoVarTree true (393216) (917504) (131072) (131072) (983040) (294912) (65536) (32768) t_67 = true := combine_splitY2 (by decide) c_59 c_66
private def t_68 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leaf ⟨32,-2⟩ ⟨0,0⟩ ⟨7,-3⟩ 2) .skip))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leafQ3 3) .skip)))) .skip)
private theorem c_68 : checkTwoVarTree true (327680) (851968) (65536) (65536) (983040) (360448) (65536) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitY2 (.splitX2 .skip (.leaf ⟨200,-4⟩ ⟨0,0⟩ ⟨6,-3⟩ 5)) (.splitX2 (.splitX3 (.leaf ⟨144,-4⟩ ⟨5,-13⟩ ⟨0,0⟩ 2) (.leafQ3 4)) (.splitX3 (.leaf ⟨184,-16⟩ ⟨4,-7⟩ ⟨0,0⟩ 2) (.leaf ⟨136,0⟩ ⟨0,0⟩ ⟨13,-5⟩ 5))))
private theorem c_69 : checkTwoVarTree true (458752) (851968) (65536) (65536) (950272) (344064) (32768) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨200,0⟩ ⟨0,0⟩ ⟨13,-6⟩ 2) .skip)) (.splitX2 (.splitX3 (.leaf ⟨110,-8⟩ ⟨0,0⟩ ⟨47,-23⟩ 3) (.leafQ3 3)) (.splitX3 (.leaf ⟨144,-4⟩ ⟨0,0⟩ ⟨47,-23⟩ 4) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨23,-10⟩ 5))))
private theorem c_70 : checkTwoVarTree true (458752) (851968) (65536) (65536) (950272) (376832) (32768) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitY3 t_69 t_70
private theorem c_71 : checkTwoVarTree true (458752) (851968) (65536) (65536) (950272) (360448) (32768) (32768) t_71 = true := combine_splitY3 (by decide) c_69 c_70
private def t_72 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leafQ3 3) .skip))) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨14,5⟩ ⟨0,0⟩ ⟨128,0⟩ 4))))
private theorem c_72 : checkTwoVarTree true (458752) (851968) (65536) (65536) (1015808) (360448) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitX3 t_71 t_72
private theorem c_73 : checkTwoVarTree true (458752) (851968) (65536) (65536) (983040) (360448) (65536) (32768) t_73 = true := combine_splitX3 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitX2 t_68 t_73
private theorem c_74 : checkTwoVarTree true (393216) (851968) (131072) (65536) (983040) (360448) (65536) (32768) t_74 = true := combine_splitX2 (by decide) c_68 c_73
private def t_75 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leaf ⟨36,15⟩ ⟨0,0⟩ ⟨24,1⟩ 2) (.leafQ3 3))) (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 2)) (.splitX3 (.leaf ⟨105,39⟩ ⟨14,-18⟩ ⟨90,0⟩ 5) (.leafQ3 3))))
private theorem c_75 : checkTwoVarTree true (327680) (983040) (65536) (65536) (950272) (344064) (32768) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leaf ⟨105,46⟩ ⟨0,0⟩ ⟨126,0⟩ 6) (.leafQ3 2)))
private theorem c_76 : checkTwoVarTree true (327680) (950272) (65536) (32768) (950272) (376832) (32768) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 2)))
private theorem c_77 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (950272) (376832) (32768) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitY2 t_76 t_77
private theorem c_78 : checkTwoVarTree true (327680) (983040) (65536) (65536) (950272) (376832) (32768) (16384) t_78 = true := combine_splitY2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitY3 t_75 t_78
private theorem c_79 : checkTwoVarTree true (327680) (983040) (65536) (65536) (950272) (360448) (32768) (32768) t_79 = true := combine_splitY3 (by decide) c_75 c_78
private def t_80 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨30,-11⟩ 3) (.splitX2 (.leaf ⟨11,5⟩ ⟨0,0⟩ ⟨176,4⟩ 4) (.splitX3 (.leafQ3 2) .skip))) (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨119,-47⟩ 3) (.splitX2 (.leaf ⟨6,3⟩ ⟨0,0⟩ ⟨192,4⟩ 3) (.leaf ⟨6,3⟩ ⟨0,0⟩ ⟨192,4⟩ 3))))
private theorem c_80 : checkTwoVarTree true (327680) (983040) (65536) (65536) (1015808) (360448) (32768) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitX3 t_79 t_80
private theorem c_81 : checkTwoVarTree true (327680) (983040) (65536) (65536) (983040) (360448) (65536) (32768) t_81 = true := combine_splitX3 (by decide) c_79 c_80
private def t_82 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨172,-26⟩ ⟨7,-30⟩ ⟨25,-15⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨80,-33⟩ 6)) (.splitX3 (.leaf ⟨128,0⟩ ⟨9,-25⟩ ⟨0,0⟩ 2) (.splitY3 (.leafQ3 4) (.leafQ3 3)))) .skip)
private theorem c_82 : checkTwoVarTree true (458752) (983040) (65536) (65536) (950272) (344064) (32768) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4)) (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨79,-38⟩ 3) (.leaf ⟨118,49⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.leaf ⟨119,46⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) .skip)
private theorem c_83 : checkTwoVarTree true (458752) (983040) (65536) (65536) (950272) (376832) (32768) (16384) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitY3 t_82 t_83
private theorem c_84 : checkTwoVarTree true (458752) (983040) (65536) (65536) (950272) (360448) (32768) (32768) t_84 = true := combine_splitY3 (by decide) c_82 c_83
private def t_85 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 5) .skip)) .skip) (.splitY2 (.splitX2 (.leaf ⟨6,3⟩ ⟨0,0⟩ ⟨192,4⟩ 4) (.splitX3 (.leafQ3 3) .skip)) .skip))
private theorem c_85 : checkTwoVarTree true (458752) (983040) (65536) (65536) (1015808) (360448) (32768) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitX3 t_84 t_85
private theorem c_86 : checkTwoVarTree true (458752) (983040) (65536) (65536) (983040) (360448) (65536) (32768) t_86 = true := combine_splitX3 (by decide) c_84 c_85
private def t_87 : TwoVarTree := .splitX2 t_81 t_86
private theorem c_87 : checkTwoVarTree true (393216) (983040) (131072) (65536) (983040) (360448) (65536) (32768) t_87 = true := combine_splitX2 (by decide) c_81 c_86
private def t_88 : TwoVarTree := .splitY2 t_74 t_87
private theorem c_88 : checkTwoVarTree true (393216) (917504) (131072) (131072) (983040) (360448) (65536) (32768) t_88 = true := combine_splitY2 (by decide) c_74 c_87
private def t_89 : TwoVarTree := .splitY3 t_67 t_88
private theorem c_89 : checkTwoVarTree true (393216) (917504) (131072) (131072) (983040) (327680) (65536) (65536) t_89 = true := combine_splitY3 (by decide) c_67 c_88
private def t_90 : TwoVarTree := .splitX3 t_58 t_89
private theorem c_90 : checkTwoVarTree true (393216) (917504) (131072) (131072) (917504) (327680) (131072) (65536) t_90 = true := combine_splitX3 (by decide) c_58 c_89
private def t_91 : TwoVarTree := .splitX2 t_41 t_90
private theorem c_91 : checkTwoVarTree true (262144) (917504) (262144) (131072) (917504) (327680) (131072) (65536) t_91 = true := combine_splitX2 (by decide) c_41 c_90
private def t_92 : TwoVarTree := .splitY2 t_0 t_91
private theorem c_92 : checkTwoVarTree true (262144) (786432) (262144) (262144) (917504) (327680) (131072) (65536) t_92 = true := combine_splitY2 (by decide) c_0 c_91

def s3_tree_317 : TwoVarTree := t_92
theorem s3_cert_317 : checkTwoVarTree true (262144) (786432) (262144) (262144) (917504) (327680) (131072) (65536) s3_tree_317 = true := c_92

end DualSmale
