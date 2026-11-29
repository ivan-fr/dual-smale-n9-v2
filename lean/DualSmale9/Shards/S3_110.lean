import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (-262144) (655360) (262144) (131072) (-393216) (983040) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.splitY3 (.leafQ3 2) (.leafQ3 2))) (.splitX3 .skip (.splitY3 (.splitY2 .skip (.leafQ3 3)) .skip)))
private theorem c_1 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-458752) (950272) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) .skip) (.splitY3 (.leafQ3 4) (.leafQ3 3))) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) .skip) (.splitY3 (.leafQ3 4) (.leafQ3 3))))
private theorem c_2 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (-458752) (950272) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (-458752) (950272) (65536) (32768) t_3 = true := combine_splitY2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .skip
private theorem c_4 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (-458752) (1015808) (65536) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (-458752) (983040) (65536) (65536) t_5 = true := combine_splitY3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY3 (.leafQ3 4) (.leafQ3 3))) (.splitX3 (.splitY3 (.leafQ3 8) .skip) (.splitY3 (.leafQ3 7) (.leafQ3 4))))
private theorem c_6 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-327680) (950272) (65536) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) .skip) (.leafQ3 4)) (.splitY2 (.splitY3 (.leafQ3 3) (.leafQ3 2)) .skip))
private theorem c_7 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (-327680) (950272) (65536) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 4)) (.splitY3 (.splitY2 (.leafQ3 3) (.splitX2 (.leaf ⟨-2,0⟩ ⟨200,8⟩ ⟨3,1⟩ 2) (.leaf ⟨-2,0⟩ ⟨200,0⟩ ⟨1,0⟩ 3))) (.splitY2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_8 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (-327680) (950272) (65536) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (-327680) (950272) (65536) (32768) t_9 = true := combine_splitX2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitY2 t_6 t_9
private theorem c_10 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (-327680) (950272) (65536) (32768) t_10 = true := combine_splitY2 (by decide) c_6 c_9
private def t_11 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.splitY3 (.leafQ3 2) .skip)) .skip) (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) .skip) (.splitY3 (.leafQ3 3) .skip)) (.splitX3 (.splitY3 (.leafQ3 3) .skip) (.splitY3 (.leafQ3 3) .skip))))
private theorem c_11 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (-327680) (1015808) (65536) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY3 t_10 t_11
private theorem c_12 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (-327680) (983040) (65536) (65536) t_12 = true := combine_splitY3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitX3 t_5 t_12
private theorem c_13 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (-393216) (983040) (131072) (65536) t_13 = true := combine_splitX3 (by decide) c_5 c_12
private def t_14 : TwoVarTree := .skip
private theorem c_14 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (-458752) (950272) (65536) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitY2 (.splitX3 .skip (.splitY3 (.splitX2 (.leafQ3 2) (.leafQ3 5)) .skip)) (.splitX2 (.leaf ⟨0,0⟩ ⟨44,0⟩ ⟨29,-9⟩ 4) (.leaf ⟨0,0⟩ ⟨84,0⟩ ⟨30,-11⟩ 4))))) .skip)
private theorem c_15 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-491520) (950272) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 .skip (.leafQ3 3))) (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 4) (.leafQ3 2)))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.splitX3 (.leafQ3 3) (.leafQ3 2)))))
private theorem c_16 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-425984) (950272) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX3 t_15 t_16
private theorem c_17 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-458752) (950272) (65536) (32768) t_17 = true := combine_splitX3 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .skip
private theorem c_18 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-458752) (950272) (65536) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨4,-3⟩ 5) (.leafQ3 4)) (.splitY2 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨208,4⟩ ⟨2,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨204,16⟩ ⟨2,-1⟩ 3))) .skip))
private theorem c_19 : checkTwoVarTree true (-98304) (999424) (32768) (16384) (-458752) (950272) (65536) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨38,0⟩ ⟨7,-3⟩ 4) .skip) (.splitY2 (.leaf ⟨0,0⟩ ⟨60,0⟩ ⟨7,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨38,0⟩ ⟨7,-3⟩ 3))) (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨32,0⟩ ⟨3,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨104,2⟩ ⟨54,-17⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨14,-5⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))))
private theorem c_20 : checkTwoVarTree true (-98304) (1032192) (32768) (16384) (-458752) (950272) (65536) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitY2 t_19 t_20
private theorem c_21 : checkTwoVarTree true (-98304) (1015808) (32768) (32768) (-458752) (950272) (65536) (32768) t_21 = true := combine_splitY2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨204,28⟩ ⟨1,-1⟩ 4)) .skip) (.leaf ⟨0,0⟩ ⟨208,0⟩ ⟨3,-2⟩ 6)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,2⟩ ⟨208,-8⟩ ⟨1,-2⟩ 5)) .skip) (.splitY3 (.leaf ⟨0,0⟩ ⟨208,-48⟩ ⟨3,-3⟩ 5) .skip))))
private theorem c_22 : checkTwoVarTree true (-32768) (999424) (32768) (16384) (-458752) (950272) (65536) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨152,12⟩ ⟨13,-6⟩ 4) (.leaf ⟨0,0⟩ ⟨56,0⟩ ⟨7,-3⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨101,-16⟩ ⟨4,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨152,0⟩ ⟨13,-7⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨150,24⟩ ⟨5,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨7,-3⟩ 3))))
private theorem c_23 : checkTwoVarTree true (-32768) (1032192) (32768) (16384) (-458752) (950272) (65536) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (-32768) (1015808) (32768) (32768) (-458752) (950272) (65536) (32768) t_24 = true := combine_splitY2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitX2 t_21 t_24
private theorem c_25 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (-458752) (950272) (65536) (32768) t_25 = true := combine_splitX2 (by decide) c_21 c_24
private def t_26 : TwoVarTree := .splitY2 t_18 t_25
private theorem c_26 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-458752) (950272) (65536) (32768) t_26 = true := combine_splitY2 (by decide) c_18 c_25
private def t_27 : TwoVarTree := .splitX2 t_17 t_26
private theorem c_27 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (-458752) (950272) (65536) (32768) t_27 = true := combine_splitX2 (by decide) c_17 c_26
private def t_28 : TwoVarTree := .splitY2 t_14 t_27
private theorem c_28 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-458752) (950272) (65536) (32768) t_28 = true := combine_splitY2 (by decide) c_14 c_27
private def t_29 : TwoVarTree := .skip
private theorem c_29 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-458752) (1015808) (65536) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY3 t_28 t_29
private theorem c_30 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-458752) (983040) (65536) (65536) t_30 = true := combine_splitY3 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitX2 (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) .skip)) .skip)) .skip)
private theorem c_31 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (-327680) (950272) (65536) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.leafQ3 2) (.leafQ3 4))) (.splitY2 (.splitX2 (.leafQ3 2) .skip) (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_32 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-360448) (950272) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.leafQ3 6) (.leafQ3 3)))
private theorem c_33 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-294912) (950272) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX3 t_32 t_33
private theorem c_34 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-327680) (950272) (65536) (32768) t_34 = true := combine_splitX3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 6))) .skip) (.splitY3 (.leafQ3 4) (.leafQ3 3))) (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨2,-1⟩ 4) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)))) .skip)))
private theorem c_35 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-360448) (933888) (32768) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨13,-4⟩ 5) (.leaf ⟨0,0⟩ ⟨192,-24⟩ ⟨7,-4⟩ 2)) (.leafQ3 7)) (.leafQ3 4))
private theorem c_36 : checkTwoVarTree true (-98304) (1015808) (32768) (32768) (-360448) (933888) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨5,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6)) (.splitY2 (.leaf ⟨0,0⟩ ⟨212,-4⟩ ⟨3,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨192,-28⟩ ⟨6,-3⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨7,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨192,-4⟩ ⟨6,-3⟩ 2)))
private theorem c_37 : checkTwoVarTree true (-32768) (1015808) (32768) (32768) (-360448) (933888) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (-360448) (933888) (32768) (16384) t_38 = true := combine_splitX2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitY2 t_35 t_38
private theorem c_39 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-360448) (933888) (32768) (16384) t_39 = true := combine_splitY2 (by decide) c_35 c_38
private def t_40 : TwoVarTree := .skip
private theorem c_40 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-360448) (966656) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 3))
private theorem c_41 : checkTwoVarTree true (-98304) (1015808) (32768) (32768) (-360448) (966656) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨5,-3⟩ 5) .skip) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨208,4⟩ ⟨2,-1⟩ 3))) (.splitY3 (.splitX2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨204,-16⟩ ⟨2,-1⟩ 3)) .skip)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 4)))
private theorem c_42 : checkTwoVarTree true (-32768) (1015808) (32768) (32768) (-360448) (966656) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX2 t_41 t_42
private theorem c_43 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (-360448) (966656) (32768) (16384) t_43 = true := combine_splitX2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .splitY2 t_40 t_43
private theorem c_44 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-360448) (966656) (32768) (16384) t_44 = true := combine_splitY2 (by decide) c_40 c_43
private def t_45 : TwoVarTree := .splitY3 t_39 t_44
private theorem c_45 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-360448) (950272) (32768) (32768) t_45 = true := combine_splitY3 (by decide) c_39 c_44
private def t_46 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨2,-1⟩ 3))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.splitX3 .skip (.leafQ3 3))))) (.splitY3 (.splitY2 .skip (.leafQ3 5)) (.splitY2 .skip (.leafQ3 4)))))
private theorem c_46 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-294912) (933888) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨11,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨13,-4⟩ 5)) (.leaf ⟨0,0⟩ ⟨192,-24⟩ ⟨7,-4⟩ 2)) (.splitY3 (.leafQ3 4) (.leafQ3 3))))
private theorem c_47 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (-294912) (933888) (32768) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitY2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-294912) (933888) (32768) (16384) t_48 = true := combine_splitY2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 .skip (.leafQ3 2)) .skip) (.splitX2 (.leafQ3 5) (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 6)) (.leafQ3 5)) (.splitY2 (.leafQ3 7) (.leafQ3 4))) (.leafQ3 4))))
private theorem c_49 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-294912) (966656) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY3 t_48 t_49
private theorem c_50 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-294912) (950272) (32768) (32768) t_50 = true := combine_splitY3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitX3 t_45 t_50
private theorem c_51 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-327680) (950272) (65536) (32768) t_51 = true := combine_splitX3 (by decide) c_45 c_50
private def t_52 : TwoVarTree := .splitX2 t_34 t_51
private theorem c_52 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (-327680) (950272) (65536) (32768) t_52 = true := combine_splitX2 (by decide) c_34 c_51
private def t_53 : TwoVarTree := .splitY2 t_31 t_52
private theorem c_53 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-327680) (950272) (65536) (32768) t_53 = true := combine_splitY2 (by decide) c_31 c_52
private def t_54 : TwoVarTree := .skip
private theorem c_54 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (-327680) (1015808) (65536) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 5)) .skip) (.splitY3 (.splitY2 (.leafQ3 4) (.leafQ3 3)) .skip))
private theorem c_55 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-327680) (1015808) (65536) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 2)) (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨39,14⟩ ⟨24,0⟩ 6) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨29,-10⟩ 5))))) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 3) (.splitX3 (.splitY3 (.leafQ3 6) (.leafQ3 4)) (.leafQ3 3)))) .skip))
private theorem c_56 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-327680) (1015808) (65536) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitX2 t_55 t_56
private theorem c_57 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (-327680) (1015808) (65536) (32768) t_57 = true := combine_splitX2 (by decide) c_55 c_56
private def t_58 : TwoVarTree := .splitY2 t_54 t_57
private theorem c_58 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-327680) (1015808) (65536) (32768) t_58 = true := combine_splitY2 (by decide) c_54 c_57
private def t_59 : TwoVarTree := .splitY3 t_53 t_58
private theorem c_59 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-327680) (983040) (65536) (65536) t_59 = true := combine_splitY3 (by decide) c_53 c_58
private def t_60 : TwoVarTree := .splitX3 t_30 t_59
private theorem c_60 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-393216) (983040) (131072) (65536) t_60 = true := combine_splitX3 (by decide) c_30 c_59
private def t_61 : TwoVarTree := .splitX2 t_13 t_60
private theorem c_61 : checkTwoVarTree true (-262144) (917504) (262144) (131072) (-393216) (983040) (131072) (65536) t_61 = true := combine_splitX2 (by decide) c_13 c_60
private def t_62 : TwoVarTree := .splitY2 t_0 t_61
private theorem c_62 : checkTwoVarTree true (-262144) (786432) (262144) (262144) (-393216) (983040) (131072) (65536) t_62 = true := combine_splitY2 (by decide) c_0 c_61

def s3_tree_110 : TwoVarTree := t_62
theorem s3_cert_110 : checkTwoVarTree true (-262144) (786432) (262144) (262144) (-393216) (983040) (131072) (65536) s3_tree_110 = true := c_62

end DualSmale
