import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) .skip)) .skip)
private theorem c_0 : checkTwoVarTree true (-262144) (655360) (262144) (131072) (-655360) (393216) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) .skip))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) .skip)))
private theorem c_1 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-655360) (393216) (131072) (131072) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) .skip)) .skip)
private theorem c_2 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (-655360) (393216) (131072) (131072) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))) .skip)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) .skip) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6)) .skip)) .skip)))
private theorem c_3 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (-655360) (393216) (131072) (131072) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (-655360) (393216) (131072) (131072) t_4 = true := combine_splitX2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitY2 t_1 t_4
private theorem c_5 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (-655360) (393216) (131072) (131072) t_5 = true := combine_splitY2 (by decide) c_1 c_4
private def t_6 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_6 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (-655360) (327680) (131072) (65536) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_7 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-720896) (458752) (65536) (65536) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨152,84⟩ ⟨0,-1⟩ ⟨0,2⟩ 2) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) (.splitY3 (.leaf ⟨136,78⟩ ⟨4,-15⟩ ⟨0,2⟩ 4) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))))
private theorem c_8 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-720896) (458752) (65536) (65536) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (-720896) (458752) (65536) (65536) t_9 = true := combine_splitX2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .skip
private theorem c_10 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (-589824) (458752) (65536) (65536) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (-655360) (458752) (131072) (65536) t_11 = true := combine_splitX3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitY3 t_6 t_11
private theorem c_12 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (-655360) (393216) (131072) (131072) t_12 = true := combine_splitY3 (by decide) c_6 c_11
private def t_13 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_13 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-655360) (327680) (131072) (65536) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6)))
private theorem c_14 : checkTwoVarTree true (-229376) (950272) (32768) (32768) (-720896) (458752) (65536) (65536) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,1⟩ ⟨184,-84⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨1,0⟩ ⟨212,-90⟩ ⟨0,-4⟩ 4) (.leaf ⟨1,1⟩ ⟨180,-74⟩ ⟨0,-4⟩ 5))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_15 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-720896) (458752) (65536) (65536) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨204,-84⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,2⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_16 : checkTwoVarTree true (-163840) (966656) (32768) (16384) (-720896) (458752) (65536) (65536) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (-163840) (950272) (32768) (32768) (-720896) (458752) (65536) (65536) t_17 = true := combine_splitY2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .splitX2 t_14 t_17
private theorem c_18 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-720896) (458752) (65536) (65536) t_18 = true := combine_splitX2 (by decide) c_14 c_17
private def t_19 : TwoVarTree := .skip
private theorem c_19 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-589824) (458752) (65536) (65536) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX3 t_18 t_19
private theorem c_20 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-655360) (458752) (131072) (65536) t_20 = true := combine_splitX3 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitY3 t_13 t_20
private theorem c_21 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-655360) (393216) (131072) (131072) t_21 = true := combine_splitY3 (by decide) c_13 c_20
private def t_22 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_22 : checkTwoVarTree true (-196608) (1015808) (65536) (32768) (-655360) (327680) (131072) (65536) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 1) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 1))))
private theorem c_23 : checkTwoVarTree true (-229376) (1015808) (32768) (32768) (-720896) (458752) (65536) (65536) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))
private theorem c_24 : checkTwoVarTree true (-163840) (1015808) (32768) (32768) (-720896) (458752) (65536) (65536) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX2 t_23 t_24
private theorem c_25 : checkTwoVarTree true (-196608) (1015808) (65536) (32768) (-720896) (458752) (65536) (65536) t_25 = true := combine_splitX2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .skip
private theorem c_26 : checkTwoVarTree true (-196608) (1015808) (65536) (32768) (-589824) (458752) (65536) (65536) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX3 t_25 t_26
private theorem c_27 : checkTwoVarTree true (-196608) (1015808) (65536) (32768) (-655360) (458752) (131072) (65536) t_27 = true := combine_splitX3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitY3 t_22 t_27
private theorem c_28 : checkTwoVarTree true (-196608) (1015808) (65536) (32768) (-655360) (393216) (131072) (131072) t_28 = true := combine_splitY3 (by decide) c_22 c_27
private def t_29 : TwoVarTree := .splitY2 t_21 t_28
private theorem c_29 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-655360) (393216) (131072) (131072) t_29 = true := combine_splitY2 (by decide) c_21 c_28
private def t_30 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_30 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-655360) (327680) (131072) (65536) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨1,1⟩ ⟨160,-16⟩ ⟨0,-3⟩ 4) (.leaf ⟨1,2⟩ ⟨116,-18⟩ ⟨0,-2⟩ 4))) (.leaf ⟨1,1⟩ ⟨164,-64⟩ ⟨0,-4⟩ 6)) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨218,-78⟩ ⟨0,-4⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_31 : checkTwoVarTree true (-98304) (933888) (32768) (16384) (-720896) (458752) (65536) (65536) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,1⟩ ⟨176,-84⟩ ⟨0,-2⟩ 4)) (.leaf ⟨128,0⟩ ⟨-5,-13⟩ ⟨0,0⟩ 2)))
private theorem c_32 : checkTwoVarTree true (-98304) (966656) (32768) (16384) (-720896) (458752) (65536) (65536) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-720896) (458752) (65536) (65536) t_33 = true := combine_splitY2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_34 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-720896) (425984) (65536) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨1,1⟩ ⟨200,16⟩ ⟨3,-4⟩ 4) (.leaf ⟨1,4⟩ ⟨218,0⟩ ⟨1,-2⟩ 4))) (.splitY3 (.leaf ⟨1,1⟩ ⟨154,-88⟩ ⟨0,-2⟩ 3) (.splitX3 (.leaf ⟨1,1⟩ ⟨202,-50⟩ ⟨1,-5⟩ 3) (.leaf ⟨1,1⟩ ⟨162,-90⟩ ⟨0,-2⟩ 2)))) (.splitY2 (.leaf ⟨128,0⟩ ⟨0,-13⟩ ⟨0,0⟩ 3) (.leaf ⟨2,5⟩ ⟨136,0⟩ ⟨1,-1⟩ 6)))
private theorem c_35 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-753664) (491520) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.leaf ⟨64,0⟩ ⟨-2,-7⟩ ⟨0,0⟩ 1)
private theorem c_36 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-688128) (491520) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX3 t_35 t_36
private theorem c_37 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-720896) (491520) (65536) (32768) t_37 = true := combine_splitX3 (by decide) c_35 c_36
private def t_38 : TwoVarTree := .splitY3 t_34 t_37
private theorem c_38 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-720896) (458752) (65536) (65536) t_38 = true := combine_splitY3 (by decide) c_34 c_37
private def t_39 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨-4,-13⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨162,-90⟩ ⟨0,-2⟩ 5) (.splitY2 (.leaf ⟨0,1⟩ ⟨144,16⟩ ⟨0,-2⟩ 5) (.leaf ⟨0,1⟩ ⟨192,-14⟩ ⟨1,-2⟩ 3))) (.leaf ⟨64,0⟩ ⟨-2,-7⟩ ⟨0,0⟩ 1)))
private theorem c_39 : checkTwoVarTree true (-32768) (966656) (32768) (16384) (-720896) (458752) (65536) (65536) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitY2 t_38 t_39
private theorem c_40 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-720896) (458752) (65536) (65536) t_40 = true := combine_splitY2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .splitX2 t_33 t_40
private theorem c_41 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-720896) (458752) (65536) (65536) t_41 = true := combine_splitX2 (by decide) c_33 c_40
private def t_42 : TwoVarTree := .skip
private theorem c_42 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-589824) (458752) (65536) (65536) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX3 t_41 t_42
private theorem c_43 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-655360) (458752) (131072) (65536) t_43 = true := combine_splitX3 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .splitY3 t_30 t_43
private theorem c_44 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-655360) (393216) (131072) (131072) t_44 = true := combine_splitY3 (by decide) c_30 c_43
private def t_45 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_45 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (-655360) (327680) (131072) (65536) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))
private theorem c_46 : checkTwoVarTree true (-98304) (1015808) (32768) (32768) (-720896) (458752) (65536) (65536) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨-4,-13⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))
private theorem c_47 : checkTwoVarTree true (-32768) (1015808) (32768) (32768) (-720896) (458752) (65536) (65536) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitX2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (-720896) (458752) (65536) (65536) t_48 = true := combine_splitX2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .skip
private theorem c_49 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (-589824) (458752) (65536) (65536) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitX3 t_48 t_49
private theorem c_50 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (-655360) (458752) (131072) (65536) t_50 = true := combine_splitX3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitY3 t_45 t_50
private theorem c_51 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (-655360) (393216) (131072) (131072) t_51 = true := combine_splitY3 (by decide) c_45 c_50
private def t_52 : TwoVarTree := .splitY2 t_44 t_51
private theorem c_52 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-655360) (393216) (131072) (131072) t_52 = true := combine_splitY2 (by decide) c_44 c_51
private def t_53 : TwoVarTree := .splitX2 t_29 t_52
private theorem c_53 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (-655360) (393216) (131072) (131072) t_53 = true := combine_splitX2 (by decide) c_29 c_52
private def t_54 : TwoVarTree := .splitY2 t_12 t_53
private theorem c_54 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-655360) (393216) (131072) (131072) t_54 = true := combine_splitY2 (by decide) c_12 c_53
private def t_55 : TwoVarTree := .splitX2 t_5 t_54
private theorem c_55 : checkTwoVarTree true (-262144) (917504) (262144) (131072) (-655360) (393216) (131072) (131072) t_55 = true := combine_splitX2 (by decide) c_5 c_54
private def t_56 : TwoVarTree := .splitY2 t_0 t_55
private theorem c_56 : checkTwoVarTree true (-262144) (786432) (262144) (262144) (-655360) (393216) (131072) (131072) t_56 = true := combine_splitY2 (by decide) c_0 c_55

def s3_tree_82 : TwoVarTree := t_56
theorem s3_cert_82 : checkTwoVarTree true (-262144) (786432) (262144) (262144) (-655360) (393216) (131072) (131072) s3_tree_82 = true := c_56

end DualSmale
