import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.leaf ⟨184,84⟩ ⟨0,0⟩ ⟨-1,-3⟩ 5) (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.leafQ3 3)) (.splitY2 .skip (.leafQ3 3))) (.splitY3 (.leaf ⟨136,60⟩ ⟨0,0⟩ ⟨-2,-11⟩ 3) (.splitY2 .skip (.leafQ3 4)))) (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) .skip)) .skip) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip)))))
private theorem c_0 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (-196608) (851968) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_1 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (-65536) (819200) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .skip
private theorem c_2 : checkTwoVarTree true (-393216) (589824) (131072) (65536) (-65536) (884736) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.leafQ3 2) .skip) (.splitX2 (.leafQ3 2) (.leafQ3 2)))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.splitX2 (.leafQ3 2) (.leafQ3 3)))))
private theorem c_3 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (-65536) (884736) (65536) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip))
private theorem c_4 : checkTwoVarTree true (-327680) (720896) (65536) (65536) (-65536) (884736) (65536) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (-393216) (720896) (131072) (65536) (-65536) (884736) (65536) (32768) t_5 = true := combine_splitX2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitY2 t_2 t_5
private theorem c_6 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (-65536) (884736) (65536) (32768) t_6 = true := combine_splitY2 (by decide) c_2 c_5
private def t_7 : TwoVarTree := .splitY3 t_1 t_6
private theorem c_7 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (-65536) (851968) (65536) (65536) t_7 = true := combine_splitY3 (by decide) c_1 c_6
private def t_8 : TwoVarTree := .splitX3 t_0 t_7
private theorem c_8 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (-131072) (851968) (131072) (65536) t_8 = true := combine_splitX3 (by decide) c_0 c_7
private def t_9 : TwoVarTree := .skip
private theorem c_9 : checkTwoVarTree true (-131072) (655360) (131072) (131072) (-131072) (851968) (131072) (65536) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (-262144) (655360) (262144) (131072) (-131072) (851968) (131072) (65536) t_10 = true := combine_splitX2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := (.splitY2 (.leaf ⟨160,8⟩ ⟨-7,-6⟩ ⟨0,0⟩ 2) (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-1,2⟩ ⟨64,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-3,5⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,2⟩ ⟨64,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX3 (.leaf ⟨-1,2⟩ ⟨80,-34⟩ ⟨0,0⟩ 4) (.leaf ⟨-2,5⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨-1,2⟩ ⟨64,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,3⟩ ⟨64,0⟩ ⟨0,0⟩ 2)))))
private theorem c_11 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-196608) (819200) (65536) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.splitY2 (.leaf ⟨-2,1⟩ ⟨144,-36⟩ ⟨0,0⟩ 3) (.leaf ⟨-2,1⟩ ⟨128,-28⟩ ⟨0,0⟩ 2)) (.splitY2 (.leafQ3 2) (.leaf ⟨-1,1⟩ ⟨60,-16⟩ ⟨0,0⟩ 3))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_12 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-196608) (819200) (65536) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX2 t_11 t_12
private theorem c_13 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-196608) (819200) (65536) (32768) t_13 = true := combine_splitX2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.splitY2 (.leaf ⟨-2,3⟩ ⟨176,-32⟩ ⟨0,0⟩ 3) (.leaf ⟨-2,3⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leafQ3 2))) (.splitY2 (.leafQ3 3) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_14 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-229376) (884736) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 3) (.leafQ3 3))) (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_15 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-163840) (884736) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX3 t_14 t_15
private theorem c_16 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-196608) (884736) (65536) (32768) t_16 = true := combine_splitX3 (by decide) c_14 c_15
private def t_17 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_17 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-229376) (884736) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.splitY2 (.leafQ3 2) (.leaf ⟨-3,3⟩ ⟨176,-84⟩ ⟨0,0⟩ 3)) (.leafQ3 3)))
private theorem c_18 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-163840) (868352) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 2)))
private theorem c_19 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-163840) (901120) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY3 t_18 t_19
private theorem c_20 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-163840) (884736) (32768) (32768) t_20 = true := combine_splitY3 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitX3 t_17 t_20
private theorem c_21 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-196608) (884736) (65536) (32768) t_21 = true := combine_splitX3 (by decide) c_17 c_20
private def t_22 : TwoVarTree := .splitX2 t_16 t_21
private theorem c_22 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-196608) (884736) (65536) (32768) t_22 = true := combine_splitX2 (by decide) c_16 c_21
private def t_23 : TwoVarTree := .splitY3 t_13 t_22
private theorem c_23 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-196608) (851968) (65536) (65536) t_23 = true := combine_splitY3 (by decide) c_13 c_22
private def t_24 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,4⟩ 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,5⟩ 3))) .skip)
private theorem c_24 : checkTwoVarTree true (-491520) (950272) (32768) (32768) (-196608) (851968) (65536) (65536) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨-3,5⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨-2,0⟩ ⟨200,24⟩ ⟨1,1⟩ 3) (.leaf ⟨-2,0⟩ ⟨208,32⟩ ⟨3,2⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-2,0⟩ ⟨212,10⟩ ⟨1,1⟩ 3)))
private theorem c_25 : checkTwoVarTree true (-425984) (950272) (32768) (32768) (-196608) (851968) (65536) (65536) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX2 t_24 t_25
private theorem c_26 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (-196608) (851968) (65536) (65536) t_26 = true := combine_splitX2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .skip
private theorem c_27 : checkTwoVarTree true (-458752) (1015808) (65536) (32768) (-196608) (851968) (65536) (65536) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitY2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (-196608) (851968) (65536) (65536) t_28 = true := combine_splitY2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨-1,3⟩ ⟨64,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨-2,0⟩ ⟨200,24⟩ ⟨1,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨67,2⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨-3,6⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-2,0⟩ ⟨200,24⟩ ⟨1,0⟩ 6)))
private theorem c_29 : checkTwoVarTree true (-360448) (950272) (32768) (32768) (-196608) (851968) (65536) (65536) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨-3,4⟩ ⟨176,-72⟩ ⟨0,0⟩ 4) (.splitX3 (.splitY3 (.leaf ⟨-3,3⟩ ⟨212,-72⟩ ⟨0,0⟩ 2) (.leafQ3 2)) (.splitX2 (.leaf ⟨-2,0⟩ ⟨200,24⟩ ⟨1,0⟩ 2) (.leafQ3 5)))) (.splitY3 (.leaf ⟨-1,3⟩ ⟨64,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨-2,0⟩ ⟨200,8⟩ ⟨3,1⟩ 2) (.leaf ⟨-2,0⟩ ⟨200,24⟩ ⟨1,0⟩ 2))))
private theorem c_30 : checkTwoVarTree true (-294912) (950272) (32768) (32768) (-196608) (851968) (65536) (65536) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitX2 t_29 t_30
private theorem c_31 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (-196608) (851968) (65536) (65536) t_31 = true := combine_splitX2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-2,0⟩ ⟨204,24⟩ ⟨1,0⟩ 2)) .skip) (.splitY2 (.splitY3 (.leaf ⟨-1,3⟩ ⟨64,0⟩ ⟨0,0⟩ 1) (.leaf ⟨-2,0⟩ ⟨204,0⟩ ⟨3,1⟩ 3)) .skip))
private theorem c_32 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (-196608) (851968) (65536) (65536) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (-196608) (851968) (65536) (65536) t_33 = true := combine_splitY2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitX2 t_28 t_33
private theorem c_34 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (-196608) (851968) (65536) (65536) t_34 = true := combine_splitX2 (by decide) c_28 c_33
private def t_35 : TwoVarTree := .splitY2 t_23 t_34
private theorem c_35 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (-196608) (851968) (65536) (65536) t_35 = true := combine_splitY2 (by decide) c_23 c_34
private def t_36 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_36 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (-65536) (819200) (65536) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.splitY2 (.leafQ3 2) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,3⟩ 3)) (.leafQ3 3))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_37 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-98304) (884736) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-7,-14⟩ 4) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_38 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-32768) (884736) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitX3 t_37 t_38
private theorem c_39 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-65536) (884736) (65536) (32768) t_39 = true := combine_splitX3 (by decide) c_37 c_38
private def t_40 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 3)) (.splitX2 (.leafQ3 4) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_40 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-98304) (868352) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 2)))
private theorem c_41 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-98304) (901120) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY3 t_40 t_41
private theorem c_42 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-98304) (884736) (32768) (32768) t_42 = true := combine_splitY3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-3,-7⟩ 3) (.splitX2 (.leafQ3 8) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_43 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-32768) (884736) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitX3 t_42 t_43
private theorem c_44 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-65536) (884736) (65536) (32768) t_44 = true := combine_splitX3 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .splitX2 t_39 t_44
private theorem c_45 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-65536) (884736) (65536) (32768) t_45 = true := combine_splitX2 (by decide) c_39 c_44
private def t_46 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,7⟩ 4) (.leaf ⟨0,0⟩ ⟨208,-4⟩ ⟨3,2⟩ 5)) .skip) (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨208,16⟩ ⟨2,1⟩ 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨208,0⟩ ⟨3,2⟩ 3) (.leaf ⟨0,0⟩ ⟨208,-4⟩ ⟨2,1⟩ 3))) (.splitX3 (.leaf ⟨-4,5⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,3⟩ 3)))) .skip)
private theorem c_46 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (-65536) (884736) (65536) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨200,28⟩ ⟨3,2⟩ 2)) (.splitX2 (.leaf ⟨0,0⟩ ⟨208,-4⟩ ⟨2,1⟩ 3) (.leaf ⟨-1,2⟩ ⟨31,-1⟩ ⟨0,0⟩ 3))) (.splitX3 (.leaf ⟨-2,0⟩ ⟨212,28⟩ ⟨3,2⟩ 2) (.leaf ⟨0,0⟩ ⟨148,10⟩ ⟨1,1⟩ 3)))
private theorem c_47 : checkTwoVarTree true (-360448) (950272) (32768) (32768) (-65536) (884736) (65536) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,16⟩ ⟨3,1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,20⟩ ⟨3,1⟩ 3)) (.splitX2 (.leaf ⟨-1,2⟩ ⟨64,-1⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨64,-2⟩ ⟨0,0⟩ 4))) (.splitX3 (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨1,1⟩ 3) (.leaf ⟨0,0⟩ ⟨208,28⟩ ⟨3,2⟩ 4)))
private theorem c_48 : checkTwoVarTree true (-294912) (950272) (32768) (32768) (-65536) (884736) (65536) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX2 t_47 t_48
private theorem c_49 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (-65536) (884736) (65536) (32768) t_49 = true := combine_splitX2 (by decide) c_47 c_48
private def t_50 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)) .skip) (.splitY2 (.leaf ⟨0,0⟩ ⟨212,8⟩ ⟨1,1⟩ 3) .skip))
private theorem c_50 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (-65536) (884736) (65536) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY2 t_49 t_50
private theorem c_51 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (-65536) (884736) (65536) (32768) t_51 = true := combine_splitY2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitX2 t_46 t_51
private theorem c_52 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (-65536) (884736) (65536) (32768) t_52 = true := combine_splitX2 (by decide) c_46 c_51
private def t_53 : TwoVarTree := .splitY2 t_45 t_52
private theorem c_53 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (-65536) (884736) (65536) (32768) t_53 = true := combine_splitY2 (by decide) c_45 c_52
private def t_54 : TwoVarTree := .splitY3 t_36 t_53
private theorem c_54 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (-65536) (851968) (65536) (65536) t_54 = true := combine_splitY3 (by decide) c_36 c_53
private def t_55 : TwoVarTree := .splitX3 t_35 t_54
private theorem c_55 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (-131072) (851968) (131072) (65536) t_55 = true := combine_splitX3 (by decide) c_35 c_54
private def t_56 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_56 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-196608) (819200) (65536) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_57 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-229376) (802816) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .skip
private theorem c_58 : checkTwoVarTree true (-65536) (819200) (65536) (32768) (-229376) (835584) (32768) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitX3 (.leafQ3 4) (.leafQ3 3))
private theorem c_59 : checkTwoVarTree true (-98304) (884736) (32768) (32768) (-229376) (835584) (32768) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨-4,9⟩ ⟨184,-16⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨-1,6⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leafQ3 2) (.leaf ⟨0,0⟩ ⟨176,-4⟩ ⟨11,-4⟩ 2))))
private theorem c_60 : checkTwoVarTree true (-32768) (884736) (32768) (32768) (-245760) (835584) (16384) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY2 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-9,-13⟩ 1) (.leafQ3 3)))
private theorem c_61 : checkTwoVarTree true (-32768) (884736) (32768) (32768) (-212992) (835584) (16384) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitX3 t_60 t_61
private theorem c_62 : checkTwoVarTree true (-32768) (884736) (32768) (32768) (-229376) (835584) (32768) (16384) t_62 = true := combine_splitX3 (by decide) c_60 c_61
private def t_63 : TwoVarTree := .splitX2 t_59 t_62
private theorem c_63 : checkTwoVarTree true (-65536) (884736) (65536) (32768) (-229376) (835584) (32768) (16384) t_63 = true := combine_splitX2 (by decide) c_59 c_62
private def t_64 : TwoVarTree := .splitY2 t_58 t_63
private theorem c_64 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-229376) (835584) (32768) (16384) t_64 = true := combine_splitY2 (by decide) c_58 c_63
private def t_65 : TwoVarTree := .splitY3 t_57 t_64
private theorem c_65 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-229376) (819200) (32768) (32768) t_65 = true := combine_splitY3 (by decide) c_57 c_64
private def t_66 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_66 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-163840) (819200) (32768) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitX3 t_65 t_66
private theorem c_67 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-196608) (819200) (65536) (32768) t_67 = true := combine_splitX3 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .splitX2 t_56 t_67
private theorem c_68 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (-196608) (819200) (65536) (32768) t_68 = true := combine_splitX2 (by decide) c_56 c_67
private def t_69 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-1,1⟩ ⟨64,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-2,1⟩ ⟨176,-16⟩ ⟨0,0⟩ 2)) (.leaf ⟨-3,3⟩ ⟨200,-12⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨1,0⟩ 3) (.leaf ⟨-6,9⟩ ⟨176,-16⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨204,0⟩ ⟨1,-1⟩ 3))) (.splitX2 (.leaf ⟨-3,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,5⟩ ⟨64,0⟩ ⟨0,0⟩ 2)))
private theorem c_69 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-196608) (819200) (65536) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨3,-1⟩ 4) (.leaf ⟨-5,8⟩ ⟨204,-12⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨204,-24⟩ ⟨1,0⟩ 3)) (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-3,4⟩ ⟨140,-10⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 2)) (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨1,0⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨208,-28⟩ ⟨3,-2⟩ 2) (.leaf ⟨-7,8⟩ ⟨212,38⟩ ⟨0,0⟩ 2))))
private theorem c_70 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-196608) (819200) (65536) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,2⟩ ⟨204,-20⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-2⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨212,-8⟩ ⟨1,-1⟩ 2) (.leaf ⟨-7,14⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_71 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (-196608) (819200) (65536) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitY2 t_70 t_71
private theorem c_72 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-196608) (819200) (65536) (32768) t_72 = true := combine_splitY2 (by decide) c_70 c_71
private def t_73 : TwoVarTree := .splitX2 t_69 t_72
private theorem c_73 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (-196608) (819200) (65536) (32768) t_73 = true := combine_splitX2 (by decide) c_69 c_72
private def t_74 : TwoVarTree := .splitY2 t_68 t_73
private theorem c_74 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-196608) (819200) (65536) (32768) t_74 = true := combine_splitY2 (by decide) c_68 c_73
private def t_75 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.splitX2 (.leafQ3 3) (.leafQ3 4))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_75 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-229376) (884736) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.splitX2 (.leafQ3 4) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_76 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-163840) (884736) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitX3 t_75 t_76
private theorem c_77 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-196608) (884736) (65536) (32768) t_77 = true := combine_splitX3 (by decide) c_75 c_76
private def t_78 : TwoVarTree := .skip
private theorem c_78 : checkTwoVarTree true (-65536) (819200) (65536) (32768) (-229376) (868352) (32768) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitX3 (.leafQ3 3) (.leafQ3 2))
private theorem c_79 : checkTwoVarTree true (-98304) (884736) (32768) (32768) (-229376) (868352) (32768) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.splitX3 .skip (.leafQ3 3))) (.splitX2 (.leafQ3 2) (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 3))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 5))))
private theorem c_80 : checkTwoVarTree true (-32768) (884736) (32768) (32768) (-245760) (868352) (16384) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 5) (.leafQ3 3)) (.splitY2 .skip (.leafQ3 3)))
private theorem c_81 : checkTwoVarTree true (-32768) (884736) (32768) (32768) (-212992) (868352) (16384) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX3 t_80 t_81
private theorem c_82 : checkTwoVarTree true (-32768) (884736) (32768) (32768) (-229376) (868352) (32768) (16384) t_82 = true := combine_splitX3 (by decide) c_80 c_81
private def t_83 : TwoVarTree := .splitX2 t_79 t_82
private theorem c_83 : checkTwoVarTree true (-65536) (884736) (65536) (32768) (-229376) (868352) (32768) (16384) t_83 = true := combine_splitX2 (by decide) c_79 c_82
private def t_84 : TwoVarTree := .splitY2 t_78 t_83
private theorem c_84 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-229376) (868352) (32768) (16384) t_84 = true := combine_splitY2 (by decide) c_78 c_83
private def t_85 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 4))) .skip) (.splitY3 (.leafQ3 8) .skip))))
private theorem c_85 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-229376) (901120) (32768) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitY3 t_84 t_85
private theorem c_86 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-229376) (884736) (32768) (32768) t_86 = true := combine_splitY3 (by decide) c_84 c_85
private def t_87 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3))))
private theorem c_87 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-163840) (868352) (32768) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 5) (.leafQ3 3))))
private theorem c_88 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-163840) (901120) (32768) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitY3 t_87 t_88
private theorem c_89 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-163840) (884736) (32768) (32768) t_89 = true := combine_splitY3 (by decide) c_87 c_88
private def t_90 : TwoVarTree := .splitX3 t_86 t_89
private theorem c_90 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-196608) (884736) (65536) (32768) t_90 = true := combine_splitX3 (by decide) c_86 c_89
private def t_91 : TwoVarTree := .splitX2 t_77 t_90
private theorem c_91 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (-196608) (884736) (65536) (32768) t_91 = true := combine_splitX2 (by decide) c_77 c_90
private def t_92 : TwoVarTree := (.splitY3 (.splitX2 (.splitY2 (.leafQ3 2) (.leaf ⟨-2,0⟩ ⟨200,0⟩ ⟨1,0⟩ 2)) (.splitX3 (.leafQ3 2) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,-1⟩ 3))) (.splitX2 (.leafQ3 3) (.leafQ3 3)))
private theorem c_92 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-229376) (884736) (32768) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitY3 (.splitX2 (.leaf ⟨-2,0⟩ ⟨200,8⟩ ⟨3,1⟩ 4) (.splitY2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨1,0⟩ 2))) (.splitX2 (.leafQ3 3) (.leafQ3 4)))
private theorem c_93 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-163840) (884736) (32768) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitX3 t_92 t_93
private theorem c_94 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-196608) (884736) (65536) (32768) t_94 = true := combine_splitX3 (by decide) c_92 c_93
private def t_95 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨1,0⟩ 3) (.leaf ⟨-2,0⟩ ⟨204,24⟩ ⟨1,0⟩ 2)) (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨1,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨204,0⟩ ⟨3,-1⟩ 2)))
private theorem c_95 : checkTwoVarTree true (-196608) (1015808) (65536) (32768) (-196608) (884736) (65536) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitY2 t_94 t_95
private theorem c_96 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-196608) (884736) (65536) (32768) t_96 = true := combine_splitY2 (by decide) c_94 c_95
private def t_97 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 5) (.leafQ3 8)) (.leafQ3 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨1,-1⟩ 2)))
private theorem c_97 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-229376) (868352) (32768) (16384) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 5) (.leafQ3 4)) (.leafQ3 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨3,-1⟩ 3)))
private theorem c_98 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-229376) (901120) (32768) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitY3 t_97 t_98
private theorem c_99 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-229376) (884736) (32768) (32768) t_99 = true := combine_splitY3 (by decide) c_97 c_98
private def t_100 : TwoVarTree := (.splitX2 (.splitY2 (.leafQ3 5) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,-1⟩ 2)) (.splitY2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨1,0⟩ 2)))
private theorem c_100 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-163840) (868352) (32768) (16384) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_101 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-163840) (901120) (32768) (16384) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitY3 t_100 t_101
private theorem c_102 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-163840) (884736) (32768) (32768) t_102 = true := combine_splitY3 (by decide) c_100 c_101
private def t_103 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨1,0⟩ 3))
private theorem c_103 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (-163840) (884736) (32768) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitY2 t_102 t_103
private theorem c_104 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-163840) (884736) (32768) (32768) t_104 = true := combine_splitY2 (by decide) c_102 c_103
private def t_105 : TwoVarTree := .splitX3 t_99 t_104
private theorem c_105 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-196608) (884736) (65536) (32768) t_105 = true := combine_splitX3 (by decide) c_99 c_104
private def t_106 : TwoVarTree := .splitX2 t_96 t_105
private theorem c_106 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (-196608) (884736) (65536) (32768) t_106 = true := combine_splitX2 (by decide) c_96 c_105
private def t_107 : TwoVarTree := .splitY2 t_91 t_106
private theorem c_107 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-196608) (884736) (65536) (32768) t_107 = true := combine_splitY2 (by decide) c_91 c_106
private def t_108 : TwoVarTree := .splitY3 t_74 t_107
private theorem c_108 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-196608) (851968) (65536) (65536) t_108 = true := combine_splitY3 (by decide) c_74 c_107
private def t_109 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_109 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (-65536) (819200) (65536) (32768) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨-17,-24⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-6,11⟩ ⟨200,-16⟩ ⟨0,0⟩ 5) (.leaf ⟨-3,4⟩ ⟨142,-18⟩ ⟨0,0⟩ 2))) (.splitX2 (.splitY2 (.leaf ⟨-7,12⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨-7,12⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_110 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-65536) (819200) (65536) (32768) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨1,0⟩ 2) (.leaf ⟨-9,12⟩ ⟨200,40⟩ ⟨0,0⟩ 2)) (.leaf ⟨-5,6⟩ ⟨148,24⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX3 (.leaf ⟨-7,9⟩ ⟨200,48⟩ ⟨0,0⟩ 2) (.leaf ⟨-6,9⟩ ⟨200,40⟩ ⟨0,0⟩ 2)) (.leaf ⟨-4,5⟩ ⟨204,36⟩ ⟨0,0⟩ 2))) (.splitX2 (.leaf ⟨-6,13⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-9,13⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_111 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-65536) (819200) (65536) (32768) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := .splitX2 t_110 t_111
private theorem c_112 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (-65536) (819200) (65536) (32768) t_112 = true := combine_splitX2 (by decide) c_110 c_111
private def t_113 : TwoVarTree := .splitY2 t_109 t_112
private theorem c_113 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-65536) (819200) (65536) (32768) t_113 = true := combine_splitY2 (by decide) c_109 c_112
private def t_114 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) .skip) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.splitX2 (.leafQ3 3) (.leafQ3 3))))
private theorem c_114 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-98304) (884736) (32768) (32768) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-12,-29⟩ 3) .skip) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.splitX2 (.leafQ3 3) (.leafQ3 3))))
private theorem c_115 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-32768) (884736) (32768) (32768) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := .splitX3 t_114 t_115
private theorem c_116 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-65536) (884736) (65536) (32768) t_116 = true := combine_splitX3 (by decide) c_114 c_115
private def t_117 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2)))) (.splitY2 .skip (.splitX2 (.leafQ3 4) (.splitX3 (.leafQ3 2) (.leafQ3 2)))))
private theorem c_117 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-98304) (884736) (32768) (32768) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))))
private theorem c_118 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-32768) (884736) (32768) (32768) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := .splitX3 t_117 t_118
private theorem c_119 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-65536) (884736) (65536) (32768) t_119 = true := combine_splitX3 (by decide) c_117 c_118
private def t_120 : TwoVarTree := .splitX2 t_116 t_119
private theorem c_120 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (-65536) (884736) (65536) (32768) t_120 = true := combine_splitX2 (by decide) c_116 c_119
private def t_121 : TwoVarTree := (.splitY2 (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨200,24⟩ ⟨1,0⟩ 3) (.leafQ3 2)) (.splitY3 (.leaf ⟨0,0⟩ ⟨200,16⟩ ⟨3,1⟩ 3) (.leafQ3 2))) (.splitX3 (.leaf ⟨0,0⟩ ⟨200,24⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨200,16⟩ ⟨1,1⟩ 4)))
private theorem c_121 : checkTwoVarTree true (-229376) (950272) (32768) (32768) (-65536) (884736) (65536) (32768) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,8⟩ ⟨3,1⟩ 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨200,24⟩ ⟨1,0⟩ 3) (.leafQ3 3)) (.leaf ⟨0,0⟩ ⟨200,24⟩ ⟨1,0⟩ 4)))
private theorem c_122 : checkTwoVarTree true (-163840) (950272) (32768) (32768) (-65536) (884736) (65536) (32768) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := .splitX2 t_121 t_122
private theorem c_123 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-65536) (884736) (65536) (32768) t_123 = true := combine_splitX2 (by decide) c_121 c_122
private def t_124 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨204,24⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,2⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,1⟩ 4) (.leaf ⟨0,0⟩ ⟨204,0⟩ ⟨1,1⟩ 2)))
private theorem c_124 : checkTwoVarTree true (-196608) (1015808) (65536) (32768) (-65536) (884736) (65536) (32768) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := .splitY2 t_123 t_124
private theorem c_125 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-65536) (884736) (65536) (32768) t_125 = true := combine_splitY2 (by decide) c_123 c_124
private def t_126 : TwoVarTree := (.splitY3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨1,0⟩ 2)) (.splitY2 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,-1⟩ 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_126 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-98304) (884736) (32768) (32768) t_126 = true := by decide +kernel
private def t_127 : TwoVarTree := (.splitY3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,1⟩ 2)) (.splitY2 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨1,0⟩ 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_127 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-32768) (884736) (32768) (32768) t_127 = true := by decide +kernel
private def t_128 : TwoVarTree := .splitX3 t_126 t_127
private theorem c_128 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-65536) (884736) (65536) (32768) t_128 = true := combine_splitX3 (by decide) c_126 c_127
private def t_129 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨204,24⟩ ⟨1,0⟩ 2)) (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨1,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨204,-8⟩ ⟨1,-1⟩ 2)))
private theorem c_129 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (-65536) (884736) (65536) (32768) t_129 = true := by decide +kernel
private def t_130 : TwoVarTree := .splitY2 t_128 t_129
private theorem c_130 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-65536) (884736) (65536) (32768) t_130 = true := combine_splitY2 (by decide) c_128 c_129
private def t_131 : TwoVarTree := .splitX2 t_125 t_130
private theorem c_131 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (-65536) (884736) (65536) (32768) t_131 = true := combine_splitX2 (by decide) c_125 c_130
private def t_132 : TwoVarTree := .splitY2 t_120 t_131
private theorem c_132 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-65536) (884736) (65536) (32768) t_132 = true := combine_splitY2 (by decide) c_120 c_131
private def t_133 : TwoVarTree := .splitY3 t_113 t_132
private theorem c_133 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-65536) (851968) (65536) (65536) t_133 = true := combine_splitY3 (by decide) c_113 c_132
private def t_134 : TwoVarTree := .splitX3 t_108 t_133
private theorem c_134 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-131072) (851968) (131072) (65536) t_134 = true := combine_splitX3 (by decide) c_108 c_133
private def t_135 : TwoVarTree := .splitX2 t_55 t_134
private theorem c_135 : checkTwoVarTree true (-262144) (917504) (262144) (131072) (-131072) (851968) (131072) (65536) t_135 = true := combine_splitX2 (by decide) c_55 c_134
private def t_136 : TwoVarTree := .splitY2 t_10 t_135
private theorem c_136 : checkTwoVarTree true (-262144) (786432) (262144) (262144) (-131072) (851968) (131072) (65536) t_136 = true := combine_splitY2 (by decide) c_10 c_135

def s3_tree_111 : TwoVarTree := t_136
theorem s3_cert_111 : checkTwoVarTree true (-262144) (786432) (262144) (262144) (-131072) (851968) (131072) (65536) s3_tree_111 = true := c_136

end DualSmale
