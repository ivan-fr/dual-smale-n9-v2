import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨200,-76⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨212,60⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨212,76⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨0,1⟩ ⟨200,56⟩ ⟨0,0⟩ 2) (.leaf ⟨0,1⟩ ⟨200,72⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨1,1⟩ ⟨200,-84⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,1⟩ ⟨212,76⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨212,-20⟩ ⟨4,-3⟩ 3))))
private theorem c_0 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-196608) (851968) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨2,3⟩ ⟨208,-52⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨208,76⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,1⟩ ⟨208,76⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨2,3⟩ ⟨208,-68⟩ ⟨0,0⟩ 1) (.leaf ⟨-1,1⟩ ⟨208,76⟩ ⟨0,0⟩ 3)))
private theorem c_1 : checkTwoVarTree true (360448) (950272) (32768) (32768) (-196608) (851968) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitX2 t_0 t_1
private theorem c_2 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-196608) (851968) (65536) (65536) t_2 = true := combine_splitX2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨3,5⟩ ⟨200,-40⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨1,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨2,-1⟩ 4))) (.splitY3 (.leaf ⟨1,1⟩ ⟨200,-52⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨1,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨208,-16⟩ ⟨1,-1⟩ 2))))
private theorem c_3 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-65536) (851968) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨200,-56⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨204,-24⟩ ⟨4,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨1,-1⟩ 2))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨1,-1⟩ 2)))
private theorem c_4 : checkTwoVarTree true (360448) (950272) (32768) (32768) (-65536) (851968) (65536) (65536) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-65536) (851968) (65536) (65536) t_5 = true := combine_splitX2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitX3 t_2 t_5
private theorem c_6 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-131072) (851968) (131072) (65536) t_6 = true := combine_splitX3 (by decide) c_2 c_5
private def t_7 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨30,1⟩ ⟨0,0⟩ 6) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨55,6⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitY2 .skip (.leaf ⟨-1,8⟩ ⟨192,28⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,2⟩ ⟨55,6⟩ ⟨0,0⟩ 5)))) (.splitY3 (.leaf ⟨-1,2⟩ ⟨200,68⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨28,2⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨31,1⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4))))
private theorem c_7 : checkTwoVarTree true (278528) (933888) (16384) (16384) (-229376) (950272) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,3⟩ ⟨212,40⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨55,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,2⟩ ⟨74,8⟩ ⟨0,-1⟩ 5)) (.splitX2 (.leaf ⟨0,2⟩ ⟨57,6⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨30,2⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨65,0⟩ ⟨0,0⟩ 3))))
private theorem c_8 : checkTwoVarTree true (311296) (933888) (16384) (16384) (-229376) (950272) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-229376) (950272) (32768) (32768) t_9 = true := combine_splitX2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨-1,2⟩ ⟨200,84⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨-1,8⟩ ⟨204,20⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨30,2⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,2⟩ ⟨69,-1⟩ ⟨0,0⟩ 5))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨67,0⟩ ⟨0,0⟩ 4)))
private theorem c_10 : checkTwoVarTree true (278528) (933888) (16384) (16384) (-163840) (950272) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,8⟩ ⟨218,-8⟩ ⟨8,-5⟩ 3) (.splitX3 (.leaf ⟨0,2⟩ ⟨73,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨204,-4⟩ ⟨0,-1⟩ 3)))
private theorem c_11 : checkTwoVarTree true (311296) (933888) (16384) (16384) (-163840) (950272) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX2 t_10 t_11
private theorem c_12 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-163840) (950272) (32768) (32768) t_12 = true := combine_splitX2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitX3 t_9 t_12
private theorem c_13 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-196608) (950272) (65536) (32768) t_13 = true := combine_splitX3 (by decide) c_9 c_12
private def t_14 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨33,0⟩ ⟨0,0⟩ 3)))) .skip))) (.splitX2 (.splitY3 (.splitY2 .skip (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨35,-2⟩ ⟨0,0⟩ 4)))) .skip) (.splitY2 .skip (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨33,-1⟩ ⟨0,0⟩ 4) (.leaf ⟨0,2⟩ ⟨72,-7⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) .skip))))
private theorem c_14 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-196608) (1015808) (65536) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitY3 t_13 t_14
private theorem c_15 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-196608) (983040) (65536) (65536) t_15 = true := combine_splitY3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨-1,4⟩ ⟨200,32⟩ ⟨0,0⟩ 5) (.leaf ⟨0,4⟩ ⟨218,-48⟩ ⟨4,-3⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,2⟩ ⟨212,62⟩ ⟨2,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6))) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨204,-44⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨208,48⟩ ⟨2,-1⟩ 3)))
private theorem c_16 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-196608) (950272) (65536) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨31,0⟩ ⟨0,0⟩ 6)) (.splitX2 (.leaf ⟨0,1⟩ ⟨34,-2⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨200,76⟩ ⟨0,-1⟩ 3)) .skip))
private theorem c_17 : checkTwoVarTree true (278528) (966656) (16384) (16384) (-229376) (1015808) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨35,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,2⟩ ⟨204,60⟩ ⟨4,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨208,-8⟩ ⟨3,-5⟩ 4)))
private theorem c_18 : checkTwoVarTree true (311296) (966656) (16384) (16384) (-229376) (1015808) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-229376) (1015808) (32768) (32768) t_19 = true := combine_splitX2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,4⟩ ⟨216,4⟩ ⟨3,-1⟩ 3)) .skip) (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-36⟩ ⟨1,-1⟩ 3) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨212,4⟩ ⟨3,-3⟩ 3)))) (.splitY2 (.splitY3 (.leaf ⟨0,2⟩ ⟨204,-4⟩ ⟨1,-1⟩ 5) .skip) (.leaf ⟨0,0⟩ ⟨204,-36⟩ ⟨0,-1⟩ 5)))
private theorem c_20 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-163840) (1015808) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX3 t_19 t_20
private theorem c_21 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-196608) (1015808) (65536) (32768) t_21 = true := combine_splitX3 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .splitY3 t_16 t_21
private theorem c_22 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-196608) (983040) (65536) (65536) t_22 = true := combine_splitY3 (by decide) c_16 c_21
private def t_23 : TwoVarTree := .splitY2 t_15 t_22
private theorem c_23 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-196608) (983040) (65536) (65536) t_23 = true := combine_splitY2 (by decide) c_15 c_22
private def t_24 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨212,20⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨74,10⟩ ⟨0,-2⟩ 3) (.leaf ⟨0,2⟩ ⟨134,50⟩ ⟨1,-3⟩ 3)) (.leaf ⟨0,1⟩ ⟨35,1⟩ ⟨0,0⟩ 3))) (.leaf ⟨0,2⟩ ⟨204,38⟩ ⟨0,-1⟩ 8)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,2⟩ ⟨73,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨204,-36⟩ ⟨0,-1⟩ 3)))
private theorem c_24 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-229376) (950272) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨50,10⟩ ⟨0,0⟩ 7) (.leaf ⟨0,0⟩ ⟨208,76⟩ ⟨2,-1⟩ 3)) (.splitY2 (.leaf ⟨1,1⟩ ⟨200,84⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)))
private theorem c_25 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-163840) (950272) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-196608) (950272) (65536) (32768) t_26 = true := combine_splitX3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := (.splitY2 .skip (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨74,8⟩ ⟨0,-2⟩ 3)) (.leaf ⟨0,1⟩ ⟨72,6⟩ ⟨0,-2⟩ 4)) (.splitX2 (.leaf ⟨0,4⟩ ⟨204,-4⟩ ⟨0,-3⟩ 4) (.leaf ⟨-2,4⟩ ⟨184,84⟩ ⟨3,-4⟩ 3))) .skip))
private theorem c_27 : checkTwoVarTree true (344064) (933888) (16384) (16384) (-229376) (1015808) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨116,32⟩ ⟨1,-5⟩ 4)) (.splitX2 (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨51,18⟩ ⟨1,-2⟩ 3)) (.leaf ⟨0,4⟩ ⟨212,52⟩ ⟨3,-8⟩ 3))) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨35,3⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨34,-2⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨71,-4⟩ ⟨0,-2⟩ 4)) .skip))
private theorem c_28 : checkTwoVarTree true (376832) (933888) (16384) (16384) (-229376) (1015808) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX2 t_27 t_28
private theorem c_29 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-229376) (1015808) (32768) (32768) t_29 = true := combine_splitX2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,2⟩ ⟨55,6⟩ ⟨0,0⟩ 7)) (.splitX2 (.leaf ⟨0,1⟩ ⟨28,3⟩ ⟨0,0⟩ 5) (.leaf ⟨0,1⟩ ⟨31,1⟩ ⟨0,0⟩ 3))) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,2⟩ ⟨212,56⟩ ⟨3,-3⟩ 4)) .skip))
private theorem c_30 : checkTwoVarTree true (344064) (933888) (16384) (16384) (-163840) (1015808) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨30,3⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨35,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 5)) .skip) (.splitY3 (.leaf ⟨0,2⟩ ⟨204,60⟩ ⟨4,-5⟩ 6) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨67,0⟩ ⟨0,0⟩ 4))))
private theorem c_31 : checkTwoVarTree true (376832) (933888) (16384) (16384) (-163840) (1015808) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-163840) (1015808) (32768) (32768) t_32 = true := combine_splitX2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .splitX3 t_29 t_32
private theorem c_33 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-196608) (1015808) (65536) (32768) t_33 = true := combine_splitX3 (by decide) c_29 c_32
private def t_34 : TwoVarTree := .splitY3 t_26 t_33
private theorem c_34 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-196608) (983040) (65536) (65536) t_34 = true := combine_splitY3 (by decide) c_26 c_33
private def t_35 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,2⟩ ⟨216,88⟩ ⟨3,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨204,76⟩ ⟨1,0⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨204,44⟩ ⟨2,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,8⟩ ⟨5,-3⟩ 3)))
private theorem c_35 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-196608) (950272) (65536) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,2⟩ ⟨148,64⟩ ⟨3,-2⟩ 3)) .skip) (.splitY3 (.leaf ⟨0,2⟩ ⟨212,34⟩ ⟨3,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨3,-1⟩ 3))) (.splitY2 (.splitY3 (.leaf ⟨0,2⟩ ⟨212,44⟩ ⟨3,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨218,30⟩ ⟨7,-9⟩ 4)) (.leaf ⟨0,0⟩ ⟨212,54⟩ ⟨7,-6⟩ 3)))
private theorem c_36 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-229376) (1015808) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨208,0⟩ ⟨2,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨212,-4⟩ ⟨0,-1⟩ 5)) (.leaf ⟨0,0⟩ ⟨212,28⟩ ⟨2,-1⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨204,72⟩ ⟨2,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨216,48⟩ ⟨4,-1⟩ 3)))
private theorem c_37 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-163840) (1015808) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX3 t_36 t_37
private theorem c_38 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-196608) (1015808) (65536) (32768) t_38 = true := combine_splitX3 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitY3 t_35 t_38
private theorem c_39 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-196608) (983040) (65536) (65536) t_39 = true := combine_splitY3 (by decide) c_35 c_38
private def t_40 : TwoVarTree := .splitY2 t_34 t_39
private theorem c_40 : checkTwoVarTree true (360448) (950272) (32768) (32768) (-196608) (983040) (65536) (65536) t_40 = true := combine_splitY2 (by decide) c_34 c_39
private def t_41 : TwoVarTree := .splitX2 t_23 t_40
private theorem c_41 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-196608) (983040) (65536) (65536) t_41 = true := combine_splitX2 (by decide) c_23 c_40
private def t_42 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨150,16⟩ ⟨3,-1⟩ 2) (.splitX3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,8⟩ ⟨218,-16⟩ ⟨13,-7⟩ 4))) (.leaf ⟨0,0⟩ ⟨152,10⟩ ⟨1,-1⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,2⟩ ⟨148,8⟩ ⟨2,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨150,14⟩ ⟨1,-1⟩ 3))) (.leaf ⟨0,0⟩ ⟨148,6⟩ ⟨3,-1⟩ 3)))
private theorem c_42 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-98304) (950272) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,2⟩ ⟨212,-24⟩ ⟨7,-3⟩ 5)) (.leaf ⟨0,0⟩ ⟨192,-4⟩ ⟨7,-3⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨204,-16⟩ ⟨2,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨6,-3⟩ 3)))
private theorem c_43 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-32768) (950272) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitX3 t_42 t_43
private theorem c_44 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-65536) (950272) (65536) (32768) t_44 = true := combine_splitX3 (by decide) c_42 c_43
private def t_45 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨67,0⟩ ⟨0,0⟩ 3))) .skip)) (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨31,1⟩ ⟨0,0⟩ 5)) (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨70,-2⟩ ⟨0,0⟩ 4))) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨67,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨1,0⟩ 3)) .skip)))
private theorem c_45 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-98304) (1015808) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 (.leaf ⟨0,2⟩ ⟨148,-8⟩ ⟨3,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨2,-1⟩ 4)) .skip)) (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,4⟩ ⟨208,8⟩ ⟨7,-2⟩ 3))) .skip) (.splitY3 (.leaf ⟨0,0⟩ ⟨208,0⟩ ⟨2,-1⟩ 4) .skip)))
private theorem c_46 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-32768) (1015808) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX3 t_45 t_46
private theorem c_47 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-65536) (1015808) (65536) (32768) t_47 = true := combine_splitX3 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .splitY3 t_44 t_47
private theorem c_48 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-65536) (983040) (65536) (65536) t_48 = true := combine_splitY3 (by decide) c_44 c_47
private def t_49 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨3,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨5,-3⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨7,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨6,-3⟩ 2)))
private theorem c_49 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-65536) (950272) (65536) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨148,8⟩ ⟨1,-1⟩ 4) .skip) (.splitY3 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨204,32⟩ ⟨2,-1⟩ 4))) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨140,42⟩ ⟨3,-1⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,2⟩ ⟨204,20⟩ ⟨1,0⟩ 5))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨150,32⟩ ⟨5,-1⟩ 3))))
private theorem c_50 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-98304) (1015808) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨32,0⟩ ⟨3,-1⟩ 7) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨15,-5⟩ 2)) (.splitX3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨204,24⟩ ⟨10,-3⟩ 3)) (.splitY3 (.leaf ⟨0,0⟩ ⟨48,0⟩ ⟨7,-2⟩ 5) .skip)))
private theorem c_51 : checkTwoVarTree true (278528) (966656) (16384) (16384) (-32768) (1015808) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨14,-5⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨204,28⟩ ⟨2,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨204,-16⟩ ⟨2,-1⟩ 4))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨160,0⟩ ⟨14,-5⟩ 4)))
private theorem c_52 : checkTwoVarTree true (311296) (966656) (16384) (16384) (-32768) (1015808) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX2 t_51 t_52
private theorem c_53 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-32768) (1015808) (32768) (32768) t_53 = true := combine_splitX2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitX3 t_50 t_53
private theorem c_54 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-65536) (1015808) (65536) (32768) t_54 = true := combine_splitX3 (by decide) c_50 c_53
private def t_55 : TwoVarTree := .splitY3 t_49 t_54
private theorem c_55 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-65536) (983040) (65536) (65536) t_55 = true := combine_splitY3 (by decide) c_49 c_54
private def t_56 : TwoVarTree := .splitY2 t_48 t_55
private theorem c_56 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-65536) (983040) (65536) (65536) t_56 = true := combine_splitY2 (by decide) c_48 c_55
private def t_57 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,4⟩ ⟨216,-6⟩ ⟨5,-3⟩ 6) (.leaf ⟨0,0⟩ ⟨200,44⟩ ⟨2,-1⟩ 2)) (.splitY2 (.leaf ⟨0,0⟩ ⟨204,-20⟩ ⟨2,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨7,-3⟩ 6) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨5,-3⟩ 4)))
private theorem c_57 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-65536) (950272) (65536) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨67,-1⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 6)) .skip) (.splitY3 (.leaf ⟨0,0⟩ ⟨212,76⟩ ⟨2,-1⟩ 4) .skip))
private theorem c_58 : checkTwoVarTree true (344064) (933888) (16384) (16384) (-98304) (1015808) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,4⟩ ⟨152,4⟩ ⟨3,-3⟩ 4) (.leaf ⟨2,2⟩ ⟨214,-16⟩ ⟨2,-1⟩ 3)) .skip) (.splitY3 (.leaf ⟨2,4⟩ ⟨218,-12⟩ ⟨8,-5⟩ 3) (.splitX3 (.leaf ⟨0,2⟩ ⟨148,6⟩ ⟨3,-3⟩ 7) (.leaf ⟨0,2⟩ ⟨204,-4⟩ ⟨1,0⟩ 4))))
private theorem c_59 : checkTwoVarTree true (376832) (933888) (16384) (16384) (-98304) (1015808) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX2 t_58 t_59
private theorem c_60 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-98304) (1015808) (32768) (32768) t_60 = true := combine_splitX2 (by decide) c_58 c_59
private def t_61 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨148,8⟩ ⟨1,-1⟩ 4)) .skip) (.splitY3 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 5) (.splitX3 (.splitX2 .skip (.leaf ⟨0,4⟩ ⟨152,-12⟩ ⟨6,-5⟩ 4)) (.splitX2 .skip (.leaf ⟨0,2⟩ ⟨212,28⟩ ⟨3,-2⟩ 3)))))
private theorem c_61 : checkTwoVarTree true (344064) (933888) (16384) (16384) (-32768) (1015808) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨152,48⟩ ⟨3,-1⟩ 4) .skip) (.splitY3 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨200,-44⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨148,42⟩ ⟨3,-1⟩ 4))))
private theorem c_62 : checkTwoVarTree true (376832) (933888) (16384) (16384) (-32768) (1015808) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitX2 t_61 t_62
private theorem c_63 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-32768) (1015808) (32768) (32768) t_63 = true := combine_splitX2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitX3 t_60 t_63
private theorem c_64 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-65536) (1015808) (65536) (32768) t_64 = true := combine_splitX3 (by decide) c_60 c_63
private def t_65 : TwoVarTree := .splitY3 t_57 t_64
private theorem c_65 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-65536) (983040) (65536) (65536) t_65 = true := combine_splitY3 (by decide) c_57 c_64
private def t_66 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨204,4⟩ ⟨6,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨1,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)))
private theorem c_66 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-65536) (950272) (65536) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨184,44⟩ ⟨4,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨148,58⟩ ⟨3,-1⟩ 6)) (.leaf ⟨0,0⟩ ⟨150,32⟩ ⟨5,-1⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨218,-36⟩ ⟨4,-3⟩ 8) (.leaf ⟨0,0⟩ ⟨204,48⟩ ⟨10,-3⟩ 3)))
private theorem c_67 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-98304) (1015808) (32768) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨0,0⟩ ⟨150,16⟩ ⟨5,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,16⟩ ⟨14,-5⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 4))) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨7,-3⟩ 3)))
private theorem c_68 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-32768) (1015808) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitX3 t_67 t_68
private theorem c_69 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-65536) (1015808) (65536) (32768) t_69 = true := combine_splitX3 (by decide) c_67 c_68
private def t_70 : TwoVarTree := .splitY3 t_66 t_69
private theorem c_70 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-65536) (983040) (65536) (65536) t_70 = true := combine_splitY3 (by decide) c_66 c_69
private def t_71 : TwoVarTree := .splitY2 t_65 t_70
private theorem c_71 : checkTwoVarTree true (360448) (950272) (32768) (32768) (-65536) (983040) (65536) (65536) t_71 = true := combine_splitY2 (by decide) c_65 c_70
private def t_72 : TwoVarTree := .splitX2 t_56 t_71
private theorem c_72 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-65536) (983040) (65536) (65536) t_72 = true := combine_splitX2 (by decide) c_56 c_71
private def t_73 : TwoVarTree := .splitX3 t_41 t_72
private theorem c_73 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-131072) (983040) (131072) (65536) t_73 = true := combine_splitX3 (by decide) c_41 c_72
private def t_74 : TwoVarTree := .splitY3 t_6 t_73
private theorem c_74 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-131072) (917504) (131072) (131072) t_74 = true := combine_splitY3 (by decide) c_6 c_73
private def t_75 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨-5,15⟩ ⟨128,0⟩ ⟨0,0⟩ 1) (.leaf ⟨0,0⟩ ⟨204,28⟩ ⟨1,-1⟩ 2)) .skip) (.splitY2 (.leaf ⟨-1,1⟩ ⟨212,76⟩ ⟨0,0⟩ 2) .skip)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨208,-16⟩ ⟨2,-1⟩ 3) .skip) (.splitY2 (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨1,-1⟩ 2) .skip)))
private theorem c_75 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (-131072) (851968) (131072) (65536) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨184,84⟩ ⟨3,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨192,-76⟩ ⟨4,-5⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨204,4⟩ ⟨6,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)))
private theorem c_76 : checkTwoVarTree true (294912) (999424) (32768) (16384) (-196608) (950272) (65536) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨214,-36⟩ ⟨2,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨208,-28⟩ ⟨8,-5⟩ 3)) (.leaf ⟨0,0⟩ ⟨204,-4⟩ ⟨2,-1⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨152,34⟩ ⟨3,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨204,-20⟩ ⟨2,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))))
private theorem c_77 : checkTwoVarTree true (294912) (999424) (32768) (16384) (-196608) (1015808) (65536) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitY3 t_76 t_77
private theorem c_78 : checkTwoVarTree true (294912) (999424) (32768) (16384) (-196608) (983040) (65536) (65536) t_78 = true := combine_splitY3 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .skip
private theorem c_79 : checkTwoVarTree true (294912) (1032192) (32768) (16384) (-196608) (983040) (65536) (65536) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitY2 t_78 t_79
private theorem c_80 : checkTwoVarTree true (294912) (1015808) (32768) (32768) (-196608) (983040) (65536) (65536) t_80 = true := combine_splitY2 (by decide) c_78 c_79
private def t_81 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨204,0⟩ ⟨3,-2⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨204,-40⟩ ⟨7,-6⟩ 5) (.leaf ⟨0,0⟩ ⟨200,-40⟩ ⟨7,-6⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-32⟩ ⟨6,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-32⟩ ⟨6,-5⟩ 3)))) .skip)
private theorem c_81 : checkTwoVarTree true (360448) (1015808) (32768) (32768) (-196608) (983040) (65536) (65536) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX2 t_80 t_81
private theorem c_82 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (-196608) (983040) (65536) (65536) t_82 = true := combine_splitX2 (by decide) c_80 c_81
private def t_83 : TwoVarTree := (.splitX3 (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨204,-16⟩ ⟨1,-1⟩ 2))
private theorem c_83 : checkTwoVarTree true (294912) (999424) (32768) (16384) (-65536) (950272) (65536) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨144,8⟩ ⟨14,-5⟩ 3)) (.leaf ⟨0,0⟩ ⟨176,-4⟩ ⟨10,-5⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨7,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-5⟩ 4)) (.leaf ⟨0,0⟩ ⟨184,-4⟩ ⟨11,-5⟩ 5)))
private theorem c_84 : checkTwoVarTree true (294912) (999424) (32768) (16384) (-65536) (1015808) (65536) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitY3 t_83 t_84
private theorem c_85 : checkTwoVarTree true (294912) (999424) (32768) (16384) (-65536) (983040) (65536) (65536) t_85 = true := combine_splitY3 (by decide) c_83 c_84
private def t_86 : TwoVarTree := .skip
private theorem c_86 : checkTwoVarTree true (294912) (1032192) (32768) (16384) (-65536) (983040) (65536) (65536) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitY2 t_85 t_86
private theorem c_87 : checkTwoVarTree true (294912) (1015808) (32768) (32768) (-65536) (983040) (65536) (65536) t_87 = true := combine_splitY2 (by decide) c_85 c_86
private def t_88 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨208,4⟩ ⟨2,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨5,-3⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨5,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨8,-3⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨6,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨5,-3⟩ 2)))) .skip)
private theorem c_88 : checkTwoVarTree true (360448) (1015808) (32768) (32768) (-65536) (983040) (65536) (65536) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitX2 t_87 t_88
private theorem c_89 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (-65536) (983040) (65536) (65536) t_89 = true := combine_splitX2 (by decide) c_87 c_88
private def t_90 : TwoVarTree := .splitX3 t_82 t_89
private theorem c_90 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (-131072) (983040) (131072) (65536) t_90 = true := combine_splitX3 (by decide) c_82 c_89
private def t_91 : TwoVarTree := .splitY3 t_75 t_90
private theorem c_91 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (-131072) (917504) (131072) (131072) t_91 = true := combine_splitY3 (by decide) c_75 c_90
private def t_92 : TwoVarTree := .splitY2 t_74 t_91
private theorem c_92 : checkTwoVarTree true (327680) (983040) (65536) (65536) (-131072) (917504) (131072) (131072) t_92 = true := combine_splitY2 (by decide) c_74 c_91
private def t_93 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨148,-36⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨1,1⟩ ⟨200,84⟩ ⟨0,0⟩ 2) (.leaf ⟨1,1⟩ ⟨200,84⟩ ⟨0,0⟩ 2))) (.leaf ⟨1,1⟩ ⟨200,84⟩ ⟨0,0⟩ 2)) (.splitY2 (.leaf ⟨2,1⟩ ⟨204,-68⟩ ⟨0,0⟩ 2) .skip))
private theorem c_93 : checkTwoVarTree true (458752) (950272) (65536) (32768) (-196608) (851968) (65536) (65536) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨204,28⟩ ⟨1,-1⟩ 2)) (.leaf ⟨0,0⟩ ⟨208,28⟩ ⟨2,-1⟩ 2)) (.leaf ⟨2,1⟩ ⟨204,-68⟩ ⟨0,0⟩ 3))
private theorem c_94 : checkTwoVarTree true (458752) (950272) (65536) (32768) (-65536) (851968) (65536) (65536) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitX3 t_93 t_94
private theorem c_95 : checkTwoVarTree true (458752) (950272) (65536) (32768) (-131072) (851968) (131072) (65536) t_95 = true := combine_splitX3 (by decide) c_93 c_94
private def t_96 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,2⟩ ⟨200,88⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨206,-74⟩ ⟨0,-1⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨212,-60⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨2,1⟩ ⟨212,-76⟩ ⟨0,0⟩ 2)))
private theorem c_96 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-196608) (950272) (65536) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨74,20⟩ ⟨1,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨84,16⟩ ⟨1,-3⟩ 2)) (.leaf ⟨0,0⟩ ⟨33,-1⟩ ⟨0,-1⟩ 6)) .skip) (.splitY3 (.leaf ⟨0,0⟩ ⟨188,16⟩ ⟨1,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨216,-6⟩ ⟨4,-7⟩ 4))) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨69,-7⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨160,-36⟩ ⟨2,-7⟩ 5)) (.leaf ⟨0,0⟩ ⟨148,-4⟩ ⟨3,-5⟩ 5)))
private theorem c_97 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-229376) (1015808) (32768) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨200,74⟩ ⟨4,-7⟩ 4) (.leaf ⟨0,4⟩ ⟨212,82⟩ ⟨7,-6⟩ 3)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨212,90⟩ ⟨7,-6⟩ 3) (.leaf ⟨0,2⟩ ⟨204,68⟩ ⟨3,-1⟩ 3)))
private theorem c_98 : checkTwoVarTree true (409600) (933888) (16384) (16384) (-163840) (1015808) (32768) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,4⟩ ⟨218,76⟩ ⟨7,-6⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨152,-2⟩ ⟨3,-7⟩ 3) (.leaf ⟨0,4⟩ ⟨214,68⟩ ⟨7,-5⟩ 3))) (.leaf ⟨0,0⟩ ⟨212,76⟩ ⟨7,-6⟩ 5))
private theorem c_99 : checkTwoVarTree true (442368) (933888) (16384) (16384) (-163840) (1015808) (32768) (32768) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitX2 t_98 t_99
private theorem c_100 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-163840) (1015808) (32768) (32768) t_100 = true := combine_splitX2 (by decide) c_98 c_99
private def t_101 : TwoVarTree := .splitX3 t_97 t_100
private theorem c_101 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-196608) (1015808) (65536) (32768) t_101 = true := combine_splitX3 (by decide) c_97 c_100
private def t_102 : TwoVarTree := .splitY3 t_96 t_101
private theorem c_102 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-196608) (983040) (65536) (65536) t_102 = true := combine_splitY3 (by decide) c_96 c_101
private def t_103 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨140,62⟩ ⟨3,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨204,36⟩ ⟨3,-2⟩ 3))
private theorem c_103 : checkTwoVarTree true (425984) (966656) (32768) (16384) (-196608) (950272) (65536) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨148,4⟩ ⟨3,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨136,-28⟩ ⟨3,-3⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨212,48⟩ ⟨7,-6⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨204,36⟩ ⟨3,-2⟩ 3)))
private theorem c_104 : checkTwoVarTree true (425984) (966656) (32768) (16384) (-196608) (1015808) (65536) (32768) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitY3 t_103 t_104
private theorem c_105 : checkTwoVarTree true (425984) (966656) (32768) (16384) (-196608) (983040) (65536) (65536) t_105 = true := combine_splitY3 (by decide) c_103 c_104
private def t_106 : TwoVarTree := .splitY2 t_102 t_105
private theorem c_106 : checkTwoVarTree true (425984) (950272) (32768) (32768) (-196608) (983040) (65536) (65536) t_106 = true := combine_splitY2 (by decide) c_102 c_105
private def t_107 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨212,-72⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,1⟩ ⟨212,-68⟩ ⟨0,0⟩ 3))
private theorem c_107 : checkTwoVarTree true (491520) (933888) (32768) (16384) (-196608) (950272) (65536) (32768) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨200,30⟩ ⟨5,-6⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨192,-4⟩ ⟨5,-6⟩ 5)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨154,12⟩ ⟨3,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨140,-24⟩ ⟨3,-3⟩ 4)))
private theorem c_108 : checkTwoVarTree true (491520) (933888) (32768) (16384) (-196608) (1015808) (65536) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitY3 t_107 t_108
private theorem c_109 : checkTwoVarTree true (491520) (933888) (32768) (16384) (-196608) (983040) (65536) (65536) t_109 = true := combine_splitY3 (by decide) c_107 c_108
private def t_110 : TwoVarTree := .skip
private theorem c_110 : checkTwoVarTree true (491520) (966656) (32768) (16384) (-196608) (983040) (65536) (65536) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := .splitY2 t_109 t_110
private theorem c_111 : checkTwoVarTree true (491520) (950272) (32768) (32768) (-196608) (983040) (65536) (65536) t_111 = true := combine_splitY2 (by decide) c_109 c_110
private def t_112 : TwoVarTree := .splitX2 t_106 t_111
private theorem c_112 : checkTwoVarTree true (458752) (950272) (65536) (32768) (-196608) (983040) (65536) (65536) t_112 = true := combine_splitX2 (by decide) c_106 c_111
private def t_113 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,12⟩ ⟨6,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨200,12⟩ ⟨5,-3⟩ 2)) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,4⟩ ⟨6,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)))
private theorem c_113 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-65536) (950272) (65536) (32768) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,4⟩ ⟨218,72⟩ ⟨8,-5⟩ 4) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨0,1⟩ ⟨67,1⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,4⟩ ⟨218,32⟩ ⟨8,-5⟩ 4)))
private theorem c_114 : checkTwoVarTree true (409600) (933888) (16384) (16384) (-98304) (1015808) (32768) (32768) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨2,4⟩ ⟨218,48⟩ ⟨7,-5⟩ 6)) (.leaf ⟨0,2⟩ ⟨214,78⟩ ⟨8,-3⟩ 4))
private theorem c_115 : checkTwoVarTree true (442368) (933888) (16384) (16384) (-98304) (1015808) (32768) (32768) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := .splitX2 t_114 t_115
private theorem c_116 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-98304) (1015808) (32768) (32768) t_116 = true := combine_splitX2 (by decide) c_114 c_115
private def t_117 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨204,56⟩ ⟨6,-1⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨204,-52⟩ ⟨0,-1⟩ 8) (.leaf ⟨0,0⟩ ⟨192,-60⟩ ⟨1,-2⟩ 6))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨148,34⟩ ⟨7,-3⟩ 5)))
private theorem c_117 : checkTwoVarTree true (409600) (933888) (16384) (16384) (-32768) (1015808) (32768) (32768) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨204,-36⟩ ⟨4,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨208,60⟩ ⟨10,-3⟩ 3))) (.leaf ⟨0,0⟩ ⟨200,84⟩ ⟨6,-1⟩ 3))
private theorem c_118 : checkTwoVarTree true (442368) (933888) (16384) (16384) (-32768) (1015808) (32768) (32768) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := .splitX2 t_117 t_118
private theorem c_119 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-32768) (1015808) (32768) (32768) t_119 = true := combine_splitX2 (by decide) c_117 c_118
private def t_120 : TwoVarTree := .splitX3 t_116 t_119
private theorem c_120 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-65536) (1015808) (65536) (32768) t_120 = true := combine_splitX3 (by decide) c_116 c_119
private def t_121 : TwoVarTree := .splitY3 t_113 t_120
private theorem c_121 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-65536) (983040) (65536) (65536) t_121 = true := combine_splitY3 (by decide) c_113 c_120
private def t_122 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨204,0⟩ ⟨3,-2⟩ 2) (.leaf ⟨0,0⟩ ⟨208,4⟩ ⟨2,-1⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨218,30⟩ ⟨8,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨184,-16⟩ ⟨6,-5⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨5,-3⟩ 6) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨8,-3⟩ 3))))
private theorem c_122 : checkTwoVarTree true (425984) (966656) (32768) (16384) (-65536) (983040) (65536) (65536) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := .splitY2 t_121 t_122
private theorem c_123 : checkTwoVarTree true (425984) (950272) (32768) (32768) (-65536) (983040) (65536) (65536) t_123 = true := combine_splitY2 (by decide) c_121 c_122
private def t_124 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨204,24⟩ ⟨3,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨204,0⟩ ⟨3,-2⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨216,58⟩ ⟨7,-4⟩ 6) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨200,24⟩ ⟨3,-2⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨204,-12⟩ ⟨2,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,16⟩ ⟨9,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨200,-44⟩ ⟨4,-3⟩ 3)))) .skip)
private theorem c_124 : checkTwoVarTree true (491520) (950272) (32768) (32768) (-65536) (983040) (65536) (65536) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := .splitX2 t_123 t_124
private theorem c_125 : checkTwoVarTree true (458752) (950272) (65536) (32768) (-65536) (983040) (65536) (65536) t_125 = true := combine_splitX2 (by decide) c_123 c_124
private def t_126 : TwoVarTree := .splitX3 t_112 t_125
private theorem c_126 : checkTwoVarTree true (458752) (950272) (65536) (32768) (-131072) (983040) (131072) (65536) t_126 = true := combine_splitX3 (by decide) c_112 c_125
private def t_127 : TwoVarTree := .splitY3 t_95 t_126
private theorem c_127 : checkTwoVarTree true (458752) (950272) (65536) (32768) (-131072) (917504) (131072) (131072) t_127 = true := combine_splitY3 (by decide) c_95 c_126
private def t_128 : TwoVarTree := .skip
private theorem c_128 : checkTwoVarTree true (458752) (1015808) (65536) (32768) (-131072) (917504) (131072) (131072) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := .splitY2 t_127 t_128
private theorem c_129 : checkTwoVarTree true (458752) (983040) (65536) (65536) (-131072) (917504) (131072) (131072) t_129 = true := combine_splitY2 (by decide) c_127 c_128
private def t_130 : TwoVarTree := .splitX2 t_92 t_129
private theorem c_130 : checkTwoVarTree true (393216) (983040) (131072) (65536) (-131072) (917504) (131072) (131072) t_130 = true := combine_splitX2 (by decide) c_92 c_129

def s3_tree_299 : TwoVarTree := t_130
theorem s3_cert_299 : checkTwoVarTree true (393216) (983040) (131072) (65536) (-131072) (917504) (131072) (131072) s3_tree_299 = true := c_130

end DualSmale
