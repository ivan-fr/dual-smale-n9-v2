import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨164,-16⟩ ⟨0,-3⟩ 4) (.splitX3 (.leaf ⟨1,2⟩ ⟨62,-20⟩ ⟨0,-2⟩ 3) (.leaf ⟨0,1⟩ ⟨164,0⟩ ⟨0,-3⟩ 3))) (.leaf ⟨0,1⟩ ⟨164,0⟩ ⟨0,-3⟩ 5)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨160,0⟩ ⟨1,-3⟩ 3) (.leaf ⟨0,2⟩ ⟨106,16⟩ ⟨1,-2⟩ 7)) (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨1,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨152,-38⟩ ⟨0,-3⟩ 4))))
private theorem c_0 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-491520) (819200) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨43,2⟩ ⟨0,-1⟩ 8) (.leaf ⟨0,0⟩ ⟨192,-72⟩ ⟨-1,-2⟩ 2)) (.leaf ⟨0,0⟩ ⟨208,16⟩ ⟨1,-4⟩ 6))
private theorem c_1 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-425984) (819200) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitX3 t_0 t_1
private theorem c_2 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-458752) (819200) (65536) (32768) t_2 = true := combine_splitX3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨1,6⟩ ⟨214,-28⟩ ⟨2,-9⟩ 3) (.leaf ⟨1,6⟩ ⟨218,4⟩ ⟨4,-9⟩ 3))) (.splitX3 (.leaf ⟨0,4⟩ ⟨208,-16⟩ ⟨2,-7⟩ 5) (.leaf ⟨0,2⟩ ⟨216,-24⟩ ⟨1,-8⟩ 3)))
private theorem c_3 : checkTwoVarTree true (278528) (933888) (16384) (16384) (-491520) (868352) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,3⟩ ⟨210,-18⟩ ⟨1,-7⟩ 3) (.leaf ⟨-1,2⟩ ⟨182,36⟩ ⟨3,-5⟩ 4)) (.leaf ⟨0,2⟩ ⟨170,16⟩ ⟨2,-5⟩ 3)) (.splitX3 (.leaf ⟨-2,7⟩ ⟨210,4⟩ ⟨3,-5⟩ 4) (.leaf ⟨0,1⟩ ⟨112,0⟩ ⟨1,-3⟩ 2)))
private theorem c_4 : checkTwoVarTree true (311296) (933888) (16384) (16384) (-491520) (868352) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-491520) (868352) (32768) (16384) t_5 = true := combine_splitX2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨214,-10⟩ ⟨3,-10⟩ 5))))
private theorem c_6 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-491520) (901120) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY3 t_5 t_6
private theorem c_7 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-491520) (884736) (32768) (32768) t_7 = true := combine_splitY3 (by decide) c_5 c_6
private def t_8 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨142,0⟩ ⟨0,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨32,0⟩ ⟨0,-1⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨-1,3⟩ ⟨194,4⟩ ⟨1,-10⟩ 3) (.leaf ⟨0,1⟩ ⟨62,0⟩ ⟨0,-2⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨184,0⟩ ⟨0,-5⟩ 4) (.splitX3 (.leaf ⟨0,2⟩ ⟨210,-8⟩ ⟨1,-9⟩ 8) (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨0,-3⟩ 5))))
private theorem c_8 : checkTwoVarTree true (278528) (933888) (16384) (16384) (-425984) (884736) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,-56⟩ ⟨-1,-3⟩ 5) (.leaf ⟨0,0⟩ ⟨212,-24⟩ ⟨0,-5⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨1,6⟩ ⟨218,-4⟩ ⟨4,-11⟩ 3) (.leaf ⟨0,8⟩ ⟨186,-12⟩ ⟨4,-9⟩ 3)) (.splitX2 (.leaf ⟨0,2⟩ ⟨150,16⟩ ⟨2,-7⟩ 2) (.leaf ⟨0,0⟩ ⟨116,16⟩ ⟨1,-4⟩ 3))))
private theorem c_9 : checkTwoVarTree true (311296) (925696) (16384) (8192) (-425984) (884736) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-32⟩ ⟨0,-5⟩ 3) (.splitX3 (.leaf ⟨0,1⟩ ⟨92,8⟩ ⟨1,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨120,-8⟩ ⟨0,-3⟩ 3)))
private theorem c_10 : checkTwoVarTree true (311296) (942080) (16384) (8192) (-425984) (884736) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (311296) (933888) (16384) (16384) (-425984) (884736) (32768) (32768) t_11 = true := combine_splitY2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitX2 t_8 t_11
private theorem c_12 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-425984) (884736) (32768) (32768) t_12 = true := combine_splitX2 (by decide) c_8 c_11
private def t_13 : TwoVarTree := .splitX3 t_7 t_12
private theorem c_13 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-458752) (884736) (65536) (32768) t_13 = true := combine_splitX3 (by decide) c_7 c_12
private def t_14 : TwoVarTree := .splitY3 t_2 t_13
private theorem c_14 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-458752) (851968) (65536) (65536) t_14 = true := combine_splitY3 (by decide) c_2 c_13
private def t_15 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-32⟩ ⟨0,-3⟩ 6) (.leaf ⟨0,0⟩ ⟨184,-8⟩ ⟨1,-3⟩ 3)) (.splitX2 (.leaf ⟨-1,1⟩ ⟨148,44⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)))
private theorem c_15 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-458752) (819200) (65536) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,2⟩ ⟨214,-22⟩ ⟨1,-7⟩ 6) (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨102,2⟩ ⟨1,-4⟩ 2) (.leaf ⟨0,3⟩ ⟨118,16⟩ ⟨2,-3⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨33,-8⟩ ⟨0,-1⟩ 6) (.leaf ⟨0,1⟩ ⟨57,-15⟩ ⟨0,-2⟩ 6)))
private theorem c_16 : checkTwoVarTree true (278528) (966656) (16384) (16384) (-491520) (884736) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨168,-32⟩ ⟨0,-3⟩ 3) (.splitX3 (.leaf ⟨0,3⟩ ⟨154,0⟩ ⟨3,-5⟩ 3) (.leaf ⟨0,1⟩ ⟨100,0⟩ ⟨1,-3⟩ 3))) (.leaf ⟨0,1⟩ ⟨200,-56⟩ ⟨0,-7⟩ 7))
private theorem c_17 : checkTwoVarTree true (311296) (966656) (16384) (16384) (-491520) (884736) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX2 t_16 t_17
private theorem c_18 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-491520) (884736) (32768) (32768) t_18 = true := combine_splitX2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-32⟩ ⟨0,-5⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨160,16⟩ ⟨1,-5⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-3⟩ 3))) (.leaf ⟨0,0⟩ ⟨40,0⟩ ⟨0,-1⟩ 6)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨208,16⟩ ⟨2,-5⟩ 2) (.leaf ⟨0,0⟩ ⟨192,-22⟩ ⟨0,-5⟩ 4)) (.leaf ⟨0,0⟩ ⟨69,-7⟩ ⟨0,-1⟩ 3)))
private theorem c_19 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-425984) (884736) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX3 t_18 t_19
private theorem c_20 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-458752) (884736) (65536) (32768) t_20 = true := combine_splitX3 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitY3 t_15 t_20
private theorem c_21 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-458752) (851968) (65536) (65536) t_21 = true := combine_splitY3 (by decide) c_15 c_20
private def t_22 : TwoVarTree := .splitY2 t_14 t_21
private theorem c_22 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-458752) (851968) (65536) (65536) t_22 = true := combine_splitY2 (by decide) c_14 c_21
private def t_23 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨90,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨88,-16⟩ ⟨0,-1⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨104,-20⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨192,0⟩ ⟨1,-2⟩ 2))) (.splitX2 (.leaf ⟨0,0⟩ ⟨212,-12⟩ ⟨1,-4⟩ 3) (.leaf ⟨0,1⟩ ⟨212,68⟩ ⟨0,0⟩ 3)))
private theorem c_23 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-458752) (819200) (65536) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,2⟩ ⟨154,-32⟩ ⟨1,-4⟩ 4) (.leaf ⟨0,2⟩ ⟨212,-32⟩ ⟨1,-5⟩ 3)) (.splitX3 .skip (.leaf ⟨0,2⟩ ⟨186,-12⟩ ⟨2,-7⟩ 6))) (.splitY3 (.leaf ⟨0,2⟩ ⟨212,-36⟩ ⟨1,-5⟩ 4) (.splitX3 (.leaf ⟨0,2⟩ ⟨186,-12⟩ ⟨1,-4⟩ 4) (.leaf ⟨-1,3⟩ ⟨210,10⟩ ⟨3,-7⟩ 3))))
private theorem c_24 : checkTwoVarTree true (344064) (933888) (16384) (16384) (-491520) (884736) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨208,14⟩ ⟨1,-3⟩ 4) (.splitX3 (.leaf ⟨0,4⟩ ⟨218,32⟩ ⟨5,-6⟩ 3) (.leaf ⟨2,0⟩ ⟨190,-36⟩ ⟨1,-5⟩ 4))) (.leaf ⟨1,2⟩ ⟨216,-6⟩ ⟨1,-5⟩ 4))
private theorem c_25 : checkTwoVarTree true (376832) (933888) (16384) (16384) (-491520) (884736) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX2 t_24 t_25
private theorem c_26 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-491520) (884736) (32768) (32768) t_26 = true := combine_splitX2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨168,-16⟩ ⟨0,-3⟩ 4) (.splitX3 (.leaf ⟨0,1⟩ ⟨184,-16⟩ ⟨1,-6⟩ 4) (.leaf ⟨0,0⟩ ⟨144,10⟩ ⟨1,-4⟩ 5))) (.splitY3 (.leaf ⟨0,0⟩ ⟨176,-56⟩ ⟨0,-3⟩ 2) (.splitX3 (.leaf ⟨0,1⟩ ⟨124,0⟩ ⟨1,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨184,0⟩ ⟨1,-4⟩ 3))))
private theorem c_27 : checkTwoVarTree true (344064) (933888) (16384) (16384) (-425984) (884736) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨176,-56⟩ ⟨0,-3⟩ 2) (.leaf ⟨0,1⟩ ⟨176,-18⟩ ⟨0,-3⟩ 5)) (.leaf ⟨0,0⟩ ⟨79,-5⟩ ⟨0,-1⟩ 5))
private theorem c_28 : checkTwoVarTree true (376832) (933888) (16384) (16384) (-425984) (884736) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX2 t_27 t_28
private theorem c_29 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-425984) (884736) (32768) (32768) t_29 = true := combine_splitX2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitX3 t_26 t_29
private theorem c_30 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-458752) (884736) (65536) (32768) t_30 = true := combine_splitX3 (by decide) c_26 c_29
private def t_31 : TwoVarTree := .splitY3 t_23 t_30
private theorem c_31 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-458752) (851968) (65536) (65536) t_31 = true := combine_splitY3 (by decide) c_23 c_30
private def t_32 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-32⟩ ⟨1,-3⟩ 3) (.leaf ⟨1,1⟩ ⟨212,24⟩ ⟨0,0⟩ 2)) (.leaf ⟨-1,1⟩ ⟨204,72⟩ ⟨0,0⟩ 3))
private theorem c_32 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-458752) (819200) (65536) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨148,16⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,1⟩ ⟨208,0⟩ ⟨2,-5⟩ 4)) (.leaf ⟨0,1⟩ ⟨184,-8⟩ ⟨1,-3⟩ 3)) (.splitY2 (.leaf ⟨0,1⟩ ⟨200,-48⟩ ⟨1,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨176,-84⟩ ⟨0,-3⟩ 4))) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨192,-16⟩ ⟨0,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨204,-14⟩ ⟨1,-3⟩ 2)) (.leaf ⟨0,0⟩ ⟨88,-36⟩ ⟨0,-1⟩ 4)))
private theorem c_33 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-458752) (884736) (65536) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY3 t_32 t_33
private theorem c_34 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-458752) (851968) (65536) (65536) t_34 = true := combine_splitY3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitY2 t_31 t_34
private theorem c_35 : checkTwoVarTree true (360448) (950272) (32768) (32768) (-458752) (851968) (65536) (65536) t_35 = true := combine_splitY2 (by decide) c_31 c_34
private def t_36 : TwoVarTree := .splitX2 t_22 t_35
private theorem c_36 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-458752) (851968) (65536) (65536) t_36 = true := combine_splitX2 (by decide) c_22 c_35
private def t_37 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨200,-72⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨148,60⟩ ⟨0,0⟩ 2)) (.leaf ⟨-1,1⟩ ⟨200,56⟩ ⟨0,0⟩ 3))
private theorem c_37 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-327680) (819200) (65536) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,4⟩ ⟨212,-2⟩ ⟨0,-3⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨120,32⟩ ⟨1,-6⟩ 3) (.leaf ⟨0,0⟩ ⟨62,0⟩ ⟨0,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨160,32⟩ ⟨1,-8⟩ 4))) (.splitY3 (.leaf ⟨0,1⟩ ⟨92,-4⟩ ⟨0,0⟩ 2) (.leaf ⟨0,1⟩ ⟨92,8⟩ ⟨0,-2⟩ 5)))
private theorem c_38 : checkTwoVarTree true (278528) (933888) (16384) (16384) (-360448) (884736) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨204,-62⟩ ⟨-1,-3⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨166,-16⟩ ⟨-1,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨192,-20⟩ ⟨-1,-4⟩ 3))) (.leaf ⟨0,0⟩ ⟨192,-8⟩ ⟨-1,-3⟩ 4))
private theorem c_39 : checkTwoVarTree true (311296) (933888) (16384) (16384) (-360448) (884736) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitX2 t_38 t_39
private theorem c_40 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-360448) (884736) (32768) (32768) t_40 = true := combine_splitX2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,8⟩ ⟨204,56⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,2⟩ ⟨212,72⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨0,2⟩ ⟨71,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨200,56⟩ ⟨0,0⟩ 2)))
private theorem c_41 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-294912) (884736) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX3 t_40 t_41
private theorem c_42 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-327680) (884736) (65536) (32768) t_42 = true := combine_splitX3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitY3 t_37 t_42
private theorem c_43 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-327680) (851968) (65536) (65536) t_43 = true := combine_splitY3 (by decide) c_37 c_42
private def t_44 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨204,-72⟩ ⟨0,0⟩ 2) (.leaf ⟨1,1⟩ ⟨200,-48⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨212,-48⟩ ⟨-1,-2⟩ 6) (.leaf ⟨0,1⟩ ⟨212,24⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,2⟩ ⟨200,40⟩ ⟨0,0⟩ 2) (.leaf ⟨1,1⟩ ⟨212,40⟩ ⟨0,0⟩ 2))))
private theorem c_44 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-327680) (851968) (65536) (65536) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitY2 t_43 t_44
private theorem c_45 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-327680) (851968) (65536) (65536) t_45 = true := combine_splitY2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨-1,1⟩ ⟨208,76⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨200,72⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨38,-3⟩ ⟨0,-1⟩ 4)) (.leaf ⟨0,0⟩ ⟨69,-3⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨192,-84⟩ ⟨-1,-1⟩ 5)) (.splitX2 (.leaf ⟨0,1⟩ ⟨212,68⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨204,84⟩ ⟨0,0⟩ 2))))
private theorem c_46 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-327680) (851968) (65536) (65536) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY3 (.leaf ⟨-1,1⟩ ⟨208,76⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨212,12⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨208,84⟩ ⟨0,0⟩ 3)))
private theorem c_47 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-327680) (851968) (65536) (65536) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitY2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (360448) (950272) (32768) (32768) (-327680) (851968) (65536) (65536) t_48 = true := combine_splitY2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitX2 t_45 t_48
private theorem c_49 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-327680) (851968) (65536) (65536) t_49 = true := combine_splitX2 (by decide) c_45 c_48
private def t_50 : TwoVarTree := .splitX3 t_36 t_49
private theorem c_50 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-393216) (851968) (131072) (65536) t_50 = true := combine_splitX3 (by decide) c_36 c_49
private def t_51 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨91,-14⟩ ⟨0,-5⟩ 3) (.leaf ⟨0,1⟩ ⟨88,4⟩ ⟨1,-4⟩ 3))) .skip)))) .skip)
private theorem c_51 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-458752) (983040) (65536) (65536) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨0,1⟩ ⟨204,-14⟩ ⟨3,-8⟩ 6) .skip)) (.splitY2 .skip (.splitY3 (.leaf ⟨0,1⟩ ⟨200,-36⟩ ⟨1,-4⟩ 4) .skip)))
private theorem c_52 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-491520) (950272) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨39,-2⟩ ⟨0,-2⟩ 5) (.leaf ⟨0,0⟩ ⟨68,-6⟩ ⟨0,-3⟩ 4))) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨148,0⟩ ⟨1,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨166,16⟩ ⟨1,-6⟩ 3)) .skip))
private theorem c_53 : checkTwoVarTree true (278528) (966656) (16384) (16384) (-425984) (950272) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,2⟩ ⟨180,16⟩ ⟨3,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-4⟩ 7)) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨116,-32⟩ ⟨0,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨140,-20⟩ ⟨0,-3⟩ 3)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨184,-26⟩ ⟨1,-6⟩ 3))))
private theorem c_54 : checkTwoVarTree true (311296) (966656) (16384) (16384) (-425984) (950272) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitX2 t_53 t_54
private theorem c_55 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-425984) (950272) (32768) (32768) t_55 = true := combine_splitX2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitX3 t_52 t_55
private theorem c_56 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-458752) (950272) (65536) (32768) t_56 = true := combine_splitX3 (by decide) c_52 c_55
private def t_57 : TwoVarTree := .skip
private theorem c_57 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-458752) (1015808) (65536) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitY3 t_56 t_57
private theorem c_58 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-458752) (983040) (65536) (65536) t_58 = true := combine_splitY3 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitY2 t_51 t_58
private theorem c_59 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-458752) (983040) (65536) (65536) t_59 = true := combine_splitY2 (by decide) c_51 c_58
private def t_60 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨1,2⟩ ⟨214,-76⟩ ⟨2,-8⟩ 4) .skip)))
private theorem c_60 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-491520) (950272) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨206,-22⟩ ⟨1,-10⟩ 3))) .skip) (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨214,-2⟩ ⟨1,-6⟩ 4) (.leaf ⟨0,1⟩ ⟨112,0⟩ ⟨1,-4⟩ 4)) .skip)) (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨218,22⟩ ⟨4,-8⟩ 2)) (.leaf ⟨0,1⟩ ⟨98,-30⟩ ⟨0,-4⟩ 4)) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,2⟩ ⟨110,14⟩ ⟨2,-3⟩ 3) (.leaf ⟨0,1⟩ ⟨200,-40⟩ ⟨0,-4⟩ 3)) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨128,-24⟩ ⟨1,-4⟩ 3)))))
private theorem c_61 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-425984) (950272) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitX3 t_60 t_61
private theorem c_62 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-458752) (950272) (65536) (32768) t_62 = true := combine_splitX3 (by decide) c_60 c_61
private def t_63 : TwoVarTree := .skip
private theorem c_63 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-458752) (1015808) (65536) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitY3 t_62 t_63
private theorem c_64 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-458752) (983040) (65536) (65536) t_64 = true := combine_splitY3 (by decide) c_62 c_63
private def t_65 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨212,-32⟩ ⟨1,-4⟩ 4) .skip) (.leaf ⟨0,1⟩ ⟨57,4⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨1,1⟩ ⟨212,-76⟩ ⟨2,-6⟩ 3) (.leaf ⟨0,1⟩ ⟨200,-48⟩ ⟨1,-3⟩ 3)))
private theorem c_65 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-491520) (950272) (32768) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨156,0⟩ ⟨1,-4⟩ 5) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨96,-16⟩ ⟨1,-4⟩ 3)))) (.leaf ⟨0,0⟩ ⟨176,-32⟩ ⟨1,-4⟩ 7)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨72,-17⟩ ⟨0,-2⟩ 7) (.leaf ⟨0,1⟩ ⟨200,-56⟩ ⟨1,-4⟩ 3)) (.leaf ⟨0,0⟩ ⟨160,-56⟩ ⟨1,-4⟩ 3)))
private theorem c_66 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-425984) (950272) (32768) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitX3 t_65 t_66
private theorem c_67 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-458752) (950272) (65536) (32768) t_67 = true := combine_splitX3 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .skip
private theorem c_68 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-458752) (1015808) (65536) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitY3 t_67 t_68
private theorem c_69 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-458752) (983040) (65536) (65536) t_69 = true := combine_splitY3 (by decide) c_67 c_68
private def t_70 : TwoVarTree := .splitY2 t_64 t_69
private theorem c_70 : checkTwoVarTree true (360448) (950272) (32768) (32768) (-458752) (983040) (65536) (65536) t_70 = true := combine_splitY2 (by decide) c_64 c_69
private def t_71 : TwoVarTree := .splitX2 t_59 t_70
private theorem c_71 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-458752) (983040) (65536) (65536) t_71 = true := combine_splitX2 (by decide) c_59 c_70
private def t_72 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨64,32⟩ ⟨1,-4⟩ 3)) (.leaf ⟨0,0⟩ ⟨104,2⟩ ⟨-1,-5⟩ 5))) .skip) (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨122,26⟩ ⟨1,-7⟩ 3)) (.leaf ⟨0,0⟩ ⟨81,5⟩ ⟨0,-4⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨66,24⟩ ⟨1,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨180,40⟩ ⟨1,-7⟩ 3))) .skip))
private theorem c_72 : checkTwoVarTree true (278528) (933888) (16384) (16384) (-360448) (950272) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,2⟩ ⟨128,16⟩ ⟨2,-7⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨124,0⟩ ⟨-1,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨-1,-5⟩ 3))) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨144,-16⟩ ⟨-1,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨148,-16⟩ ⟨-1,-4⟩ 3)) (.leaf ⟨0,0⟩ ⟨67,5⟩ ⟨0,-2⟩ 3)) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨21,1⟩ ⟨0,-1⟩ 3))))))
private theorem c_73 : checkTwoVarTree true (311296) (933888) (16384) (16384) (-360448) (950272) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitX2 t_72 t_73
private theorem c_74 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-360448) (950272) (32768) (32768) t_74 = true := combine_splitX2 (by decide) c_72 c_73
private def t_75 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨98,56⟩ ⟨1,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨120,64⟩ ⟨1,-5⟩ 3)) (.leaf ⟨0,0⟩ ⟨108,60⟩ ⟨1,-5⟩ 3)) (.splitX2 (.leaf ⟨0,2⟩ ⟨37,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨0,2⟩ ⟨49,5⟩ ⟨0,0⟩ 3))) .skip)
private theorem c_75 : checkTwoVarTree true (278528) (925696) (16384) (8192) (-294912) (950272) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨-2,4⟩ ⟨158,70⟩ ⟨2,-3⟩ 4) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨208,84⟩ ⟨3,-10⟩ 3))) (.splitX2 (.splitY2 .skip (.leaf ⟨0,4⟩ ⟨164,-20⟩ ⟨-1,-5⟩ 3)) (.leaf ⟨0,4⟩ ⟨160,-36⟩ ⟨-2,-5⟩ 5))))
private theorem c_76 : checkTwoVarTree true (278528) (942080) (16384) (8192) (-294912) (950272) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitY2 t_75 t_76
private theorem c_77 : checkTwoVarTree true (278528) (933888) (16384) (16384) (-294912) (950272) (32768) (32768) t_77 = true := combine_splitY2 (by decide) c_75 c_76
private def t_78 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨172,8⟩ ⟨-1,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨74,32⟩ ⟨1,-3⟩ 2)) (.leaf ⟨0,2⟩ ⟨60,3⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨84,0⟩ ⟨-1,-4⟩ 3)))))
private theorem c_78 : checkTwoVarTree true (311296) (925696) (16384) (8192) (-294912) (950272) (32768) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨184,42⟩ ⟨1,-5⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨146,8⟩ ⟨-1,-7⟩ 5) (.leaf ⟨0,0⟩ ⟨148,-8⟩ ⟨-1,-7⟩ 3)) (.splitX2 (.leaf ⟨0,2⟩ ⟨57,6⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨162,78⟩ ⟨3,-8⟩ 3))))
private theorem c_79 : checkTwoVarTree true (311296) (942080) (16384) (8192) (-294912) (950272) (32768) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitY2 t_78 t_79
private theorem c_80 : checkTwoVarTree true (311296) (933888) (16384) (16384) (-294912) (950272) (32768) (32768) t_80 = true := combine_splitY2 (by decide) c_78 c_79
private def t_81 : TwoVarTree := .splitX2 t_77 t_80
private theorem c_81 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-294912) (950272) (32768) (32768) t_81 = true := combine_splitX2 (by decide) c_77 c_80
private def t_82 : TwoVarTree := .splitX3 t_74 t_81
private theorem c_82 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-327680) (950272) (65536) (32768) t_82 = true := combine_splitX3 (by decide) c_74 c_81
private def t_83 : TwoVarTree := .skip
private theorem c_83 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-327680) (1015808) (65536) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitY3 t_82 t_83
private theorem c_84 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-327680) (983040) (65536) (65536) t_84 = true := combine_splitY3 (by decide) c_82 c_83
private def t_85 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨148,20⟩ ⟨1,-7⟩ 3) (.leaf ⟨0,2⟩ ⟨208,30⟩ ⟨1,-5⟩ 3)) (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨68,11⟩ ⟨0,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨72,10⟩ ⟨0,-3⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨68,2⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨77,-8⟩ ⟨0,-4⟩ 4) (.leaf ⟨0,2⟩ ⟨184,60⟩ ⟨2,-5⟩ 4))))
private theorem c_85 : checkTwoVarTree true (278528) (966656) (16384) (16384) (-360448) (950272) (32768) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨75,1⟩ ⟨0,-2⟩ 5) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨160,-34⟩ ⟨-1,-5⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-6⟩ 5))) (.splitY3 (.leaf ⟨0,0⟩ ⟨65,-2⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨74,-7⟩ ⟨0,-2⟩ 5)))
private theorem c_86 : checkTwoVarTree true (311296) (966656) (16384) (16384) (-360448) (950272) (32768) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitX2 t_85 t_86
private theorem c_87 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-360448) (950272) (32768) (32768) t_87 = true := combine_splitX2 (by decide) c_85 c_86
private def t_88 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,2⟩ ⟨212,48⟩ ⟨1,-1⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨67,8⟩ ⟨0,-2⟩ 3) (.leaf ⟨0,2⟩ ⟨196,84⟩ ⟨3,-7⟩ 3)) (.splitX2 (.leaf ⟨0,1⟩ ⟨35,-3⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨32,2⟩ ⟨0,-1⟩ 2)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,2⟩ ⟨212,76⟩ ⟨1,-3⟩ 4)))
private theorem c_88 : checkTwoVarTree true (278528) (966656) (16384) (16384) (-294912) (950272) (32768) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 8) (.splitX3 (.leaf ⟨0,0⟩ ⟨67,7⟩ ⟨0,-2⟩ 4) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨0,1⟩ ⟨67,0⟩ ⟨0,0⟩ 3))
private theorem c_89 : checkTwoVarTree true (311296) (966656) (16384) (16384) (-294912) (950272) (32768) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitX2 t_88 t_89
private theorem c_90 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-294912) (950272) (32768) (32768) t_90 = true := combine_splitX2 (by decide) c_88 c_89
private def t_91 : TwoVarTree := .splitX3 t_87 t_90
private theorem c_91 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-327680) (950272) (65536) (32768) t_91 = true := combine_splitX3 (by decide) c_87 c_90
private def t_92 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨204,-4⟩ ⟨3,-8⟩ 4) .skip))) (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨34,0⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,2⟩ ⟨192,60⟩ ⟨3,-4⟩ 5)) .skip)) (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,2⟩ ⟨196,80⟩ ⟨5,-9⟩ 3))) .skip) (.splitY3 (.leaf ⟨0,0⟩ ⟨198,48⟩ ⟨1,-4⟩ 4) .skip))))
private theorem c_92 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-327680) (1015808) (65536) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitY3 t_91 t_92
private theorem c_93 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-327680) (983040) (65536) (65536) t_93 = true := combine_splitY3 (by decide) c_91 c_92
private def t_94 : TwoVarTree := .splitY2 t_84 t_93
private theorem c_94 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-327680) (983040) (65536) (65536) t_94 = true := combine_splitY2 (by decide) c_84 c_93
private def t_95 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨144,-16⟩ ⟨-1,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨128,14⟩ ⟨1,-4⟩ 4)) (.leaf ⟨0,0⟩ ⟨130,18⟩ ⟨1,-5⟩ 4)) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨172,16⟩ ⟨1,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨38,-4⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨138,0⟩ ⟨1,-5⟩ 2)) (.splitX2 (.leaf ⟨0,0⟩ ⟨22,0⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨120,16⟩ ⟨1,-5⟩ 3)))))
private theorem c_95 : checkTwoVarTree true (344064) (933888) (16384) (16384) (-360448) (950272) (32768) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨70,-11⟩ ⟨0,-2⟩ 7) (.leaf ⟨0,0⟩ ⟨78,-11⟩ ⟨0,-2⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨76,-15⟩ ⟨0,-4⟩ 3) (.leaf ⟨0,2⟩ ⟨154,24⟩ ⟨3,-7⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨40,-8⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨0,1⟩ ⟨152,-16⟩ ⟨1,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨112,-8⟩ ⟨0,-3⟩ 4))))
private theorem c_96 : checkTwoVarTree true (376832) (933888) (16384) (16384) (-360448) (950272) (32768) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitX2 t_95 t_96
private theorem c_97 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-360448) (950272) (32768) (32768) t_97 = true := combine_splitX2 (by decide) c_95 c_96
private def t_98 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨72,3⟩ ⟨0,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨68,0⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨37,2⟩ ⟨0,-2⟩ 3)) (.leaf ⟨0,0⟩ ⟨19,0⟩ ⟨0,-1⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨68,24⟩ ⟨1,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨72,1⟩ ⟨0,-4⟩ 3))))
private theorem c_98 : checkTwoVarTree true (344064) (925696) (16384) (8192) (-294912) (950272) (32768) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨204,14⟩ ⟨1,-4⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨154,16⟩ ⟨1,-7⟩ 6) (.leaf ⟨0,0⟩ ⟨88,18⟩ ⟨1,-4⟩ 4)))
private theorem c_99 : checkTwoVarTree true (344064) (942080) (16384) (8192) (-294912) (950272) (32768) (32768) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitY2 t_98 t_99
private theorem c_100 : checkTwoVarTree true (344064) (933888) (16384) (16384) (-294912) (950272) (32768) (32768) t_100 = true := combine_splitY2 (by decide) c_98 c_99
private def t_101 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨196,-20⟩ ⟨0,-3⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-3⟩ 5) (.leaf ⟨0,0⟩ ⟨74,1⟩ ⟨0,-2⟩ 4))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨100,-5⟩ ⟨0,-2⟩ 6)))
private theorem c_101 : checkTwoVarTree true (376832) (933888) (16384) (16384) (-294912) (950272) (32768) (32768) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitX2 t_100 t_101
private theorem c_102 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-294912) (950272) (32768) (32768) t_102 = true := combine_splitX2 (by decide) c_100 c_101
private def t_103 : TwoVarTree := .splitX3 t_97 t_102
private theorem c_103 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-327680) (950272) (65536) (32768) t_103 = true := combine_splitX3 (by decide) c_97 c_102
private def t_104 : TwoVarTree := (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨37,-5⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨74,-3⟩ ⟨0,-2⟩ 5)) .skip))))
private theorem c_104 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-327680) (1015808) (65536) (32768) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitY3 t_103 t_104
private theorem c_105 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-327680) (983040) (65536) (65536) t_105 = true := combine_splitY3 (by decide) c_103 c_104
private def t_106 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨196,0⟩ ⟨1,-5⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨160,0⟩ ⟨1,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨67,-3⟩ ⟨0,-2⟩ 3))) (.leaf ⟨0,0⟩ ⟨69,-3⟩ ⟨0,-1⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨200,-34⟩ ⟨0,-5⟩ 5) (.leaf ⟨0,0⟩ ⟨100,-38⟩ ⟨0,-1⟩ 3)))
private theorem c_106 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-360448) (950272) (32768) (32768) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨68,-2⟩ ⟨0,-1⟩ 4)) (.leaf ⟨0,0⟩ ⟨200,-86⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨200,-86⟩ ⟨0,-1⟩ 6))
private theorem c_107 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-294912) (950272) (32768) (32768) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := .splitX3 t_106 t_107
private theorem c_108 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-327680) (950272) (65536) (32768) t_108 = true := combine_splitX3 (by decide) c_106 c_107
private def t_109 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨144,-46⟩ ⟨2,-5⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨69,-4⟩ ⟨1,-2⟩ 4) .skip) (.leaf ⟨0,0⟩ ⟨192,-12⟩ ⟨5,-6⟩ 3))) (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨70,-7⟩ ⟨0,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨33,0⟩ ⟨0,-1⟩ 4)) .skip) (.leaf ⟨0,0⟩ ⟨146,-4⟩ ⟨3,-5⟩ 5)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨140,-12⟩ ⟨1,-4⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨144,-18⟩ ⟨3,-5⟩ 3))))
private theorem c_109 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-327680) (1015808) (65536) (32768) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitY3 t_108 t_109
private theorem c_110 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-327680) (983040) (65536) (65536) t_110 = true := combine_splitY3 (by decide) c_108 c_109
private def t_111 : TwoVarTree := .splitY2 t_105 t_110
private theorem c_111 : checkTwoVarTree true (360448) (950272) (32768) (32768) (-327680) (983040) (65536) (65536) t_111 = true := combine_splitY2 (by decide) c_105 c_110
private def t_112 : TwoVarTree := .splitX2 t_94 t_111
private theorem c_112 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-327680) (983040) (65536) (65536) t_112 = true := combine_splitX2 (by decide) c_94 c_111
private def t_113 : TwoVarTree := .splitX3 t_71 t_112
private theorem c_113 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-393216) (983040) (131072) (65536) t_113 = true := combine_splitX3 (by decide) c_71 c_112
private def t_114 : TwoVarTree := .splitY3 t_50 t_113
private theorem c_114 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-393216) (917504) (131072) (131072) t_114 = true := combine_splitY3 (by decide) c_50 c_113
private def t_115 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨154,-36⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,1⟩ ⟨148,52⟩ ⟨0,0⟩ 2))
private theorem c_115 : checkTwoVarTree true (294912) (999424) (32768) (16384) (-458752) (819200) (65536) (32768) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨44,-16⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨168,-16⟩ ⟨1,-4⟩ 3)) (.leaf ⟨0,0⟩ ⟨44,-15⟩ ⟨0,-1⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨44,-14⟩ ⟨0,-1⟩ 6) (.leaf ⟨0,0⟩ ⟨88,-42⟩ ⟨0,-1⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-86⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨208,-90⟩ ⟨-1,-1⟩ 2)))
private theorem c_116 : checkTwoVarTree true (294912) (999424) (32768) (16384) (-458752) (884736) (65536) (32768) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := .splitY3 t_115 t_116
private theorem c_117 : checkTwoVarTree true (294912) (999424) (32768) (16384) (-458752) (851968) (65536) (65536) t_117 = true := combine_splitY3 (by decide) c_115 c_116
private def t_118 : TwoVarTree := .skip
private theorem c_118 : checkTwoVarTree true (294912) (1032192) (32768) (16384) (-458752) (851968) (65536) (65536) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := .splitY2 t_117 t_118
private theorem c_119 : checkTwoVarTree true (294912) (1015808) (32768) (32768) (-458752) (851968) (65536) (65536) t_119 = true := combine_splitY2 (by decide) c_117 c_118
private def t_120 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨212,8⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨88,-42⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨204,-84⟩ ⟨0,-1⟩ 3)) (.leaf ⟨1,1⟩ ⟨200,40⟩ ⟨0,0⟩ 5))) .skip)
private theorem c_120 : checkTwoVarTree true (360448) (1015808) (32768) (32768) (-458752) (851968) (65536) (65536) t_120 = true := by decide +kernel
private def t_121 : TwoVarTree := .splitX2 t_119 t_120
private theorem c_121 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (-458752) (851968) (65536) (65536) t_121 = true := combine_splitX2 (by decide) c_119 c_120
private def t_122 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨-1,2⟩ ⟨212,44⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,1⟩ ⟨212,8⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨212,40⟩ ⟨0,0⟩ 2))) .skip) (.splitY2 (.splitY3 (.leaf ⟨-1,1⟩ ⟨212,76⟩ ⟨0,0⟩ 2) (.leaf ⟨0,1⟩ ⟨212,80⟩ ⟨0,0⟩ 4)) .skip))
private theorem c_122 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (-327680) (851968) (65536) (65536) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := .splitX3 t_121 t_122
private theorem c_123 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (-393216) (851968) (131072) (65536) t_123 = true := combine_splitX3 (by decide) c_121 c_122
private def t_124 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨136,-16⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨204,12⟩ ⟨5,-6⟩ 4)) (.splitY2 (.leaf ⟨0,1⟩ ⟨200,-76⟩ ⟨1,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨184,-24⟩ ⟨4,-7⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨69,-3⟩ ⟨0,-1⟩ 6) (.leaf ⟨0,0⟩ ⟨154,12⟩ ⟨3,-5⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-6⟩ 6))) .skip) .skip)
private theorem c_124 : checkTwoVarTree true (294912) (1015808) (32768) (32768) (-458752) (983040) (65536) (65536) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨200,0⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨4,-5⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨212,28⟩ ⟨5,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨212,22⟩ ⟨5,-7⟩ 3))) .skip) .skip)
private theorem c_125 : checkTwoVarTree true (360448) (1015808) (32768) (32768) (-458752) (983040) (65536) (65536) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := .splitX2 t_124 t_125
private theorem c_126 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (-458752) (983040) (65536) (65536) t_126 = true := combine_splitX2 (by decide) c_124 c_125
private def t_127 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨68,3⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨150,46⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨150,46⟩ ⟨1,-1⟩ 6)) (.splitX2 (.splitY2 (.leaf ⟨-2,4⟩ ⟨218,74⟩ ⟨5,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨204,76⟩ ⟨3,-2⟩ 3)))
private theorem c_127 : checkTwoVarTree true (294912) (999424) (32768) (16384) (-327680) (950272) (65536) (32768) t_127 = true := by decide +kernel
private def t_128 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨206,-14⟩ ⟨6,-11⟩ 8) (.leaf ⟨0,0⟩ ⟨184,-32⟩ ⟨6,-9⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨120,-26⟩ ⟨3,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨118,-44⟩ ⟨3,-5⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨212,44⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨212,8⟩ ⟨7,-5⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨218,50⟩ ⟨7,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))))
private theorem c_128 : checkTwoVarTree true (294912) (999424) (32768) (16384) (-327680) (1015808) (65536) (32768) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := .splitY3 t_127 t_128
private theorem c_129 : checkTwoVarTree true (294912) (999424) (32768) (16384) (-327680) (983040) (65536) (65536) t_129 = true := combine_splitY3 (by decide) c_127 c_128
private def t_130 : TwoVarTree := .skip
private theorem c_130 : checkTwoVarTree true (294912) (1032192) (32768) (16384) (-327680) (983040) (65536) (65536) t_130 = true := by decide +kernel
private def t_131 : TwoVarTree := .splitY2 t_129 t_130
private theorem c_131 : checkTwoVarTree true (294912) (1015808) (32768) (32768) (-327680) (983040) (65536) (65536) t_131 = true := combine_splitY2 (by decide) c_129 c_130
private def t_132 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨154,46⟩ ⟨3,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨212,54⟩ ⟨5,-6⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨148,16⟩ ⟨3,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨112,-32⟩ ⟨3,-5⟩ 5) (.leaf ⟨0,0⟩ ⟨184,-32⟩ ⟨5,-6⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨7,-6⟩ 5) (.leaf ⟨0,0⟩ ⟨120,-28⟩ ⟨3,-3⟩ 3)))) .skip)
private theorem c_132 : checkTwoVarTree true (360448) (1015808) (32768) (32768) (-327680) (983040) (65536) (65536) t_132 = true := by decide +kernel
private def t_133 : TwoVarTree := .splitX2 t_131 t_132
private theorem c_133 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (-327680) (983040) (65536) (65536) t_133 = true := combine_splitX2 (by decide) c_131 c_132
private def t_134 : TwoVarTree := .splitX3 t_126 t_133
private theorem c_134 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (-393216) (983040) (131072) (65536) t_134 = true := combine_splitX3 (by decide) c_126 c_133
private def t_135 : TwoVarTree := .splitY3 t_123 t_134
private theorem c_135 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (-393216) (917504) (131072) (131072) t_135 = true := combine_splitY3 (by decide) c_123 c_134
private def t_136 : TwoVarTree := .splitY2 t_114 t_135
private theorem c_136 : checkTwoVarTree true (327680) (983040) (65536) (65536) (-393216) (917504) (131072) (131072) t_136 = true := combine_splitY2 (by decide) c_114 c_135

def s3_tree_287 : TwoVarTree := t_136
theorem s3_cert_287 : checkTwoVarTree true (327680) (983040) (65536) (65536) (-393216) (917504) (131072) (131072) s3_tree_287 = true := c_136

end DualSmale
