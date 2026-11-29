import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨210,-38⟩ ⟨1,-9⟩ 3)))))) .skip)))) .skip)
private theorem c_0 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-458752) (983040) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,3⟩ ⟨218,-14⟩ ⟨3,-6⟩ 6)))) .skip) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨214,-44⟩ ⟨2,-4⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨1,3⟩ ⟨218,26⟩ ⟨4,-5⟩ 3) (.leaf ⟨1,2⟩ ⟨212,-32⟩ ⟨2,-4⟩ 3)) (.splitY2 (.leaf ⟨2,1⟩ ⟨200,-56⟩ ⟨2,-3⟩ 4) (.leaf ⟨1,1⟩ ⟨212,-16⟩ ⟨1,-2⟩ 3))))))
private theorem c_1 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-491520) (950272) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨154,-36⟩ ⟨1,-3⟩ 4)) .skip)))) .skip))
private theorem c_2 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-425984) (950272) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨184,22⟩ ⟨2,-5⟩ 3)) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨144,-40⟩ ⟨1,-4⟩ 3)))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨2,4⟩ ⟨218,-22⟩ ⟨3,-9⟩ 4)) (.splitY2 (.leaf ⟨1,1⟩ ⟨200,-4⟩ ⟨2,-5⟩ 5) (.leaf ⟨1,1⟩ ⟨184,-48⟩ ⟨1,-5⟩ 3))))) .skip)
private theorem c_3 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-425984) (950272) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 .skip (.splitX3 (.leaf ⟨2,7⟩ ⟨218,10⟩ ⟨3,-7⟩ 3) (.leaf ⟨1,3⟩ ⟨214,4⟩ ⟨1,-4⟩ 3))) .skip) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨4,7⟩ ⟨218,-34⟩ ⟨3,-7⟩ 3) (.leaf ⟨1,1⟩ ⟨152,-40⟩ ⟨1,-3⟩ 4)) .skip) (.leaf ⟨1,3⟩ ⟨214,48⟩ ⟨3,-4⟩ 3)))
private theorem c_4 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-425984) (950272) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨196,-12⟩ ⟨1,-3⟩ 4) (.leaf ⟨1,1⟩ ⟨136,0⟩ ⟨1,-2⟩ 3)) .skip) (.leaf ⟨1,1⟩ ⟨176,-72⟩ ⟨1,-5⟩ 4)) (.leaf ⟨0,1⟩ ⟨148,0⟩ ⟨1,-2⟩ 6))
private theorem c_5 : checkTwoVarTree true (491520) (901120) (32768) (16384) (-425984) (950272) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (491520) (884736) (32768) (32768) (-425984) (950272) (32768) (32768) t_6 = true := combine_splitY2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitX2 t_3 t_6
private theorem c_7 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-425984) (950272) (32768) (32768) t_7 = true := combine_splitX2 (by decide) c_3 c_6
private def t_8 : TwoVarTree := .splitY2 t_2 t_7
private theorem c_8 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-425984) (950272) (32768) (32768) t_8 = true := combine_splitY2 (by decide) c_2 c_7
private def t_9 : TwoVarTree := .splitX3 t_1 t_8
private theorem c_9 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-458752) (950272) (65536) (32768) t_9 = true := combine_splitX3 (by decide) c_1 c_8
private def t_10 : TwoVarTree := .skip
private theorem c_10 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-458752) (1015808) (65536) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-458752) (983040) (65536) (65536) t_11 = true := combine_splitY3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitX2 t_0 t_11
private theorem c_12 : checkTwoVarTree true (393216) (851968) (131072) (65536) (-458752) (983040) (65536) (65536) t_12 = true := combine_splitX2 (by decide) c_0 c_11
private def t_13 : TwoVarTree := .skip
private theorem c_13 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-360448) (950272) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨122,0⟩ ⟨-1,-5⟩ 4))))))) .skip)
private theorem c_14 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-360448) (950272) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX3 (.splitX2 .skip (.leaf ⟨-2,5⟩ ⟨186,6⟩ ⟨1,-6⟩ 4)) (.splitX2 (.leaf ⟨0,5⟩ ⟨190,2⟩ ⟨1,-9⟩ 3) (.leaf ⟨0,0⟩ ⟨114,18⟩ ⟨1,-5⟩ 4)))) (.splitY2 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,4⟩ ⟨118,-4⟩ ⟨0,-3⟩ 3)) (.leaf ⟨0,4⟩ ⟨152,0⟩ ⟨2,-7⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨0,4⟩ ⟨130,12⟩ ⟨3,-6⟩ 3) (.leaf ⟨0,1⟩ ⟨106,16⟩ ⟨1,-3⟩ 2)) (.leaf ⟨0,0⟩ ⟨128,-16⟩ ⟨0,-5⟩ 8))))) .skip)
private theorem c_15 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-360448) (950272) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX2 t_14 t_15
private theorem c_16 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-360448) (950272) (32768) (32768) t_16 = true := combine_splitX2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitY2 t_13 t_16
private theorem c_17 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-360448) (950272) (32768) (32768) t_17 = true := combine_splitY2 (by decide) c_13 c_16
private def t_18 : TwoVarTree := .skip
private theorem c_18 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-294912) (950272) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .skip
private theorem c_19 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-294912) (933888) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY2 .skip (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨116,16⟩ ⟨-1,-6⟩ 5))) (.splitX2 (.splitY2 .skip (.leaf ⟨-4,11⟩ ⟨142,22⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨-5,11⟩ ⟨136,40⟩ ⟨0,0⟩ 8) (.leaf ⟨0,2⟩ ⟨33,1⟩ ⟨0,0⟩ 3)))))
private theorem c_20 : checkTwoVarTree true (278528) (901120) (16384) (16384) (-294912) (933888) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨-2,-7⟩ 4)))) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨124,8⟩ ⟨-1,-6⟩ 3)) (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨-1,-3⟩ 4)) (.splitX2 (.leaf ⟨-5,11⟩ ⟨160,54⟩ ⟨0,0⟩ 6) (.leaf ⟨0,0⟩ ⟨144,-16⟩ ⟨-2,-7⟩ 3))))
private theorem c_21 : checkTwoVarTree true (311296) (901120) (16384) (16384) (-294912) (933888) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (294912) (901120) (32768) (16384) (-294912) (933888) (32768) (16384) t_22 = true := combine_splitX2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitY2 t_19 t_22
private theorem c_23 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-294912) (933888) (32768) (16384) t_23 = true := combine_splitY2 (by decide) c_19 c_22
private def t_24 : TwoVarTree := .skip
private theorem c_24 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-294912) (966656) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY3 t_23 t_24
private theorem c_25 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-294912) (950272) (32768) (32768) t_25 = true := combine_splitY3 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨104,0⟩ ⟨-1,-5⟩ 4))))) (.splitY2 .skip (.splitX3 (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨120,-16⟩ ⟨-1,-4⟩ 4)) (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨116,-8⟩ ⟨-1,-5⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,-2⟩ ⟨-1,-4⟩ 3)))))
private theorem c_26 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-294912) (933888) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨150,0⟩ ⟨-2,-5⟩ 4)) (.leaf ⟨0,0⟩ ⟨56,2⟩ ⟨0,-3⟩ 5)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨114,36⟩ ⟨1,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨120,34⟩ ⟨1,-7⟩ 3)) (.leaf ⟨0,0⟩ ⟨132,32⟩ ⟨1,-7⟩ 3)))
private theorem c_27 : checkTwoVarTree true (344064) (892928) (16384) (8192) (-294912) (933888) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨124,28⟩ ⟨1,-6⟩ 3) (.leaf ⟨0,0⟩ ⟨132,20⟩ ⟨1,-6⟩ 2)) (.splitX2 (.leaf ⟨0,0⟩ ⟨160,34⟩ ⟨1,-8⟩ 3) (.leaf ⟨0,0⟩ ⟨176,24⟩ ⟨1,-8⟩ 2)))
private theorem c_28 : checkTwoVarTree true (344064) (909312) (16384) (8192) (-294912) (933888) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitY2 t_27 t_28
private theorem c_29 : checkTwoVarTree true (344064) (901120) (16384) (16384) (-294912) (933888) (32768) (16384) t_29 = true := combine_splitY2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨120,-16⟩ ⟨-1,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨152,-16⟩ ⟨-1,-4⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-5⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨40,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨95,-3⟩ ⟨0,-2⟩ 3)))
private theorem c_30 : checkTwoVarTree true (376832) (901120) (16384) (16384) (-294912) (933888) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitX2 t_29 t_30
private theorem c_31 : checkTwoVarTree true (360448) (901120) (32768) (16384) (-294912) (933888) (32768) (16384) t_31 = true := combine_splitX2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := .splitY2 t_26 t_31
private theorem c_32 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-294912) (933888) (32768) (16384) t_32 = true := combine_splitY2 (by decide) c_26 c_31
private def t_33 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨144,-4⟩ ⟨-1,-4⟩ 4))))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨73,8⟩ ⟨0,-4⟩ 3)))) (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨136,20⟩ ⟨1,-8⟩ 4) (.leaf ⟨0,0⟩ ⟨148,-16⟩ ⟨-1,-5⟩ 3))))))
private theorem c_33 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-294912) (966656) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY3 t_32 t_33
private theorem c_34 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-294912) (950272) (32768) (32768) t_34 = true := combine_splitY3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitX2 t_25 t_34
private theorem c_35 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-294912) (950272) (32768) (32768) t_35 = true := combine_splitX2 (by decide) c_25 c_34
private def t_36 : TwoVarTree := .splitY2 t_18 t_35
private theorem c_36 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-294912) (950272) (32768) (32768) t_36 = true := combine_splitY2 (by decide) c_18 c_35
private def t_37 : TwoVarTree := .splitX3 t_17 t_36
private theorem c_37 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-327680) (950272) (65536) (32768) t_37 = true := combine_splitX3 (by decide) c_17 c_36
private def t_38 : TwoVarTree := .skip
private theorem c_38 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-327680) (1015808) (65536) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY3 t_37 t_38
private theorem c_39 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-327680) (983040) (65536) (65536) t_39 = true := combine_splitY3 (by decide) c_37 c_38
private def t_40 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 (.leaf ⟨2,4⟩ ⟨212,-20⟩ ⟨1,-5⟩ 5) (.leaf ⟨2,3⟩ ⟨212,-30⟩ ⟨1,-5⟩ 3)))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,5⟩ ⟨214,-14⟩ ⟨2,-6⟩ 3) (.leaf ⟨2,3⟩ ⟨214,-22⟩ ⟨1,-6⟩ 2))) (.splitY2 (.splitX2 (.leaf ⟨2,8⟩ ⟨196,16⟩ ⟨4,-5⟩ 3) (.leaf ⟨2,3⟩ ⟨164,16⟩ ⟨2,-3⟩ 2)) (.leaf ⟨2,1⟩ ⟨200,-62⟩ ⟨1,-5⟩ 3))))) .skip))
private theorem c_40 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-360448) (950272) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY3 (.splitX2 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨0,2⟩ ⟨68,2⟩ ⟨1,-3⟩ 4) (.leaf ⟨0,3⟩ ⟨120,18⟩ ⟨1,-3⟩ 3)))) (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨2,3⟩ ⟨212,-4⟩ ⟨1,-6⟩ 3) (.leaf ⟨0,1⟩ ⟨80,16⟩ ⟨1,-2⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨1,5⟩ ⟨212,20⟩ ⟨4,-7⟩ 3) (.leaf ⟨0,2⟩ ⟨180,4⟩ ⟨0,-3⟩ 3)) (.leaf ⟨1,2⟩ ⟨140,-12⟩ ⟨1,-4⟩ 4)))) .skip)
private theorem c_41 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-360448) (950272) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,4⟩ ⟨146,14⟩ ⟨3,-6⟩ 3) (.leaf ⟨1,1⟩ ⟨200,-22⟩ ⟨1,-6⟩ 2)) (.splitX2 (.leaf ⟨0,1⟩ ⟨160,-16⟩ ⟨-1,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨140,-52⟩ ⟨-1,-3⟩ 3))) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,2⟩ ⟨130,0⟩ ⟨1,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨160,2⟩ ⟨1,-4⟩ 3)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨184,0⟩ ⟨2,-7⟩ 3)))))
private theorem c_42 : checkTwoVarTree true (409600) (901120) (16384) (16384) (-360448) (950272) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨184,-40⟩ ⟨1,-6⟩ 3) (.leaf ⟨0,0⟩ ⟨176,-34⟩ ⟨0,-3⟩ 4)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨1,5⟩ ⟨128,0⟩ ⟨2,-3⟩ 4)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨168,-46⟩ ⟨0,-3⟩ 4) (.splitX3 (.leaf ⟨1,1⟩ ⟨176,-48⟩ ⟨1,-6⟩ 3) (.leaf ⟨1,1⟩ ⟨172,0⟩ ⟨1,-4⟩ 4))))
private theorem c_43 : checkTwoVarTree true (442368) (901120) (16384) (16384) (-360448) (950272) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitX2 t_42 t_43
private theorem c_44 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-360448) (950272) (32768) (32768) t_44 = true := combine_splitX2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .splitY2 t_41 t_44
private theorem c_45 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-360448) (950272) (32768) (32768) t_45 = true := combine_splitY2 (by decide) c_41 c_44
private def t_46 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨212,-34⟩ ⟨0,-5⟩ 4) (.leaf ⟨2,2⟩ ⟨214,-4⟩ ⟨1,-5⟩ 2)) (.leaf ⟨1,3⟩ ⟨192,-8⟩ ⟨2,-5⟩ 4)) .skip) (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨96,0⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨92,-2⟩ ⟨0,-1⟩ 4)) (.splitX3 .skip (.leaf ⟨1,2⟩ ⟨212,2⟩ ⟨1,-6⟩ 4))))
private theorem c_46 : checkTwoVarTree true (475136) (868352) (16384) (16384) (-360448) (950272) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨148,46⟩ ⟨1,-2⟩ 4) (.splitX3 .skip (.leaf ⟨1,2⟩ ⟨148,18⟩ ⟨1,-3⟩ 4))) (.splitY3 (.leaf ⟨0,0⟩ ⟨160,0⟩ ⟨1,-2⟩ 5) (.leaf ⟨1,1⟩ ⟨204,-16⟩ ⟨2,-5⟩ 6)))
private theorem c_47 : checkTwoVarTree true (507904) (868352) (16384) (16384) (-360448) (950272) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitX2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-360448) (950272) (32768) (32768) t_48 = true := combine_splitX2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨176,-72⟩ ⟨0,-3⟩ 5) (.splitX3 (.leaf ⟨0,1⟩ ⟨75,-3⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,1⟩ ⟨200,-2⟩ ⟨2,-5⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨176,-84⟩ ⟨0,-3⟩ 3) (.splitX3 (.leaf ⟨1,1⟩ ⟨184,8⟩ ⟨2,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨44,-20⟩ ⟨0,-1⟩ 4))))
private theorem c_49 : checkTwoVarTree true (475136) (901120) (16384) (16384) (-360448) (950272) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨160,-32⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,2⟩ ⟨200,0⟩ ⟨1,-2⟩ 3)) (.leaf ⟨0,0⟩ ⟨160,-44⟩ ⟨1,-3⟩ 3))
private theorem c_50 : checkTwoVarTree true (507904) (901120) (16384) (16384) (-360448) (950272) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitX2 t_49 t_50
private theorem c_51 : checkTwoVarTree true (491520) (901120) (32768) (16384) (-360448) (950272) (32768) (32768) t_51 = true := combine_splitX2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitY2 t_48 t_51
private theorem c_52 : checkTwoVarTree true (491520) (884736) (32768) (32768) (-360448) (950272) (32768) (32768) t_52 = true := combine_splitY2 (by decide) c_48 c_51
private def t_53 : TwoVarTree := .splitX2 t_45 t_52
private theorem c_53 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-360448) (950272) (32768) (32768) t_53 = true := combine_splitX2 (by decide) c_45 c_52
private def t_54 : TwoVarTree := .splitY2 t_40 t_53
private theorem c_54 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-360448) (950272) (32768) (32768) t_54 = true := combine_splitY2 (by decide) c_40 c_53
private def t_55 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,3⟩ ⟨148,16⟩ ⟨2,-5⟩ 3))))) (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨188,-32⟩ ⟨-1,-6⟩ 4) (.leaf ⟨0,0⟩ ⟨144,-16⟩ ⟨-1,-3⟩ 6)))))) .skip)
private theorem c_55 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-294912) (950272) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitX2 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨2,3⟩ ⟨192,-18⟩ ⟨1,-6⟩ 2))))) (.splitY2 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨90,16⟩ ⟨1,-2⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨0,4⟩ ⟨106,16⟩ ⟨2,-3⟩ 3) (.leaf ⟨3,3⟩ ⟨162,0⟩ ⟨2,-4⟩ 3)) (.splitX2 (.leaf ⟨1,2⟩ ⟨88,16⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,1⟩ ⟨60,-10⟩ ⟨0,-1⟩ 3)))))
private theorem c_56 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-294912) (933888) (32768) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨3,3⟩ ⟨192,-16⟩ ⟨1,-5⟩ 3)) (.splitX2 (.leaf ⟨1,3⟩ ⟨160,-14⟩ ⟨1,-6⟩ 3) (.leaf ⟨1,2⟩ ⟨144,-16⟩ ⟨0,-3⟩ 3))) (.splitX3 (.leaf ⟨4,5⟩ ⟨216,-32⟩ ⟨2,-8⟩ 7) (.leaf ⟨0,0⟩ ⟨132,16⟩ ⟨1,-3⟩ 5)))
private theorem c_57 : checkTwoVarTree true (475136) (835584) (16384) (16384) (-294912) (933888) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨2,3⟩ ⟨176,-44⟩ ⟨1,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨176,-44⟩ ⟨0,-3⟩ 5)) (.splitX3 (.leaf ⟨0,0⟩ ⟨176,-64⟩ ⟨0,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨176,-68⟩ ⟨0,-3⟩ 3)))
private theorem c_58 : checkTwoVarTree true (507904) (835584) (16384) (16384) (-294912) (933888) (32768) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX2 t_57 t_58
private theorem c_59 : checkTwoVarTree true (491520) (835584) (32768) (16384) (-294912) (933888) (32768) (16384) t_59 = true := combine_splitX2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := .splitY2 t_56 t_59
private theorem c_60 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-294912) (933888) (32768) (16384) t_60 = true := combine_splitY2 (by decide) c_56 c_59
private def t_61 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨176,-42⟩ ⟨1,-5⟩ 3))))) (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨3,3⟩ ⟨212,-10⟩ ⟨1,-5⟩ 3)) (.splitX2 (.leaf ⟨2,3⟩ ⟨134,2⟩ ⟨1,-3⟩ 3) (.leaf ⟨1,2⟩ ⟨184,-36⟩ ⟨0,-3⟩ 3))))))
private theorem c_61 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-294912) (966656) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitY3 t_60 t_61
private theorem c_62 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-294912) (950272) (32768) (32768) t_62 = true := combine_splitY3 (by decide) c_60 c_61
private def t_63 : TwoVarTree := .splitX2 t_55 t_62
private theorem c_63 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-294912) (950272) (32768) (32768) t_63 = true := combine_splitX2 (by decide) c_55 c_62
private def t_64 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨1,3⟩ ⟨202,-8⟩ ⟨1,-8⟩ 3)) (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨72,-16⟩ ⟨-1,-2⟩ 3)) (.leaf ⟨0,0⟩ ⟨28,0⟩ ⟨0,-1⟩ 4))) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨144,-16⟩ ⟨-1,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨156,-16⟩ ⟨-1,-4⟩ 3)) (.leaf ⟨0,0⟩ ⟨126,16⟩ ⟨1,-4⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨136,24⟩ ⟨1,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨144,-16⟩ ⟨0,-5⟩ 2)))) .skip)
private theorem c_64 : checkTwoVarTree true (409600) (868352) (16384) (16384) (-294912) (950272) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨2,3⟩ ⟨154,-24⟩ ⟨0,-4⟩ 3) (.leaf ⟨1,1⟩ ⟨140,-10⟩ ⟨0,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-5⟩ 5)) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨40,-8⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨184,-40⟩ ⟨0,-5⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨0,3⟩ ⟨156,16⟩ ⟨2,-5⟩ 3)) (.splitX2 (.leaf ⟨1,1⟩ ⟨162,0⟩ ⟨0,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨122,0⟩ ⟨0,-3⟩ 4)))))
private theorem c_65 : checkTwoVarTree true (442368) (868352) (16384) (16384) (-294912) (950272) (32768) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitX2 t_64 t_65
private theorem c_66 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-294912) (950272) (32768) (32768) t_66 = true := combine_splitX2 (by decide) c_64 c_65
private def t_67 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨146,16⟩ ⟨1,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨78,-9⟩ ⟨0,-2⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨1,4⟩ ⟨162,20⟩ ⟨1,-4⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨134,-16⟩ ⟨-1,-5⟩ 5) (.leaf ⟨0,0⟩ ⟨130,16⟩ ⟨1,-5⟩ 3))))
private theorem c_67 : checkTwoVarTree true (409600) (892928) (16384) (8192) (-294912) (950272) (32768) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨212,-4⟩ ⟨1,-5⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨49,-5⟩ ⟨0,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨136,16⟩ ⟨1,-4⟩ 3)) (.leaf ⟨0,0⟩ ⟨156,16⟩ ⟨1,-5⟩ 4)))
private theorem c_68 : checkTwoVarTree true (409600) (909312) (16384) (8192) (-294912) (950272) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitY2 t_67 t_68
private theorem c_69 : checkTwoVarTree true (409600) (901120) (16384) (16384) (-294912) (950272) (32768) (32768) t_69 = true := combine_splitY2 (by decide) c_67 c_68
private def t_70 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨176,-52⟩ ⟨0,-5⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨86,0⟩ ⟨1,-4⟩ 5) (.leaf ⟨0,0⟩ ⟨55,-16⟩ ⟨0,-2⟩ 3)) (.leaf ⟨0,0⟩ ⟨176,-26⟩ ⟨0,-5⟩ 4))) (.splitY3 (.leaf ⟨0,0⟩ ⟨136,4⟩ ⟨1,-2⟩ 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-5⟩ 5)))
private theorem c_70 : checkTwoVarTree true (442368) (901120) (16384) (16384) (-294912) (950272) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitX2 t_69 t_70
private theorem c_71 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-294912) (950272) (32768) (32768) t_71 = true := combine_splitX2 (by decide) c_69 c_70
private def t_72 : TwoVarTree := .splitY2 t_66 t_71
private theorem c_72 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-294912) (950272) (32768) (32768) t_72 = true := combine_splitY2 (by decide) c_66 c_71
private def t_73 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨140,0⟩ ⟨1,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨152,0⟩ ⟨1,-3⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨2,2⟩ ⟨144,0⟩ ⟨2,-5⟩ 3)) (.splitX2 (.leaf ⟨1,1⟩ ⟨102,16⟩ ⟨1,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨92,4⟩ ⟨1,-3⟩ 4)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨88,-33⟩ ⟨0,-2⟩ 3) (.splitX3 (.leaf ⟨1,1⟩ ⟨112,0⟩ ⟨1,-3⟩ 7) (.leaf ⟨0,0⟩ ⟨144,16⟩ ⟨1,-3⟩ 4))))
private theorem c_73 : checkTwoVarTree true (475136) (868352) (16384) (16384) (-294912) (950272) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨176,-84⟩ ⟨0,-3⟩ 3) (.splitX3 (.leaf ⟨1,2⟩ ⟨176,-48⟩ ⟨1,-6⟩ 4) (.leaf ⟨0,0⟩ ⟨160,0⟩ ⟨1,-3⟩ 5))) (.splitY3 (.leaf ⟨1,1⟩ ⟨212,-60⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨140,-16⟩ ⟨1,-3⟩ 7)))
private theorem c_74 : checkTwoVarTree true (507904) (868352) (16384) (16384) (-294912) (950272) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitX2 t_73 t_74
private theorem c_75 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-294912) (950272) (32768) (32768) t_75 = true := combine_splitX2 (by decide) c_73 c_74
private def t_76 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨136,-8⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨76,-17⟩ ⟨0,-2⟩ 7)) (.leaf ⟨0,0⟩ ⟨112,16⟩ ⟨1,-2⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨176,-80⟩ ⟨0,-3⟩ 4) (.leaf ⟨1,1⟩ ⟨212,-60⟩ ⟨0,0⟩ 2)))
private theorem c_76 : checkTwoVarTree true (491520) (901120) (32768) (16384) (-294912) (950272) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitY2 t_75 t_76
private theorem c_77 : checkTwoVarTree true (491520) (884736) (32768) (32768) (-294912) (950272) (32768) (32768) t_77 = true := combine_splitY2 (by decide) c_75 c_76
private def t_78 : TwoVarTree := .splitX2 t_72 t_77
private theorem c_78 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-294912) (950272) (32768) (32768) t_78 = true := combine_splitX2 (by decide) c_72 c_77
private def t_79 : TwoVarTree := .splitY2 t_63 t_78
private theorem c_79 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-294912) (950272) (32768) (32768) t_79 = true := combine_splitY2 (by decide) c_63 c_78
private def t_80 : TwoVarTree := .splitX3 t_54 t_79
private theorem c_80 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-327680) (950272) (65536) (32768) t_80 = true := combine_splitX3 (by decide) c_54 c_79
private def t_81 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨1,1⟩ ⟨160,-48⟩ ⟨2,-5⟩ 3) .skip)) (.splitY2 (.leaf ⟨1,1⟩ ⟨212,-16⟩ ⟨3,-5⟩ 4) (.leaf ⟨1,1⟩ ⟨176,0⟩ ⟨0,0⟩ 3))))))
private theorem c_81 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-360448) (1015808) (32768) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .skip
private theorem c_82 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-294912) (1015808) (32768) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-5⟩ 8)) .skip))))
private theorem c_83 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-294912) (1015808) (32768) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 (.leaf ⟨2,1⟩ ⟨136,-26⟩ ⟨1,-3⟩ 4) (.splitX2 (.leaf ⟨1,1⟩ ⟨136,0⟩ ⟨1,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨144,-18⟩ ⟨1,-3⟩ 3))) .skip)))
private theorem c_84 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-294912) (1015808) (32768) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨184,0⟩ ⟨3,-6⟩ 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨126,-40⟩ ⟨0,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨142,0⟩ ⟨1,-3⟩ 3))) .skip) (.splitY3 (.leaf ⟨0,0⟩ ⟨176,-88⟩ ⟨0,-5⟩ 5) .skip)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨144,-36⟩ ⟨1,-3⟩ 6) .skip) (.leaf ⟨0,0⟩ ⟨192,-20⟩ ⟨4,-7⟩ 4)))
private theorem c_85 : checkTwoVarTree true (491520) (901120) (32768) (16384) (-294912) (1015808) (32768) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitY2 t_84 t_85
private theorem c_86 : checkTwoVarTree true (491520) (884736) (32768) (32768) (-294912) (1015808) (32768) (32768) t_86 = true := combine_splitY2 (by decide) c_84 c_85
private def t_87 : TwoVarTree := .splitX2 t_83 t_86
private theorem c_87 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-294912) (1015808) (32768) (32768) t_87 = true := combine_splitX2 (by decide) c_83 c_86
private def t_88 : TwoVarTree := .splitY2 t_82 t_87
private theorem c_88 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-294912) (1015808) (32768) (32768) t_88 = true := combine_splitY2 (by decide) c_82 c_87
private def t_89 : TwoVarTree := .splitX3 t_81 t_88
private theorem c_89 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-327680) (1015808) (65536) (32768) t_89 = true := combine_splitX3 (by decide) c_81 c_88
private def t_90 : TwoVarTree := .splitY3 t_80 t_89
private theorem c_90 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-327680) (983040) (65536) (65536) t_90 = true := combine_splitY3 (by decide) c_80 c_89
private def t_91 : TwoVarTree := .splitX2 t_39 t_90
private theorem c_91 : checkTwoVarTree true (393216) (851968) (131072) (65536) (-327680) (983040) (65536) (65536) t_91 = true := combine_splitX2 (by decide) c_39 c_90
private def t_92 : TwoVarTree := .splitX3 t_12 t_91
private theorem c_92 : checkTwoVarTree true (393216) (851968) (131072) (65536) (-393216) (983040) (131072) (65536) t_92 = true := combine_splitX3 (by decide) c_12 c_91

def s3_tree_286 : TwoVarTree := t_92
theorem s3_cert_286 : checkTwoVarTree true (393216) (851968) (131072) (65536) (-393216) (983040) (131072) (65536) s3_tree_286 = true := c_92

end DualSmale
