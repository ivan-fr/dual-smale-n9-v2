import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨104,38⟩ ⟨0,0⟩ ⟨-1,0⟩ 6) (.leaf ⟨112,-6⟩ ⟨0,-1⟩ ⟨-1,0⟩ 2)) (.splitX3 (.splitY2 (.leaf ⟨96,38⟩ ⟨0,0⟩ ⟨-1,0⟩ 5) (.splitX2 (.leaf ⟨110,-18⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 3) (.splitY3 (.leaf ⟨96,42⟩ ⟨0,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨112,-24⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 3)))) (.leaf ⟨112,20⟩ ⟨0,-1⟩ ⟨-1,0⟩ 2)))
private theorem c_0 : checkTwoVarTree false (-458752) (851968) (65536) (65536) (-983040) (-196608) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitX3 .skip (.leaf ⟨144,12⟩ ⟨-1,0⟩ ⟨-1,0⟩ 3)) (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨114,6⟩ ⟨0,0⟩ ⟨-1,0⟩ 3)) (.splitX3 .skip (.leaf ⟨112,34⟩ ⟨0,0⟩ ⟨-1,0⟩ 2))) .skip)) (.leaf ⟨124,32⟩ ⟨-1,-1⟩ ⟨-1,0⟩ 3)))
private theorem c_1 : checkTwoVarTree false (-327680) (851968) (65536) (65536) (-983040) (-196608) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitX2 t_0 t_1
private theorem c_2 : checkTwoVarTree false (-393216) (851968) (131072) (65536) (-983040) (-196608) (65536) (65536) t_2 = true := combine_splitX2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨96,40⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) .skip) (.leaf ⟨96,44⟩ ⟨0,0⟩ ⟨-1,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,1⟩ 5) .skip) (.leaf ⟨116,-10⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2))) .skip)
private theorem c_3 : checkTwoVarTree false (-491520) (950272) (32768) (32768) (-983040) (-196608) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨104,20⟩ ⟨0,0⟩ ⟨-1,0⟩ 6) (.leaf ⟨112,10⟩ ⟨-1,-1⟩ ⟨-1,0⟩ 2)) (.splitX3 (.leaf ⟨120,-16⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2)))
private theorem c_4 : checkTwoVarTree false (-425984) (933888) (32768) (16384) (-983040) (-196608) (65536) (65536) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨128,24⟩ ⟨0,0⟩ 4) .skip) (.splitY2 (.leaf ⟨102,22⟩ ⟨0,0⟩ ⟨-1,0⟩ 5) (.leaf ⟨1,0⟩ ⟨126,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2))
private theorem c_5 : checkTwoVarTree false (-425984) (966656) (32768) (16384) (-983040) (-229376) (65536) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨124,16⟩ ⟨0,0⟩ 5) .skip) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨124,-16⟩ ⟨-2,-1⟩ ⟨-1,1⟩ 3) (.leaf ⟨1,0⟩ ⟨122,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨116,-18⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 3)) (.leaf ⟨1,0⟩ ⟨136,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2))
private theorem c_6 : checkTwoVarTree false (-425984) (966656) (32768) (16384) (-983040) (-163840) (65536) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY3 t_5 t_6
private theorem c_7 : checkTwoVarTree false (-425984) (966656) (32768) (16384) (-983040) (-196608) (65536) (65536) t_7 = true := combine_splitY3 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitY2 t_4 t_7
private theorem c_8 : checkTwoVarTree false (-425984) (950272) (32768) (32768) (-983040) (-196608) (65536) (65536) t_8 = true := combine_splitY2 (by decide) c_4 c_7
private def t_9 : TwoVarTree := .splitX2 t_3 t_8
private theorem c_9 : checkTwoVarTree false (-458752) (950272) (65536) (32768) (-983040) (-196608) (65536) (65536) t_9 = true := combine_splitX2 (by decide) c_3 c_8
private def t_10 : TwoVarTree := .skip
private theorem c_10 : checkTwoVarTree false (-458752) (1015808) (65536) (32768) (-983040) (-196608) (65536) (65536) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY2 t_9 t_10
private theorem c_11 : checkTwoVarTree false (-458752) (983040) (65536) (65536) (-983040) (-196608) (65536) (65536) t_11 = true := combine_splitY2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨110,18⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨104,34⟩ ⟨0,0⟩ ⟨-1,0⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨104,32⟩ ⟨0,0⟩ ⟨-1,0⟩ 6) (.leaf ⟨1,0⟩ ⟨108,0⟩ ⟨0,0⟩ 6)) (.splitY2 (.splitY3 (.leaf ⟨108,32⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨100,46⟩ ⟨0,0⟩ ⟨-1,0⟩ 4)) (.splitY3 (.leaf ⟨106,36⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨96,52⟩ ⟨0,0⟩ ⟨-1,0⟩ 5)))))
private theorem c_12 : checkTwoVarTree false (-360448) (950272) (32768) (32768) (-1015808) (-229376) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY3 (.splitX3 .skip (.leaf ⟨112,50⟩ ⟨0,0⟩ ⟨-1,0⟩ 4)) (.splitX3 (.splitY2 .skip (.leaf ⟨92,56⟩ ⟨0,0⟩ ⟨-1,0⟩ 7)) (.leaf ⟨112,52⟩ ⟨0,0⟩ ⟨-1,0⟩ 3)))
private theorem c_13 : checkTwoVarTree false (-294912) (950272) (32768) (32768) (-1015808) (-229376) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX2 t_12 t_13
private theorem c_14 : checkTwoVarTree false (-327680) (950272) (65536) (32768) (-1015808) (-229376) (32768) (32768) t_14 = true := combine_splitX2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := (.leaf ⟨118,4⟩ ⟨-1,-1⟩ ⟨-1,0⟩ 2)
private theorem c_15 : checkTwoVarTree false (-327680) (950272) (65536) (32768) (-950272) (-229376) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX3 t_14 t_15
private theorem c_16 : checkTwoVarTree false (-327680) (950272) (65536) (32768) (-983040) (-229376) (65536) (32768) t_16 = true := combine_splitX3 (by decide) c_14 c_15
private def t_17 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨120,-24⟩ ⟨-2,0⟩ ⟨-1,1⟩ 4) (.leaf ⟨124,-18⟩ ⟨-2,0⟩ ⟨-1,1⟩ 7)) (.leaf ⟨112,12⟩ ⟨-1,-1⟩ ⟨-1,0⟩ 2))
private theorem c_17 : checkTwoVarTree false (-360448) (933888) (32768) (16384) (-983040) (-163840) (65536) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨120,-16⟩ ⟨-1,-2⟩ ⟨-1,1⟩ 5) (.leaf ⟨1,0⟩ ⟨114,0⟩ ⟨0,0⟩ 7)) (.splitY2 (.leaf ⟨124,-8⟩ ⟨-2,-1⟩ ⟨-1,1⟩ 5) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨134,20⟩ ⟨0,-4⟩ 3) (.leaf ⟨1,0⟩ ⟨134,24⟩ ⟨0,-2⟩ 3)) (.leaf ⟨1,0⟩ ⟨138,0⟩ ⟨0,-1⟩ 3)) (.leaf ⟨120,-2⟩ ⟨-2,-1⟩ ⟨-1,1⟩ 4)))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2))
private theorem c_18 : checkTwoVarTree false (-360448) (966656) (32768) (16384) (-983040) (-163840) (65536) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY2 t_17 t_18
private theorem c_19 : checkTwoVarTree false (-360448) (950272) (32768) (32768) (-983040) (-163840) (65536) (32768) t_19 = true := combine_splitY2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.leaf ⟨128,-4⟩ ⟨-2,-1⟩ ⟨-1,1⟩ 3) .skip)) (.leaf ⟨104,56⟩ ⟨0,-2⟩ ⟨-1,0⟩ 5))
private theorem c_20 : checkTwoVarTree false (-294912) (950272) (32768) (32768) (-1015808) (-180224) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY2 (.splitX3 .skip (.leaf ⟨104,54⟩ ⟨0,-2⟩ ⟨-1,0⟩ 3)) (.splitX2 (.splitY2 (.splitX3 .skip (.leaf ⟨100,56⟩ ⟨0,-2⟩ ⟨-1,0⟩ 2)) (.splitX3 (.leaf ⟨120,6⟩ ⟨-2,-1⟩ ⟨-1,1⟩ 3) (.leaf ⟨1,0⟩ ⟨138,0⟩ ⟨0,-1⟩ 3))) (.splitY2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨126,30⟩ ⟨1,-2⟩ 7)) (.splitX3 (.leaf ⟨122,12⟩ ⟨-2,-1⟩ ⟨-1,1⟩ 5) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4)))))
private theorem c_21 : checkTwoVarTree false (-294912) (950272) (32768) (32768) (-1015808) (-147456) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY3 t_20 t_21
private theorem c_22 : checkTwoVarTree false (-294912) (950272) (32768) (32768) (-1015808) (-163840) (32768) (32768) t_22 = true := combine_splitY3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.leaf ⟨114,6⟩ ⟨-1,-1⟩ ⟨-1,0⟩ 2)
private theorem c_23 : checkTwoVarTree false (-294912) (950272) (32768) (32768) (-950272) (-163840) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX3 t_22 t_23
private theorem c_24 : checkTwoVarTree false (-294912) (950272) (32768) (32768) (-983040) (-163840) (65536) (32768) t_24 = true := combine_splitX3 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitX2 t_19 t_24
private theorem c_25 : checkTwoVarTree false (-327680) (950272) (65536) (32768) (-983040) (-163840) (65536) (32768) t_25 = true := combine_splitX2 (by decide) c_19 c_24
private def t_26 : TwoVarTree := .splitY3 t_16 t_25
private theorem c_26 : checkTwoVarTree false (-327680) (950272) (65536) (32768) (-983040) (-196608) (65536) (65536) t_26 = true := combine_splitY3 (by decide) c_16 c_25
private def t_27 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨138,-16⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨150,-16⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) .skip)
private theorem c_27 : checkTwoVarTree false (-360448) (1015808) (32768) (32768) (-983040) (-196608) (65536) (65536) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨152,16⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,0⟩ ⟨150,-16⟩ ⟨0,-1⟩ 3)) (.splitY2 (.leaf ⟨1,0⟩ ⟨148,16⟩ ⟨1,-1⟩ 6) (.leaf ⟨1,0⟩ ⟨182,-6⟩ ⟨1,-1⟩ 4))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2))
private theorem c_28 : checkTwoVarTree false (-294912) (999424) (32768) (16384) (-983040) (-229376) (65536) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨154,16⟩ ⟨1,0⟩ 5) (.leaf ⟨1,0⟩ ⟨172,-12⟩ ⟨0,-2⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨130,0⟩ ⟨1,0⟩ 6) (.leaf ⟨1,0⟩ ⟨142,12⟩ ⟨1,0⟩ 5)) (.leaf ⟨1,0⟩ ⟨172,-6⟩ ⟨1,0⟩ 4))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2))
private theorem c_29 : checkTwoVarTree false (-294912) (999424) (32768) (16384) (-983040) (-163840) (65536) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY3 t_28 t_29
private theorem c_30 : checkTwoVarTree false (-294912) (999424) (32768) (16384) (-983040) (-196608) (65536) (65536) t_30 = true := combine_splitY3 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .skip
private theorem c_31 : checkTwoVarTree false (-294912) (1032192) (32768) (16384) (-983040) (-196608) (65536) (65536) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitY2 t_30 t_31
private theorem c_32 : checkTwoVarTree false (-294912) (1015808) (32768) (32768) (-983040) (-196608) (65536) (65536) t_32 = true := combine_splitY2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .splitX2 t_27 t_32
private theorem c_33 : checkTwoVarTree false (-327680) (1015808) (65536) (32768) (-983040) (-196608) (65536) (65536) t_33 = true := combine_splitX2 (by decide) c_27 c_32
private def t_34 : TwoVarTree := .splitY2 t_26 t_33
private theorem c_34 : checkTwoVarTree false (-327680) (983040) (65536) (65536) (-983040) (-196608) (65536) (65536) t_34 = true := combine_splitY2 (by decide) c_26 c_33
private def t_35 : TwoVarTree := .splitX2 t_11 t_34
private theorem c_35 : checkTwoVarTree false (-393216) (983040) (131072) (65536) (-983040) (-196608) (65536) (65536) t_35 = true := combine_splitX2 (by decide) c_11 c_34
private def t_36 : TwoVarTree := .splitY2 t_2 t_35
private theorem c_36 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (-983040) (-196608) (65536) (65536) t_36 = true := combine_splitY2 (by decide) c_2 c_35
private def t_37 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)
private theorem c_37 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (-851968) (-196608) (65536) (65536) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX3 t_36 t_37
private theorem c_38 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (-917504) (-196608) (131072) (65536) t_38 = true := combine_splitX3 (by decide) c_36 c_37

def s2_tree_55 : TwoVarTree := t_38
theorem s2_cert_55 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (-917504) (-196608) (131072) (65536) s2_tree_55 = true := c_38

end DualSmale
