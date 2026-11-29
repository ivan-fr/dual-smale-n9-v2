import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨128,-72⟩ ⟨0,-1⟩ 2)) (.leaf ⟨1,1⟩ ⟨200,72⟩ ⟨0,0⟩ 4))
private theorem c_0 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-458752) (819200) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨206,14⟩ ⟨2,-3⟩ 3) (.leaf ⟨1,2⟩ ⟨214,40⟩ ⟨3,-4⟩ 4)) (.leaf ⟨0,1⟩ ⟨140,0⟩ ⟨1,-2⟩ 4)) (.splitY2 (.leaf ⟨1,1⟩ ⟨218,-60⟩ ⟨1,-4⟩ 3) (.leaf ⟨0,1⟩ ⟨200,0⟩ ⟨1,-2⟩ 3)))
private theorem c_1 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-491520) (884736) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-40⟩ ⟨1,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨136,16⟩ ⟨1,-2⟩ 5)) (.leaf ⟨0,0⟩ ⟨192,-12⟩ ⟨1,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨96,-48⟩ ⟨0,-1⟩ 5))
private theorem c_2 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-425984) (884736) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-458752) (884736) (65536) (32768) t_3 = true := combine_splitX3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitY3 t_0 t_3
private theorem c_4 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-458752) (851968) (65536) (65536) t_4 = true := combine_splitY3 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨212,84⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨212,84⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨200,0⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨176,-32⟩ ⟨1,-2⟩ 3)) (.leaf ⟨0,0⟩ ⟨176,-48⟩ ⟨1,-2⟩ 3)) (.splitX2 (.leaf ⟨0,1⟩ ⟨200,56⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))))
private theorem c_5 : checkTwoVarTree true (425984) (966656) (32768) (16384) (-458752) (851968) (65536) (65536) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (425984) (950272) (32768) (32768) (-458752) (851968) (65536) (65536) t_6 = true := combine_splitY2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨2,1⟩ ⟨212,-84⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨212,-76⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨148,-16⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨144,8⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨1,-1⟩ 3)) (.splitX2 (.leaf ⟨1,1⟩ ⟨200,-84⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)))) .skip)
private theorem c_7 : checkTwoVarTree true (491520) (950272) (32768) (32768) (-458752) (851968) (65536) (65536) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (458752) (950272) (65536) (32768) (-458752) (851968) (65536) (65536) t_8 = true := combine_splitX2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨208,76⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨200,84⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨212,-60⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,1⟩ ⟨200,84⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨0,1⟩ ⟨200,84⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨1,1⟩ ⟨208,84⟩ ⟨0,0⟩ 3) (.leaf ⟨1,1⟩ ⟨200,84⟩ ⟨0,0⟩ 2))))
private theorem c_9 : checkTwoVarTree true (425984) (950272) (32768) (32768) (-327680) (851968) (65536) (65536) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨2,1⟩ ⟨204,-68⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨2,1⟩ ⟨212,-76⟩ ⟨0,0⟩ 3) (.leaf ⟨2,1⟩ ⟨212,-68⟩ ⟨0,0⟩ 2))) .skip)
private theorem c_10 : checkTwoVarTree true (491520) (950272) (32768) (32768) (-327680) (851968) (65536) (65536) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (458752) (950272) (65536) (32768) (-327680) (851968) (65536) (65536) t_11 = true := combine_splitX2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitX3 t_8 t_11
private theorem c_12 : checkTwoVarTree true (458752) (950272) (65536) (32768) (-393216) (851968) (131072) (65536) t_12 = true := combine_splitX3 (by decide) c_8 c_11
private def t_13 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,2⟩ ⟨214,22⟩ ⟨3,-5⟩ 3) .skip) (.leaf ⟨1,1⟩ ⟨212,-72⟩ ⟨2,-6⟩ 4)) (.leaf ⟨0,1⟩ ⟨106,-8⟩ ⟨1,-2⟩ 4)) (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,2⟩ ⟨109,-8⟩ ⟨2,-4⟩ 3) (.leaf ⟨0,2⟩ ⟨212,0⟩ ⟨2,-5⟩ 3)) .skip) (.leaf ⟨0,1⟩ ⟨184,16⟩ ⟨2,-3⟩ 4)) (.splitY2 (.leaf ⟨1,1⟩ ⟨192,-36⟩ ⟨2,-5⟩ 5) (.leaf ⟨0,0⟩ ⟨120,-32⟩ ⟨1,-3⟩ 7)))) .skip)
private theorem c_13 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-458752) (983040) (65536) (65536) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨112,16⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨204,4⟩ ⟨3,-3⟩ 7)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨2,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨208,32⟩ ⟨4,-3⟩ 3))) .skip)
private theorem c_14 : checkTwoVarTree true (425984) (966656) (32768) (16384) (-458752) (983040) (65536) (65536) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitY2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (425984) (950272) (32768) (32768) (-458752) (983040) (65536) (65536) t_15 = true := combine_splitY2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨200,0⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,1⟩ ⟨200,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨34,-1⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨3,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨204,32⟩ ⟨3,-3⟩ 3))) .skip) .skip)
private theorem c_16 : checkTwoVarTree true (491520) (950272) (32768) (32768) (-458752) (983040) (65536) (65536) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (458752) (950272) (65536) (32768) (-458752) (983040) (65536) (65536) t_17 = true := combine_splitX2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨164,16⟩ ⟨1,-3⟩ 4) (.splitX3 (.leaf ⟨0,1⟩ ⟨126,0⟩ ⟨1,-3⟩ 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨96,2⟩ ⟨1,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨152,0⟩ ⟨1,-4⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨2,-5⟩ 2) (.leaf ⟨0,0⟩ ⟨184,-66⟩ ⟨0,-5⟩ 5)))
private theorem c_18 : checkTwoVarTree true (409600) (933888) (16384) (16384) (-360448) (950272) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨176,-84⟩ ⟨0,-3⟩ 3) (.splitX3 (.leaf ⟨0,1⟩ ⟨184,-16⟩ ⟨1,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨176,-20⟩ ⟨1,-4⟩ 3))) (.leaf ⟨0,0⟩ ⟨44,-21⟩ ⟨0,-1⟩ 3))
private theorem c_19 : checkTwoVarTree true (442368) (933888) (16384) (16384) (-360448) (950272) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-360448) (950272) (32768) (32768) t_20 = true := combine_splitX2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨0,0⟩ ⟨76,-15⟩ ⟨0,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨51,-9⟩ ⟨0,-1⟩ 3))) (.leaf ⟨0,0⟩ ⟨184,-66⟩ ⟨-1,-1⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨69,-7⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨200,-90⟩ ⟨-1,-3⟩ 2)))
private theorem c_21 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-294912) (950272) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX3 t_20 t_21
private theorem c_22 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-327680) (950272) (65536) (32768) t_22 = true := combine_splitX3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨71,-3⟩ ⟨1,-2⟩ 3)) .skip)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨160,-48⟩ ⟨1,-4⟩ 4)) .skip) (.leaf ⟨0,0⟩ ⟨128,-40⟩ ⟨2,-5⟩ 5))) (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨156,0⟩ ⟨1,-4⟩ 3)) (.leaf ⟨0,0⟩ ⟨152,32⟩ ⟨2,-5⟩ 5)) .skip) (.leaf ⟨0,1⟩ ⟨67,0⟩ ⟨0,0⟩ 6)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨160,-36⟩ ⟨1,-5⟩ 4) .skip) (.leaf ⟨0,0⟩ ⟨200,16⟩ ⟨5,-6⟩ 4))))
private theorem c_23 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-327680) (1015808) (65536) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY3 t_22 t_23
private theorem c_24 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-327680) (983040) (65536) (65536) t_24 = true := combine_splitY3 (by decide) c_22 c_23
private def t_25 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨176,-68⟩ ⟨0,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨204,-76⟩ ⟨1,-1⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨206,-74⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨214,56⟩ ⟨5,-6⟩ 3)))
private theorem c_25 : checkTwoVarTree true (425984) (966656) (32768) (16384) (-327680) (950272) (65536) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨192,-8⟩ ⟨5,-6⟩ 3) (.leaf ⟨0,0⟩ ⟨184,-24⟩ ⟨5,-6⟩ 2)) (.leaf ⟨0,0⟩ ⟨184,-24⟩ ⟨5,-7⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨142,-18⟩ ⟨3,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨184,-12⟩ ⟨5,-6⟩ 4)))
private theorem c_26 : checkTwoVarTree true (425984) (966656) (32768) (16384) (-327680) (1015808) (65536) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitY3 t_25 t_26
private theorem c_27 : checkTwoVarTree true (425984) (966656) (32768) (16384) (-327680) (983040) (65536) (65536) t_27 = true := combine_splitY3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitY2 t_24 t_27
private theorem c_28 : checkTwoVarTree true (425984) (950272) (32768) (32768) (-327680) (983040) (65536) (65536) t_28 = true := combine_splitY2 (by decide) c_24 c_27
private def t_29 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨176,-84⟩ ⟨0,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,1⟩ ⟨148,84⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨1,1⟩ ⟨148,84⟩ ⟨0,0⟩ 3) (.leaf ⟨1,1⟩ ⟨212,-60⟩ ⟨0,0⟩ 2)))
private theorem c_29 : checkTwoVarTree true (491520) (933888) (32768) (16384) (-327680) (950272) (65536) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,-1⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨184,-36⟩ ⟨4,-7⟩ 3)) (.leaf ⟨0,0⟩ ⟨184,-32⟩ ⟨4,-5⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨192,16⟩ ⟨5,-6⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨184,-32⟩ ⟨4,-5⟩ 4)))
private theorem c_30 : checkTwoVarTree true (491520) (933888) (32768) (16384) (-327680) (1015808) (65536) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitY3 t_29 t_30
private theorem c_31 : checkTwoVarTree true (491520) (933888) (32768) (16384) (-327680) (983040) (65536) (65536) t_31 = true := combine_splitY3 (by decide) c_29 c_30
private def t_32 : TwoVarTree := .skip
private theorem c_32 : checkTwoVarTree true (491520) (966656) (32768) (16384) (-327680) (983040) (65536) (65536) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (491520) (950272) (32768) (32768) (-327680) (983040) (65536) (65536) t_33 = true := combine_splitY2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitX2 t_28 t_33
private theorem c_34 : checkTwoVarTree true (458752) (950272) (65536) (32768) (-327680) (983040) (65536) (65536) t_34 = true := combine_splitX2 (by decide) c_28 c_33
private def t_35 : TwoVarTree := .splitX3 t_17 t_34
private theorem c_35 : checkTwoVarTree true (458752) (950272) (65536) (32768) (-393216) (983040) (131072) (65536) t_35 = true := combine_splitX3 (by decide) c_17 c_34
private def t_36 : TwoVarTree := .splitY3 t_12 t_35
private theorem c_36 : checkTwoVarTree true (458752) (950272) (65536) (32768) (-393216) (917504) (131072) (131072) t_36 = true := combine_splitY3 (by decide) c_12 c_35
private def t_37 : TwoVarTree := .skip
private theorem c_37 : checkTwoVarTree true (458752) (1015808) (65536) (32768) (-393216) (917504) (131072) (131072) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (458752) (983040) (65536) (65536) (-393216) (917504) (131072) (131072) t_38 = true := combine_splitY2 (by decide) c_36 c_37

def s3_tree_288 : TwoVarTree := t_38
theorem s3_cert_288 : checkTwoVarTree true (458752) (983040) (65536) (65536) (-393216) (917504) (131072) (131072) s3_tree_288 = true := c_38

end DualSmale
