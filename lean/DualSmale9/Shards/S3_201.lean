import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨168,-24⟩ ⟨1,-2⟩ 5))) .skip)))) .skip))
private theorem c_0 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-1015808) (294912) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨166,-6⟩ ⟨1,-2⟩ 5)) (.splitY2 (.splitY3 (.splitX3 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨132,0⟩ ⟨1,-1⟩ 3)) .skip)) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨158,14⟩ ⟨1,-1⟩ 2) (.leaf ⟨0,1⟩ ⟨140,58⟩ ⟨2,-3⟩ 5))) (.leaf ⟨0,4⟩ ⟨160,18⟩ ⟨1,0⟩ 4))))
private theorem c_1 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-1015808) (294912) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨168,-8⟩ ⟨1,0⟩ 5) (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨136,18⟩ ⟨1,-3⟩ 4) (.splitX3 .skip (.splitX2 (.leaf ⟨1,2⟩ ⟨170,-4⟩ ⟨1,0⟩ 2) (.leaf ⟨5,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))) (.leaf ⟨0,1⟩ ⟨206,58⟩ ⟨1,-2⟩ 3)))
private theorem c_2 : checkTwoVarTree true (163840) (1032192) (32768) (16384) (-1015808) (294912) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (163840) (1015808) (32768) (32768) (-1015808) (294912) (32768) (32768) t_3 = true := combine_splitY2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨1,-2⟩ 7)) .skip) (.leaf ⟨1,0⟩ ⟨156,-4⟩ ⟨1,-3⟩ 7)) (.splitY2 (.leaf ⟨1,1⟩ ⟨108,4⟩ ⟨1,-1⟩ 4) (.leaf ⟨-1,4⟩ ⟨202,26⟩ ⟨1,-1⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨2,2⟩ ⟨202,-84⟩ ⟨0,-3⟩ 3) .skip) (.splitY2 (.leaf ⟨0,1⟩ ⟨196,36⟩ ⟨1,-1⟩ 3) .skip)))
private theorem c_4 : checkTwoVarTree true (229376) (1015808) (32768) (32768) (-1015808) (294912) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (-1015808) (294912) (32768) (32768) t_5 = true := combine_splitX2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitY2 t_0 t_5
private theorem c_6 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-1015808) (294912) (32768) (32768) t_6 = true := combine_splitY2 (by decide) c_0 c_5
private def t_7 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨142,14⟩ ⟨1,-1⟩ 7)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨208,20⟩ ⟨1,-3⟩ 4)))) (.splitY3 (.splitY2 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨178,0⟩ ⟨1,-2⟩ 3))) (.splitX2 (.leaf ⟨1,0⟩ ⟨130,2⟩ ⟨1,-1⟩ 2) (.leaf ⟨0,11⟩ ⟨176,8⟩ ⟨1,0⟩ 3))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨68,-8⟩ ⟨0,-1⟩ 4) (.leaf ⟨-1,3⟩ ⟨202,74⟩ ⟨2,-3⟩ 3)))))))
private theorem c_7 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-966656) (278528) (16384) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨210,8⟩ ⟨1,-3⟩ 4))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨212,10⟩ ⟨1,-3⟩ 5)))) (.splitY3 (.splitY2 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨33,-124⟩ ⟨0,0⟩ 2))) (.leaf ⟨1,7⟩ ⟨144,8⟩ ⟨1,0⟩ 3)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨154,20⟩ ⟨1,-1⟩ 3)))))
private theorem c_8 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-933888) (278528) (16384) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨202,20⟩ ⟨1,-3⟩ 3) (.leaf ⟨1,1⟩ ⟨214,16⟩ ⟨1,-3⟩ 4)) (.leaf ⟨1,1⟩ ⟨218,50⟩ ⟨1,-3⟩ 4)) (.splitY2 (.leaf ⟨5,10⟩ ⟨138,-48⟩ ⟨1,0⟩ 3) (.leaf ⟨2,3⟩ ⟨202,-68⟩ ⟨0,-3⟩ 3)))
private theorem c_9 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-933888) (278528) (16384) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-933888) (278528) (16384) (16384) t_10 = true := combine_splitY2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitX3 t_7 t_10
private theorem c_11 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-950272) (278528) (32768) (16384) t_11 = true := combine_splitX3 (by decide) c_7 c_10
private def t_12 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨194,24⟩ ⟨1,-3⟩ 4))) .skip) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨184,-32⟩ ⟨0,-3⟩ 3) (.leaf ⟨0,11⟩ ⟨176,6⟩ ⟨1,0⟩ 2)))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨0,7⟩ ⟨152,6⟩ ⟨1,0⟩ 3)))))))
private theorem c_12 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-966656) (311296) (16384) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨156,-28⟩ ⟨0,-3⟩ 4)))) .skip) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨216,82⟩ ⟨3,-4⟩ 3) (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨166,56⟩ ⟨3,-6⟩ 4))))) (.splitX3 .skip (.leaf ⟨4,5⟩ ⟨218,-84⟩ ⟨2,-2⟩ 5))))
private theorem c_13 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-933888) (311296) (16384) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨210,36⟩ ⟨1,-3⟩ 2)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨202,44⟩ ⟨1,-4⟩ 3))) (.splitY3 (.leaf ⟨1,0⟩ ⟨176,16⟩ ⟨1,-7⟩ 3) (.leaf ⟨1,0⟩ ⟨160,16⟩ ⟨1,-7⟩ 4))) (.leaf ⟨3,3⟩ ⟨190,-38⟩ ⟨0,-3⟩ 5)) (.splitX2 (.leaf ⟨3,7⟩ ⟨130,-44⟩ ⟨0,-1⟩ 6) (.leaf ⟨1,1⟩ ⟨109,-2⟩ ⟨0,-2⟩ 4)))
private theorem c_14 : checkTwoVarTree true (147456) (966656) (16384) (16384) (-933888) (311296) (16384) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨2,7⟩ ⟨142,-14⟩ ⟨0,-4⟩ 5) (.leaf ⟨1,1⟩ ⟨116,-16⟩ ⟨0,-3⟩ 4)) (.leaf ⟨2,3⟩ ⟨186,-66⟩ ⟨0,-3⟩ 2)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨2,5⟩ ⟨186,-52⟩ ⟨0,-3⟩ 2)) (.leaf ⟨1,1⟩ ⟨208,74⟩ ⟨3,-4⟩ 2)) (.leaf ⟨0,11⟩ ⟨160,-2⟩ ⟨1,0⟩ 4))) (.splitX2 (.leaf ⟨0,3⟩ ⟨200,-12⟩ ⟨0,-3⟩ 3) (.leaf ⟨-1,3⟩ ⟨190,54⟩ ⟨1,-2⟩ 3)))
private theorem c_15 : checkTwoVarTree true (180224) (966656) (16384) (16384) (-933888) (311296) (16384) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX2 t_14 t_15
private theorem c_16 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-933888) (311296) (16384) (16384) t_16 = true := combine_splitX2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitY2 t_13 t_16
private theorem c_17 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-933888) (311296) (16384) (16384) t_17 = true := combine_splitY2 (by decide) c_13 c_16
private def t_18 : TwoVarTree := .splitX3 t_12 t_17
private theorem c_18 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-950272) (311296) (32768) (16384) t_18 = true := combine_splitX3 (by decide) c_12 c_17
private def t_19 : TwoVarTree := .splitY3 t_11 t_18
private theorem c_19 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-950272) (294912) (32768) (32768) t_19 = true := combine_splitY3 (by decide) c_11 c_18
private def t_20 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨150,-20⟩ ⟨1,-2⟩ 4)))) .skip))
private theorem c_20 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-966656) (278528) (16384) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨194,-16⟩ ⟨1,-2⟩ 3)) (.leaf ⟨1,2⟩ ⟨186,14⟩ ⟨2,-3⟩ 4)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨154,0⟩ ⟨1,-2⟩ 5))) (.leaf ⟨1,0⟩ ⟨142,0⟩ ⟨1,-2⟩ 5))
private theorem c_21 : checkTwoVarTree true (212992) (966656) (16384) (16384) (-966656) (278528) (16384) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨1,2⟩ ⟨190,12⟩ ⟨2,-3⟩ 5) (.leaf ⟨1,2⟩ ⟨182,-42⟩ ⟨1,-1⟩ 3)) (.splitY2 (.leaf ⟨0,9⟩ ⟨168,-16⟩ ⟨1,-2⟩ 4) (.leaf ⟨-1,6⟩ ⟨160,36⟩ ⟨1,0⟩ 2))) (.leaf ⟨0,1⟩ ⟨124,4⟩ ⟨1,-1⟩ 4))
private theorem c_22 : checkTwoVarTree true (245760) (966656) (16384) (16384) (-966656) (278528) (16384) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-966656) (278528) (16384) (16384) t_23 = true := combine_splitX2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitY2 t_20 t_23
private theorem c_24 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-966656) (278528) (16384) (16384) t_24 = true := combine_splitY2 (by decide) c_20 c_23
private def t_25 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨178,14⟩ ⟨2,-3⟩ 3)) (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨218,6⟩ ⟨2,-3⟩ 3))) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨140,2⟩ ⟨1,-2⟩ 4)))) (.splitX2 (.leaf ⟨1,1⟩ ⟨146,0⟩ ⟨1,-2⟩ 4) (.splitY2 (.leaf ⟨0,9⟩ ⟨176,-8⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,1⟩ ⟨188,-8⟩ ⟨1,-3⟩ 3))))
private theorem c_25 : checkTwoVarTree true (212992) (933888) (16384) (16384) (-933888) (278528) (16384) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,13⟩ ⟨114,-2⟩ ⟨1,0⟩ 3) .skip) (.leaf ⟨-1,4⟩ ⟨130,14⟩ ⟨2,-3⟩ 4)) (.leaf ⟨0,2⟩ ⟨128,0⟩ ⟨1,-1⟩ 4)) (.leaf ⟨-1,6⟩ ⟨160,48⟩ ⟨1,0⟩ 3))
private theorem c_26 : checkTwoVarTree true (245760) (933888) (16384) (16384) (-933888) (278528) (16384) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX2 t_25 t_26
private theorem c_27 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-933888) (278528) (16384) (16384) t_27 = true := combine_splitX2 (by decide) c_25 c_26
private def t_28 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨138,24⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,1⟩ ⟨160,0⟩ ⟨1,-4⟩ 6)) (.leaf ⟨0,1⟩ ⟨210,36⟩ ⟨1,-1⟩ 3)) (.splitY2 (.leaf ⟨0,2⟩ ⟨178,14⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,1⟩ ⟨218,40⟩ ⟨1,-1⟩ 2)))
private theorem c_28 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-933888) (278528) (16384) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitY2 t_27 t_28
private theorem c_29 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-933888) (278528) (16384) (16384) t_29 = true := combine_splitY2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitX3 t_24 t_29
private theorem c_30 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-950272) (278528) (32768) (16384) t_30 = true := combine_splitX3 (by decide) c_24 c_29
private def t_31 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨146,16⟩ ⟨1,-3⟩ 3) (.leaf ⟨0,1⟩ ⟨142,8⟩ ⟨1,-4⟩ 4)))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨148,4⟩ ⟨1,-3⟩ 2) (.leaf ⟨0,1⟩ ⟨128,18⟩ ⟨1,-3⟩ 4))))) (.splitY2 (.splitY3 (.splitX2 (.splitX3 .skip (.leaf ⟨0,3⟩ ⟨140,12⟩ ⟨1,-2⟩ 3)) (.leaf ⟨1,1⟩ ⟨110,0⟩ ⟨1,-2⟩ 7)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨180,-14⟩ ⟨1,-2⟩ 4))) (.leaf ⟨0,3⟩ ⟨134,4⟩ ⟨1,-2⟩ 5))))
private theorem c_31 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-966656) (311296) (16384) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨170,30⟩ ⟨2,-3⟩ 3) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨130,20⟩ ⟨1,-3⟩ 3))) (.splitY2 (.splitX3 .skip (.leaf ⟨-1,5⟩ ⟨160,10⟩ ⟨1,-2⟩ 3)) (.leaf ⟨1,1⟩ ⟨146,10⟩ ⟨1,-2⟩ 3)))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨5,21⟩ ⟨170,-32⟩ ⟨1,0⟩ 8))))
private theorem c_32 : checkTwoVarTree true (212992) (933888) (16384) (16384) (-933888) (311296) (16384) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.splitX3 .skip (.leaf ⟨0,9⟩ ⟨134,2⟩ ⟨1,0⟩ 2)) (.leaf ⟨0,2⟩ ⟨126,0⟩ ⟨1,-1⟩ 4)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,2⟩ ⟨170,32⟩ ⟨2,-3⟩ 4)))) (.leaf ⟨-1,5⟩ ⟨142,44⟩ ⟨1,0⟩ 4))
private theorem c_33 : checkTwoVarTree true (245760) (933888) (16384) (16384) (-933888) (311296) (16384) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX2 t_32 t_33
private theorem c_34 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-933888) (311296) (16384) (16384) t_34 = true := combine_splitX2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨102,12⟩ ⟨1,-3⟩ 5) (.leaf ⟨0,1⟩ ⟨134,28⟩ ⟨1,-3⟩ 5)) (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨132,6⟩ ⟨1,-4⟩ 5) (.leaf ⟨0,1⟩ ⟨116,12⟩ ⟨1,-3⟩ 3)) (.leaf ⟨0,1⟩ ⟨144,10⟩ ⟨1,-4⟩ 4))) (.splitX2 (.leaf ⟨0,1⟩ ⟨154,44⟩ ⟨1,-1⟩ 2) (.leaf ⟨1,2⟩ ⟨122,-90⟩ ⟨0,-1⟩ 2))) (.leaf ⟨0,1⟩ ⟨146,14⟩ ⟨1,-2⟩ 5))
private theorem c_35 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-933888) (311296) (16384) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitY2 t_34 t_35
private theorem c_36 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-933888) (311296) (16384) (16384) t_36 = true := combine_splitY2 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .splitX3 t_31 t_36
private theorem c_37 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-950272) (311296) (32768) (16384) t_37 = true := combine_splitX3 (by decide) c_31 c_36
private def t_38 : TwoVarTree := .splitY3 t_30 t_37
private theorem c_38 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-950272) (294912) (32768) (32768) t_38 = true := combine_splitY3 (by decide) c_30 c_37
private def t_39 : TwoVarTree := .splitX2 t_19 t_38
private theorem c_39 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-950272) (294912) (32768) (32768) t_39 = true := combine_splitX2 (by decide) c_19 c_38
private def t_40 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨184,2⟩ ⟨1,-7⟩ 4) (.splitY3 (.leaf ⟨1,0⟩ ⟨192,40⟩ ⟨2,-7⟩ 3) (.leaf ⟨1,0⟩ ⟨184,24⟩ ⟨1,-7⟩ 4))) (.splitY2 (.leaf ⟨1,0⟩ ⟨190,0⟩ ⟨1,-7⟩ 5) (.leaf ⟨4,11⟩ ⟨64,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨0,1⟩ ⟨198,74⟩ ⟨1,-1⟩ 2))
private theorem c_40 : checkTwoVarTree true (147456) (991232) (16384) (8192) (-950272) (278528) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨192,24⟩ ⟨1,-8⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨184,16⟩ ⟨1,-8⟩ 3))) (.leaf ⟨1,0⟩ ⟨168,18⟩ ⟨1,-7⟩ 5)) (.leaf ⟨3,3⟩ ⟨202,-54⟩ ⟨0,-3⟩ 3)) (.leaf ⟨0,3⟩ ⟨176,22⟩ ⟨0,-4⟩ 5))
private theorem c_41 : checkTwoVarTree true (147456) (991232) (16384) (8192) (-950272) (311296) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY3 t_40 t_41
private theorem c_42 : checkTwoVarTree true (147456) (991232) (16384) (8192) (-950272) (294912) (32768) (32768) t_42 = true := combine_splitY3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := (.splitY3 (.leaf ⟨1,2⟩ ⟨202,36⟩ ⟨1,-1⟩ 3) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨190,24⟩ ⟨1,-8⟩ 3) (.leaf ⟨1,0⟩ ⟨190,40⟩ ⟨1,-8⟩ 6)) (.leaf ⟨4,11⟩ ⟨164,-48⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨218,64⟩ ⟨0,-5⟩ 5)))
private theorem c_43 : checkTwoVarTree true (147456) (1007616) (16384) (8192) (-950272) (294912) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitY2 t_42 t_43
private theorem c_44 : checkTwoVarTree true (147456) (999424) (16384) (16384) (-950272) (294912) (32768) (32768) t_44 = true := combine_splitY2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨2,2⟩ ⟨186,-76⟩ ⟨0,-3⟩ 3) (.splitX3 (.leaf ⟨1,2⟩ ⟨186,-48⟩ ⟨0,-3⟩ 4) (.leaf ⟨0,1⟩ ⟨212,18⟩ ⟨0,-5⟩ 7))) (.leaf ⟨5,11⟩ ⟨194,-90⟩ ⟨0,-1⟩ 6))
private theorem c_45 : checkTwoVarTree true (180224) (999424) (16384) (16384) (-950272) (294912) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitX2 t_44 t_45
private theorem c_46 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-950272) (294912) (32768) (32768) t_46 = true := combine_splitX2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨218,28⟩ ⟨0,-3⟩ 4) (.leaf ⟨1,3⟩ ⟨32,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨0,0⟩ ⟨32,0⟩ ⟨0,-1⟩ 6)) (.splitY2 (.leaf ⟨-1,4⟩ ⟨218,42⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-5⟩ 6)))
private theorem c_47 : checkTwoVarTree true (163840) (1032192) (32768) (16384) (-950272) (294912) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitY2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (163840) (1015808) (32768) (32768) (-950272) (294912) (32768) (32768) t_48 = true := combine_splitY2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨168,34⟩ ⟨1,-2⟩ 6) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨140,16⟩ ⟨1,-3⟩ 4) (.splitY2 (.leaf ⟨0,1⟩ ⟨132,18⟩ ⟨1,-3⟩ 4) (.leaf ⟨0,1⟩ ⟨158,18⟩ ⟨1,-4⟩ 4))) (.leaf ⟨0,1⟩ ⟨116,-16⟩ ⟨0,-1⟩ 3))) (.leaf ⟨1,1⟩ ⟨142,-88⟩ ⟨0,-1⟩ 3))
private theorem c_49 : checkTwoVarTree true (212992) (999424) (16384) (16384) (-950272) (294912) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨218,18⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,1⟩ ⟨150,14⟩ ⟨1,-2⟩ 3)) (.leaf ⟨0,3⟩ ⟨96,-16⟩ ⟨0,-1⟩ 5))
private theorem c_50 : checkTwoVarTree true (245760) (999424) (16384) (16384) (-950272) (294912) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitX2 t_49 t_50
private theorem c_51 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-950272) (294912) (32768) (32768) t_51 = true := combine_splitX2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := (.splitX2 (.leaf ⟨0,1⟩ ⟨188,-40⟩ ⟨0,-1⟩ 4) (.leaf ⟨-1,13⟩ ⟨110,0⟩ ⟨0,0⟩ 4))
private theorem c_52 : checkTwoVarTree true (229376) (1032192) (32768) (16384) (-950272) (294912) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitY2 t_51 t_52
private theorem c_53 : checkTwoVarTree true (229376) (1015808) (32768) (32768) (-950272) (294912) (32768) (32768) t_53 = true := combine_splitY2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitX2 t_48 t_53
private theorem c_54 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (-950272) (294912) (32768) (32768) t_54 = true := combine_splitX2 (by decide) c_48 c_53
private def t_55 : TwoVarTree := .splitY2 t_39 t_54
private theorem c_55 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-950272) (294912) (32768) (32768) t_55 = true := combine_splitY2 (by decide) c_39 c_54
private def t_56 : TwoVarTree := .splitX3 t_6 t_55
private theorem c_56 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-983040) (294912) (65536) (32768) t_56 = true := combine_splitX3 (by decide) c_6 c_55
private def t_57 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨166,48⟩ ⟨4,-11⟩ 7) .skip) (.leaf ⟨1,2⟩ ⟨190,-58⟩ ⟨0,-1⟩ 3)) (.leaf ⟨2,3⟩ ⟨180,-90⟩ ⟨0,-1⟩ 4))) (.splitY2 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨3,11⟩ ⟨178,-48⟩ ⟨1,0⟩ 4) .skip)) (.splitY2 .skip (.leaf ⟨-1,4⟩ ⟨202,26⟩ ⟨1,-1⟩ 3))) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨134,0⟩ ⟨0,-3⟩ 6) (.leaf ⟨3,9⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) .skip) (.leaf ⟨0,9⟩ ⟨206,-42⟩ ⟨0,-1⟩ 4)))))
private theorem c_57 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-1015808) (360448) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .skip
private theorem c_58 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-966656) (344064) (16384) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .skip
private theorem c_59 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-933888) (344064) (16384) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨3,5⟩ ⟨118,-58⟩ ⟨0,-1⟩ 3))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨208,8⟩ ⟨0,-4⟩ 3)))) (.splitX2 (.splitY2 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨218,34⟩ ⟨0,-8⟩ 4)) (.leaf ⟨1,1⟩ ⟨218,28⟩ ⟨0,-8⟩ 4)) (.splitY2 (.leaf ⟨1,0⟩ ⟨180,0⟩ ⟨0,-8⟩ 4) (.leaf ⟨1,0⟩ ⟨194,6⟩ ⟨0,-8⟩ 3))))
private theorem c_60 : checkTwoVarTree true (147456) (966656) (16384) (16384) (-933888) (335872) (16384) (8192) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitX3 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨168,0⟩ ⟨0,-8⟩ 7)) (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨166,0⟩ ⟨0,-8⟩ 4)) (.splitX2 (.leaf ⟨7,23⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨4,11⟩ ⟨64,0⟩ ⟨0,0⟩ 4))))
private theorem c_61 : checkTwoVarTree true (147456) (966656) (16384) (16384) (-933888) (352256) (16384) (8192) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitY3 t_60 t_61
private theorem c_62 : checkTwoVarTree true (147456) (966656) (16384) (16384) (-933888) (344064) (16384) (16384) t_62 = true := combine_splitY3 (by decide) c_60 c_61
private def t_63 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨2,2⟩ ⟨146,-42⟩ ⟨0,-3⟩ 4) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨214,84⟩ ⟨3,-3⟩ 3))) (.leaf ⟨1,0⟩ ⟨164,16⟩ ⟨2,-5⟩ 4))
private theorem c_63 : checkTwoVarTree true (180224) (966656) (16384) (16384) (-933888) (344064) (16384) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitX2 t_62 t_63
private theorem c_64 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-933888) (344064) (16384) (16384) t_64 = true := combine_splitX2 (by decide) c_62 c_63
private def t_65 : TwoVarTree := .splitY2 t_59 t_64
private theorem c_65 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-933888) (344064) (16384) (16384) t_65 = true := combine_splitY2 (by decide) c_59 c_64
private def t_66 : TwoVarTree := .splitX3 t_58 t_65
private theorem c_66 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-950272) (344064) (32768) (16384) t_66 = true := combine_splitX3 (by decide) c_58 c_65
private def t_67 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨180,20⟩ ⟨0,-9⟩ 3) (.leaf ⟨4,11⟩ ⟨64,0⟩ ⟨0,0⟩ 7)))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,4⟩ ⟨192,-20⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,0⟩ ⟨176,0⟩ ⟨-1,-9⟩ 4))))) (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨0,3⟩ ⟨132,38⟩ ⟨1,0⟩ 2))) (.splitY2 (.leaf ⟨1,1⟩ ⟨200,78⟩ ⟨3,-4⟩ 4) (.leaf ⟨5,10⟩ ⟨168,-72⟩ ⟨0,-1⟩ 3))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨2,3⟩ ⟨218,-76⟩ ⟨-1,-3⟩ 4)))))))
private theorem c_67 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-950272) (376832) (32768) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY3 t_66 t_67
private theorem c_68 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-950272) (360448) (32768) (32768) t_68 = true := combine_splitY3 (by decide) c_66 c_67
private def t_69 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨100,18⟩ ⟨1,-3⟩ 4) (.leaf ⟨0,1⟩ ⟨120,20⟩ ⟨1,-3⟩ 4)))) .skip) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨5,17⟩ ⟨166,-60⟩ ⟨1,0⟩ 3) (.leaf ⟨-1,3⟩ ⟨168,40⟩ ⟨1,0⟩ 2)))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨146,14⟩ ⟨1,-1⟩ 3))))))
private theorem c_69 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-966656) (344064) (16384) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨88,20⟩ ⟨1,-1⟩ 4))) .skip) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨-1,6⟩ ⟨152,46⟩ ⟨1,0⟩ 3))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨152,16⟩ ⟨1,-1⟩ 3)))))
private theorem c_70 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-933888) (344064) (16384) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨90,16⟩ ⟨1,-3⟩ 6) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨2,-7⟩ 7))) (.leaf ⟨0,1⟩ ⟨100,20⟩ ⟨1,-3⟩ 4)) (.splitY2 (.leaf ⟨1,3⟩ ⟨194,-4⟩ ⟨1,-2⟩ 3) (.splitY3 (.leaf ⟨0,1⟩ ⟨126,22⟩ ⟨1,-3⟩ 3) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨172,20⟩ ⟨1,-7⟩ 4))))) (.splitX2 (.leaf ⟨3,7⟩ ⟨68,-20⟩ ⟨0,-2⟩ 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨2,-7⟩ 7)))
private theorem c_71 : checkTwoVarTree true (212992) (966656) (16384) (16384) (-933888) (344064) (16384) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY2 (.leaf ⟨-1,6⟩ ⟨152,48⟩ ⟨1,0⟩ 3) (.leaf ⟨-2,5⟩ ⟨218,26⟩ ⟨1,-1⟩ 4))
private theorem c_72 : checkTwoVarTree true (245760) (966656) (16384) (16384) (-933888) (344064) (16384) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitX2 t_71 t_72
private theorem c_73 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-933888) (344064) (16384) (16384) t_73 = true := combine_splitX2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitY2 t_70 t_73
private theorem c_74 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-933888) (344064) (16384) (16384) t_74 = true := combine_splitY2 (by decide) c_70 c_73
private def t_75 : TwoVarTree := .splitX3 t_69 t_74
private theorem c_75 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-950272) (344064) (32768) (16384) t_75 = true := combine_splitX3 (by decide) c_69 c_74
private def t_76 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨-3,7⟩ ⟨158,38⟩ ⟨1,0⟩ 3)))) .skip)))
private theorem c_76 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-966656) (376832) (16384) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨-1,5⟩ ⟨128,52⟩ ⟨1,0⟩ 3))) .skip))
private theorem c_77 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-933888) (376832) (16384) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitY3 (.splitX2 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨3,11⟩ ⟨128,-32⟩ ⟨1,0⟩ 3))) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨158,2⟩ ⟨1,-7⟩ 4))) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨140,16⟩ ⟨1,-7⟩ 4)))))
private theorem c_78 : checkTwoVarTree true (212992) (958464) (16384) (8192) (-933888) (376832) (16384) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitX2 (.leaf ⟨3,11⟩ ⟨126,-32⟩ ⟨1,0⟩ 5) (.splitY2 (.splitY3 (.leaf ⟨6,23⟩ ⟨184,-46⟩ ⟨1,0⟩ 3) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨168,26⟩ ⟨1,-8⟩ 4))) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-7⟩ 3) (.splitX3 (.leaf ⟨0,1⟩ ⟨148,20⟩ ⟨1,-7⟩ 4) (.leaf ⟨-2,5⟩ ⟨218,58⟩ ⟨1,-2⟩ 2)))))
private theorem c_79 : checkTwoVarTree true (212992) (974848) (16384) (8192) (-933888) (376832) (16384) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitY2 t_78 t_79
private theorem c_80 : checkTwoVarTree true (212992) (966656) (16384) (16384) (-933888) (376832) (16384) (16384) t_80 = true := combine_splitY2 (by decide) c_78 c_79
private def t_81 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨150,14⟩ ⟨1,-1⟩ 3) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨168,16⟩ ⟨1,-7⟩ 4)) (.leaf ⟨1,0⟩ ⟨152,0⟩ ⟨1,-7⟩ 4))) (.splitY2 (.leaf ⟨1,1⟩ ⟨156,16⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,3⟩ ⟨68,-16⟩ ⟨0,-1⟩ 4))) (.splitX2 (.leaf ⟨7,17⟩ ⟨164,-80⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,1⟩ ⟨184,-18⟩ ⟨0,-3⟩ 4)))
private theorem c_81 : checkTwoVarTree true (245760) (966656) (16384) (16384) (-933888) (376832) (16384) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX2 t_80 t_81
private theorem c_82 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-933888) (376832) (16384) (16384) t_82 = true := combine_splitX2 (by decide) c_80 c_81
private def t_83 : TwoVarTree := .splitY2 t_77 t_82
private theorem c_83 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-933888) (376832) (16384) (16384) t_83 = true := combine_splitY2 (by decide) c_77 c_82
private def t_84 : TwoVarTree := .splitX3 t_76 t_83
private theorem c_84 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-950272) (376832) (32768) (16384) t_84 = true := combine_splitX3 (by decide) c_76 c_83
private def t_85 : TwoVarTree := .splitY3 t_75 t_84
private theorem c_85 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-950272) (360448) (32768) (32768) t_85 = true := combine_splitY3 (by decide) c_75 c_84
private def t_86 : TwoVarTree := .splitX2 t_68 t_85
private theorem c_86 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-950272) (360448) (32768) (32768) t_86 = true := combine_splitX2 (by decide) c_68 c_85
private def t_87 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.splitX2 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,8⟩ ⟨162,0⟩ ⟨1,0⟩ 3))) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨174,-6⟩ ⟨0,-8⟩ 4))) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨168,48⟩ ⟨4,-11⟩ 4))) (.leaf ⟨1,0⟩ ⟨210,12⟩ ⟨0,-8⟩ 4)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨184,-6⟩ ⟨-1,-8⟩ 6)))
private theorem c_87 : checkTwoVarTree true (147456) (991232) (16384) (8192) (-950272) (360448) (32768) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,2⟩ ⟨192,52⟩ ⟨2,-7⟩ 4) (.leaf ⟨2,6⟩ ⟨210,-90⟩ ⟨0,-1⟩ 4)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,7⟩ ⟨142,4⟩ ⟨1,0⟩ 3) (.leaf ⟨0,3⟩ ⟨218,54⟩ ⟨2,-2⟩ 2)) (.leaf ⟨1,0⟩ ⟨162,48⟩ ⟨4,-11⟩ 3)) (.splitX2 (.leaf ⟨1,9⟩ ⟨184,-20⟩ ⟨0,-1⟩ 5) (.leaf ⟨4,7⟩ ⟨196,-90⟩ ⟨0,-1⟩ 2))))
private theorem c_88 : checkTwoVarTree true (147456) (1007616) (16384) (8192) (-950272) (360448) (32768) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitY2 t_87 t_88
private theorem c_89 : checkTwoVarTree true (147456) (999424) (16384) (16384) (-950272) (360448) (32768) (32768) t_89 = true := combine_splitY2 (by decide) c_87 c_88
private def t_90 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.splitY3 (.splitY2 (.splitX3 .skip (.leaf ⟨1,3⟩ ⟨218,-36⟩ ⟨0,-4⟩ 2)) (.leaf ⟨1,2⟩ ⟨206,-12⟩ ⟨0,-4⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨152,0⟩ ⟨0,-5⟩ 3))) (.leaf ⟨0,3⟩ ⟨202,42⟩ ⟨2,-2⟩ 3)) (.leaf ⟨1,1⟩ ⟨208,16⟩ ⟨0,-3⟩ 4)) (.splitX3 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨130,0⟩ ⟨0,-3⟩ 6)) .skip) (.leaf ⟨1,1⟩ ⟨218,-52⟩ ⟨-1,-5⟩ 3))) (.leaf ⟨1,1⟩ ⟨128,-76⟩ ⟨0,-1⟩ 7))
private theorem c_90 : checkTwoVarTree true (180224) (999424) (16384) (16384) (-950272) (360448) (32768) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitX2 t_89 t_90
private theorem c_91 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-950272) (360448) (32768) (32768) t_91 = true := combine_splitX2 (by decide) c_89 c_90
private def t_92 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,2⟩ ⟨82,-34⟩ ⟨-2,-4⟩ 5) (.leaf ⟨0,1⟩ ⟨218,84⟩ ⟨0,-4⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,5⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,4⟩ ⟨160,-42⟩ ⟨0,-1⟩ 3)) (.leaf ⟨1,1⟩ ⟨216,-74⟩ ⟨0,-1⟩ 2))) (.leaf ⟨1,1⟩ ⟨214,-74⟩ ⟨0,-1⟩ 3))
private theorem c_92 : checkTwoVarTree true (147456) (1032192) (16384) (16384) (-950272) (360448) (32768) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨144,20⟩ ⟨0,-3⟩ 5) (.leaf ⟨0,1⟩ ⟨218,38⟩ ⟨-1,-6⟩ 5)) (.splitX3 (.splitX2 (.leaf ⟨5,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨5,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,5⟩ ⟨210,-8⟩ ⟨0,-1⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨218,8⟩ ⟨-1,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨44,0⟩ ⟨0,-1⟩ 2)) (.leaf ⟨5,12⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_93 : checkTwoVarTree true (180224) (1032192) (16384) (16384) (-950272) (360448) (32768) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitX2 t_92 t_93
private theorem c_94 : checkTwoVarTree true (163840) (1032192) (32768) (16384) (-950272) (360448) (32768) (32768) t_94 = true := combine_splitX2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .splitY2 t_91 t_94
private theorem c_95 : checkTwoVarTree true (163840) (1015808) (32768) (32768) (-950272) (360448) (32768) (32768) t_95 = true := combine_splitY2 (by decide) c_91 c_94
private def t_96 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨102,20⟩ ⟨1,-3⟩ 4) (.leaf ⟨0,1⟩ ⟨92,20⟩ ⟨1,-3⟩ 4)) (.leaf ⟨0,1⟩ ⟨114,30⟩ ⟨1,-3⟩ 5)) (.splitY2 (.leaf ⟨0,1⟩ ⟨108,18⟩ ⟨1,-3⟩ 5) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨2,-7⟩ 4) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨196,56⟩ ⟨2,-7⟩ 3))))) (.leaf ⟨0,1⟩ ⟨190,74⟩ ⟨1,-1⟩ 3))
private theorem c_96 : checkTwoVarTree true (212992) (991232) (16384) (8192) (-950272) (344064) (32768) (16384) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨144,16⟩ ⟨2,-7⟩ 6) (.leaf ⟨0,9⟩ ⟨160,-16⟩ ⟨1,0⟩ 5))
private theorem c_97 : checkTwoVarTree true (212992) (991232) (16384) (8192) (-950272) (376832) (32768) (16384) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := .splitY3 t_96 t_97
private theorem c_98 : checkTwoVarTree true (212992) (991232) (16384) (8192) (-950272) (360448) (32768) (32768) t_98 = true := combine_splitY3 (by decide) c_96 c_97
private def t_99 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨3,11⟩ ⟨168,-48⟩ ⟨1,0⟩ 3) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨132,42⟩ ⟨1,-4⟩ 4) (.leaf ⟨0,1⟩ ⟨196,86⟩ ⟨3,-8⟩ 3)) (.leaf ⟨0,1⟩ ⟨148,54⟩ ⟨1,-2⟩ 3)) (.leaf ⟨0,1⟩ ⟨208,90⟩ ⟨1,-2⟩ 3)))
private theorem c_99 : checkTwoVarTree true (212992) (1007616) (16384) (8192) (-950272) (360448) (32768) (32768) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitY2 t_98 t_99
private theorem c_100 : checkTwoVarTree true (212992) (999424) (16384) (16384) (-950272) (360448) (32768) (32768) t_100 = true := combine_splitY2 (by decide) c_98 c_99
private def t_101 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨130,14⟩ ⟨1,-3⟩ 7) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-5⟩ 3)) (.leaf ⟨-1,11⟩ ⟨184,2⟩ ⟨1,0⟩ 4)) (.splitY3 (.leaf ⟨0,1⟩ ⟨200,38⟩ ⟨1,-3⟩ 4) (.leaf ⟨0,1⟩ ⟨190,58⟩ ⟨1,-3⟩ 4)))
private theorem c_101 : checkTwoVarTree true (245760) (999424) (16384) (16384) (-950272) (360448) (32768) (32768) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitX2 t_100 t_101
private theorem c_102 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-950272) (360448) (32768) (32768) t_102 = true := combine_splitX2 (by decide) c_100 c_101
private def t_103 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,3⟩ ⟨174,-56⟩ ⟨0,-1⟩ 7) .skip) (.splitY2 (.leaf ⟨1,1⟩ ⟨214,10⟩ ⟨1,0⟩ 2) .skip))
private theorem c_103 : checkTwoVarTree true (229376) (1032192) (32768) (16384) (-950272) (360448) (32768) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitY2 t_102 t_103
private theorem c_104 : checkTwoVarTree true (229376) (1015808) (32768) (32768) (-950272) (360448) (32768) (32768) t_104 = true := combine_splitY2 (by decide) c_102 c_103
private def t_105 : TwoVarTree := .splitX2 t_95 t_104
private theorem c_105 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (-950272) (360448) (32768) (32768) t_105 = true := combine_splitX2 (by decide) c_95 c_104
private def t_106 : TwoVarTree := .splitY2 t_86 t_105
private theorem c_106 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-950272) (360448) (32768) (32768) t_106 = true := combine_splitY2 (by decide) c_86 c_105
private def t_107 : TwoVarTree := .splitX3 t_57 t_106
private theorem c_107 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-983040) (360448) (65536) (32768) t_107 = true := combine_splitX3 (by decide) c_57 c_106
private def t_108 : TwoVarTree := .splitY3 t_56 t_107
private theorem c_108 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-983040) (327680) (65536) (65536) t_108 = true := combine_splitY3 (by decide) c_56 c_107

def s3_tree_201 : TwoVarTree := t_108
theorem s3_cert_201 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-983040) (327680) (65536) (65536) s3_tree_201 = true := c_108

end DualSmale
