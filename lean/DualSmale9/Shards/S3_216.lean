import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-1015808) (425984) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-2,5⟩ ⟨172,34⟩ ⟨1,0⟩ 3))))
private theorem c_1 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-966656) (409600) (16384) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨128,10⟩ ⟨1,-3⟩ 4) (.leaf ⟨0,1⟩ ⟨148,4⟩ ⟨1,-4⟩ 5)))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨180,0⟩ ⟨1,-2⟩ 4)))))
private theorem c_2 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-933888) (409600) (16384) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨1,1⟩ ⟨184,8⟩ ⟨1,-2⟩ 3) (.splitX3 .skip (.leaf ⟨1,2⟩ ⟨186,-78⟩ ⟨0,-3⟩ 2))) (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨112,14⟩ ⟨1,-3⟩ 4) .skip) (.leaf ⟨0,1⟩ ⟨120,22⟩ ⟨1,-3⟩ 7))) (.leaf ⟨1,0⟩ ⟨100,-62⟩ ⟨0,-1⟩ 3)) (.splitY2 (.leaf ⟨0,1⟩ ⟨94,20⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨154,42⟩ ⟨1,-1⟩ 3)))
private theorem c_3 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-933888) (409600) (16384) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-933888) (409600) (16384) (16384) t_4 = true := combine_splitY2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitX3 t_1 t_4
private theorem c_5 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-950272) (409600) (32768) (16384) t_5 = true := combine_splitX3 (by decide) c_1 c_4
private def t_6 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨-1,7⟩ ⟨140,4⟩ ⟨1,0⟩ 3)) (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨120,22⟩ ⟨1,-3⟩ 4)) (.splitY2 (.leaf ⟨0,4⟩ ⟨190,-2⟩ ⟨1,-2⟩ 3) (.leaf ⟨-1,3⟩ ⟨152,28⟩ ⟨1,-2⟩ 3))) (.leaf ⟨-2,7⟩ ⟨176,56⟩ ⟨1,0⟩ 3)))))
private theorem c_6 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-950272) (442368) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY3 t_5 t_6
private theorem c_7 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-950272) (425984) (32768) (32768) t_7 = true := combine_splitY3 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitX3 t_0 t_7
private theorem c_8 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-983040) (425984) (65536) (32768) t_8 = true := combine_splitX3 (by decide) c_0 c_7
private def t_9 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨-2,11⟩ ⟨160,8⟩ ⟨1,0⟩ 2)))) .skip) (.splitY2 .skip (.splitX2 (.leaf ⟨-3,7⟩ ⟨164,72⟩ ⟨1,0⟩ 2) (.leaf ⟨1,4⟩ ⟨118,-40⟩ ⟨0,-1⟩ 3)))))) .skip))
private theorem c_9 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-983040) (491520) (65536) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY3 t_8 t_9
private theorem c_10 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-983040) (458752) (65536) (65536) t_10 = true := combine_splitY3 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .skip
private theorem c_11 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-1015808) (425984) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 (.splitY3 (.splitX2 .skip (.leaf ⟨0,5⟩ ⟨136,-8⟩ ⟨1,-2⟩ 7)) .skip) (.splitX2 (.leaf ⟨2,5⟩ ⟨140,10⟩ ⟨1,0⟩ 3) (.leaf ⟨0,1⟩ ⟨126,8⟩ ⟨1,-2⟩ 5)))) (.splitX3 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨132,22⟩ ⟨1,-2⟩ 5))) .skip)))
private theorem c_12 : checkTwoVarTree true (344064) (933888) (16384) (16384) (-950272) (425984) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨1,4⟩ ⟨150,-24⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,4⟩ ⟨128,0⟩ ⟨1,-2⟩ 4)) (.splitY2 (.leaf ⟨0,2⟩ ⟨146,-16⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,1⟩ ⟨134,0⟩ ⟨1,-2⟩ 4)))) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨152,6⟩ ⟨1,-2⟩ 3)) .skip)))))
private theorem c_13 : checkTwoVarTree true (376832) (925696) (16384) (8192) (-950272) (425984) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨126,0⟩ ⟨1,-2⟩ 6)) (.splitX2 (.leaf ⟨0,1⟩ ⟨158,2⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,1⟩ ⟨172,0⟩ ⟨1,-2⟩ 3))) (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨132,10⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,1⟩ ⟨148,10⟩ ⟨1,-2⟩ 4))))
private theorem c_14 : checkTwoVarTree true (376832) (942080) (16384) (8192) (-950272) (425984) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitY2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (376832) (933888) (16384) (16384) (-950272) (425984) (32768) (32768) t_15 = true := combine_splitY2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitX2 t_12 t_15
private theorem c_16 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-950272) (425984) (32768) (32768) t_16 = true := combine_splitX2 (by decide) c_12 c_15
private def t_17 : TwoVarTree := .splitX3 t_11 t_16
private theorem c_17 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-983040) (425984) (65536) (32768) t_17 = true := combine_splitX3 (by decide) c_11 c_16
private def t_18 : TwoVarTree := (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨-1,7⟩ ⟨160,52⟩ ⟨1,0⟩ 2))) .skip))))
private theorem c_18 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-983040) (491520) (65536) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY3 t_17 t_18
private theorem c_19 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-983040) (458752) (65536) (65536) t_19 = true := combine_splitY3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨2,7⟩ ⟨152,-26⟩ ⟨1,0⟩ 5) (.leaf ⟨0,2⟩ ⟨108,-48⟩ ⟨0,-1⟩ 4)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨168,20⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨218,26⟩ ⟨1,-2⟩ 4)) (.leaf ⟨1,2⟩ ⟨104,-64⟩ ⟨0,-1⟩ 4)) (.leaf ⟨0,1⟩ ⟨210,48⟩ ⟨1,-2⟩ 5))))
private theorem c_20 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-983040) (425984) (65536) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨182,-36⟩ ⟨0,-3⟩ 4) (.leaf ⟨0,5⟩ ⟨174,-24⟩ ⟨0,-3⟩ 4))) .skip) (.leaf ⟨4,4⟩ ⟨150,-88⟩ ⟨0,-1⟩ 4)) (.splitY2 (.leaf ⟨1,2⟩ ⟨104,-52⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,2⟩ ⟨146,-68⟩ ⟨0,-1⟩ 3))))
private theorem c_21 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-983040) (491520) (65536) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY3 t_20 t_21
private theorem c_22 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-983040) (458752) (65536) (65536) t_22 = true := combine_splitY3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitY2 t_19 t_22
private theorem c_23 : checkTwoVarTree true (360448) (950272) (32768) (32768) (-983040) (458752) (65536) (65536) t_23 = true := combine_splitY2 (by decide) c_19 c_22
private def t_24 : TwoVarTree := .splitX2 t_10 t_23
private theorem c_24 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-983040) (458752) (65536) (65536) t_24 = true := combine_splitX2 (by decide) c_10 c_23
private def t_25 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨0,3⟩ ⟨92,16⟩ ⟨1,-1⟩ 3) (.splitX2 (.leaf ⟨0,1⟩ ⟨150,46⟩ ⟨1,-1⟩ 2) (.leaf ⟨-5,12⟩ ⟨178,72⟩ ⟨1,0⟩ 2))) (.leaf ⟨-2,7⟩ ⟨148,42⟩ ⟨1,0⟩ 4))
private theorem c_25 : checkTwoVarTree true (278528) (933888) (16384) (16384) (-884736) (409600) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitY3 (.splitY2 .skip (.leaf ⟨-2,5⟩ ⟨202,58⟩ ⟨2,-2⟩ 3)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨3,21⟩ ⟨156,-28⟩ ⟨1,0⟩ 3))))
private theorem c_26 : checkTwoVarTree true (278528) (933888) (16384) (16384) (-901120) (442368) (16384) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨10,20⟩ ⟨126,-78⟩ ⟨0,-1⟩ 4) (.splitY3 (.leaf ⟨0,1⟩ ⟨192,64⟩ ⟨2,-7⟩ 4) (.leaf ⟨6,19⟩ ⟨64,0⟩ ⟨0,0⟩ 5))) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-7⟩ 4) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨188,40⟩ ⟨1,-7⟩ 4))) (.leaf ⟨-1,8⟩ ⟨146,36⟩ ⟨1,0⟩ 2))) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-5⟩ 5) (.leaf ⟨0,3⟩ ⟨194,56⟩ ⟨1,-1⟩ 2)))
private theorem c_27 : checkTwoVarTree true (278528) (933888) (16384) (16384) (-868352) (442368) (16384) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX3 t_26 t_27
private theorem c_28 : checkTwoVarTree true (278528) (933888) (16384) (16384) (-884736) (442368) (32768) (16384) t_28 = true := combine_splitX3 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitY3 t_25 t_28
private theorem c_29 : checkTwoVarTree true (278528) (933888) (16384) (16384) (-884736) (425984) (32768) (32768) t_29 = true := combine_splitY3 (by decide) c_25 c_28
private def t_30 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨166,2⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,6⟩ ⟨144,20⟩ ⟨1,0⟩ 2)) (.leaf ⟨1,3⟩ ⟨94,-20⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitY3 (.splitX2 (.leaf ⟨1,2⟩ ⟨174,-8⟩ ⟨1,-2⟩ 3) (.leaf ⟨-1,3⟩ ⟨138,14⟩ ⟨1,-2⟩ 4)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨1,3⟩ ⟨74,-8⟩ ⟨0,-2⟩ 7)))) (.splitX2 (.leaf ⟨-1,4⟩ ⟨68,-8⟩ ⟨0,-1⟩ 4) (.leaf ⟨3,22⟩ ⟨158,-54⟩ ⟨0,-1⟩ 3))))
private theorem c_30 : checkTwoVarTree true (311296) (925696) (16384) (8192) (-884736) (425984) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,3⟩ ⟨186,28⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,3⟩ ⟨210,24⟩ ⟨1,-2⟩ 3)) (.leaf ⟨-1,2⟩ ⟨214,90⟩ ⟨1,-2⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨-3,15⟩ ⟨162,8⟩ ⟨1,0⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨174,2⟩ ⟨1,-7⟩ 7) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨190,20⟩ ⟨1,-7⟩ 4))) (.leaf ⟨0,20⟩ ⟨67,-5⟩ ⟨0,0⟩ 3))) (.leaf ⟨-1,4⟩ ⟨124,-20⟩ ⟨0,-1⟩ 3)))
private theorem c_31 : checkTwoVarTree true (311296) (942080) (16384) (8192) (-884736) (425984) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitY2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (311296) (933888) (16384) (16384) (-884736) (425984) (32768) (32768) t_32 = true := combine_splitY2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .splitX2 t_29 t_32
private theorem c_33 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-884736) (425984) (32768) (32768) t_33 = true := combine_splitX2 (by decide) c_29 c_32
private def t_34 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-3,21⟩ ⟨64,8⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨204,-68⟩ ⟨0,-1⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨148,16⟩ ⟨0,-1⟩ 3)))
private theorem c_34 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-819200) (425984) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX3 t_33 t_34
private theorem c_35 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-851968) (425984) (65536) (32768) t_35 = true := combine_splitX3 (by decide) c_33 c_34
private def t_36 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨-3,40⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨126,-4⟩ ⟨0,-3⟩ 3)))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨0,3⟩ ⟨146,-4⟩ ⟨0,-3⟩ 4))))))
private theorem c_36 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-901120) (475136) (16384) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨150,58⟩ ⟨1,-4⟩ 3))) .skip) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨-3,22⟩ ⟨164,10⟩ ⟨1,0⟩ 2)) .skip) (.splitY3 (.leaf ⟨-5,21⟩ ⟨166,20⟩ ⟨1,0⟩ 2) (.leaf ⟨0,2⟩ ⟨206,36⟩ ⟨1,-7⟩ 4))))
private theorem c_37 : checkTwoVarTree true (278528) (925696) (16384) (8192) (-868352) (475136) (16384) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨154,62⟩ ⟨2,-7⟩ 7) (.leaf ⟨0,1⟩ ⟨192,64⟩ ⟨1,-6⟩ 3)) (.leaf ⟨1,1⟩ ⟨200,48⟩ ⟨1,-7⟩ 4)) (.leaf ⟨1,3⟩ ⟨108,-48⟩ ⟨0,-1⟩ 2)) (.leaf ⟨-7,22⟩ ⟨180,22⟩ ⟨1,0⟩ 7))
private theorem c_38 : checkTwoVarTree true (278528) (942080) (16384) (8192) (-868352) (475136) (16384) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY2 t_37 t_38
private theorem c_39 : checkTwoVarTree true (278528) (933888) (16384) (16384) (-868352) (475136) (16384) (16384) t_39 = true := combine_splitY2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨-1,6⟩ ⟨146,-8⟩ ⟨0,-3⟩ 8) (.leaf ⟨2,19⟩ ⟨132,-30⟩ ⟨0,-1⟩ 3)) (.leaf ⟨3,9⟩ ⟨114,-60⟩ ⟨0,-1⟩ 3)) (.splitX2 (.leaf ⟨-3,41⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,3⟩ ⟨116,-28⟩ ⟨0,-1⟩ 3)))
private theorem c_40 : checkTwoVarTree true (311296) (933888) (16384) (16384) (-868352) (475136) (16384) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitX2 t_39 t_40
private theorem c_41 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-868352) (475136) (16384) (16384) t_41 = true := combine_splitX2 (by decide) c_39 c_40
private def t_42 : TwoVarTree := .splitX3 t_36 t_41
private theorem c_42 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-884736) (475136) (32768) (16384) t_42 = true := combine_splitX3 (by decide) c_36 c_41
private def t_43 : TwoVarTree := .skip
private theorem c_43 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-901120) (507904) (16384) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨2,5⟩ ⟨118,-88⟩ ⟨0,-1⟩ 4))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨8,21⟩ ⟨166,-86⟩ ⟨0,-1⟩ 4))))
private theorem c_44 : checkTwoVarTree true (278528) (933888) (16384) (16384) (-868352) (507904) (16384) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨160,16⟩ ⟨0,-8⟩ 7))) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨182,0⟩ ⟨0,-5⟩ 4))) .skip) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨-1,20⟩ ⟨66,-2⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨158,24⟩ ⟨0,-8⟩ 6))) (.leaf ⟨-3,40⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨1,1⟩ ⟨192,4⟩ ⟨0,-5⟩ 4) (.leaf ⟨0,7⟩ ⟨120,-34⟩ ⟨0,-1⟩ 3))))
private theorem c_45 : checkTwoVarTree true (311296) (933888) (16384) (16384) (-868352) (507904) (16384) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitX2 t_44 t_45
private theorem c_46 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-868352) (507904) (16384) (16384) t_46 = true := combine_splitX2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitX3 t_43 t_46
private theorem c_47 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-884736) (507904) (32768) (16384) t_47 = true := combine_splitX3 (by decide) c_43 c_46
private def t_48 : TwoVarTree := .splitY3 t_42 t_47
private theorem c_48 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-884736) (491520) (32768) (32768) t_48 = true := combine_splitY3 (by decide) c_42 c_47
private def t_49 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-8⟩ 6) (.leaf ⟨3,42⟩ ⟨136,-18⟩ ⟨0,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨16,0⟩ ⟨0,-1⟩ 5)) (.leaf ⟨1,2⟩ ⟨154,-16⟩ ⟨0,-1⟩ 2))
private theorem c_49 : checkTwoVarTree true (278528) (925696) (16384) (8192) (-819200) (475136) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨-2,5⟩ ⟨218,58⟩ ⟨1,-2⟩ 2)) (.leaf ⟨1,1⟩ ⟨196,30⟩ ⟨0,-8⟩ 4)) (.splitY3 (.leaf ⟨0,1⟩ ⟨176,68⟩ ⟨1,-8⟩ 7) (.leaf ⟨7,21⟩ ⟨156,-76⟩ ⟨0,-1⟩ 3)))
private theorem c_50 : checkTwoVarTree true (270336) (925696) (8192) (8192) (-835584) (507904) (16384) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨160,24⟩ ⟨0,-8⟩ 6) (.leaf ⟨0,1⟩ ⟨202,52⟩ ⟨0,-8⟩ 4)) (.leaf ⟨-2,11⟩ ⟨110,8⟩ ⟨1,0⟩ 2)) (.splitY3 (.leaf ⟨0,0⟩ ⟨16,0⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨0,1⟩ ⟨160,34⟩ ⟨0,-8⟩ 6) (.leaf ⟨0,1⟩ ⟨206,64⟩ ⟨0,-9⟩ 4))))
private theorem c_51 : checkTwoVarTree true (286720) (925696) (8192) (8192) (-835584) (507904) (16384) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitX2 t_50 t_51
private theorem c_52 : checkTwoVarTree true (278528) (925696) (16384) (8192) (-835584) (507904) (16384) (16384) t_52 = true := combine_splitX2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := (.leaf ⟨1,2⟩ ⟨138,-34⟩ ⟨0,-1⟩ 3)
private theorem c_53 : checkTwoVarTree true (278528) (925696) (16384) (8192) (-802816) (507904) (16384) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitX3 t_52 t_53
private theorem c_54 : checkTwoVarTree true (278528) (925696) (16384) (8192) (-819200) (507904) (32768) (16384) t_54 = true := combine_splitX3 (by decide) c_52 c_53
private def t_55 : TwoVarTree := .splitY3 t_49 t_54
private theorem c_55 : checkTwoVarTree true (278528) (925696) (16384) (8192) (-819200) (491520) (32768) (32768) t_55 = true := combine_splitY3 (by decide) c_49 c_54
private def t_56 : TwoVarTree := (.splitY3 (.leaf ⟨1,2⟩ ⟨154,-32⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨1,2⟩ ⟨126,-52⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨218,84⟩ ⟨0,-4⟩ 3)))
private theorem c_56 : checkTwoVarTree true (278528) (942080) (16384) (8192) (-819200) (491520) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitY2 t_55 t_56
private theorem c_57 : checkTwoVarTree true (278528) (933888) (16384) (16384) (-819200) (491520) (32768) (32768) t_57 = true := combine_splitY2 (by decide) c_55 c_56
private def t_58 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,21⟩ ⟨70,-2⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨-1,20⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,41⟩ ⟨138,-6⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨216,28⟩ ⟨-1,-4⟩ 5))) (.leaf ⟨0,4⟩ ⟨148,-32⟩ ⟨0,-1⟩ 3))
private theorem c_58 : checkTwoVarTree true (311296) (933888) (16384) (16384) (-819200) (491520) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX2 t_57 t_58
private theorem c_59 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-819200) (491520) (32768) (32768) t_59 = true := combine_splitX2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := .splitX3 t_48 t_59
private theorem c_60 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-851968) (491520) (65536) (32768) t_60 = true := combine_splitX3 (by decide) c_48 c_59
private def t_61 : TwoVarTree := .splitY3 t_35 t_60
private theorem c_61 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-851968) (458752) (65536) (65536) t_61 = true := combine_splitY3 (by decide) c_35 c_60
private def t_62 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨122,-46⟩ ⟨0,-1⟩ 4) (.leaf ⟨-1,14⟩ ⟨154,-8⟩ ⟨1,0⟩ 5)) (.leaf ⟨0,1⟩ ⟨194,76⟩ ⟨1,-1⟩ 3)) (.splitY2 (.leaf ⟨-1,7⟩ ⟨184,52⟩ ⟨1,0⟩ 3) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-5⟩ 7)))) (.splitX2 (.leaf ⟨0,0⟩ ⟨204,60⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,66⟩ ⟨0,-1⟩ 3)))
private theorem c_62 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-851968) (425984) (65536) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY3 (.leaf ⟨-1,7⟩ ⟨124,8⟩ ⟨1,0⟩ 2) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨116,-66⟩ ⟨0,-1⟩ 2)))) (.splitY2 (.leaf ⟨1,1⟩ ⟨196,24⟩ ⟨1,-7⟩ 6) (.leaf ⟨4,25⟩ ⟨164,-48⟩ ⟨1,0⟩ 3))) (.splitX2 (.leaf ⟨1,2⟩ ⟨136,-64⟩ ⟨0,-1⟩ 2) (.leaf ⟨-2,3⟩ ⟨218,86⟩ ⟨1,-2⟩ 2))) (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨108,-66⟩ ⟨0,-1⟩ 3) (.leaf ⟨-4,23⟩ ⟨184,0⟩ ⟨1,0⟩ 3))))
private theorem c_63 : checkTwoVarTree true (278528) (958464) (16384) (8192) (-884736) (491520) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨2,0⟩ ⟨218,-28⟩ ⟨-1,-5⟩ 3) (.leaf ⟨0,1⟩ ⟨140,64⟩ ⟨1,-2⟩ 3)) (.leaf ⟨1,4⟩ ⟨192,-64⟩ ⟨0,-1⟩ 2))
private theorem c_64 : checkTwoVarTree true (278528) (974848) (16384) (8192) (-884736) (475136) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,5⟩ ⟨108,-46⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,24⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitY2 (.leaf ⟨-2,11⟩ ⟨144,8⟩ ⟨1,0⟩ 2) (.splitY3 (.leaf ⟨1,12⟩ ⟨152,-16⟩ ⟨1,0⟩ 2) (.leaf ⟨1,10⟩ ⟨154,-68⟩ ⟨0,-1⟩ 5)))) (.leaf ⟨1,4⟩ ⟨160,-54⟩ ⟨0,-1⟩ 3))
private theorem c_65 : checkTwoVarTree true (278528) (974848) (16384) (8192) (-884736) (507904) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitY3 t_64 t_65
private theorem c_66 : checkTwoVarTree true (278528) (974848) (16384) (8192) (-884736) (491520) (32768) (32768) t_66 = true := combine_splitY3 (by decide) c_64 c_65
private def t_67 : TwoVarTree := .splitY2 t_63 t_66
private theorem c_67 : checkTwoVarTree true (278528) (966656) (16384) (16384) (-884736) (491520) (32768) (32768) t_67 = true := combine_splitY2 (by decide) c_63 c_66
private def t_68 : TwoVarTree := (.splitY3 (.leaf ⟨-1,7⟩ ⟨144,20⟩ ⟨1,0⟩ 4) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,5⟩ ⟨102,-26⟩ ⟨0,-1⟩ 3)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,7⟩ ⟨120,-40⟩ ⟨0,-1⟩ 2)) .skip) (.splitY3 (.leaf ⟨1,5⟩ ⟨112,-32⟩ ⟨0,-1⟩ 3) (.leaf ⟨-1,7⟩ ⟨114,-28⟩ ⟨0,-1⟩ 4)))) (.leaf ⟨-1,8⟩ ⟨136,-30⟩ ⟨0,-1⟩ 4)))
private theorem c_68 : checkTwoVarTree true (311296) (958464) (16384) (8192) (-884736) (491520) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨158,74⟩ ⟨1,-2⟩ 3) (.leaf ⟨2,1⟩ ⟨214,-84⟩ ⟨0,-1⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨-1,8⟩ ⟨124,-18⟩ ⟨0,-1⟩ 3) (.leaf ⟨-1,24⟩ ⟨120,-12⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,2⟩ ⟨164,-50⟩ ⟨0,-1⟩ 2)))
private theorem c_69 : checkTwoVarTree true (311296) (974848) (16384) (8192) (-884736) (491520) (32768) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitY2 t_68 t_69
private theorem c_70 : checkTwoVarTree true (311296) (966656) (16384) (16384) (-884736) (491520) (32768) (32768) t_70 = true := combine_splitY2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := .splitX2 t_67 t_70
private theorem c_71 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-884736) (491520) (32768) (32768) t_71 = true := combine_splitX2 (by decide) c_67 c_70
private def t_72 : TwoVarTree := (.splitX2 (.leaf ⟨1,4⟩ ⟨208,-60⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨218,-84⟩ ⟨0,-1⟩ 4))
private theorem c_72 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-819200) (491520) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitX3 t_71 t_72
private theorem c_73 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-851968) (491520) (65536) (32768) t_73 = true := combine_splitX3 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitY3 t_62 t_73
private theorem c_74 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-851968) (458752) (65536) (65536) t_74 = true := combine_splitY3 (by decide) c_62 c_73
private def t_75 : TwoVarTree := .splitY2 t_61 t_74
private theorem c_75 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-851968) (458752) (65536) (65536) t_75 = true := combine_splitY2 (by decide) c_61 c_74
private def t_76 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨146,18⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,1⟩ ⟨162,16⟩ ⟨1,-2⟩ 3)) (.leaf ⟨0,2⟩ ⟨118,48⟩ ⟨1,-2⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨174,0⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,1⟩ ⟨190,2⟩ ⟨1,-2⟩ 4)) (.leaf ⟨-11,42⟩ ⟨130,14⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨1,6⟩ ⟨154,38⟩ ⟨1,0⟩ 2) (.leaf ⟨2,7⟩ ⟨164,6⟩ ⟨1,0⟩ 3)))
private theorem c_76 : checkTwoVarTree true (344064) (933888) (16384) (16384) (-884736) (425984) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨198,20⟩ ⟨1,-1⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨146,16⟩ ⟨1,-2⟩ 4) (.splitY2 (.leaf ⟨2,7⟩ ⟨154,14⟩ ⟨1,0⟩ 2) (.leaf ⟨0,1⟩ ⟨214,10⟩ ⟨1,-4⟩ 4))) (.leaf ⟨0,2⟩ ⟨212,86⟩ ⟨1,0⟩ 2))) (.leaf ⟨-1,4⟩ ⟨204,80⟩ ⟨1,0⟩ 3))
private theorem c_77 : checkTwoVarTree true (376832) (933888) (16384) (16384) (-884736) (425984) (32768) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX2 t_76 t_77
private theorem c_78 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-884736) (425984) (32768) (32768) t_78 = true := combine_splitX2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨164,0⟩ ⟨0,-1⟩ 7) (.leaf ⟨0,0⟩ ⟨158,16⟩ ⟨0,-1⟩ 4))
private theorem c_79 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-819200) (425984) (32768) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitX3 t_78 t_79
private theorem c_80 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-851968) (425984) (65536) (32768) t_80 = true := combine_splitX3 (by decide) c_78 c_79
private def t_81 : TwoVarTree := (.splitY2 (.splitX3 (.splitY3 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨166,6⟩ ⟨1,-2⟩ 4)) .skip) (.splitX2 (.splitY2 (.leaf ⟨4,39⟩ ⟨124,-4⟩ ⟨0,0⟩ 5) (.leaf ⟨3,41⟩ ⟨144,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨-10,41⟩ ⟨136,16⟩ ⟨0,0⟩ 4))) (.splitX3 (.leaf ⟨1,1⟩ ⟨86,-48⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨210,8⟩ ⟨0,-3⟩ 5)))
private theorem c_81 : checkTwoVarTree true (344064) (933888) (16384) (16384) (-884736) (475136) (32768) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨2,2⟩ ⟨202,-36⟩ ⟨0,-3⟩ 4))) .skip) (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨2,2⟩ ⟨178,-28⟩ ⟨0,-3⟩ 3) .skip) (.leaf ⟨2,2⟩ ⟨196,-28⟩ ⟨0,-3⟩ 3)) (.splitY2 (.leaf ⟨-5,22⟩ ⟨160,-4⟩ ⟨1,0⟩ 2) (.leaf ⟨0,1⟩ ⟨116,44⟩ ⟨1,-1⟩ 2))) (.leaf ⟨2,3⟩ ⟨124,-80⟩ ⟨0,-1⟩ 3)))
private theorem c_82 : checkTwoVarTree true (344064) (933888) (16384) (16384) (-884736) (507904) (32768) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitY3 t_81 t_82
private theorem c_83 : checkTwoVarTree true (344064) (933888) (16384) (16384) (-884736) (491520) (32768) (32768) t_83 = true := combine_splitY3 (by decide) c_81 c_82
private def t_84 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,6⟩ ⟨136,44⟩ ⟨1,0⟩ 4) (.leaf ⟨0,1⟩ ⟨204,46⟩ ⟨1,-2⟩ 3)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨126,18⟩ ⟨1,-3⟩ 5))) (.splitX2 (.leaf ⟨0,1⟩ ⟨132,40⟩ ⟨1,-1⟩ 2) (.leaf ⟨0,3⟩ ⟨218,34⟩ ⟨1,-3⟩ 3)))) (.splitY3 (.leaf ⟨-1,5⟩ ⟨170,62⟩ ⟨1,0⟩ 4) (.leaf ⟨0,3⟩ ⟨148,44⟩ ⟨1,-1⟩ 5)))
private theorem c_84 : checkTwoVarTree true (376832) (933888) (16384) (16384) (-884736) (491520) (32768) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitX2 t_83 t_84
private theorem c_85 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-884736) (491520) (32768) (32768) t_85 = true := combine_splitX2 (by decide) c_83 c_84
private def t_86 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨3,3⟩ ⟨148,-90⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨94,16⟩ ⟨0,-1⟩ 6)) (.splitY2 (.leaf ⟨0,6⟩ ⟨198,78⟩ ⟨1,0⟩ 3) (.leaf ⟨0,1⟩ ⟨160,0⟩ ⟨0,-1⟩ 3)))
private theorem c_86 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-819200) (491520) (32768) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitX3 t_85 t_86
private theorem c_87 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-851968) (491520) (65536) (32768) t_87 = true := combine_splitX3 (by decide) c_85 c_86
private def t_88 : TwoVarTree := .splitY3 t_80 t_87
private theorem c_88 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-851968) (458752) (65536) (65536) t_88 = true := combine_splitY3 (by decide) c_80 c_87
private def t_89 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,4⟩ ⟨132,-40⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,2⟩ ⟨218,10⟩ ⟨1,0⟩ 2)) (.splitY2 (.leaf ⟨4,25⟩ ⟨130,-16⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨216,-62⟩ ⟨0,-1⟩ 3))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 3))
private theorem c_89 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-851968) (425984) (65536) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,3⟩ ⟨122,-62⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,2⟩ ⟨208,0⟩ ⟨0,-5⟩ 6)) (.leaf ⟨0,1⟩ ⟨192,40⟩ ⟨0,-3⟩ 4)) (.leaf ⟨2,3⟩ ⟨124,-80⟩ ⟨0,-1⟩ 4)) (.leaf ⟨1,2⟩ ⟨154,-72⟩ ⟨0,-1⟩ 3))
private theorem c_90 : checkTwoVarTree true (344064) (966656) (16384) (16384) (-884736) (491520) (32768) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨2,14⟩ ⟨172,-34⟩ ⟨0,-1⟩ 4) (.splitX3 (.leaf ⟨2,7⟩ ⟨142,-58⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨214,90⟩ ⟨1,-1⟩ 2))) (.leaf ⟨1,0⟩ ⟨154,-56⟩ ⟨0,-1⟩ 3))
private theorem c_91 : checkTwoVarTree true (376832) (966656) (16384) (16384) (-884736) (491520) (32768) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitX2 t_90 t_91
private theorem c_92 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-884736) (491520) (32768) (32768) t_92 = true := combine_splitX2 (by decide) c_90 c_91
private def t_93 : TwoVarTree := (.splitX2 (.leaf ⟨1,1⟩ ⟨218,-48⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨212,64⟩ ⟨0,-1⟩ 3))
private theorem c_93 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-819200) (491520) (32768) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitX3 t_92 t_93
private theorem c_94 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-851968) (491520) (65536) (32768) t_94 = true := combine_splitX3 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .splitY3 t_89 t_94
private theorem c_95 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-851968) (458752) (65536) (65536) t_95 = true := combine_splitY3 (by decide) c_89 c_94
private def t_96 : TwoVarTree := .splitY2 t_88 t_95
private theorem c_96 : checkTwoVarTree true (360448) (950272) (32768) (32768) (-851968) (458752) (65536) (65536) t_96 = true := combine_splitY2 (by decide) c_88 c_95
private def t_97 : TwoVarTree := .splitX2 t_75 t_96
private theorem c_97 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-851968) (458752) (65536) (65536) t_97 = true := combine_splitX2 (by decide) c_75 c_96
private def t_98 : TwoVarTree := .splitX3 t_24 t_97
private theorem c_98 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-917504) (458752) (131072) (65536) t_98 = true := combine_splitX3 (by decide) c_24 c_97

def s3_tree_216 : TwoVarTree := t_98
theorem s3_cert_216 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-917504) (458752) (131072) (65536) s3_tree_216 = true := c_98

end DualSmale
