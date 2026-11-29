import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.splitX3 .skip (.leaf ⟨6,37⟩ ⟨208,36⟩ ⟨0,1⟩ 3)) (.splitX2 (.splitX3 .skip (.leaf ⟨4,44⟩ ⟨204,16⟩ ⟨0,1⟩ 2)) (.leaf ⟨5,43⟩ ⟨200,10⟩ ⟨0,1⟩ 3))) (.leaf ⟨3,32⟩ ⟨52,-8⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨3,37⟩ ⟨204,40⟩ ⟨0,1⟩ 2)) (.splitX3 .skip (.leaf ⟨3,37⟩ ⟨200,36⟩ ⟨0,1⟩ 2)))) (.leaf ⟨-3,39⟩ ⟨200,42⟩ ⟨0,1⟩ 3)) (.leaf ⟨3,32⟩ ⟨60,-2⟩ ⟨0,0⟩ 4)))
private theorem c_0 : checkTwoVarTree true (409600) (925696) (16384) (8192) (-1015808) (32768) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨2,35⟩ ⟨200,36⟩ ⟨0,1⟩ 2) (.leaf ⟨-1,30⟩ ⟨52,-8⟩ ⟨0,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨116,-24⟩ ⟨1,0⟩ 7)) (.leaf ⟨0,0⟩ ⟨130,0⟩ ⟨1,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,0⟩ 5) (.leaf ⟨1,2⟩ ⟨138,-36⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨150,0⟩ ⟨1,0⟩ 3)))
private theorem c_1 : checkTwoVarTree true (409600) (942080) (16384) (8192) (-1015808) (32768) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY2 t_0 t_1
private theorem c_2 : checkTwoVarTree true (409600) (933888) (16384) (16384) (-1015808) (32768) (32768) (32768) t_2 = true := combine_splitY2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,7⟩ ⟨192,56⟩ ⟨1,1⟩ 4) (.leaf ⟨2,3⟩ ⟨128,-48⟩ ⟨1,0⟩ 4)) (.leaf ⟨1,2⟩ ⟨218,58⟩ ⟨1,1⟩ 4)) (.leaf ⟨-5,66⟩ ⟨130,6⟩ ⟨0,0⟩ 3))
private theorem c_3 : checkTwoVarTree true (442368) (925696) (16384) (8192) (-1015808) (16384) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨6,21⟩ ⟨142,-32⟩ ⟨1,0⟩ 6) (.leaf ⟨1,4⟩ ⟨120,-16⟩ ⟨1,0⟩ 5)) (.splitY2 (.leaf ⟨-6,61⟩ ⟨112,-16⟩ ⟨0,0⟩ 6) (.leaf ⟨3,8⟩ ⟨140,-20⟩ ⟨1,0⟩ 3))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 5))
private theorem c_4 : checkTwoVarTree true (442368) (925696) (16384) (8192) (-1015808) (49152) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (442368) (925696) (16384) (8192) (-1015808) (32768) (32768) (32768) t_5 = true := combine_splitY3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.leaf ⟨8,36⟩ ⟨218,38⟩ ⟨0,1⟩ 3)
private theorem c_6 : checkTwoVarTree true (442368) (942080) (16384) (8192) (-1015808) (32768) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (442368) (933888) (16384) (16384) (-1015808) (32768) (32768) (32768) t_7 = true := combine_splitY2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitX2 t_2 t_7
private theorem c_8 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-1015808) (32768) (32768) (32768) t_8 = true := combine_splitX2 (by decide) c_2 c_7
private def t_9 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨192,32⟩ ⟨1,0⟩ 6))
private theorem c_9 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-950272) (32768) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX3 t_8 t_9
private theorem c_10 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-983040) (32768) (65536) (32768) t_10 = true := combine_splitX3 (by decide) c_8 c_9
private def t_11 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨2,16⟩ ⟨120,-8⟩ ⟨1,0⟩ 5)) (.splitY2 (.leaf ⟨-6,39⟩ ⟨192,46⟩ ⟨0,1⟩ 2) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,0⟩ 3))) (.leaf ⟨3,32⟩ ⟨62,-6⟩ ⟨0,0⟩ 6)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,12⟩ ⟨144,-26⟩ ⟨1,0⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨130,0⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨140,0⟩ ⟨1,0⟩ 3))))
private theorem c_11 : checkTwoVarTree true (409600) (925696) (16384) (8192) (-1015808) (98304) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,12⟩ ⟨128,0⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨114,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨140,16⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨118,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨134,-6⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨160,16⟩ ⟨1,0⟩ 3)))
private theorem c_12 : checkTwoVarTree true (409600) (942080) (16384) (8192) (-1015808) (98304) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitY2 t_11 t_12
private theorem c_13 : checkTwoVarTree true (409600) (933888) (16384) (16384) (-1015808) (98304) (32768) (32768) t_13 = true := combine_splitY2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,3⟩ ⟨128,-38⟩ ⟨1,0⟩ 3) (.leaf ⟨1,2⟩ ⟨116,-12⟩ ⟨1,0⟩ 5)) (.leaf ⟨2,10⟩ ⟨126,-2⟩ ⟨1,0⟩ 4)) (.splitY2 (.leaf ⟨1,2⟩ ⟨112,-12⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨106,0⟩ ⟨1,0⟩ 3))) (.leaf ⟨0,0⟩ ⟨152,0⟩ ⟨1,0⟩ 4))
private theorem c_14 : checkTwoVarTree true (442368) (925696) (16384) (8192) (-1015808) (81920) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨2,4⟩ ⟨132,-26⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨118,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨144,-22⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨142,16⟩ ⟨1,0⟩ 5))
private theorem c_15 : checkTwoVarTree true (442368) (925696) (16384) (8192) (-1015808) (114688) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY3 t_14 t_15
private theorem c_16 : checkTwoVarTree true (442368) (925696) (16384) (8192) (-1015808) (98304) (32768) (32768) t_16 = true := combine_splitY3 (by decide) c_14 c_15
private def t_17 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨8,40⟩ ⟨218,6⟩ ⟨0,1⟩ 3) (.leaf ⟨0,0⟩ ⟨172,16⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 5))
private theorem c_17 : checkTwoVarTree true (442368) (942080) (16384) (8192) (-1015808) (98304) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitY2 t_16 t_17
private theorem c_18 : checkTwoVarTree true (442368) (933888) (16384) (16384) (-1015808) (98304) (32768) (32768) t_18 = true := combine_splitY2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitX2 t_13 t_18
private theorem c_19 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-1015808) (98304) (32768) (32768) t_19 = true := combine_splitX2 (by decide) c_13 c_18
private def t_20 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨212,56⟩ ⟨1,0⟩ 5))
private theorem c_20 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-950272) (98304) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX3 t_19 t_20
private theorem c_21 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-983040) (98304) (65536) (32768) t_21 = true := combine_splitX3 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .splitY3 t_10 t_21
private theorem c_22 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-983040) (65536) (65536) (65536) t_22 = true := combine_splitY3 (by decide) c_10 c_21
private def t_23 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,40⟩ ⟨218,30⟩ ⟨0,1⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨184,16⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨156,0⟩ ⟨1,0⟩ 4)) .skip)) (.leaf ⟨3,28⟩ ⟨114,0⟩ ⟨0,0⟩ 4))
private theorem c_23 : checkTwoVarTree true (425984) (966656) (32768) (16384) (-983040) (32768) (65536) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨186,32⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)) (.splitX2 (.leaf ⟨6,27⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,7⟩ ⟨32,0⟩ ⟨0,0⟩ 2)))
private theorem c_24 : checkTwoVarTree true (425984) (966656) (32768) (16384) (-983040) (98304) (65536) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY3 t_23 t_24
private theorem c_25 : checkTwoVarTree true (425984) (966656) (32768) (16384) (-983040) (65536) (65536) (65536) t_25 = true := combine_splitY3 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitY2 t_22 t_25
private theorem c_26 : checkTwoVarTree true (425984) (950272) (32768) (32768) (-983040) (65536) (65536) (65536) t_26 = true := combine_splitY2 (by decide) c_22 c_25
private def t_27 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-9,64⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨3,33⟩ ⟨72,-8⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨126,0⟩ ⟨1,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨-13,64⟩ ⟨136,8⟩ ⟨0,0⟩ 4) (.leaf ⟨3,4⟩ ⟨136,-24⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨168,0⟩ ⟨1,0⟩ 3))) (.splitY3 (.leaf ⟨1,42⟩ ⟨108,-4⟩ ⟨0,0⟩ 6) (.leaf ⟨1,42⟩ ⟨112,-12⟩ ⟨0,0⟩ 6)))
private theorem c_27 : checkTwoVarTree true (475136) (933888) (16384) (16384) (-1015808) (32768) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨5,8⟩ ⟨164,-48⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨160,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨4,21⟩ ⟨56,-6⟩ ⟨0,0⟩ 5)) .skip)
private theorem c_28 : checkTwoVarTree true (507904) (933888) (16384) (16384) (-1015808) (32768) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX2 t_27 t_28
private theorem c_29 : checkTwoVarTree true (491520) (933888) (32768) (16384) (-1015808) (32768) (32768) (32768) t_29 = true := combine_splitX2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨194,56⟩ ⟨1,0⟩ 4) (.leaf ⟨9,27⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_30 : checkTwoVarTree true (491520) (933888) (32768) (16384) (-950272) (32768) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitX3 t_29 t_30
private theorem c_31 : checkTwoVarTree true (491520) (933888) (32768) (16384) (-983040) (32768) (65536) (32768) t_31 = true := combine_splitX3 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨124,-12⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨154,16⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨124,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨146,-8⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨184,16⟩ ⟨1,0⟩ 3))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4))
private theorem c_32 : checkTwoVarTree true (475136) (933888) (16384) (16384) (-1015808) (98304) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨4,21⟩ ⟨62,0⟩ ⟨0,0⟩ 7) (.leaf ⟨0,0⟩ ⟨162,0⟩ ⟨1,0⟩ 4)) .skip)
private theorem c_33 : checkTwoVarTree true (507904) (933888) (16384) (16384) (-1015808) (98304) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX2 t_32 t_33
private theorem c_34 : checkTwoVarTree true (491520) (933888) (32768) (16384) (-1015808) (98304) (32768) (32768) t_34 = true := combine_splitX2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨214,84⟩ ⟨1,0⟩ 3) (.leaf ⟨5,27⟩ ⟨128,8⟩ ⟨0,0⟩ 2))
private theorem c_35 : checkTwoVarTree true (491520) (933888) (32768) (16384) (-950272) (98304) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX3 t_34 t_35
private theorem c_36 : checkTwoVarTree true (491520) (933888) (32768) (16384) (-983040) (98304) (65536) (32768) t_36 = true := combine_splitX3 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .splitY3 t_31 t_36
private theorem c_37 : checkTwoVarTree true (491520) (933888) (32768) (16384) (-983040) (65536) (65536) (65536) t_37 = true := combine_splitY3 (by decide) c_31 c_36
private def t_38 : TwoVarTree := .skip
private theorem c_38 : checkTwoVarTree true (491520) (966656) (32768) (16384) (-983040) (65536) (65536) (65536) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY2 t_37 t_38
private theorem c_39 : checkTwoVarTree true (491520) (950272) (32768) (32768) (-983040) (65536) (65536) (65536) t_39 = true := combine_splitY2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitX2 t_26 t_39
private theorem c_40 : checkTwoVarTree true (458752) (950272) (65536) (32768) (-983040) (65536) (65536) (65536) t_40 = true := combine_splitX2 (by decide) c_26 c_39
private def t_41 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip))
private theorem c_41 : checkTwoVarTree true (458752) (950272) (65536) (32768) (-851968) (65536) (65536) (65536) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX3 t_40 t_41
private theorem c_42 : checkTwoVarTree true (458752) (950272) (65536) (32768) (-917504) (65536) (131072) (65536) t_42 = true := combine_splitX3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,4⟩ ⟨120,0⟩ ⟨1,0⟩ 3))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 5)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4))) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 6) (.leaf ⟨0,0⟩ ⟨172,16⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 6)))
private theorem c_43 : checkTwoVarTree true (409600) (933888) (16384) (16384) (-1015808) (163840) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨120,0⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨134,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨148,16⟩ ⟨1,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨130,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨142,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨154,16⟩ ⟨1,0⟩ 4))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3))
private theorem c_44 : checkTwoVarTree true (442368) (933888) (16384) (16384) (-1015808) (163840) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitX2 t_43 t_44
private theorem c_45 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-1015808) (163840) (32768) (32768) t_45 = true := combine_splitX2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3))
private theorem c_46 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-950272) (163840) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX3 t_45 t_46
private theorem c_47 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-983040) (163840) (65536) (32768) t_47 = true := combine_splitX3 (by decide) c_45 c_46
private def t_48 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨144,0⟩ ⟨1,0⟩ 4) (.leaf ⟨2,8⟩ ⟨160,-2⟩ ⟨1,0⟩ 3))) (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨148,-8⟩ ⟨1,0⟩ 4) (.leaf ⟨1,2⟩ ⟨148,2⟩ ⟨1,0⟩ 3)))) (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨144,16⟩ ⟨1,0⟩ 5) (.leaf ⟨0,4⟩ ⟨188,16⟩ ⟨1,0⟩ 4)) (.splitX3 (.leaf ⟨0,1⟩ ⟨160,16⟩ ⟨1,0⟩ 4) (.leaf ⟨0,4⟩ ⟨168,28⟩ ⟨1,0⟩ 4))))
private theorem c_48 : checkTwoVarTree true (409600) (933888) (16384) (16384) (-1015808) (229376) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 6) (.splitX3 .skip (.leaf ⟨2,4⟩ ⟨156,16⟩ ⟨1,0⟩ 6))) (.leaf ⟨0,0⟩ ⟨160,32⟩ ⟨1,0⟩ 6))
private theorem c_49 : checkTwoVarTree true (442368) (933888) (16384) (16384) (-1015808) (229376) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitX2 t_48 t_49
private theorem c_50 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-1015808) (229376) (32768) (32768) t_50 = true := combine_splitX2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3) (.leaf ⟨3,43⟩ ⟨136,-2⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨202,56⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨180,0⟩ ⟨1,-1⟩ 5)))
private theorem c_51 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-950272) (229376) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitX3 t_50 t_51
private theorem c_52 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-983040) (229376) (65536) (32768) t_52 = true := combine_splitX3 (by decide) c_50 c_51
private def t_53 : TwoVarTree := .splitY3 t_47 t_52
private theorem c_53 : checkTwoVarTree true (425984) (933888) (32768) (16384) (-983040) (196608) (65536) (65536) t_53 = true := combine_splitY3 (by decide) c_47 c_52
private def t_54 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨218,10⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨214,18⟩ ⟨1,-1⟩ 3)))
private theorem c_54 : checkTwoVarTree true (425984) (966656) (32768) (16384) (-983040) (163840) (65536) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,4⟩ ⟨180,48⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 8)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨180,56⟩ ⟨1,0⟩ 3) (.leaf ⟨4,25⟩ ⟨112,0⟩ ⟨0,0⟩ 4)) .skip)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨218,36⟩ ⟨1,-1⟩ 4)))
private theorem c_55 : checkTwoVarTree true (425984) (966656) (32768) (16384) (-983040) (229376) (65536) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitY3 t_54 t_55
private theorem c_56 : checkTwoVarTree true (425984) (966656) (32768) (16384) (-983040) (196608) (65536) (65536) t_56 = true := combine_splitY3 (by decide) c_54 c_55
private def t_57 : TwoVarTree := .splitY2 t_53 t_56
private theorem c_57 : checkTwoVarTree true (425984) (950272) (32768) (32768) (-983040) (196608) (65536) (65536) t_57 = true := combine_splitY2 (by decide) c_53 c_56
private def t_58 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 8) (.leaf ⟨0,0⟩ ⟨174,32⟩ ⟨1,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨218,90⟩ ⟨1,0⟩ 3) (.leaf ⟨5,27⟩ ⟨142,8⟩ ⟨0,0⟩ 2)))
private theorem c_58 : checkTwoVarTree true (491520) (933888) (32768) (16384) (-983040) (163840) (65536) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)) (.splitX2 (.leaf ⟨7,25⟩ ⟨118,0⟩ ⟨0,0⟩ 5) (.leaf ⟨5,27⟩ ⟨142,-2⟩ ⟨0,0⟩ 3)))
private theorem c_59 : checkTwoVarTree true (491520) (933888) (32768) (16384) (-983040) (229376) (65536) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitY3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (491520) (933888) (32768) (16384) (-983040) (196608) (65536) (65536) t_60 = true := combine_splitY3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .skip
private theorem c_61 : checkTwoVarTree true (491520) (966656) (32768) (16384) (-983040) (196608) (65536) (65536) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitY2 t_60 t_61
private theorem c_62 : checkTwoVarTree true (491520) (950272) (32768) (32768) (-983040) (196608) (65536) (65536) t_62 = true := combine_splitY2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := .splitX2 t_57 t_62
private theorem c_63 : checkTwoVarTree true (458752) (950272) (65536) (32768) (-983040) (196608) (65536) (65536) t_63 = true := combine_splitX2 (by decide) c_57 c_62
private def t_64 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨8,27⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨14,-127⟩ ⟨0,0⟩ 3)) (.leaf ⟨2,7⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨4,13⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip))
private theorem c_64 : checkTwoVarTree true (458752) (950272) (65536) (32768) (-851968) (196608) (65536) (65536) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX3 t_63 t_64
private theorem c_65 : checkTwoVarTree true (458752) (950272) (65536) (32768) (-917504) (196608) (131072) (65536) t_65 = true := combine_splitX3 (by decide) c_63 c_64
private def t_66 : TwoVarTree := .splitY3 t_42 t_65
private theorem c_66 : checkTwoVarTree true (458752) (950272) (65536) (32768) (-917504) (131072) (131072) (131072) t_66 = true := combine_splitY3 (by decide) c_42 c_65
private def t_67 : TwoVarTree := .skip
private theorem c_67 : checkTwoVarTree true (458752) (1015808) (65536) (32768) (-917504) (131072) (131072) (131072) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY2 t_66 t_67
private theorem c_68 : checkTwoVarTree true (458752) (983040) (65536) (65536) (-917504) (131072) (131072) (131072) t_68 = true := combine_splitY2 (by decide) c_66 c_67

def s3_tree_197 : TwoVarTree := t_68
theorem s3_cert_197 : checkTwoVarTree true (458752) (983040) (65536) (65536) (-917504) (131072) (131072) (131072) s3_tree_197 = true := c_68

end DualSmale
