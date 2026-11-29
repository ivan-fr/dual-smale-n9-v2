import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (458752) (-1015808) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,-43⟩ ⟨0,0⟩ ⟨112,4⟩ 5) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨-14,-65⟩ ⟨0,0⟩ ⟨136,-8⟩ 3) (.leaf ⟨1,-2⟩ ⟨1,0⟩ ⟨148,44⟩ 3)) .skip) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨108,24⟩ 4) (.leaf ⟨-16,-67⟩ ⟨0,0⟩ ⟨144,-20⟩ 3)) .skip))) (.splitY3 .skip (.splitY2 (.splitX2 (.leaf ⟨7,-42⟩ ⟨0,0⟩ ⟨118,0⟩ 5) .skip) (.splitX2 (.leaf ⟨1,-4⟩ ⟨1,0⟩ ⟨152,48⟩ 4) .skip)))) .skip)
private theorem c_1 : checkTwoVarTree false (-983040) (32768) (65536) (32768) (425984) (-966656) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,-21⟩ ⟨0,0⟩ ⟨46,8⟩ 5) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨208,-56⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨202,-64⟩ 3)) .skip) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨180,-48⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨196,-48⟩ 3)) .skip))) (.splitY3 .skip (.splitY2 (.splitX2 (.leaf ⟨1,-2⟩ ⟨1,0⟩ ⟨138,52⟩ 5) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨194,-64⟩ 6) .skip)))) .skip)
private theorem c_2 : checkTwoVarTree false (-983040) (98304) (65536) (32768) (425984) (-966656) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY2 t_1 t_2
private theorem c_3 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (425984) (-966656) (32768) (16384) t_3 = true := combine_splitY2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,-63⟩ ⟨0,0⟩ ⟨112,12⟩ 3) (.leaf ⟨-5,-32⟩ ⟨0,0⟩ ⟨64,-12⟩ 4)) (.splitX3 (.leaf ⟨6,-63⟩ ⟨0,0⟩ ⟨110,20⟩ 3) .skip)) (.splitX2 (.splitX3 (.leaf ⟨1,-79⟩ ⟨0,0⟩ ⟨140,2⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨200,-56⟩ 4)) (.splitX3 (.leaf ⟨2,-83⟩ ⟨0,0⟩ ⟨146,2⟩ 3) .skip)))
private theorem c_4 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (409600) (-942080) (16384) (8192) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨100,24⟩ 6) (.leaf ⟨8,-63⟩ ⟨0,0⟩ ⟨102,20⟩ 3)) (.splitX3 (.leaf ⟨-10,-79⟩ ⟨0,0⟩ ⟨120,-8⟩ 3) (.leaf ⟨11,-63⟩ ⟨0,0⟩ ⟨104,22⟩ 3))) (.splitX2 (.leaf ⟨9,-93⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨10,-93⟩ ⟨0,0⟩ ⟨128,0⟩ 5)))
private theorem c_5 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (409600) (-925696) (16384) (8192) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY3 t_4 t_5
private theorem c_6 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (409600) (-933888) (16384) (16384) t_6 = true := combine_splitY3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨-7,-62⟩ ⟨0,0⟩ ⟨130,-10⟩ 4) (.leaf ⟨-7,-51⟩ ⟨0,0⟩ ⟨116,-14⟩ 3)) .skip) (.splitX2 (.splitX3 (.leaf ⟨-1,-6⟩ ⟨1,-1⟩ ⟨202,-64⟩ 4) (.leaf ⟨3,-8⟩ ⟨1,0⟩ ⟨136,40⟩ 5)) .skip))
private theorem c_7 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (442368) (-942080) (16384) (8192) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨4,-7⟩ ⟨1,0⟩ ⟨136,64⟩ 4) (.leaf ⟨1,-3⟩ ⟨1,-1⟩ ⟨198,-72⟩ 6)) (.splitX3 (.leaf ⟨-5,-31⟩ ⟨0,0⟩ ⟨56,-8⟩ 4) .skip)) (.splitX2 (.splitX3 (.leaf ⟨-1,-6⟩ ⟨1,-1⟩ ⟨192,-56⟩ 5) (.leaf ⟨-15,-78⟩ ⟨0,0⟩ ⟨138,-8⟩ 4)) (.splitX3 (.leaf ⟨-5,-47⟩ ⟨0,0⟩ ⟨80,-6⟩ 3) .skip)))
private theorem c_8 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (442368) (-925696) (16384) (8192) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY3 t_7 t_8
private theorem c_9 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (442368) (-933888) (16384) (16384) t_9 = true := combine_splitY3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitX3 t_6 t_9
private theorem c_10 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (425984) (-933888) (32768) (16384) t_10 = true := combine_splitX3 (by decide) c_6 c_9
private def t_11 : TwoVarTree := .skip
private theorem c_11 : checkTwoVarTree false (-950272) (32768) (32768) (32768) (425984) (-933888) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX2 t_10 t_11
private theorem c_12 : checkTwoVarTree false (-983040) (32768) (65536) (32768) (425984) (-933888) (32768) (16384) t_12 = true := combine_splitX2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨184,-48⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨182,-48⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨188,-56⟩ 5) (.leaf ⟨9,-63⟩ ⟨0,0⟩ ⟨108,22⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨1,-53⟩ ⟨0,0⟩ ⟨86,0⟩ 3) (.leaf ⟨6,-79⟩ ⟨0,0⟩ ⟨138,6⟩ 4)) (.splitX3 (.leaf ⟨94,-14⟩ ⟨0,0⟩ ⟨11,144⟩ 3) (.splitY3 .skip (.leaf ⟨5,-79⟩ ⟨0,0⟩ ⟨122,18⟩ 2)))))
private theorem c_13 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (409600) (-942080) (16384) (8192) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨9,-93⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.splitX3 (.leaf ⟨13,-1⟩ ⟨0,0⟩ ⟨1,18⟩ 3) (.leaf ⟨96,-12⟩ ⟨0,0⟩ ⟨11,143⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨-3,-92⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.splitX2 (.leaf ⟨-1,1⟩ ⟨104,-6⟩ ⟨-1,-1⟩ 2) (.leaf ⟨1,-92⟩ ⟨0,0⟩ ⟨128,0⟩ 5))) (.splitX3 (.leaf ⟨118,-16⟩ ⟨0,0⟩ ⟨23,156⟩ 2) (.leaf ⟨1,-94⟩ ⟨0,0⟩ ⟨136,0⟩ 3))))
private theorem c_14 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (409600) (-925696) (16384) (8192) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitY3 t_13 t_14
private theorem c_15 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (409600) (-933888) (16384) (16384) t_15 = true := combine_splitY3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨190,-48⟩ 6) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨188,-64⟩ 6)) .skip) (.splitX2 (.splitX3 (.leaf ⟨-3,-64⟩ ⟨0,0⟩ ⟨112,6⟩ 4) (.leaf ⟨-15,-65⟩ ⟨0,0⟩ ⟨126,-20⟩ 3)) .skip))
private theorem c_16 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (442368) (-942080) (16384) (8192) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨-10,-51⟩ ⟨0,0⟩ ⟨84,-14⟩ 3) (.leaf ⟨7,-78⟩ ⟨0,0⟩ ⟨128,24⟩ 3)) (.splitX3 (.leaf ⟨-15,-78⟩ ⟨0,0⟩ ⟨124,-14⟩ 3) (.leaf ⟨-18,-77⟩ ⟨0,0⟩ ⟨128,-12⟩ 4)))
private theorem c_17 : checkTwoVarTree false (-1015808) (81920) (32768) (16384) (442368) (-925696) (16384) (8192) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-3,-23⟩ ⟨0,0⟩ ⟨32,0⟩ 8) (.splitX2 (.leaf ⟨-1,1⟩ ⟨124,0⟩ ⟨0,0⟩ 5) (.leaf ⟨-12,-91⟩ ⟨0,0⟩ ⟨128,0⟩ 8))) (.splitX3 (.leaf ⟨4,-38⟩ ⟨0,0⟩ ⟨57,10⟩ 3) (.leaf ⟨-17,-89⟩ ⟨0,0⟩ ⟨140,-8⟩ 3)))
private theorem c_18 : checkTwoVarTree false (-1015808) (114688) (32768) (16384) (442368) (-925696) (16384) (8192) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY2 t_17 t_18
private theorem c_19 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (442368) (-925696) (16384) (8192) t_19 = true := combine_splitY2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitY3 t_16 t_19
private theorem c_20 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (442368) (-933888) (16384) (16384) t_20 = true := combine_splitY3 (by decide) c_16 c_19
private def t_21 : TwoVarTree := .splitX3 t_15 t_20
private theorem c_21 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (425984) (-933888) (32768) (16384) t_21 = true := combine_splitX3 (by decide) c_15 c_20
private def t_22 : TwoVarTree := .skip
private theorem c_22 : checkTwoVarTree false (-950272) (98304) (32768) (32768) (425984) (-933888) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX2 t_21 t_22
private theorem c_23 : checkTwoVarTree false (-983040) (98304) (65536) (32768) (425984) (-933888) (32768) (16384) t_23 = true := combine_splitX2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitY2 t_12 t_23
private theorem c_24 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (425984) (-933888) (32768) (16384) t_24 = true := combine_splitY2 (by decide) c_12 c_23
private def t_25 : TwoVarTree := .splitY3 t_3 t_24
private theorem c_25 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (425984) (-950272) (32768) (32768) t_25 = true := combine_splitY3 (by decide) c_3 c_24
private def t_26 : TwoVarTree := .skip
private theorem c_26 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (491520) (-966656) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,-42⟩ ⟨0,0⟩ ⟨104,2⟩ 4) .skip) (.leaf ⟨1,-57⟩ ⟨0,0⟩ ⟨128,12⟩ 6)) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,-1⟩ ⟨1,-1⟩ ⟨214,-64⟩ 5) (.leaf ⟨-8,-65⟩ ⟨0,0⟩ ⟨132,-2⟩ 3)) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,-63⟩ ⟨0,0⟩ ⟨112,16⟩ 4) (.leaf ⟨-1,-7⟩ ⟨1,-1⟩ ⟨186,-64⟩ 4)) .skip))) (.splitY3 .skip (.splitY2 (.splitX2 (.leaf ⟨7,-20⟩ ⟨1,0⟩ ⟨164,40⟩ 5) .skip) (.leaf ⟨8,-57⟩ ⟨0,0⟩ ⟨128,12⟩ 5)))) .skip)
private theorem c_27 : checkTwoVarTree false (-983040) (32768) (65536) (32768) (491520) (-933888) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,-68⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨-1,-78⟩ ⟨0,0⟩ ⟨136,6⟩ 4) (.leaf ⟨0,-8⟩ ⟨1,-1⟩ ⟨184,-48⟩ 5)) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,-77⟩ ⟨0,0⟩ ⟨128,8⟩ 3) (.leaf ⟨3,-36⟩ ⟨0,0⟩ ⟨68,0⟩ 4)) .skip))) (.splitY3 .skip (.splitY2 (.leaf ⟨-6,-65⟩ ⟨0,0⟩ ⟨136,-14⟩ 5) (.leaf ⟨1,-67⟩ ⟨0,0⟩ ⟨132,4⟩ 5)))) .skip)
private theorem c_28 : checkTwoVarTree false (-983040) (98304) (65536) (32768) (491520) (-933888) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitY2 t_27 t_28
private theorem c_29 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (491520) (-933888) (32768) (16384) t_29 = true := combine_splitY2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitY3 t_26 t_29
private theorem c_30 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (491520) (-950272) (32768) (32768) t_30 = true := combine_splitY3 (by decide) c_26 c_29
private def t_31 : TwoVarTree := .splitX3 t_25 t_30
private theorem c_31 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (458752) (-950272) (65536) (32768) t_31 = true := combine_splitX3 (by decide) c_25 c_30
private def t_32 : TwoVarTree := .skip
private theorem c_32 : checkTwoVarTree false (-851968) (65536) (65536) (65536) (458752) (-950272) (65536) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX2 t_31 t_32
private theorem c_33 : checkTwoVarTree false (-917504) (65536) (131072) (65536) (458752) (-950272) (65536) (32768) t_33 = true := combine_splitX2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitY3 (.leaf ⟨-16,-69⟩ ⟨0,0⟩ ⟨144,-20⟩ 5) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨178,-32⟩ 5) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨192,-32⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨196,-32⟩ 8) .skip)) (.splitX2 (.splitY2 (.leaf ⟨-1,-32⟩ ⟨0,0⟩ ⟨52,6⟩ 6) (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,34⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨90,-32⟩ ⟨-1,-1⟩ 6))) (.splitX3 (.leaf ⟨-8,-31⟩ ⟨0,0⟩ ⟨50,-6⟩ 3) .skip))))
private theorem c_34 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (409600) (-966656) (16384) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY3 .skip (.splitY2 (.leaf ⟨-8,-65⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitX2 (.leaf ⟨-9,-64⟩ ⟨0,0⟩ ⟨128,-16⟩ 4) .skip)))
private theorem c_35 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (442368) (-966656) (16384) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX3 t_34 t_35
private theorem c_36 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (425984) (-966656) (32768) (16384) t_36 = true := combine_splitX3 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .skip
private theorem c_37 : checkTwoVarTree false (-950272) (163840) (32768) (32768) (425984) (-966656) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX2 t_36 t_37
private theorem c_38 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (425984) (-966656) (32768) (16384) t_38 = true := combine_splitX2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨-1,1⟩ ⟨104,-8⟩ ⟨-1,-1⟩ 4)) (.splitX2 .skip (.leaf ⟨-1,1⟩ ⟨104,-4⟩ ⟨-1,-1⟩ 3))) (.splitX3 (.splitX2 .skip (.leaf ⟨-1,1⟩ ⟨110,-6⟩ ⟨-1,-1⟩ 3)) (.splitX2 .skip (.leaf ⟨-1,1⟩ ⟨110,0⟩ ⟨-1,-1⟩ 3)))) (.splitX3 (.splitY3 .skip (.splitX3 (.leaf ⟨-16,-79⟩ ⟨0,0⟩ ⟨120,-8⟩ 3) (.leaf ⟨3,-64⟩ ⟨0,0⟩ ⟨104,12⟩ 3))) (.splitY3 .skip (.leaf ⟨-5,-67⟩ ⟨0,0⟩ ⟨128,-12⟩ 4))))
private theorem c_39 : checkTwoVarTree false (-1015808) (212992) (32768) (16384) (425984) (-966656) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨96,36⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨96,40⟩ ⟨0,0⟩ 3))) (.splitX3 (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨104,56⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨104,56⟩ ⟨0,0⟩ 3))))
private theorem c_40 : checkTwoVarTree false (-1032192) (245760) (16384) (16384) (425984) (-966656) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨104,-2⟩ ⟨-1,-1⟩ 4) (.splitY3 .skip (.splitX3 (.leaf ⟨0,-61⟩ ⟨0,0⟩ ⟨94,0⟩ 3) .skip))) (.splitY3 .skip (.leaf ⟨-9,-67⟩ ⟨0,0⟩ ⟨120,-12⟩ 4))) (.splitX3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨106,-22⟩ ⟨-1,-1⟩ 3) (.splitY2 (.splitY3 .skip (.leaf ⟨-12,-79⟩ ⟨0,0⟩ ⟨120,-12⟩ 6)) (.leaf ⟨-1,1⟩ ⟨98,-14⟩ ⟨-1,-1⟩ 4))) (.splitX2 (.leaf ⟨-1,1⟩ ⟨110,-14⟩ ⟨-1,-1⟩ 3) .skip)))
private theorem c_41 : checkTwoVarTree false (-999424) (245760) (16384) (16384) (425984) (-966656) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX2 t_40 t_41
private theorem c_42 : checkTwoVarTree false (-1015808) (245760) (32768) (16384) (425984) (-966656) (32768) (16384) t_42 = true := combine_splitX2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitY2 t_39 t_42
private theorem c_43 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (425984) (-966656) (32768) (16384) t_43 = true := combine_splitY2 (by decide) c_39 c_42
private def t_44 : TwoVarTree := .skip
private theorem c_44 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (425984) (-966656) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitX2 t_43 t_44
private theorem c_45 : checkTwoVarTree false (-983040) (229376) (65536) (32768) (425984) (-966656) (32768) (16384) t_45 = true := combine_splitX2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := .splitY2 t_38 t_45
private theorem c_46 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (425984) (-966656) (32768) (16384) t_46 = true := combine_splitY2 (by decide) c_38 c_45
private def t_47 : TwoVarTree := (.splitY3 (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,1⟩ ⟨104,8⟩ ⟨-1,-1⟩ 3) (.leaf ⟨6,-93⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitX2 (.leaf ⟨-1,1⟩ ⟨112,8⟩ ⟨-1,-1⟩ 3) (.leaf ⟨6,-93⟩ ⟨0,0⟩ ⟨128,0⟩ 7))) (.leaf ⟨128,-34⟩ ⟨0,-1⟩ ⟨51,176⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨1,16⟩ 4) (.leaf ⟨-1,1⟩ ⟨112,-8⟩ ⟨-1,-1⟩ 7)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨9,128⟩ 5)))
private theorem c_47 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (409600) (-933888) (16384) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨-5,-47⟩ ⟨0,0⟩ ⟨80,-4⟩ 4) (.leaf ⟨-2,-16⟩ ⟨0,0⟩ ⟨29,-1⟩ 3)) (.splitX3 (.leaf ⟨3,-90⟩ ⟨0,0⟩ ⟨154,10⟩ 5) .skip))
private theorem c_48 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (442368) (-942080) (16384) (8192) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitX2 (.leaf ⟨-1,1⟩ ⟨102,6⟩ ⟨-1,-1⟩ 3) (.splitY2 (.splitX3 (.leaf ⟨-1,1⟩ ⟨116,14⟩ ⟨0,0⟩ 5) (.leaf ⟨-15,-77⟩ ⟨0,0⟩ ⟨120,-8⟩ 3)) (.splitX3 (.leaf ⟨-1,1⟩ ⟨120,22⟩ ⟨0,0⟩ 4) (.leaf ⟨-15,-88⟩ ⟨0,0⟩ ⟨134,-8⟩ 3))))
private theorem c_49 : checkTwoVarTree false (-1032192) (139264) (16384) (8192) (442368) (-925696) (16384) (8192) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitX2 (.leaf ⟨-1,1⟩ ⟨112,10⟩ ⟨-1,-1⟩ 3) (.splitY2 (.splitX3 (.leaf ⟨-1,1⟩ ⟨126,16⟩ ⟨0,0⟩ 3) (.leaf ⟨-14,-46⟩ ⟨0,0⟩ ⟨71,-11⟩ 3)) (.leaf ⟨-1,1⟩ ⟨126,16⟩ ⟨0,0⟩ 6)))
private theorem c_50 : checkTwoVarTree false (-1032192) (155648) (16384) (8192) (442368) (-925696) (16384) (8192) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY2 t_49 t_50
private theorem c_51 : checkTwoVarTree false (-1032192) (147456) (16384) (16384) (442368) (-925696) (16384) (8192) t_51 = true := combine_splitY2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := (.leaf ⟨154,-10⟩ ⟨0,-1⟩ ⟨16,183⟩ 4)
private theorem c_52 : checkTwoVarTree false (-999424) (147456) (16384) (16384) (442368) (-925696) (16384) (8192) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX2 t_51 t_52
private theorem c_53 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (442368) (-925696) (16384) (8192) t_53 = true := combine_splitX2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitY3 t_48 t_53
private theorem c_54 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (442368) (-933888) (16384) (16384) t_54 = true := combine_splitY3 (by decide) c_48 c_53
private def t_55 : TwoVarTree := .splitX3 t_47 t_54
private theorem c_55 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (425984) (-933888) (32768) (16384) t_55 = true := combine_splitX3 (by decide) c_47 c_54
private def t_56 : TwoVarTree := (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,48⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨102,-8⟩ ⟨-1,-1⟩ 4))
private theorem c_56 : checkTwoVarTree false (-1032192) (172032) (16384) (8192) (409600) (-933888) (16384) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitX2 (.leaf ⟨-1,1⟩ ⟨100,-24⟩ ⟨-1,-1⟩ 3) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-5,-78⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨-7,-80⟩ ⟨0,0⟩ ⟨140,0⟩ 3)) (.leaf ⟨-1,1⟩ ⟨92,-16⟩ ⟨-1,-1⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨-5,-78⟩ ⟨0,0⟩ ⟨128,-2⟩ 3) (.leaf ⟨-7,-79⟩ ⟨0,0⟩ ⟨136,2⟩ 3)) (.leaf ⟨-1,1⟩ ⟨94,-24⟩ ⟨-1,-1⟩ 3))))
private theorem c_57 : checkTwoVarTree false (-1032192) (172032) (16384) (8192) (442368) (-933888) (16384) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX3 t_56 t_57
private theorem c_58 : checkTwoVarTree false (-1032192) (172032) (16384) (8192) (425984) (-933888) (32768) (16384) t_58 = true := combine_splitX3 (by decide) c_56 c_57
private def t_59 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,24⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨96,-26⟩ ⟨-1,-1⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,32⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨94,-18⟩ ⟨-1,-1⟩ 4)))
private theorem c_59 : checkTwoVarTree false (-1032192) (188416) (16384) (8192) (425984) (-933888) (32768) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitY2 t_58 t_59
private theorem c_60 : checkTwoVarTree false (-1032192) (180224) (16384) (16384) (425984) (-933888) (32768) (16384) t_60 = true := combine_splitY2 (by decide) c_58 c_59
private def t_61 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 (.leaf ⟨-25,-93⟩ ⟨0,0⟩ ⟨132,-24⟩ 3) (.leaf ⟨-1,-76⟩ ⟨0,0⟩ ⟨110,8⟩ 3)) (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨1,16⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨2,-77⟩ ⟨0,0⟩ ⟨124,10⟩ 4) (.leaf ⟨-7,-79⟩ ⟨0,0⟩ ⟨132,4⟩ 3)) (.splitX3 (.leaf ⟨2,-45⟩ ⟨0,0⟩ ⟨60,4⟩ 3) (.leaf ⟨-7,-91⟩ ⟨0,0⟩ ⟨128,0⟩ 3))))
private theorem c_61 : checkTwoVarTree false (-999424) (180224) (16384) (16384) (425984) (-933888) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitX2 t_60 t_61
private theorem c_62 : checkTwoVarTree false (-1015808) (180224) (32768) (16384) (425984) (-933888) (32768) (16384) t_62 = true := combine_splitX2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := .splitY2 t_55 t_62
private theorem c_63 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (425984) (-933888) (32768) (16384) t_63 = true := combine_splitY2 (by decide) c_55 c_62
private def t_64 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨9,128⟩ 4))) .skip)
private theorem c_64 : checkTwoVarTree false (-950272) (163840) (32768) (32768) (425984) (-933888) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX2 t_63 t_64
private theorem c_65 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (425984) (-933888) (32768) (16384) t_65 = true := combine_splitX2 (by decide) c_63 c_64
private def t_66 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨-1,1⟩ ⟨104,-16⟩ ⟨-1,-1⟩ 3)) (.splitX2 .skip (.leaf ⟨-1,1⟩ ⟨100,-10⟩ ⟨-1,-1⟩ 3))) (.splitX3 (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨96,36⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.leaf ⟨-1,1⟩ ⟨108,-4⟩ ⟨-1,-1⟩ 3))))
private theorem c_66 : checkTwoVarTree false (-1032192) (212992) (16384) (16384) (425984) (-933888) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨3,-92⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨-3,-82⟩ ⟨0,0⟩ ⟨116,4⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨7,128⟩ 3)) (.splitX2 (.leaf ⟨-1,1⟩ ⟨96,-14⟩ ⟨-1,-1⟩ 3) (.splitY3 (.splitX3 (.leaf ⟨3,-92⟩ ⟨0,0⟩ ⟨120,8⟩ 3) (.leaf ⟨-3,-93⟩ ⟨0,0⟩ ⟨128,4⟩ 3)) (.leaf ⟨108,0⟩ ⟨0,0⟩ ⟨7,128⟩ 5))))
private theorem c_67 : checkTwoVarTree false (-999424) (212992) (16384) (16384) (409600) (-933888) (16384) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitY3 (.leaf ⟨-8,-47⟩ ⟨0,0⟩ ⟨64,0⟩ 5) (.splitY2 (.splitX3 (.leaf ⟨-24,-105⟩ ⟨0,0⟩ ⟨144,-16⟩ 3) (.leaf ⟨-25,-90⟩ ⟨0,0⟩ ⟨128,-16⟩ 3)) (.splitX2 (.leaf ⟨-1,1⟩ ⟨94,-14⟩ ⟨-1,-1⟩ 3) (.splitX3 (.leaf ⟨-14,-117⟩ ⟨0,0⟩ ⟨152,-6⟩ 3) (.leaf ⟨-17,-82⟩ ⟨0,0⟩ ⟨112,-8⟩ 3)))))
private theorem c_68 : checkTwoVarTree false (-999424) (212992) (16384) (16384) (442368) (-933888) (16384) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitX3 t_67 t_68
private theorem c_69 : checkTwoVarTree false (-999424) (212992) (16384) (16384) (425984) (-933888) (32768) (16384) t_69 = true := combine_splitX3 (by decide) c_67 c_68
private def t_70 : TwoVarTree := .splitX2 t_66 t_69
private theorem c_70 : checkTwoVarTree false (-1015808) (212992) (32768) (16384) (425984) (-933888) (32768) (16384) t_70 = true := combine_splitX2 (by decide) c_66 c_69
private def t_71 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨112,48⟩ ⟨0,0⟩ 4) (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨96,48⟩ ⟨0,0⟩ 3))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨120,42⟩ ⟨0,0⟩ 5)))
private theorem c_71 : checkTwoVarTree false (-1032192) (245760) (16384) (16384) (425984) (-933888) (32768) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitX2 (.leaf ⟨-1,1⟩ ⟨108,-4⟩ ⟨-1,-1⟩ 3) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,1⟩ ⟨124,0⟩ ⟨-2,0⟩ 5) (.leaf ⟨-5,-93⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.leaf ⟨-1,1⟩ ⟨102,-2⟩ ⟨-1,-1⟩ 2)) (.splitY3 (.splitX3 (.leaf ⟨-1,1⟩ ⟨104,6⟩ ⟨-1,-1⟩ 3) (.leaf ⟨-3,-93⟩ ⟨0,0⟩ ⟨128,-2⟩ 3)) (.leaf ⟨-1,1⟩ ⟨108,0⟩ ⟨-1,-1⟩ 2))))
private theorem c_72 : checkTwoVarTree false (-999424) (237568) (16384) (8192) (409600) (-933888) (16384) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitX2 (.leaf ⟨-1,1⟩ ⟨104,4⟩ ⟨-1,-1⟩ 4) (.splitY2 (.splitY3 (.leaf ⟨-16,-93⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitX3 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-35,-105⟩ ⟨0,0⟩ ⟨144,-26⟩ 3))) (.splitY3 (.leaf ⟨-16,-93⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitX3 (.leaf ⟨-1,1⟩ ⟨96,-14⟩ ⟨-1,-1⟩ 2) (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 8)))))
private theorem c_73 : checkTwoVarTree false (-999424) (237568) (16384) (8192) (442368) (-933888) (16384) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitX3 t_72 t_73
private theorem c_74 : checkTwoVarTree false (-999424) (237568) (16384) (8192) (425984) (-933888) (32768) (16384) t_74 = true := combine_splitX3 (by decide) c_72 c_73
private def t_75 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨100,44⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨102,-8⟩ ⟨-1,-1⟩ 4)) (.splitX2 (.leaf ⟨-1,1⟩ ⟨108,-16⟩ ⟨-1,-1⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨-16,-93⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨-1,1⟩ ⟨100,-6⟩ ⟨-1,-1⟩ 3)) (.leaf ⟨-1,1⟩ ⟨98,-12⟩ ⟨-1,-1⟩ 3))))
private theorem c_75 : checkTwoVarTree false (-999424) (253952) (16384) (8192) (425984) (-933888) (32768) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitY2 t_74 t_75
private theorem c_76 : checkTwoVarTree false (-999424) (245760) (16384) (16384) (425984) (-933888) (32768) (16384) t_76 = true := combine_splitY2 (by decide) c_74 c_75
private def t_77 : TwoVarTree := .splitX2 t_71 t_76
private theorem c_77 : checkTwoVarTree false (-1015808) (245760) (32768) (16384) (425984) (-933888) (32768) (16384) t_77 = true := combine_splitX2 (by decide) c_71 c_76
private def t_78 : TwoVarTree := .splitY2 t_70 t_77
private theorem c_78 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (425984) (-933888) (32768) (16384) t_78 = true := combine_splitY2 (by decide) c_70 c_77
private def t_79 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨152,8⟩ ⟨0,-1⟩ ⟨11,186⟩ 4)) (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨1,16⟩ 6)) (.splitY3 .skip (.leaf ⟨152,14⟩ ⟨0,-1⟩ ⟨18,195⟩ 7)))
private theorem c_79 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (425984) (-933888) (32768) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitX2 t_78 t_79
private theorem c_80 : checkTwoVarTree false (-983040) (229376) (65536) (32768) (425984) (-933888) (32768) (16384) t_80 = true := combine_splitX2 (by decide) c_78 c_79
private def t_81 : TwoVarTree := .splitY2 t_65 t_80
private theorem c_81 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (425984) (-933888) (32768) (16384) t_81 = true := combine_splitY2 (by decide) c_65 c_80
private def t_82 : TwoVarTree := .splitY3 t_46 t_81
private theorem c_82 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (425984) (-950272) (32768) (32768) t_82 = true := combine_splitY3 (by decide) c_46 c_81
private def t_83 : TwoVarTree := .skip
private theorem c_83 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (491520) (-966656) (32768) (16384) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitY2 (.leaf ⟨-15,-67⟩ ⟨0,0⟩ ⟨128,-8⟩ 6) (.leaf ⟨1,-67⟩ ⟨0,0⟩ ⟨126,0⟩ 6))
private theorem c_84 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (475136) (-942080) (16384) (8192) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨120,14⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨124,16⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨-19,-78⟩ ⟨0,0⟩ ⟨124,-12⟩ 3) (.leaf ⟨6,-63⟩ ⟨0,0⟩ ⟨112,4⟩ 3)))
private theorem c_85 : checkTwoVarTree false (-1032192) (139264) (16384) (8192) (475136) (-925696) (16384) (8192) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitX2 (.leaf ⟨-1,1⟩ ⟨104,4⟩ ⟨-1,-1⟩ 3) (.splitY2 (.splitX3 (.leaf ⟨-15,-77⟩ ⟨0,0⟩ ⟨120,-8⟩ 3) (.leaf ⟨14,-79⟩ ⟨0,0⟩ ⟨140,12⟩ 3)) (.splitX3 (.leaf ⟨-15,-85⟩ ⟨0,0⟩ ⟨132,-12⟩ 3) (.leaf ⟨20,-79⟩ ⟨0,0⟩ ⟨144,14⟩ 3))))
private theorem c_86 : checkTwoVarTree false (-1032192) (155648) (16384) (8192) (475136) (-925696) (16384) (8192) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitY2 t_85 t_86
private theorem c_87 : checkTwoVarTree false (-1032192) (147456) (16384) (16384) (475136) (-925696) (16384) (8192) t_87 = true := combine_splitY2 (by decide) c_85 c_86
private def t_88 : TwoVarTree := (.splitX3 (.leaf ⟨-2,-69⟩ ⟨0,0⟩ ⟨104,12⟩ 3) .skip)
private theorem c_88 : checkTwoVarTree false (-999424) (147456) (16384) (16384) (475136) (-925696) (16384) (8192) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitX2 t_87 t_88
private theorem c_89 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (475136) (-925696) (16384) (8192) t_89 = true := combine_splitX2 (by decide) c_87 c_88
private def t_90 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨5,-94⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leaf ⟨5,-94⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitX3 (.leaf ⟨9,-46⟩ ⟨0,0⟩ ⟨72,8⟩ 4) (.leaf ⟨6,-79⟩ ⟨0,0⟩ ⟨128,8⟩ 3)))
private theorem c_90 : checkTwoVarTree false (-1015808) (180224) (32768) (16384) (475136) (-925696) (16384) (8192) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitY2 t_89 t_90
private theorem c_91 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (475136) (-925696) (16384) (8192) t_91 = true := combine_splitY2 (by decide) c_89 c_90
private def t_92 : TwoVarTree := .splitY3 t_84 t_91
private theorem c_92 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (475136) (-933888) (16384) (16384) t_92 = true := combine_splitY3 (by decide) c_84 c_91
private def t_93 : TwoVarTree := (.splitY3 .skip (.splitY2 (.leaf ⟨-3,-67⟩ ⟨0,0⟩ ⟨128,-8⟩ 5) (.splitX2 (.leaf ⟨13,-66⟩ ⟨0,0⟩ ⟨128,10⟩ 4) .skip)))
private theorem c_93 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (507904) (-933888) (16384) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitX3 t_92 t_93
private theorem c_94 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (491520) (-933888) (32768) (16384) t_94 = true := combine_splitX3 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .skip
private theorem c_95 : checkTwoVarTree false (-950272) (163840) (32768) (32768) (491520) (-933888) (32768) (16384) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitX2 t_94 t_95
private theorem c_96 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (491520) (-933888) (32768) (16384) t_96 = true := combine_splitX2 (by decide) c_94 c_95
private def t_97 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨-1,1⟩ ⟨96,-18⟩ ⟨-1,-1⟩ 3)) (.splitX2 .skip (.leaf ⟨-1,1⟩ ⟨96,-16⟩ ⟨-1,-1⟩ 3))) (.splitX3 (.splitX2 .skip (.leaf ⟨-1,1⟩ ⟨108,0⟩ ⟨-1,-1⟩ 3)) (.splitX2 .skip (.leaf ⟨-1,1⟩ ⟨108,0⟩ ⟨-1,-1⟩ 3)))) (.splitX3 (.splitY3 (.leaf ⟨7,-66⟩ ⟨0,0⟩ ⟨112,20⟩ 4) (.splitX3 (.leaf ⟨-15,-91⟩ ⟨0,0⟩ ⟨128,-8⟩ 3) (.leaf ⟨-7,-71⟩ ⟨0,0⟩ ⟨106,-2⟩ 3))) (.splitY3 .skip (.leaf ⟨13,-66⟩ ⟨0,0⟩ ⟨124,2⟩ 8))))
private theorem c_97 : checkTwoVarTree false (-1015808) (212992) (32768) (16384) (491520) (-933888) (32768) (16384) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨96,44⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,0⟩ ⟨104,44⟩ ⟨0,0⟩ 7)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨122,28⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6)))
private theorem c_98 : checkTwoVarTree false (-1032192) (245760) (16384) (16384) (491520) (-933888) (32768) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨96,-16⟩ ⟨-1,-1⟩ 3) (.splitY3 .skip (.splitY2 (.splitX3 (.leaf ⟨2,-91⟩ ⟨0,0⟩ ⟨128,0⟩ 3) .skip) (.splitX3 (.leaf ⟨1,-47⟩ ⟨0,0⟩ ⟨64,2⟩ 3) .skip)))) (.splitX2 (.leaf ⟨-1,1⟩ ⟨104,6⟩ ⟨-1,-1⟩ 3) .skip))
private theorem c_99 : checkTwoVarTree false (-999424) (237568) (16384) (8192) (491520) (-933888) (32768) (16384) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨106,-20⟩ ⟨-1,-1⟩ 3) (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨1,-45⟩ ⟨0,0⟩ ⟨60,4⟩ 3) .skip)) (.splitY3 .skip (.splitX3 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 6))))) (.splitX2 (.leaf ⟨-1,1⟩ ⟨104,-24⟩ ⟨-1,-1⟩ 3) .skip))
private theorem c_100 : checkTwoVarTree false (-999424) (253952) (16384) (8192) (491520) (-933888) (32768) (16384) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitY2 t_99 t_100
private theorem c_101 : checkTwoVarTree false (-999424) (245760) (16384) (16384) (491520) (-933888) (32768) (16384) t_101 = true := combine_splitY2 (by decide) c_99 c_100
private def t_102 : TwoVarTree := .splitX2 t_98 t_101
private theorem c_102 : checkTwoVarTree false (-1015808) (245760) (32768) (16384) (491520) (-933888) (32768) (16384) t_102 = true := combine_splitX2 (by decide) c_98 c_101
private def t_103 : TwoVarTree := .splitY2 t_97 t_102
private theorem c_103 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (491520) (-933888) (32768) (16384) t_103 = true := combine_splitY2 (by decide) c_97 c_102
private def t_104 : TwoVarTree := .skip
private theorem c_104 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (491520) (-933888) (32768) (16384) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitX2 t_103 t_104
private theorem c_105 : checkTwoVarTree false (-983040) (229376) (65536) (32768) (491520) (-933888) (32768) (16384) t_105 = true := combine_splitX2 (by decide) c_103 c_104
private def t_106 : TwoVarTree := .splitY2 t_96 t_105
private theorem c_106 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (491520) (-933888) (32768) (16384) t_106 = true := combine_splitY2 (by decide) c_96 c_105
private def t_107 : TwoVarTree := .splitY3 t_83 t_106
private theorem c_107 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (491520) (-950272) (32768) (32768) t_107 = true := combine_splitY3 (by decide) c_83 c_106
private def t_108 : TwoVarTree := .splitX3 t_82 t_107
private theorem c_108 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (458752) (-950272) (65536) (32768) t_108 = true := combine_splitX3 (by decide) c_82 c_107
private def t_109 : TwoVarTree := .skip
private theorem c_109 : checkTwoVarTree false (-851968) (196608) (65536) (65536) (458752) (-950272) (65536) (32768) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitX2 t_108 t_109
private theorem c_110 : checkTwoVarTree false (-917504) (196608) (131072) (65536) (458752) (-950272) (65536) (32768) t_110 = true := combine_splitX2 (by decide) c_108 c_109
private def t_111 : TwoVarTree := .splitY2 t_33 t_110
private theorem c_111 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (458752) (-950272) (65536) (32768) t_111 = true := combine_splitY2 (by decide) c_33 c_110
private def t_112 : TwoVarTree := .splitY3 t_0 t_111
private theorem c_112 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (458752) (-983040) (65536) (65536) t_112 = true := combine_splitY3 (by decide) c_0 c_111

def s2_tree_20 : TwoVarTree := t_112
theorem s2_cert_20 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (458752) (-983040) (65536) (65536) s2_tree_20 = true := c_112

end DualSmale
