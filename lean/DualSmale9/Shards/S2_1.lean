import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (-458752) (-1015808) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (-491520) (-966656) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 .skip (.splitY2 (.splitX2 (.splitX3 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨84,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨88,-8⟩ 4))) .skip) (.splitX2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨100,-16⟩ 4)) .skip)))
private theorem c_2 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (-507904) (-933888) (16384) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,1⟩ ⟨148,-24⟩ 7) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,1⟩ ⟨152,-28⟩ 3) (.leaf ⟨1,0⟩ ⟨1,1⟩ ⟨128,-16⟩ 4)) .skip)) (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨3,24⟩ ⟨218,88⟩ 5) .skip) (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨82,-6⟩ 4) (.leaf ⟨0,0⟩ ⟨-1,57⟩ ⟨142,0⟩ 5)) (.leaf ⟨0,1⟩ ⟨8,28⟩ ⟨218,28⟩ 2)) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨200,72⟩ 4)) .skip)))
private theorem c_3 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (-475136) (-933888) (16384) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX3 t_2 t_3
private theorem c_4 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (-491520) (-933888) (32768) (16384) t_4 = true := combine_splitX3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .skip
private theorem c_5 : checkTwoVarTree false (-950272) (32768) (32768) (32768) (-491520) (-933888) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX2 t_4 t_5
private theorem c_6 : checkTwoVarTree false (-983040) (32768) (65536) (32768) (-491520) (-933888) (32768) (16384) t_6 = true := combine_splitX2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 .skip (.splitY2 (.splitX2 (.splitX3 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨112,-24⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨124,-48⟩ 3))) .skip) (.leaf ⟨128,0⟩ ⟨-1,-1⟩ ⟨0,0⟩ 4))) (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨-1,3⟩ ⟨138,-18⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨124,-20⟩ 3)) .skip) (.leaf ⟨128,0⟩ ⟨-1,-1⟩ ⟨0,0⟩ 5)) (.splitY2 (.splitX2 (.leaf ⟨116,2⟩ ⟨-1,-1⟩ ⟨-2,0⟩ 5) .skip) (.leaf ⟨108,0⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 3)))) .skip)
private theorem c_7 : checkTwoVarTree false (-983040) (98304) (65536) (32768) (-491520) (-933888) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY2 t_6 t_7
private theorem c_8 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (-491520) (-933888) (32768) (16384) t_8 = true := combine_splitY2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .splitY3 t_1 t_8
private theorem c_9 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (-491520) (-950272) (32768) (32768) t_9 = true := combine_splitY3 (by decide) c_1 c_8
private def t_10 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 .skip (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨144,-16⟩ 4) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨110,0⟩ 5) .skip))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨158,0⟩ 5) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨-2,11⟩ ⟨134,-2⟩ 4) (.leaf ⟨1,0⟩ ⟨1,1⟩ ⟨132,-24⟩ 3)) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨1,1⟩ ⟨132,-24⟩ 5) .skip)))) .skip)
private theorem c_10 : checkTwoVarTree false (-983040) (32768) (65536) (32768) (-425984) (-966656) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 .skip (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,-16⟩ 3) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨130,-16⟩ 4))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨148,0⟩ 4) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨1,1⟩ ⟨132,-24⟩ 3) (.leaf ⟨1,0⟩ ⟨-2,4⟩ ⟨126,-16⟩ 3)) .skip) (.splitX2 (.leaf ⟨108,4⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 3) .skip)))) .skip)
private theorem c_11 : checkTwoVarTree false (-983040) (98304) (65536) (32768) (-425984) (-966656) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY2 t_10 t_11
private theorem c_12 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (-425984) (-966656) (32768) (16384) t_12 = true := combine_splitY2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨1,6⟩ ⟨138,-26⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨116,-24⟩ 4)) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨2,4⟩ ⟨136,-32⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨106,-16⟩ 4)) .skip))
private theorem c_13 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (-442368) (-942080) (16384) (8192) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨3,4⟩ ⟨132,-32⟩ 3) (.leaf ⟨1,0⟩ ⟨-1,22⟩ ⟨136,-8⟩ 4)) (.leaf ⟨108,18⟩ ⟨-1,-1⟩ ⟨-2,0⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨116,-24⟩ 4))) (.leaf ⟨124,0⟩ ⟨-1,-1⟩ ⟨0,0⟩ 6))
private theorem c_14 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (-442368) (-925696) (16384) (8192) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitY3 t_13 t_14
private theorem c_15 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (-442368) (-933888) (16384) (16384) t_15 = true := combine_splitY3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,1⟩ ⟨1,20⟩ ⟨210,88⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨64,0⟩ 4)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨1,3⟩ ⟨144,-34⟩ 3))) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,1⟩ ⟨0,4⟩ ⟨212,84⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨82,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨64,0⟩ 4)) (.leaf ⟨110,-20⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 3))) (.leaf ⟨104,6⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 2))
private theorem c_16 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (-409600) (-933888) (16384) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX3 t_15 t_16
private theorem c_17 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (-425984) (-933888) (32768) (16384) t_17 = true := combine_splitX3 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .skip
private theorem c_18 : checkTwoVarTree false (-950272) (32768) (32768) (32768) (-425984) (-933888) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX2 t_17 t_18
private theorem c_19 : checkTwoVarTree false (-983040) (32768) (65536) (32768) (-425984) (-933888) (32768) (16384) t_19 = true := combine_splitX2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨110,-16⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨110,-26⟩ 4)) .skip) (.splitX2 (.leaf ⟨124,8⟩ ⟨-1,-1⟩ ⟨-2,0⟩ 4) .skip)) (.leaf ⟨112,0⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 3)) (.leaf ⟨112,12⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 4)) .skip)
private theorem c_20 : checkTwoVarTree false (-983040) (98304) (65536) (32768) (-425984) (-933888) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitY2 t_19 t_20
private theorem c_21 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (-425984) (-933888) (32768) (16384) t_21 = true := combine_splitY2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .splitY3 t_12 t_21
private theorem c_22 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (-425984) (-950272) (32768) (32768) t_22 = true := combine_splitY3 (by decide) c_12 c_21
private def t_23 : TwoVarTree := .splitX3 t_9 t_22
private theorem c_23 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (-458752) (-950272) (65536) (32768) t_23 = true := combine_splitX3 (by decide) c_9 c_22
private def t_24 : TwoVarTree := .skip
private theorem c_24 : checkTwoVarTree false (-851968) (65536) (65536) (65536) (-458752) (-950272) (65536) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX2 t_23 t_24
private theorem c_25 : checkTwoVarTree false (-917504) (65536) (131072) (65536) (-458752) (-950272) (65536) (32768) t_25 = true := combine_splitX2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.splitY3 .skip (.splitY2 (.splitX2 (.splitX3 (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨-1,-1⟩ ⟨0,0⟩ 5)) (.leaf ⟨116,10⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 3)) .skip) (.splitX2 (.splitX3 (.splitY3 .skip (.leaf ⟨96,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨1,2⟩ ⟨122,-26⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨114,-16⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨122,-32⟩ 6)) (.leaf ⟨100,-22⟩ ⟨-1,0⟩ ⟨0,0⟩ 3))) .skip)))
private theorem c_26 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (-491520) (-950272) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨124,-16⟩ 5)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨136,0⟩ 4) (.splitY2 (.leaf ⟨116,18⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 3) (.splitX2 (.leaf ⟨124,16⟩ ⟨-1,-1⟩ ⟨-2,1⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨136,-24⟩ 4))))) .skip) (.splitX2 (.splitX3 (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,-24⟩ 4)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨126,0⟩ 4) (.leaf ⟨102,-22⟩ ⟨-1,0⟩ ⟨0,0⟩ 5))) .skip))
private theorem c_27 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (-425984) (-966656) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨120,16⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 4) (.splitX3 .skip (.leaf ⟨104,62⟩ ⟨0,-1⟩ ⟨-2,0⟩ 3))) (.splitX2 (.leaf ⟨104,-20⟩ ⟨-1,0⟩ ⟨0,0⟩ 6) (.splitX3 (.leaf ⟨124,-32⟩ ⟨-1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨130,-26⟩ ⟨-1,0⟩ ⟨0,0⟩ 3))))
private theorem c_28 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (-425984) (-933888) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitY3 t_27 t_28
private theorem c_29 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (-425984) (-950272) (32768) (32768) t_29 = true := combine_splitY3 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitX3 t_26 t_29
private theorem c_30 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (-458752) (-950272) (65536) (32768) t_30 = true := combine_splitX3 (by decide) c_26 c_29
private def t_31 : TwoVarTree := .skip
private theorem c_31 : checkTwoVarTree false (-851968) (196608) (65536) (65536) (-458752) (-950272) (65536) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX2 t_30 t_31
private theorem c_32 : checkTwoVarTree false (-917504) (196608) (131072) (65536) (-458752) (-950272) (65536) (32768) t_32 = true := combine_splitX2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .splitY2 t_25 t_32
private theorem c_33 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (-458752) (-950272) (65536) (32768) t_33 = true := combine_splitY2 (by decide) c_25 c_32
private def t_34 : TwoVarTree := .splitY3 t_0 t_33
private theorem c_34 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (-458752) (-983040) (65536) (65536) t_34 = true := combine_splitY3 (by decide) c_0 c_33
private def t_35 : TwoVarTree := (.splitY3 .skip (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨174,16⟩ 7) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨162,16⟩ 6) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) .skip)))
private theorem c_35 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (-360448) (-1015808) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY3 .skip (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨172,16⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,1⟩ ⟨160,16⟩ 4) (.leaf ⟨1,0⟩ ⟨0,1⟩ ⟨144,0⟩ 5))) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,2⟩ ⟨210,-26⟩ 3) (.leaf ⟨1,0⟩ ⟨0,1⟩ ⟨146,0⟩ 5)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,1⟩ ⟨156,16⟩ 4) (.leaf ⟨1,0⟩ ⟨0,1⟩ ⟨158,-18⟩ 5))) .skip)))
private theorem c_36 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (-294912) (-1015808) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX3 t_35 t_36
private theorem c_37 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (-327680) (-1015808) (65536) (32768) t_37 = true := combine_splitX3 (by decide) c_35 c_36
private def t_38 : TwoVarTree := .skip
private theorem c_38 : checkTwoVarTree false (-851968) (65536) (65536) (65536) (-327680) (-1015808) (65536) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitX2 t_37 t_38
private theorem c_39 : checkTwoVarTree false (-917504) (65536) (131072) (65536) (-327680) (-1015808) (65536) (32768) t_39 = true := combine_splitX2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := (.splitY3 .skip (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨150,16⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨138,16⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) .skip)))
private theorem c_40 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (-360448) (-1015808) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .skip
private theorem c_41 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (-294912) (-1032192) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,2⟩ ⟨170,12⟩ 3) (.leaf ⟨1,0⟩ ⟨1,0⟩ ⟨154,-16⟩ 5)) (.splitY3 (.leaf ⟨1,0⟩ ⟨1,0⟩ ⟨172,6⟩ 4) (.leaf ⟨1,0⟩ ⟨1,0⟩ ⟨168,-32⟩ 5))) .skip)
private theorem c_42 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (-294912) (-999424) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,1⟩ ⟨150,16⟩ 3) (.leaf ⟨1,0⟩ ⟨1,1⟩ ⟨152,-16⟩ 4)) (.splitY3 (.leaf ⟨1,0⟩ ⟨1,1⟩ ⟨182,6⟩ 4) (.leaf ⟨1,0⟩ ⟨1,1⟩ ⟨144,0⟩ 5))) (.splitX3 .skip (.leafQ3 3)))
private theorem c_43 : checkTwoVarTree false (-983040) (229376) (65536) (32768) (-294912) (-999424) (32768) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitY2 t_42 t_43
private theorem c_44 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (-294912) (-999424) (32768) (16384) t_44 = true := combine_splitY2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .splitY3 t_41 t_44
private theorem c_45 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (-294912) (-1015808) (32768) (32768) t_45 = true := combine_splitY3 (by decide) c_41 c_44
private def t_46 : TwoVarTree := .splitX3 t_40 t_45
private theorem c_46 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (-327680) (-1015808) (65536) (32768) t_46 = true := combine_splitX3 (by decide) c_40 c_45
private def t_47 : TwoVarTree := .skip
private theorem c_47 : checkTwoVarTree false (-851968) (196608) (65536) (65536) (-327680) (-1015808) (65536) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitX2 t_46 t_47
private theorem c_48 : checkTwoVarTree false (-917504) (196608) (131072) (65536) (-327680) (-1015808) (65536) (32768) t_48 = true := combine_splitX2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitY2 t_39 t_48
private theorem c_49 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (-327680) (-1015808) (65536) (32768) t_49 = true := combine_splitY2 (by decide) c_39 c_48
private def t_50 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨152,-16⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨130,0⟩ 6)) (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨1,31⟩ ⟨218,8⟩ 5) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨120,0⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨-1,10⟩ ⟨150,-20⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨108,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨1,3⟩ ⟨146,-26⟩ 6))))
private theorem c_50 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (-376832) (-966656) (16384) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨112,0⟩ 5) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨110,0⟩ 5) .skip)) (.leaf ⟨104,-12⟩ ⟨-1,-1⟩ ⟨-2,1⟩ 3))
private theorem c_51 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (-344064) (-966656) (16384) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitX3 t_50 t_51
private theorem c_52 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (-360448) (-966656) (32768) (16384) t_52 = true := combine_splitX3 (by decide) c_50 c_51
private def t_53 : TwoVarTree := .skip
private theorem c_53 : checkTwoVarTree false (-950272) (32768) (32768) (32768) (-360448) (-966656) (32768) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitX2 t_52 t_53
private theorem c_54 : checkTwoVarTree false (-983040) (32768) (65536) (32768) (-360448) (-966656) (32768) (16384) t_54 = true := combine_splitX2 (by decide) c_52 c_53
private def t_55 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨154,-32⟩ 4) (.splitY2 (.leaf ⟨114,-10⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 6) (.splitX2 (.leaf ⟨114,8⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨142,-44⟩ 4)))) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨130,-16⟩ 4) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,2⟩ ⟨130,-16⟩ 4) (.leaf ⟨1,0⟩ ⟨0,1⟩ ⟨118,0⟩ 4))) (.leaf ⟨124,12⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 3))) .skip)
private theorem c_55 : checkTwoVarTree false (-983040) (98304) (65536) (32768) (-360448) (-966656) (32768) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitY2 t_54 t_55
private theorem c_56 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (-360448) (-966656) (32768) (16384) t_56 = true := combine_splitY2 (by decide) c_54 c_55
private def t_57 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨110,2⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 4) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,-1⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨96,-36⟩ ⟨-1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨112,48⟩ ⟨0,-1⟩ ⟨-2,0⟩ 3)))
private theorem c_57 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (-360448) (-933888) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitY3 t_56 t_57
private theorem c_58 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (-360448) (-950272) (32768) (32768) t_58 = true := combine_splitY3 (by decide) c_56 c_57
private def t_59 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 7) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 7)) (.leaf ⟨120,-4⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 3)) (.leaf ⟨112,-20⟩ ⟨-1,-1⟩ ⟨-2,1⟩ 4)) .skip) (.splitX2 (.splitX3 (.leaf ⟨120,-6⟩ ⟨-1,-1⟩ ⟨-2,1⟩ 5) (.leaf ⟨92,48⟩ ⟨0,-1⟩ ⟨-2,0⟩ 3)) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,-1⟩ ⟨0,0⟩ 7)))) (.leaf ⟨108,-40⟩ ⟨-1,0⟩ ⟨0,2⟩ 6))
private theorem c_59 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (-294912) (-950272) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX3 t_58 t_59
private theorem c_60 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (-327680) (-950272) (65536) (32768) t_60 = true := combine_splitX3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .skip
private theorem c_61 : checkTwoVarTree false (-851968) (65536) (65536) (65536) (-327680) (-950272) (65536) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitX2 t_60 t_61
private theorem c_62 : checkTwoVarTree false (-917504) (65536) (131072) (65536) (-327680) (-950272) (65536) (32768) t_62 = true := combine_splitX2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨114,0⟩ 7) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨64,0⟩ 6) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨122,-16⟩ 5)) (.leaf ⟨96,-46⟩ ⟨-1,0⟩ ⟨0,0⟩ 3)))
private theorem c_63 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (-376832) (-966656) (16384) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨0,1⟩ ⟨-1,2⟩ ⟨206,58⟩ 6) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,4⟩ ⟨132,-16⟩ 3) (.leaf ⟨1,0⟩ ⟨0,2⟩ ⟨120,-4⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,1⟩ ⟨112,0⟩ 4))) (.leaf ⟨104,-32⟩ ⟨-1,0⟩ ⟨0,0⟩ 3))
private theorem c_64 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (-344064) (-966656) (16384) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX3 t_63 t_64
private theorem c_65 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (-360448) (-966656) (32768) (16384) t_65 = true := combine_splitX3 (by decide) c_63 c_64
private def t_66 : TwoVarTree := .skip
private theorem c_66 : checkTwoVarTree false (-950272) (163840) (32768) (32768) (-360448) (-966656) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitX2 t_65 t_66
private theorem c_67 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (-360448) (-966656) (32768) (16384) t_67 = true := combine_splitX2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨108,0⟩ 6) (.leaf ⟨106,-20⟩ ⟨-1,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitY2 (.leaf ⟨100,-46⟩ ⟨-1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨108,-32⟩ ⟨-1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨114,-6⟩ ⟨-1,0⟩ ⟨0,0⟩ 2))) (.splitX3 (.splitY3 .skip (.leaf ⟨128,-44⟩ ⟨-1,0⟩ ⟨0,0⟩ 3)) (.splitY3 .skip (.leaf ⟨116,-32⟩ ⟨-1,0⟩ ⟨-1,1⟩ 2))))
private theorem c_68 : checkTwoVarTree false (-983040) (229376) (65536) (32768) (-360448) (-966656) (32768) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitY2 t_67 t_68
private theorem c_69 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (-360448) (-966656) (32768) (16384) t_69 = true := combine_splitY2 (by decide) c_67 c_68
private def t_70 : TwoVarTree := (.splitY2 (.leaf ⟨110,-50⟩ ⟨-1,0⟩ ⟨0,2⟩ 4) (.leaf ⟨128,-20⟩ ⟨-1,0⟩ ⟨0,0⟩ 3))
private theorem c_70 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (-360448) (-933888) (32768) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitY3 t_69 t_70
private theorem c_71 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (-360448) (-950272) (32768) (32768) t_71 = true := combine_splitY3 (by decide) c_69 c_70
private def t_72 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨94,-58⟩ ⟨-1,0⟩ ⟨0,2⟩ 4) (.leaf ⟨108,-46⟩ ⟨-1,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨116,60⟩ ⟨0,-1⟩ ⟨-2,0⟩ 4) (.leaf ⟨126,64⟩ ⟨0,-1⟩ ⟨-2,2⟩ 4))) (.splitX2 (.splitX3 (.leaf ⟨108,-34⟩ ⟨-1,0⟩ ⟨0,2⟩ 4) (.leaf ⟨120,-16⟩ ⟨-1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨132,-24⟩ ⟨-1,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨106,2⟩ ⟨-1,0⟩ ⟨-1,1⟩ 2))
private theorem c_72 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (-294912) (-950272) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitX3 t_71 t_72
private theorem c_73 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (-327680) (-950272) (65536) (32768) t_73 = true := combine_splitX3 (by decide) c_71 c_72
private def t_74 : TwoVarTree := (.splitX3 .skip (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)))
private theorem c_74 : checkTwoVarTree false (-851968) (196608) (65536) (65536) (-327680) (-950272) (65536) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitX2 t_73 t_74
private theorem c_75 : checkTwoVarTree false (-917504) (196608) (131072) (65536) (-327680) (-950272) (65536) (32768) t_75 = true := combine_splitX2 (by decide) c_73 c_74
private def t_76 : TwoVarTree := .splitY2 t_62 t_75
private theorem c_76 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (-327680) (-950272) (65536) (32768) t_76 = true := combine_splitY2 (by decide) c_62 c_75
private def t_77 : TwoVarTree := .splitY3 t_49 t_76
private theorem c_77 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (-327680) (-983040) (65536) (65536) t_77 = true := combine_splitY3 (by decide) c_49 c_76
private def t_78 : TwoVarTree := .splitX3 t_34 t_77
private theorem c_78 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (-393216) (-983040) (131072) (65536) t_78 = true := combine_splitX3 (by decide) c_34 c_77
private def t_79 : TwoVarTree := .skip
private theorem c_79 : checkTwoVarTree false (-655360) (131072) (131072) (131072) (-393216) (-983040) (131072) (65536) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitX2 t_78 t_79
private theorem c_80 : checkTwoVarTree false (-786432) (131072) (262144) (131072) (-393216) (-983040) (131072) (65536) t_80 = true := combine_splitX2 (by decide) c_78 c_79
private def t_81 : TwoVarTree := .skip
private theorem c_81 : checkTwoVarTree false (-917504) (393216) (131072) (131072) (-458752) (-1015808) (65536) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitY3 .skip (.splitY2 (.splitX2 (.leaf ⟨108,-16⟩ ⟨-1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨128,-6⟩ ⟨-1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨124,-22⟩ ⟨-1,0⟩ ⟨0,0⟩ 3)))
private theorem c_82 : checkTwoVarTree false (-983040) (327680) (65536) (65536) (-491520) (-950272) (32768) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨108,-6⟩ ⟨-1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨108,-14⟩ ⟨-1,0⟩ ⟨-1,1⟩ 3)) (.leaf ⟨126,-6⟩ ⟨-1,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨112,-16⟩ ⟨-1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨110,-38⟩ ⟨-1,0⟩ ⟨-1,1⟩ 3)) (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 3)))
private theorem c_83 : checkTwoVarTree false (-983040) (327680) (65536) (65536) (-425984) (-950272) (32768) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitX3 t_82 t_83
private theorem c_84 : checkTwoVarTree false (-983040) (327680) (65536) (65536) (-458752) (-950272) (65536) (32768) t_84 = true := combine_splitX3 (by decide) c_82 c_83
private def t_85 : TwoVarTree := (.splitX3 .skip (.splitY3 .skip (.splitY2 .skip (.leaf ⟨170,-16⟩ ⟨-1,0⟩ ⟨-1,1⟩ 3))))
private theorem c_85 : checkTwoVarTree false (-851968) (327680) (65536) (65536) (-458752) (-950272) (65536) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitX2 t_84 t_85
private theorem c_86 : checkTwoVarTree false (-917504) (327680) (131072) (65536) (-458752) (-950272) (65536) (32768) t_86 = true := combine_splitX2 (by decide) c_84 c_85
private def t_87 : TwoVarTree := (.splitX2 (.leaf ⟨128,16⟩ ⟨-1,0⟩ ⟨0,0⟩ 5) (.splitX3 (.splitY3 .skip (.leaf ⟨176,18⟩ ⟨-1,0⟩ ⟨0,1⟩ 3)) (.leaf ⟨184,48⟩ ⟨-1,0⟩ ⟨0,0⟩ 4)))
private theorem c_87 : checkTwoVarTree false (-917504) (458752) (131072) (65536) (-458752) (-950272) (65536) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitY2 t_86 t_87
private theorem c_88 : checkTwoVarTree false (-917504) (393216) (131072) (131072) (-458752) (-950272) (65536) (32768) t_88 = true := combine_splitY2 (by decide) c_86 c_87
private def t_89 : TwoVarTree := .splitY3 t_81 t_88
private theorem c_89 : checkTwoVarTree false (-917504) (393216) (131072) (131072) (-458752) (-983040) (65536) (65536) t_89 = true := combine_splitY3 (by decide) c_81 c_88
private def t_90 : TwoVarTree := (.splitY3 .skip (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6)) (.splitX3 .skip (.leafQ3 4))) (.splitX2 (.leaf ⟨112,14⟩ ⟨-1,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨1,0⟩ ⟨1,1⟩ ⟨204,-16⟩ 5)))))
private theorem c_90 : checkTwoVarTree false (-983040) (327680) (65536) (65536) (-360448) (-1015808) (32768) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitY3 .skip (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨112,-30⟩ ⟨-1,0⟩ ⟨0,0⟩ 6) (.splitY3 (.leaf ⟨1,0⟩ ⟨1,1⟩ ⟨184,-4⟩ 4) (.leaf ⟨1,0⟩ ⟨1,1⟩ ⟨144,0⟩ 5))) (.splitX3 (.leafQ3 3) (.leafQ3 3))) (.splitX2 (.leaf ⟨120,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨130,-18⟩ ⟨-1,0⟩ ⟨-1,1⟩ 3))))
private theorem c_91 : checkTwoVarTree false (-983040) (327680) (65536) (65536) (-294912) (-1015808) (32768) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitX3 t_90 t_91
private theorem c_92 : checkTwoVarTree false (-983040) (327680) (65536) (65536) (-327680) (-1015808) (65536) (32768) t_92 = true := combine_splitX3 (by decide) c_90 c_91
private def t_93 : TwoVarTree := .skip
private theorem c_93 : checkTwoVarTree false (-851968) (327680) (65536) (65536) (-327680) (-1015808) (65536) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitX2 t_92 t_93
private theorem c_94 : checkTwoVarTree false (-917504) (327680) (131072) (65536) (-327680) (-1015808) (65536) (32768) t_94 = true := combine_splitX2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 .skip (.leaf ⟨128,18⟩ ⟨-1,0⟩ ⟨0,0⟩ 4)) (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 5))) (.splitX3 (.splitY3 .skip (.splitY2 .skip (.leaf ⟨184,48⟩ ⟨-1,0⟩ ⟨0,0⟩ 3))) (.splitY3 .skip (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.leaf ⟨178,70⟩ ⟨-1,0⟩ ⟨0,0⟩ 3)))))
private theorem c_95 : checkTwoVarTree false (-917504) (458752) (131072) (65536) (-327680) (-1015808) (65536) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitY2 t_94 t_95
private theorem c_96 : checkTwoVarTree false (-917504) (393216) (131072) (131072) (-327680) (-1015808) (65536) (32768) t_96 = true := combine_splitY2 (by decide) c_94 c_95
private def t_97 : TwoVarTree := (.splitY2 (.splitX3 (.splitY3 (.splitX2 (.leaf ⟨112,-4⟩ ⟨-1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨112,-20⟩ ⟨-1,0⟩ ⟨-1,1⟩ 3)) (.leaf ⟨120,-26⟩ ⟨-1,0⟩ ⟨-1,1⟩ 2)) (.leaf ⟨120,-22⟩ ⟨-1,0⟩ ⟨-1,1⟩ 3)) (.splitX2 (.leaf ⟨120,8⟩ ⟨-1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨144,12⟩ ⟨-1,0⟩ ⟨0,0⟩ 5)))
private theorem c_97 : checkTwoVarTree false (-983040) (327680) (65536) (65536) (-327680) (-950272) (65536) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitY2 (.splitX2 (.leaf ⟨156,4⟩ ⟨-1,0⟩ ⟨-1,1⟩ 2) .skip) (.splitX2 (.leaf ⟨160,32⟩ ⟨-1,0⟩ ⟨-1,1⟩ 2) .skip))) (.splitY3 (.splitY2 .skip (.leaf ⟨190,2⟩ ⟨-1,0⟩ ⟨-2,0⟩ 3)) (.leaf ⟨204,36⟩ ⟨-1,0⟩ ⟨-2,0⟩ 2)))
private theorem c_98 : checkTwoVarTree false (-851968) (327680) (65536) (65536) (-327680) (-950272) (65536) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitX2 t_97 t_98
private theorem c_99 : checkTwoVarTree false (-917504) (327680) (131072) (65536) (-327680) (-950272) (65536) (32768) t_99 = true := combine_splitX2 (by decide) c_97 c_98
private def t_100 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨134,14⟩ ⟨-1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX3 (.leaf ⟨184,52⟩ ⟨-1,0⟩ ⟨-1,1⟩ 4) (.leaf ⟨200,66⟩ ⟨-1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨192,50⟩ ⟨-1,0⟩ ⟨0,0⟩ 3)))
private theorem c_100 : checkTwoVarTree false (-917504) (458752) (131072) (65536) (-327680) (-950272) (65536) (32768) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitY2 t_99 t_100
private theorem c_101 : checkTwoVarTree false (-917504) (393216) (131072) (131072) (-327680) (-950272) (65536) (32768) t_101 = true := combine_splitY2 (by decide) c_99 c_100
private def t_102 : TwoVarTree := .splitY3 t_96 t_101
private theorem c_102 : checkTwoVarTree false (-917504) (393216) (131072) (131072) (-327680) (-983040) (65536) (65536) t_102 = true := combine_splitY3 (by decide) c_96 c_101
private def t_103 : TwoVarTree := .splitX3 t_89 t_102
private theorem c_103 : checkTwoVarTree false (-917504) (393216) (131072) (131072) (-393216) (-983040) (131072) (65536) t_103 = true := combine_splitX3 (by decide) c_89 c_102
private def t_104 : TwoVarTree := .skip
private theorem c_104 : checkTwoVarTree false (-655360) (393216) (131072) (131072) (-393216) (-983040) (131072) (65536) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitX2 t_103 t_104
private theorem c_105 : checkTwoVarTree false (-786432) (393216) (262144) (131072) (-393216) (-983040) (131072) (65536) t_105 = true := combine_splitX2 (by decide) c_103 c_104
private def t_106 : TwoVarTree := .splitY2 t_80 t_105
private theorem c_106 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (-393216) (-983040) (131072) (65536) t_106 = true := combine_splitY2 (by decide) c_80 c_105
private def t_107 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨8,32⟩ ⟨218,40⟩ 3) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨192,64⟩ 3) (.splitY2 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨182,56⟩ 4) (.leaf ⟨112,8⟩ ⟨-1,-1⟩ ⟨0,0⟩ 4))) .skip)) (.splitY2 (.leaf ⟨112,-8⟩ ⟨-1,-1⟩ ⟨0,0⟩ 5) (.leaf ⟨120,-8⟩ ⟨-1,-1⟩ ⟨0,0⟩ 3)))
private theorem c_107 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (-507904) (-901120) (16384) (16384) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨110,-4⟩ ⟨-1,-1⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨124,-8⟩ ⟨-1,-1⟩ ⟨0,0⟩ 3))) (.leaf ⟨118,6⟩ ⟨-1,-1⟩ ⟨-2,0⟩ 3)) (.leaf ⟨128,-4⟩ ⟨-1,-1⟩ ⟨0,0⟩ 3))
private theorem c_108 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (-475136) (-901120) (16384) (16384) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitX3 t_107 t_108
private theorem c_109 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (-491520) (-901120) (32768) (16384) t_109 = true := combine_splitX3 (by decide) c_107 c_108
private def t_110 : TwoVarTree := .skip
private theorem c_110 : checkTwoVarTree false (-950272) (32768) (32768) (32768) (-491520) (-901120) (32768) (16384) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := .splitX2 t_109 t_110
private theorem c_111 : checkTwoVarTree false (-983040) (32768) (65536) (32768) (-491520) (-901120) (32768) (16384) t_111 = true := combine_splitX2 (by decide) c_109 c_110
private def t_112 : TwoVarTree := (.splitX2 (.leaf ⟨126,-2⟩ ⟨-1,-1⟩ ⟨0,0⟩ 3) (.leaf ⟨98,28⟩ ⟨0,-1⟩ ⟨-2,0⟩ 3))
private theorem c_112 : checkTwoVarTree false (-983040) (32768) (65536) (32768) (-491520) (-868352) (32768) (16384) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := .splitY3 t_111 t_112
private theorem c_113 : checkTwoVarTree false (-983040) (32768) (65536) (32768) (-491520) (-884736) (32768) (32768) t_113 = true := combine_splitY3 (by decide) c_111 c_112
private def t_114 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨120,0⟩ ⟨-1,-1⟩ ⟨-2,0⟩ 4) (.leaf ⟨104,4⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 3)) (.leaf ⟨104,0⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 3)) (.leaf ⟨108,0⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 3)) (.leaf ⟨112,0⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 2)) (.splitY3 .skip (.leaf ⟨108,40⟩ ⟨0,-1⟩ ⟨-2,0⟩ 2)))
private theorem c_114 : checkTwoVarTree false (-983040) (98304) (65536) (32768) (-491520) (-884736) (32768) (32768) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := .splitY2 t_113 t_114
private theorem c_115 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (-491520) (-884736) (32768) (32768) t_115 = true := combine_splitY2 (by decide) c_113 c_114
private def t_116 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨110,0⟩ ⟨-1,-1⟩ ⟨-2,1⟩ 4) (.leaf ⟨106,34⟩ ⟨0,-1⟩ ⟨0,0⟩ 3)) (.leaf ⟨104,-40⟩ ⟨-1,0⟩ ⟨0,0⟩ 4))
private theorem c_116 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (-425984) (-884736) (32768) (32768) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := .splitX3 t_115 t_116
private theorem c_117 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (-458752) (-884736) (65536) (32768) t_117 = true := combine_splitX3 (by decide) c_115 c_116
private def t_118 : TwoVarTree := (.leaf ⟨112,-54⟩ ⟨-1,0⟩ ⟨0,0⟩ 3)
private theorem c_118 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (-458752) (-819200) (65536) (32768) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := .splitY3 t_117 t_118
private theorem c_119 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (-458752) (-851968) (65536) (65536) t_119 = true := combine_splitY3 (by decide) c_117 c_118
private def t_120 : TwoVarTree := (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))
private theorem c_120 : checkTwoVarTree false (-851968) (65536) (65536) (65536) (-458752) (-851968) (65536) (65536) t_120 = true := by decide +kernel
private def t_121 : TwoVarTree := .splitX2 t_119 t_120
private theorem c_121 : checkTwoVarTree false (-917504) (65536) (131072) (65536) (-458752) (-851968) (65536) (65536) t_121 = true := combine_splitX2 (by decide) c_119 c_120
private def t_122 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨110,18⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 3) (.leaf ⟨108,-28⟩ ⟨-1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨100,-44⟩ ⟨-1,0⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨112,-40⟩ ⟨-1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,-40⟩ ⟨-1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨112,-14⟩ ⟨-1,0⟩ ⟨0,1⟩ 2)))
private theorem c_122 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (-458752) (-851968) (65536) (65536) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := (.splitX2 (.leaf ⟨104,-38⟩ ⟨-1,0⟩ ⟨0,0⟩ 6) (.splitY3 (.leaf ⟨124,-44⟩ ⟨-1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨126,10⟩ ⟨-1,0⟩ ⟨0,1⟩ 2)))
private theorem c_123 : checkTwoVarTree false (-983040) (229376) (65536) (32768) (-458752) (-851968) (65536) (65536) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := .splitY2 t_122 t_123
private theorem c_124 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (-458752) (-851968) (65536) (65536) t_124 = true := combine_splitY2 (by decide) c_122 c_123
private def t_125 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 (.splitX2 (.leaf ⟨122,-26⟩ ⟨-1,0⟩ ⟨-1,1⟩ 2) .skip) (.splitY3 .skip (.leaf ⟨164,14⟩ ⟨-1,0⟩ ⟨0,2⟩ 2)))) (.leaf ⟨146,14⟩ ⟨-1,0⟩ ⟨-1,1⟩ 3))
private theorem c_125 : checkTwoVarTree false (-851968) (196608) (65536) (65536) (-458752) (-851968) (65536) (65536) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := .splitX2 t_124 t_125
private theorem c_126 : checkTwoVarTree false (-917504) (196608) (131072) (65536) (-458752) (-851968) (65536) (65536) t_126 = true := combine_splitX2 (by decide) c_124 c_125
private def t_127 : TwoVarTree := .splitY2 t_121 t_126
private theorem c_127 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (-458752) (-851968) (65536) (65536) t_127 = true := combine_splitY2 (by decide) c_121 c_126
private def t_128 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨120,-56⟩ ⟨-1,0⟩ ⟨0,0⟩ 4) (.splitY3 (.splitX3 (.leaf ⟨166,-58⟩ ⟨-1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨122,-16⟩ ⟨-1,0⟩ ⟨-1,2⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) (.splitX2 (.leaf ⟨128,6⟩ ⟨-1,0⟩ ⟨0,1⟩ 4) (.splitY3 (.leaf ⟨158,32⟩ ⟨-1,0⟩ ⟨-1,1⟩ 7) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))))
private theorem c_128 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (-327680) (-851968) (65536) (65536) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := .splitX3 t_127 t_128
private theorem c_129 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (-393216) (-851968) (131072) (65536) t_129 = true := combine_splitX3 (by decide) c_127 c_128
private def t_130 : TwoVarTree := .skip
private theorem c_130 : checkTwoVarTree false (-655360) (131072) (131072) (131072) (-393216) (-851968) (131072) (65536) t_130 = true := by decide +kernel
private def t_131 : TwoVarTree := .splitX2 t_129 t_130
private theorem c_131 : checkTwoVarTree false (-786432) (131072) (262144) (131072) (-393216) (-851968) (131072) (65536) t_131 = true := combine_splitX2 (by decide) c_129 c_130
private def t_132 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨112,6⟩ ⟨-1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,18⟩ ⟨-1,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨144,-8⟩ ⟨-1,0⟩ ⟨0,1⟩ 4) (.leaf ⟨178,44⟩ ⟨-1,0⟩ ⟨0,1⟩ 2)) (.splitY3 .skip (.leaf ⟨194,56⟩ ⟨-1,0⟩ ⟨-1,1⟩ 2))) (.splitX2 (.leaf ⟨160,-8⟩ ⟨-1,0⟩ ⟨0,1⟩ 3) (.leaf ⟨174,56⟩ ⟨-1,0⟩ ⟨-1,0⟩ 5))))
private theorem c_132 : checkTwoVarTree false (-917504) (327680) (131072) (65536) (-458752) (-851968) (65536) (65536) t_132 = true := by decide +kernel
private def t_133 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨192,54⟩ ⟨-1,0⟩ ⟨0,0⟩ 5))
private theorem c_133 : checkTwoVarTree false (-917504) (458752) (131072) (65536) (-458752) (-851968) (65536) (65536) t_133 = true := by decide +kernel
private def t_134 : TwoVarTree := .splitY2 t_132 t_133
private theorem c_134 : checkTwoVarTree false (-917504) (393216) (131072) (131072) (-458752) (-851968) (65536) (65536) t_134 = true := combine_splitY2 (by decide) c_132 c_133
private def t_135 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨154,22⟩ ⟨-1,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨202,76⟩ ⟨-1,0⟩ ⟨-1,1⟩ 2)) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3)))
private theorem c_135 : checkTwoVarTree false (-917504) (393216) (131072) (131072) (-327680) (-851968) (65536) (65536) t_135 = true := by decide +kernel
private def t_136 : TwoVarTree := .splitX3 t_134 t_135
private theorem c_136 : checkTwoVarTree false (-917504) (393216) (131072) (131072) (-393216) (-851968) (131072) (65536) t_136 = true := combine_splitX3 (by decide) c_134 c_135
private def t_137 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) .skip)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6)))
private theorem c_137 : checkTwoVarTree false (-655360) (393216) (131072) (131072) (-393216) (-851968) (131072) (65536) t_137 = true := by decide +kernel
private def t_138 : TwoVarTree := .splitX2 t_136 t_137
private theorem c_138 : checkTwoVarTree false (-786432) (393216) (262144) (131072) (-393216) (-851968) (131072) (65536) t_138 = true := combine_splitX2 (by decide) c_136 c_137
private def t_139 : TwoVarTree := .splitY2 t_131 t_138
private theorem c_139 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (-393216) (-851968) (131072) (65536) t_139 = true := combine_splitY2 (by decide) c_131 c_138
private def t_140 : TwoVarTree := .splitY3 t_106 t_139
private theorem c_140 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (-393216) (-917504) (131072) (131072) t_140 = true := combine_splitY3 (by decide) c_106 c_139

def s2_tree_1 : TwoVarTree := t_140
theorem s2_cert_1 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (-393216) (-917504) (131072) (131072) s2_tree_1 = true := c_140

end DualSmale
