import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨190,-16⟩ ⟨9,-11⟩ 3)) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) .skip) (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨168,0⟩ ⟨11,-11⟩ 3) (.leaf ⟨1,0⟩ ⟨144,0⟩ ⟨9,-11⟩ 3))) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨166,-16⟩ ⟨15,-19⟩ 3) (.leaf ⟨1,0⟩ ⟨162,0⟩ ⟨17,-17⟩ 3)))) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 7)))
private theorem c_0 : checkTwoVarTree true (-491520) (933888) (32768) (16384) (-1015808) (294912) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_1 : checkTwoVarTree true (-491520) (933888) (32768) (16384) (-950272) (294912) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitX3 t_0 t_1
private theorem c_2 : checkTwoVarTree true (-491520) (933888) (32768) (16384) (-983040) (294912) (65536) (32768) t_2 = true := combine_splitX3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := .skip
private theorem c_3 : checkTwoVarTree true (-491520) (966656) (32768) (16384) (-983040) (294912) (65536) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (-491520) (950272) (32768) (32768) (-983040) (294912) (65536) (32768) t_4 = true := combine_splitY2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨142,-14⟩ ⟨21,-39⟩ 8) .skip) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨23,-39⟩ 7)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨188,-8⟩ ⟨19,-22⟩ 5)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨170,-30⟩ ⟨19,-29⟩ 5))) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) .skip) (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip) (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) .skip))
private theorem c_5 : checkTwoVarTree true (-491520) (950272) (32768) (32768) (-983040) (360448) (65536) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY3 t_4 t_5
private theorem c_6 : checkTwoVarTree true (-491520) (950272) (32768) (32768) (-983040) (327680) (65536) (65536) t_6 = true := combine_splitY3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨10,-15⟩ 5) (.splitY2 (.leaf ⟨1,0⟩ ⟨120,8⟩ ⟨11,-16⟩ 4) (.leaf ⟨1,0⟩ ⟨168,24⟩ ⟨14,-21⟩ 3)))) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨178,24⟩ ⟨19,-22⟩ 3) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨11,-22⟩ 8)))) (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨140,-16⟩ ⟨9,-14⟩ 3) (.leaf ⟨1,0⟩ ⟨170,0⟩ ⟨10,-15⟩ 3))) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5))))
private theorem c_7 : checkTwoVarTree true (-442368) (933888) (16384) (16384) (-1015808) (294912) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨118,18⟩ ⟨12,-13⟩ 6) (.leaf ⟨1,0⟩ ⟨146,14⟩ ⟨11,-21⟩ 3)) (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨146,16⟩ ⟨12,-11⟩ 3)) .skip)))) (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨130,2⟩ ⟨10,-22⟩ 3)) .skip)))
private theorem c_8 : checkTwoVarTree true (-409600) (925696) (16384) (8192) (-1015808) (294912) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨184,30⟩ ⟨15,-16⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨136,4⟩ ⟨10,-14⟩ 4) (.leaf ⟨1,0⟩ ⟨144,0⟩ ⟨9,-12⟩ 3)))) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨170,4⟩ ⟨13,-17⟩ 4) (.splitY2 (.leaf ⟨1,0⟩ ⟨140,0⟩ ⟨3,-12⟩ 8) (.leaf ⟨1,0⟩ ⟨162,8⟩ ⟨13,-15⟩ 3)))))
private theorem c_9 : checkTwoVarTree true (-409600) (942080) (16384) (8192) (-1015808) (294912) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (-409600) (933888) (16384) (16384) (-1015808) (294912) (32768) (32768) t_10 = true := combine_splitY2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitX2 t_7 t_10
private theorem c_11 : checkTwoVarTree true (-425984) (933888) (32768) (16384) (-1015808) (294912) (32768) (32768) t_11 = true := combine_splitX2 (by decide) c_7 c_10
private def t_12 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 7)) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_12 : checkTwoVarTree true (-442368) (933888) (16384) (16384) (-950272) (294912) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨162,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨140,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨200,-48⟩ ⟨6,-11⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨166,0⟩ ⟨10,-15⟩ 4) (.splitY2 (.leaf ⟨1,0⟩ ⟨140,0⟩ ⟨3,-12⟩ 7) (.leaf ⟨1,0⟩ ⟨154,0⟩ ⟨9,-11⟩ 3))) (.leaf ⟨1,0⟩ ⟨192,-40⟩ ⟨7,-11⟩ 3))) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_13 : checkTwoVarTree true (-409600) (933888) (16384) (16384) (-950272) (294912) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (-425984) (933888) (32768) (16384) (-950272) (294912) (32768) (32768) t_14 = true := combine_splitX2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitX3 t_11 t_14
private theorem c_15 : checkTwoVarTree true (-425984) (933888) (32768) (16384) (-983040) (294912) (65536) (32768) t_15 = true := combine_splitX3 (by decide) c_11 c_14
private def t_16 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨186,18⟩ ⟨23,-26⟩ 3) .skip)) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨194,-8⟩ ⟨17,-23⟩ 4)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨208,-16⟩ ⟨19,-30⟩ 4)))) (.splitY3 (.splitY2 .skip (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨176,0⟩ ⟨15,-21⟩ 3) .skip))) .skip))
private theorem c_16 : checkTwoVarTree true (-425984) (933888) (32768) (16384) (-1015808) (360448) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨154,-16⟩ ⟨11,-17⟩ 3) (.leaf ⟨1,0⟩ ⟨166,4⟩ ⟨13,-15⟩ 4)) (.leaf ⟨1,0⟩ ⟨218,-66⟩ ⟨6,-11⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨174,-16⟩ ⟨15,-20⟩ 3) (.leaf ⟨1,0⟩ ⟨174,0⟩ ⟨17,-20⟩ 4)) (.leaf ⟨1,0⟩ ⟨218,-60⟩ ⟨10,-18⟩ 3))) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_17 : checkTwoVarTree true (-442368) (933888) (16384) (16384) (-950272) (360448) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨180,20⟩ ⟨16,-20⟩ 5) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨164,16⟩ ⟨12,-20⟩ 3) (.leaf ⟨1,0⟩ ⟨126,0⟩ ⟨9,-22⟩ 4)) (.leaf ⟨1,0⟩ ⟨174,16⟩ ⟨13,-21⟩ 3))) (.leaf ⟨1,0⟩ ⟨208,-28⟩ ⟨10,-15⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨176,16⟩ ⟨18,-19⟩ 5) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨182,16⟩ ⟨15,-19⟩ 3))) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_18 : checkTwoVarTree true (-409600) (925696) (16384) (8192) (-950272) (360448) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨1,0⟩ ⟨218,-64⟩ ⟨5,-11⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨1,0⟩ ⟨216,-54⟩ ⟨8,-13⟩ 3)))
private theorem c_19 : checkTwoVarTree true (-409600) (942080) (16384) (8192) (-950272) (360448) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (-409600) (933888) (16384) (16384) (-950272) (360448) (32768) (32768) t_20 = true := combine_splitY2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitX2 t_17 t_20
private theorem c_21 : checkTwoVarTree true (-425984) (933888) (32768) (16384) (-950272) (360448) (32768) (32768) t_21 = true := combine_splitX2 (by decide) c_17 c_20
private def t_22 : TwoVarTree := .splitX3 t_16 t_21
private theorem c_22 : checkTwoVarTree true (-425984) (933888) (32768) (16384) (-983040) (360448) (65536) (32768) t_22 = true := combine_splitX3 (by decide) c_16 c_21
private def t_23 : TwoVarTree := .splitY3 t_15 t_22
private theorem c_23 : checkTwoVarTree true (-425984) (933888) (32768) (16384) (-983040) (327680) (65536) (65536) t_23 = true := combine_splitY3 (by decide) c_15 c_22
private def t_24 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨196,16⟩ ⟨3,-6⟩ 4)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨194,0⟩ ⟨14,-15⟩ 4))) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_24 : checkTwoVarTree true (-425984) (966656) (32768) (16384) (-983040) (294912) (65536) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨194,-16⟩ ⟨13,-21⟩ 4)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨204,-20⟩ ⟨18,-22⟩ 4))) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨218,-50⟩ ⟨6,-11⟩ 3))))
private theorem c_25 : checkTwoVarTree true (-425984) (966656) (32768) (16384) (-983040) (360448) (65536) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (-425984) (966656) (32768) (16384) (-983040) (327680) (65536) (65536) t_26 = true := combine_splitY3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitY2 t_23 t_26
private theorem c_27 : checkTwoVarTree true (-425984) (950272) (32768) (32768) (-983040) (327680) (65536) (65536) t_27 = true := combine_splitY2 (by decide) c_23 c_26
private def t_28 : TwoVarTree := .splitX2 t_6 t_27
private theorem c_28 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (-983040) (327680) (65536) (65536) t_28 = true := combine_splitX2 (by decide) c_6 c_27
private def t_29 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 7)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))) .skip)
private theorem c_29 : checkTwoVarTree true (-491520) (950272) (32768) (32768) (-851968) (327680) (65536) (65536) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨92,-56⟩ ⟨1,-7⟩ 4) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))))
private theorem c_30 : checkTwoVarTree true (-425984) (950272) (32768) (32768) (-851968) (327680) (65536) (65536) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitX2 t_29 t_30
private theorem c_31 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (-851968) (327680) (65536) (65536) t_31 = true := combine_splitX2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := .splitX3 t_28 t_31
private theorem c_32 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (-917504) (327680) (131072) (65536) t_32 = true := combine_splitX3 (by decide) c_28 c_31
private def t_33 : TwoVarTree := (.splitX3 .skip (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨76,8⟩ ⟨9,-9⟩ 4) .skip) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨42,0⟩ ⟨4,-5⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨104,0⟩ ⟨17,-19⟩ 4) (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨9,-9⟩ 4)))) .skip))
private theorem c_33 : checkTwoVarTree true (-491520) (950272) (32768) (32768) (-983040) (425984) (65536) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitX3 .skip (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨42,-2⟩ ⟨5,-4⟩ 4) (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨54,4⟩ ⟨9,-9⟩ 4) (.leaf ⟨0,0⟩ ⟨140,0⟩ ⟨18,-19⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨110,6⟩ ⟨19,-17⟩ 3) (.leaf ⟨0,0⟩ ⟨140,0⟩ ⟨19,-18⟩ 2)))) .skip))
private theorem c_34 : checkTwoVarTree true (-491520) (950272) (32768) (32768) (-983040) (491520) (65536) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitY3 t_33 t_34
private theorem c_35 : checkTwoVarTree true (-491520) (950272) (32768) (32768) (-983040) (458752) (65536) (65536) t_35 = true := combine_splitY3 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .skip
private theorem c_36 : checkTwoVarTree true (-425984) (933888) (32768) (16384) (-1015808) (425984) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨202,-22⟩ ⟨20,-29⟩ 3) (.leaf ⟨1,0⟩ ⟨200,0⟩ ⟨23,-26⟩ 3)) (.leaf ⟨1,0⟩ ⟨212,-44⟩ ⟨10,-18⟩ 5)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨218,-16⟩ ⟨21,-24⟩ 3))) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_37 : checkTwoVarTree true (-442368) (933888) (16384) (16384) (-950272) (425984) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨204,-20⟩ ⟨14,-18⟩ 3) (.leaf ⟨1,0⟩ ⟨190,-16⟩ ⟨10,-18⟩ 8))) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨206,-16⟩ ⟨18,-22⟩ 4) (.leaf ⟨1,0⟩ ⟨218,8⟩ ⟨21,-22⟩ 6)))) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨216,-48⟩ ⟨11,-18⟩ 4)) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6)))
private theorem c_38 : checkTwoVarTree true (-409600) (933888) (16384) (16384) (-950272) (425984) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitX2 t_37 t_38
private theorem c_39 : checkTwoVarTree true (-425984) (933888) (32768) (16384) (-950272) (425984) (32768) (32768) t_39 = true := combine_splitX2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitX3 t_36 t_39
private theorem c_40 : checkTwoVarTree true (-425984) (933888) (32768) (16384) (-983040) (425984) (65536) (32768) t_40 = true := combine_splitX3 (by decide) c_36 c_39
private def t_41 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨218,-50⟩ ⟨21,-31⟩ 4)) .skip) (.splitY3 (.leaf ⟨0,0⟩ ⟨96,4⟩ ⟨16,-19⟩ 7) (.leaf ⟨0,0⟩ ⟨94,2⟩ ⟨17,-18⟩ 4))) (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨208,-32⟩ ⟨20,-28⟩ 3) .skip)) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨218,-34⟩ ⟨20,-28⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨218,-62⟩ ⟨21,-37⟩ 3))))))
private theorem c_41 : checkTwoVarTree true (-425984) (933888) (32768) (16384) (-983040) (491520) (65536) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY3 t_40 t_41
private theorem c_42 : checkTwoVarTree true (-425984) (933888) (32768) (16384) (-983040) (458752) (65536) (65536) t_42 = true := combine_splitY3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip) (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))) (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨63,0⟩ ⟨8,-10⟩ 4) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨76,0⟩ ⟨9,-10⟩ 6)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨136,4⟩ ⟨18,-19⟩ 4))))))
private theorem c_43 : checkTwoVarTree true (-425984) (966656) (32768) (16384) (-983040) (458752) (65536) (65536) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitY2 t_42 t_43
private theorem c_44 : checkTwoVarTree true (-425984) (950272) (32768) (32768) (-983040) (458752) (65536) (65536) t_44 = true := combine_splitY2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .splitX2 t_35 t_44
private theorem c_45 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (-983040) (458752) (65536) (65536) t_45 = true := combine_splitX2 (by decide) c_35 c_44
private def t_46 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨184,-56⟩ ⟨3,-6⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨192,-40⟩ ⟨3,-2⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨158,0⟩ ⟨10,-9⟩ 4) (.leaf ⟨0,0⟩ ⟨136,-24⟩ ⟨5,-5⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)))) .skip)
private theorem c_46 : checkTwoVarTree true (-491520) (950272) (32768) (32768) (-851968) (458752) (65536) (65536) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨152,-56⟩ ⟨3,-14⟩ 3)) (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))
private theorem c_47 : checkTwoVarTree true (-425984) (933888) (32768) (16384) (-851968) (425984) (65536) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨68,8⟩ ⟨9,-9⟩ 3) (.leaf ⟨0,0⟩ ⟨158,0⟩ ⟨9,-9⟩ 2))) (.splitY3 (.leaf ⟨0,0⟩ ⟨140,16⟩ ⟨9,-10⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨9,-9⟩ 3)))
private theorem c_48 : checkTwoVarTree true (-442368) (933888) (16384) (16384) (-884736) (491520) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨138,0⟩ ⟨10,-9⟩ 2)) (.splitX3 (.leaf ⟨1,0⟩ ⟨218,-20⟩ ⟨21,-23⟩ 4) (.leaf ⟨0,0⟩ ⟨48,2⟩ ⟨4,-5⟩ 3))) (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨58,9⟩ ⟨8,-8⟩ 4) (.leaf ⟨0,0⟩ ⟨138,16⟩ ⟨10,-9⟩ 2))))
private theorem c_49 : checkTwoVarTree true (-409600) (933888) (16384) (16384) (-884736) (491520) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitX2 t_48 t_49
private theorem c_50 : checkTwoVarTree true (-425984) (933888) (32768) (16384) (-884736) (491520) (32768) (32768) t_50 = true := combine_splitX2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨136,-44⟩ ⟨3,-3⟩ 3))
private theorem c_51 : checkTwoVarTree true (-425984) (933888) (32768) (16384) (-819200) (491520) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitX3 t_50 t_51
private theorem c_52 : checkTwoVarTree true (-425984) (933888) (32768) (16384) (-851968) (491520) (65536) (32768) t_52 = true := combine_splitX3 (by decide) c_50 c_51
private def t_53 : TwoVarTree := .splitY3 t_47 t_52
private theorem c_53 : checkTwoVarTree true (-425984) (933888) (32768) (16384) (-851968) (458752) (65536) (65536) t_53 = true := combine_splitY3 (by decide) c_47 c_52
private def t_54 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨3,-14⟩ 3) (.leaf ⟨0,0⟩ ⟨86,-48⟩ ⟨1,-7⟩ 6)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)))
private theorem c_54 : checkTwoVarTree true (-425984) (966656) (32768) (16384) (-851968) (425984) (65536) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨176,-40⟩ ⟨6,-7⟩ 4) (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨134,-44⟩ ⟨3,-13⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))
private theorem c_55 : checkTwoVarTree true (-425984) (966656) (32768) (16384) (-851968) (491520) (65536) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitY3 t_54 t_55
private theorem c_56 : checkTwoVarTree true (-425984) (966656) (32768) (16384) (-851968) (458752) (65536) (65536) t_56 = true := combine_splitY3 (by decide) c_54 c_55
private def t_57 : TwoVarTree := .splitY2 t_53 t_56
private theorem c_57 : checkTwoVarTree true (-425984) (950272) (32768) (32768) (-851968) (458752) (65536) (65536) t_57 = true := combine_splitY2 (by decide) c_53 c_56
private def t_58 : TwoVarTree := .splitX2 t_46 t_57
private theorem c_58 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (-851968) (458752) (65536) (65536) t_58 = true := combine_splitX2 (by decide) c_46 c_57
private def t_59 : TwoVarTree := .splitX3 t_45 t_58
private theorem c_59 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (-917504) (458752) (131072) (65536) t_59 = true := combine_splitX3 (by decide) c_45 c_58
private def t_60 : TwoVarTree := .splitY3 t_32 t_59
private theorem c_60 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (-917504) (393216) (131072) (131072) t_60 = true := combine_splitY3 (by decide) c_32 c_59
private def t_61 : TwoVarTree := .skip
private theorem c_61 : checkTwoVarTree true (-458752) (1015808) (65536) (32768) (-917504) (393216) (131072) (131072) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitY2 t_60 t_61
private theorem c_62 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (-917504) (393216) (131072) (131072) t_62 = true := combine_splitY2 (by decide) c_60 c_61

def s3_tree_73 : TwoVarTree := t_62
theorem s3_cert_73 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (-917504) (393216) (131072) (131072) s3_tree_73 = true := c_62

end DualSmale
