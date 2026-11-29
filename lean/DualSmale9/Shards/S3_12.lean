import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨11,-13⟩ ⟨194,-16⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6)) .skip) (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨11,-11⟩ ⟨168,0⟩ 3) (.leaf ⟨1,0⟩ ⟨13,-15⟩ ⟨150,0⟩ 3))) (.splitX2 .skip (.leafQ3 5))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 7))) (.splitX3 .skip (.leafQ3 4)))
private theorem c_0 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (-491520) (933888) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6) .skip) (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨19,-22⟩ ⟨188,-8⟩ 5)) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨17,-29⟩ ⟨170,-32⟩ 6))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) (.splitX3 (.leafQ3 2) (.leafQ3 3)))
private theorem c_1 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (-491520) (933888) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY2 t_0 t_1
private theorem c_2 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-491520) (933888) (32768) (16384) t_2 = true := combine_splitY2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := .skip
private theorem c_3 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-491520) (966656) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY3 t_2 t_3
private theorem c_4 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-491520) (950272) (32768) (32768) t_4 = true := combine_splitY3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨12,-15⟩ ⟨142,0⟩ 3) (.leaf ⟨1,0⟩ ⟨11,-17⟩ ⟨144,0⟩ 3))) (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨19,-24⟩ ⟨190,16⟩ 3) (.leaf ⟨1,0⟩ ⟨16,-21⟩ ⟨172,8⟩ 3)))) (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨9,-14⟩ ⟨142,-16⟩ 3) (.leaf ⟨1,0⟩ ⟨10,-11⟩ ⟨160,0⟩ 3))) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5))))
private theorem c_5 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (-442368) (933888) (16384) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨9,-16⟩ ⟨152,0⟩ 4) (.leaf ⟨1,0⟩ ⟨11,-14⟩ ⟨148,2⟩ 4))) (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨13,-17⟩ ⟨150,0⟩ 3) (.leaf ⟨1,0⟩ ⟨13,-19⟩ ⟨158,0⟩ 3)))) (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨13,-14⟩ ⟨176,8⟩ 3) (.leaf ⟨1,0⟩ ⟨9,-12⟩ ⟨160,4⟩ 3))) (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨9,-11⟩ ⟨176,0⟩ 3) (.leaf ⟨1,0⟩ ⟨12,-21⟩ ⟨176,2⟩ 3)))))
private theorem c_6 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (-409600) (933888) (16384) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX3 t_5 t_6
private theorem c_7 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (-425984) (933888) (32768) (16384) t_7 = true := combine_splitX3 (by decide) c_5 c_6
private def t_8 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 5) (.leafQ3 4)) (.leafQ3 4))
private theorem c_8 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-442368) (933888) (16384) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨162,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨150,0⟩ 3)) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨10,-13⟩ ⟨188,0⟩ 3) (.leaf ⟨1,0⟩ ⟨9,-13⟩ ⟨150,-16⟩ 3)) (.leaf ⟨1,0⟩ ⟨8,-11⟩ ⟨196,0⟩ 6))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 8) (.leafQ3 5)))
private theorem c_9 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-409600) (933888) (16384) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX3 t_8 t_9
private theorem c_10 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-425984) (933888) (32768) (16384) t_10 = true := combine_splitX3 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitX2 t_7 t_10
private theorem c_11 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (-425984) (933888) (32768) (16384) t_11 = true := combine_splitX2 (by decide) c_7 c_10
private def t_12 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨21,-27⟩ ⟨194,8⟩ 3) (.leaf ⟨1,0⟩ ⟨19,-24⟩ ⟨170,0⟩ 3))) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨7,-28⟩ ⟨64,-16⟩ 7))) (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨15,-27⟩ ⟨192,-14⟩ 4)) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨19,-30⟩ ⟨208,-16⟩ 4))))
private theorem c_12 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (-442368) (933888) (16384) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨13,-17⟩ ⟨158,0⟩ 3) (.leaf ⟨1,0⟩ ⟨13,-17⟩ ⟨166,0⟩ 3))) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨27,-58⟩ ⟨128,12⟩ 5))) (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨15,-24⟩ ⟨192,-8⟩ 3) (.leaf ⟨1,0⟩ ⟨13,-19⟩ ⟨160,-16⟩ 3))) (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨20,-29⟩ ⟨202,-12⟩ 3) (.leaf ⟨1,0⟩ ⟨17,-26⟩ ⟨180,-16⟩ 3)))))
private theorem c_13 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (-409600) (933888) (16384) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX3 t_12 t_13
private theorem c_14 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (-425984) (933888) (32768) (16384) t_14 = true := combine_splitX3 (by decide) c_12 c_13
private def t_15 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 6) (.leaf ⟨1,0⟩ ⟨9,-14⟩ ⟨196,-16⟩ 8)) (.splitX2 (.leafQ3 4) (.leafQ3 2))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6)))
private theorem c_15 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (-425984) (933888) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX2 t_14 t_15
private theorem c_16 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (-425984) (933888) (32768) (16384) t_16 = true := combine_splitX2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitY2 t_11 t_16
private theorem c_17 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-425984) (933888) (32768) (16384) t_17 = true := combine_splitY2 (by decide) c_11 c_16
private def t_18 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨5,-6⟩ ⟨184,8⟩ 4)) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨14,-15⟩ ⟨194,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3))) (.splitX3 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3) .skip)))
private theorem c_18 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (-425984) (966656) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3) .skip) (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨13,-21⟩ ⟨194,-16⟩ 4)) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨18,-26⟩ ⟨216,-16⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3))) (.splitX3 (.leafQ3 3) (.leafQ3 5)))
private theorem c_19 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (-425984) (966656) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-425984) (966656) (32768) (16384) t_20 = true := combine_splitY2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitY3 t_17 t_20
private theorem c_21 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-425984) (950272) (32768) (32768) t_21 = true := combine_splitY3 (by decide) c_17 c_20
private def t_22 : TwoVarTree := .splitX3 t_4 t_21
private theorem c_22 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-458752) (950272) (65536) (32768) t_22 = true := combine_splitX3 (by decide) c_4 c_21
private def t_23 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 4) .skip)) .skip))
private theorem c_23 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (-458752) (950272) (65536) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (-458752) (950272) (65536) (32768) t_24 = true := combine_splitX2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.leafQ3 7) .skip)) (.splitX2 .skip (.splitY3 (.leafQ3 3) .skip)))
private theorem c_25 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-491520) (950272) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 4) (.splitY3 (.splitY2 (.leafQ3 7) (.leafQ3 5)) (.leafQ3 4)))) (.splitX2 .skip (.splitX3 (.leafQ3 3) (.splitY3 (.leafQ3 5) (.leafQ3 3)))))
private theorem c_26 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-425984) (933888) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 3) (.leafQ3 4))) (.splitX2 .skip (.splitX3 (.leafQ3 2) (.leafQ3 3))))
private theorem c_27 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-425984) (966656) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitY3 t_26 t_27
private theorem c_28 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-425984) (950272) (32768) (32768) t_28 = true := combine_splitY3 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitX3 t_25 t_28
private theorem c_29 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-458752) (950272) (65536) (32768) t_29 = true := combine_splitX3 (by decide) c_25 c_28
private def t_30 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 4) .skip) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.leafQ3 7)) (.splitY2 .skip (.leafQ3 3))))
private theorem c_30 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-458752) (950272) (65536) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitX2 t_29 t_30
private theorem c_31 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (-458752) (950272) (65536) (32768) t_31 = true := combine_splitX2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := .splitY2 t_24 t_31
private theorem c_32 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-458752) (950272) (65536) (32768) t_32 = true := combine_splitY2 (by decide) c_24 c_31
private def t_33 : TwoVarTree := .skip
private theorem c_33 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-458752) (1015808) (65536) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY3 t_32 t_33
private theorem c_34 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-458752) (983040) (65536) (65536) t_34 = true := combine_splitY3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨9,-13⟩ ⟨138,2⟩ 3) (.leaf ⟨1,0⟩ ⟨8,-11⟩ ⟨132,4⟩ 3))) (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨17,-19⟩ ⟨164,18⟩ 3) (.leaf ⟨1,0⟩ ⟨9,-17⟩ ⟨134,-4⟩ 3)))) (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨9,-12⟩ ⟨146,0⟩ 3) (.leaf ⟨1,0⟩ ⟨15,-13⟩ ⟨176,32⟩ 3))) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨17,-20⟩ ⟨184,32⟩ 5))))
private theorem c_35 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (-376832) (933888) (16384) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨0,-1⟩ ⟨16,-58⟩ ⟨218,-16⟩ 3)) (.splitX2 .skip (.leaf ⟨0,-1⟩ ⟨19,-55⟩ ⟨218,-44⟩ 3))) (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨8,-12⟩ ⟨148,2⟩ 3) (.leaf ⟨1,0⟩ ⟨6,-10⟩ ⟨156,4⟩ 3))) (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨8,-14⟩ ⟨150,0⟩ 3) (.leaf ⟨1,0⟩ ⟨10,-18⟩ ⟨166,0⟩ 3)))))
private theorem c_36 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (-344064) (933888) (16384) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX3 t_35 t_36
private theorem c_37 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (-360448) (933888) (32768) (16384) t_37 = true := combine_splitX3 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨152,8⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨136,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨9,-11⟩ ⟨160,0⟩ 3) (.leaf ⟨1,0⟩ ⟨9,-12⟩ ⟨154,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨5,-7⟩ ⟨194,16⟩ 5))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 8) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5)))
private theorem c_38 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-376832) (933888) (16384) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨162,16⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨148,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨6,-7⟩ ⟨184,16⟩ 8)) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨14,-17⟩ ⟨198,32⟩ 3) (.leaf ⟨1,0⟩ ⟨9,-12⟩ ⟨172,8⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5)))
private theorem c_39 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-344064) (933888) (16384) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitX3 t_38 t_39
private theorem c_40 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-360448) (933888) (32768) (16384) t_40 = true := combine_splitX3 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .splitX2 t_37 t_40
private theorem c_41 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (-360448) (933888) (32768) (16384) t_41 = true := combine_splitX2 (by decide) c_37 c_40
private def t_42 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨15,-21⟩ ⟨150,-6⟩ 3) (.leaf ⟨1,0⟩ ⟨13,-21⟩ ⟨138,-8⟩ 3))) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨33,-60⟩ ⟨128,12⟩ 6))) (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨18,-19⟩ ⟨184,16⟩ 3) (.leaf ⟨1,0⟩ ⟨15,-19⟩ ⟨160,0⟩ 3))) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨19,-24⟩ ⟨172,0⟩ 7))))
private theorem c_42 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (-376832) (933888) (16384) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨14,-23⟩ ⟨144,0⟩ 3) (.leaf ⟨1,0⟩ ⟨15,-23⟩ ⟨154,8⟩ 3))) (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨13,-23⟩ ⟨164,0⟩ 3) (.leaf ⟨1,0⟩ ⟨12,-21⟩ ⟨168,0⟩ 3)))) (.splitX2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨20,-30⟩ ⟨160,10⟩ 4) (.leaf ⟨1,0⟩ ⟨18,-25⟩ ⟨172,8⟩ 5))))
private theorem c_43 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (-344064) (933888) (16384) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitX3 t_42 t_43
private theorem c_44 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (-360448) (933888) (32768) (16384) t_44 = true := combine_splitX3 (by decide) c_42 c_43
private def t_45 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨9,-15⟩ ⟨152,-16⟩ 3) (.leaf ⟨1,0⟩ ⟨13,-17⟩ ⟨166,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨12,-13⟩ ⟨200,8⟩ 5)) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨13,-23⟩ ⟨174,-16⟩ 3) (.leaf ⟨1,0⟩ ⟨13,-19⟩ ⟨154,-16⟩ 3)) (.leaf ⟨1,0⟩ ⟨10,-19⟩ ⟨190,-16⟩ 4))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)))
private theorem c_45 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (-376832) (933888) (16384) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨16,-20⟩ ⟨196,24⟩ 3) (.leaf ⟨1,0⟩ ⟨9,-15⟩ ⟨168,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitX2 (.leaf ⟨1,0⟩ ⟨13,-23⟩ ⟨164,-4⟩ 5) (.leaf ⟨1,0⟩ ⟨9,-15⟩ ⟨172,-16⟩ 6))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5)))
private theorem c_46 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (-344064) (933888) (16384) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX3 t_45 t_46
private theorem c_47 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (-360448) (933888) (32768) (16384) t_47 = true := combine_splitX3 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .splitX2 t_44 t_47
private theorem c_48 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (-360448) (933888) (32768) (16384) t_48 = true := combine_splitX2 (by decide) c_44 c_47
private def t_49 : TwoVarTree := .splitY2 t_41 t_48
private theorem c_49 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-360448) (933888) (32768) (16384) t_49 = true := combine_splitY2 (by decide) c_41 c_48
private def t_50 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨9,-12⟩ ⟨176,16⟩ 6)) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5))) (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨9,-16⟩ ⟨192,0⟩ 5)))))
private theorem c_50 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (-360448) (966656) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3)))
private theorem c_51 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-360448) (966656) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitX2 t_50 t_51
private theorem c_52 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (-360448) (966656) (32768) (16384) t_52 = true := combine_splitX2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨20,-23⟩ ⟨196,8⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨11,-27⟩ ⟨174,-14⟩ 5))) (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨14,-21⟩ ⟨204,-8⟩ 6)))))
private theorem c_53 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (-360448) (966656) (32768) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leafQ3 4)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3)))
private theorem c_54 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (-360448) (966656) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitX2 t_53 t_54
private theorem c_55 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (-360448) (966656) (32768) (16384) t_55 = true := combine_splitX2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitY2 t_52 t_55
private theorem c_56 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-360448) (966656) (32768) (16384) t_56 = true := combine_splitY2 (by decide) c_52 c_55
private def t_57 : TwoVarTree := .splitY3 t_49 t_56
private theorem c_57 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-360448) (950272) (32768) (32768) t_57 = true := combine_splitY3 (by decide) c_49 c_56
private def t_58 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨0,-1⟩ ⟨21,-45⟩ ⟨190,-10⟩ 4)) (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨8,-12⟩ ⟨142,4⟩ 4) (.leaf ⟨1,0⟩ ⟨8,-13⟩ ⟨130,-2⟩ 4)))) (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨136,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨130,0⟩ 3))) (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨10,-12⟩ ⟨156,8⟩ 3) (.leaf ⟨1,0⟩ ⟨8,-16⟩ ⟨148,0⟩ 3)))))
private theorem c_58 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (-311296) (933888) (16384) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨5,-14⟩ ⟨128,0⟩ 3) (.leaf ⟨1,0⟩ ⟨5,-12⟩ ⟨132,4⟩ 3))) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨14,-24⟩ ⟨160,32⟩ 5))) (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨132,0⟩ 4))) (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨8,-14⟩ ⟨146,4⟩ 3) (.leaf ⟨1,0⟩ ⟨7,-12⟩ ⟨154,10⟩ 3)))))
private theorem c_59 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (-278528) (933888) (16384) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (-294912) (933888) (32768) (16384) t_60 = true := combine_splitX3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨4,-7⟩ ⟨144,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨132,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨7,-6⟩ ⟨184,46⟩ 4)) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨8,-10⟩ ⟨152,0⟩ 3) (.leaf ⟨1,0⟩ ⟨8,-12⟩ ⟨146,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5)))
private theorem c_61 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-311296) (933888) (16384) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨63,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨150,0⟩ 6)) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨132,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨132,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨150,0⟩ 6))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5)))
private theorem c_62 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-278528) (933888) (16384) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitX3 t_61 t_62
private theorem c_63 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-294912) (933888) (32768) (16384) t_63 = true := combine_splitX3 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitX2 t_60 t_63
private theorem c_64 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (-294912) (933888) (32768) (16384) t_64 = true := combine_splitX2 (by decide) c_60 c_63
private def t_65 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨27,-74⟩ ⟨128,8⟩ 7)) (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨12,-20⟩ ⟨160,-2⟩ 3) (.leaf ⟨1,0⟩ ⟨8,-12⟩ ⟨146,0⟩ 3)))) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨15,-87⟩ ⟨128,-26⟩ 3) (.leaf ⟨0,0⟩ ⟨25,-67⟩ ⟨124,10⟩ 5))))
private theorem c_65 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (-311296) (933888) (16384) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨11,-19⟩ ⟨130,2⟩ 6) (.leaf ⟨1,0⟩ ⟨8,-14⟩ ⟨138,0⟩ 6))) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨48,0⟩ ⟨23,64⟩ 3) (.leaf ⟨1,0⟩ ⟨12,-21⟩ ⟨142,-4⟩ 4))))
private theorem c_66 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (-278528) (933888) (16384) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitX3 t_65 t_66
private theorem c_67 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (-294912) (933888) (32768) (16384) t_67 = true := combine_splitX3 (by decide) c_65 c_66
private def t_68 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨10,-12⟩ ⟨160,0⟩ 3) (.leaf ⟨1,0⟩ ⟨8,-16⟩ ⟨156,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨13,-23⟩ ⟨176,-4⟩ 3) (.leaf ⟨1,0⟩ ⟨12,-17⟩ ⟨156,-4⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5)))
private theorem c_68 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (-311296) (933888) (16384) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨8,-14⟩ ⟨142,0⟩ 6) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨152,0⟩ 7)) (.splitX2 (.leaf ⟨1,0⟩ ⟨14,-17⟩ ⟨158,16⟩ 4) (.leaf ⟨1,0⟩ ⟨8,-13⟩ ⟨154,-10⟩ 5))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5)))
private theorem c_69 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (-278528) (933888) (16384) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitX3 t_68 t_69
private theorem c_70 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (-294912) (933888) (32768) (16384) t_70 = true := combine_splitX3 (by decide) c_68 c_69
private def t_71 : TwoVarTree := .splitX2 t_67 t_70
private theorem c_71 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (-294912) (933888) (32768) (16384) t_71 = true := combine_splitX2 (by decide) c_67 c_70
private def t_72 : TwoVarTree := .splitY2 t_64 t_71
private theorem c_72 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-294912) (933888) (32768) (16384) t_72 = true := combine_splitY2 (by decide) c_64 c_71
private def t_73 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨10,-12⟩ ⟨168,16⟩ 4))) (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨158,0⟩ 5)) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨8,-14⟩ ⟨178,4⟩ 4)))) (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨144,0⟩ 8)) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨8,-12⟩ ⟨152,0⟩ 5))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6))))
private theorem c_73 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (-294912) (966656) (32768) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3)))
private theorem c_74 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-294912) (966656) (32768) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitX2 t_73 t_74
private theorem c_75 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (-294912) (966656) (32768) (16384) t_75 = true := combine_splitX2 (by decide) c_73 c_74
private def t_76 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨8,-12⟩ ⟨156,-16⟩ 5)) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨10,-21⟩ ⟨174,-16⟩ 4)))) (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨8,-12⟩ ⟨152,0⟩ 4)) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨8,-18⟩ ⟨158,-4⟩ 4))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 8) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨8,-18⟩ ⟨162,-16⟩ 4)))))
private theorem c_76 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (-294912) (966656) (32768) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3)))
private theorem c_77 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (-294912) (966656) (32768) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX2 t_76 t_77
private theorem c_78 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (-294912) (966656) (32768) (16384) t_78 = true := combine_splitX2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitY2 t_75 t_78
private theorem c_79 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-294912) (966656) (32768) (16384) t_79 = true := combine_splitY2 (by decide) c_75 c_78
private def t_80 : TwoVarTree := .splitY3 t_72 t_79
private theorem c_80 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-294912) (950272) (32768) (32768) t_80 = true := combine_splitY3 (by decide) c_72 c_79
private def t_81 : TwoVarTree := .splitX3 t_57 t_80
private theorem c_81 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-327680) (950272) (65536) (32768) t_81 = true := combine_splitX3 (by decide) c_57 c_80
private def t_82 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 .skip (.leafQ3 4)) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 4)) .skip)) .skip)
private theorem c_82 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (-360448) (950272) (32768) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) .skip) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leafQ3 3)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) .skip))
private theorem c_83 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (-294912) (933888) (32768) (16384) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 4)) .skip))
private theorem c_84 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (-294912) (966656) (32768) (16384) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitY3 t_83 t_84
private theorem c_85 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (-294912) (950272) (32768) (32768) t_85 = true := combine_splitY3 (by decide) c_83 c_84
private def t_86 : TwoVarTree := .splitX3 t_82 t_85
private theorem c_86 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (-327680) (950272) (65536) (32768) t_86 = true := combine_splitX3 (by decide) c_82 c_85
private def t_87 : TwoVarTree := .splitX2 t_81 t_86
private theorem c_87 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (-327680) (950272) (65536) (32768) t_87 = true := combine_splitX2 (by decide) c_81 c_86
private def t_88 : TwoVarTree := .skip
private theorem c_88 : checkTwoVarTree true (-1015808) (425984) (32768) (32768) (-360448) (933888) (32768) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨21,-29⟩ ⟨194,-6⟩ 5) (.leaf ⟨1,0⟩ ⟨10,-22⟩ ⟨182,-32⟩ 5)) (.splitX2 (.leaf ⟨1,0⟩ ⟨22,-36⟩ ⟨192,-24⟩ 4) (.leaf ⟨1,0⟩ ⟨20,-26⟩ ⟨218,-20⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5))
private theorem c_89 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-376832) (933888) (16384) (16384) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨19,-26⟩ ⟨176,0⟩ 4) (.leaf ⟨1,0⟩ ⟨9,-19⟩ ⟨192,-16⟩ 5)) (.splitX2 (.leaf ⟨1,0⟩ ⟨21,-29⟩ ⟨164,-16⟩ 4) (.leaf ⟨1,0⟩ ⟨20,-25⟩ ⟨212,-12⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 7))
private theorem c_90 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-344064) (933888) (16384) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitX3 t_89 t_90
private theorem c_91 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-360448) (933888) (32768) (16384) t_91 = true := combine_splitX3 (by decide) c_89 c_90
private def t_92 : TwoVarTree := .splitX2 t_88 t_91
private theorem c_92 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (-360448) (933888) (32768) (16384) t_92 = true := combine_splitX2 (by decide) c_88 c_91
private def t_93 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨16,-38⟩ ⟨212,-56⟩ 4)) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨21,-35⟩ ⟨200,-72⟩ 4))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3))) (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨23,-33⟩ ⟨216,-26⟩ 3)) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨18,-43⟩ ⟨192,-56⟩ 3))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)))))
private theorem c_93 : checkTwoVarTree true (-983040) (491520) (65536) (32768) (-360448) (933888) (32768) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitY2 t_92 t_93
private theorem c_94 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-360448) (933888) (32768) (16384) t_94 = true := combine_splitY2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨13,-21⟩ ⟨218,-36⟩ 5)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3))))
private theorem c_95 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (-360448) (966656) (32768) (16384) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 5) (.leaf ⟨1,0⟩ ⟨20,-29⟩ ⟨218,-52⟩ 6)) (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨22,-31⟩ ⟨218,-16⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitY2 (.leaf ⟨1,0⟩ ⟨20,-25⟩ ⟨218,-14⟩ 4) (.leaf ⟨1,0⟩ ⟨18,-32⟩ ⟨218,-54⟩ 7)))))
private theorem c_96 : checkTwoVarTree true (-983040) (491520) (65536) (32768) (-360448) (966656) (32768) (16384) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitY2 t_95 t_96
private theorem c_97 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-360448) (966656) (32768) (16384) t_97 = true := combine_splitY2 (by decide) c_95 c_96
private def t_98 : TwoVarTree := .splitY3 t_94 t_97
private theorem c_98 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-360448) (950272) (32768) (32768) t_98 = true := combine_splitY3 (by decide) c_94 c_97
private def t_99 : TwoVarTree := .skip
private theorem c_99 : checkTwoVarTree true (-1015808) (425984) (32768) (32768) (-294912) (933888) (32768) (16384) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨37,-58⟩ ⟨128,26⟩ 6) (.leaf ⟨1,0⟩ ⟨14,-21⟩ ⟨196,0⟩ 4)) (.splitX2 (.leaf ⟨1,0⟩ ⟨18,-29⟩ ⟨160,-16⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5)))
private theorem c_100 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-311296) (933888) (16384) (16384) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨14,-25⟩ ⟨158,0⟩ 4) (.leaf ⟨1,0⟩ ⟨11,-19⟩ ⟨168,-8⟩ 4)) (.splitX2 (.leaf ⟨1,0⟩ ⟨17,-28⟩ ⟨156,-8⟩ 4) (.leaf ⟨1,0⟩ ⟨11,-23⟩ ⟨158,-24⟩ 4))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6)))
private theorem c_101 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-278528) (933888) (16384) (16384) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitX3 t_100 t_101
private theorem c_102 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-294912) (933888) (32768) (16384) t_102 = true := combine_splitX3 (by decide) c_100 c_101
private def t_103 : TwoVarTree := .splitX2 t_99 t_102
private theorem c_103 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (-294912) (933888) (32768) (16384) t_103 = true := combine_splitX2 (by decide) c_99 c_102
private def t_104 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨19,-33⟩ ⟨208,-28⟩ 4)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨96,-4⟩ ⟨108,159⟩ 3))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5))) (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨18,-29⟩ ⟨180,-16⟩ 4)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨96,-8⟩ ⟨93,155⟩ 3))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 8) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨19,-31⟩ ⟨192,-32⟩ 3))))))
private theorem c_104 : checkTwoVarTree true (-983040) (491520) (65536) (32768) (-294912) (933888) (32768) (16384) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitY2 t_103 t_104
private theorem c_105 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-294912) (933888) (32768) (16384) t_105 = true := combine_splitY2 (by decide) c_103 c_104
private def t_106 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3)))) (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3)))))
private theorem c_106 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-294912) (966656) (32768) (16384) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitY3 t_105 t_106
private theorem c_107 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-294912) (950272) (32768) (32768) t_107 = true := combine_splitY3 (by decide) c_105 c_106
private def t_108 : TwoVarTree := .splitX3 t_98 t_107
private theorem c_108 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-327680) (950272) (65536) (32768) t_108 = true := combine_splitX3 (by decide) c_98 c_107
private def t_109 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 4)) .skip) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 2))) (.splitY2 (.splitX2 (.leafQ3 7) .skip) (.splitX2 (.leafQ3 5) .skip)))
private theorem c_109 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-360448) (950272) (32768) (32768) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 5) (.leafQ3 3)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leafQ3 5))) (.leafQ3 5))
private theorem c_110 : checkTwoVarTree true (-851968) (425984) (65536) (32768) (-294912) (933888) (32768) (16384) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 5) (.leafQ3 3)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3))) (.leafQ3 5))
private theorem c_111 : checkTwoVarTree true (-851968) (491520) (65536) (32768) (-294912) (933888) (32768) (16384) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := .splitY2 t_110 t_111
private theorem c_112 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-294912) (933888) (32768) (16384) t_112 = true := combine_splitY2 (by decide) c_110 c_111
private def t_113 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 4)) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 5)) (.leafQ3 3)))
private theorem c_113 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-294912) (966656) (32768) (16384) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := .splitY3 t_112 t_113
private theorem c_114 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-294912) (950272) (32768) (32768) t_114 = true := combine_splitY3 (by decide) c_112 c_113
private def t_115 : TwoVarTree := .splitX3 t_109 t_114
private theorem c_115 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-327680) (950272) (65536) (32768) t_115 = true := combine_splitX3 (by decide) c_109 c_114
private def t_116 : TwoVarTree := .splitX2 t_108 t_115
private theorem c_116 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (-327680) (950272) (65536) (32768) t_116 = true := combine_splitX2 (by decide) c_108 c_115
private def t_117 : TwoVarTree := .splitY2 t_87 t_116
private theorem c_117 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-327680) (950272) (65536) (32768) t_117 = true := combine_splitY2 (by decide) c_87 c_116
private def t_118 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3) .skip)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨218,-90⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3)))) .skip)
private theorem c_118 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-360448) (1015808) (32768) (32768) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨3,-7⟩ ⟨208,-32⟩ 4)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨198,-56⟩ 4))))
private theorem c_119 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (-294912) (999424) (32768) (16384) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨4,-8⟩ ⟨178,-48⟩ 6)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3))) (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨218,-84⟩ 3)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨196,-72⟩ 4))))
private theorem c_120 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (-294912) (999424) (32768) (16384) t_120 = true := by decide +kernel
private def t_121 : TwoVarTree := .splitY2 t_119 t_120
private theorem c_121 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-294912) (999424) (32768) (16384) t_121 = true := combine_splitY2 (by decide) c_119 c_120
private def t_122 : TwoVarTree := .skip
private theorem c_122 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-294912) (1032192) (32768) (16384) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := .splitY3 t_121 t_122
private theorem c_123 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-294912) (1015808) (32768) (32768) t_123 = true := combine_splitY3 (by decide) c_121 c_122
private def t_124 : TwoVarTree := .splitX3 t_118 t_123
private theorem c_124 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-327680) (1015808) (65536) (32768) t_124 = true := combine_splitX3 (by decide) c_118 c_123
private def t_125 : TwoVarTree := .skip
private theorem c_125 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (-327680) (1015808) (65536) (32768) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := .splitX2 t_124 t_125
private theorem c_126 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (-327680) (1015808) (65536) (32768) t_126 = true := combine_splitX2 (by decide) c_124 c_125
private def t_127 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨2,-5⟩ ⟨218,-90⟩ 4) (.splitY3 (.leafQ3 4) .skip))) (.splitX2 .skip (.splitX3 (.leafQ3 3) (.splitY3 (.leaf ⟨1,0⟩ ⟨20,-25⟩ ⟨218,-30⟩ 4) .skip)))) .skip)
private theorem c_127 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-360448) (1015808) (32768) (32768) t_127 = true := by decide +kernel
private def t_128 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨12,-17⟩ ⟨218,-14⟩ 6) (.leaf ⟨1,0⟩ ⟨5,-11⟩ ⟨218,-66⟩ 3)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨1,0⟩ ⟨5,-11⟩ ⟨218,-50⟩ 4)))) (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leafQ3 5)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨1,0⟩ ⟨11,-21⟩ ⟨218,-64⟩ 4))))) .skip)
private theorem c_128 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-294912) (1015808) (32768) (32768) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := .splitX3 t_127 t_128
private theorem c_129 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-327680) (1015808) (65536) (32768) t_129 = true := combine_splitX3 (by decide) c_127 c_128
private def t_130 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 5)) .skip) (.splitY3 (.splitY2 (.splitX2 (.splitX3 .skip (.leafQ3 3)) .skip) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) .skip)) .skip))
private theorem c_130 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-327680) (1015808) (65536) (32768) t_130 = true := by decide +kernel
private def t_131 : TwoVarTree := .splitX2 t_129 t_130
private theorem c_131 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (-327680) (1015808) (65536) (32768) t_131 = true := combine_splitX2 (by decide) c_129 c_130
private def t_132 : TwoVarTree := .splitY2 t_126 t_131
private theorem c_132 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-327680) (1015808) (65536) (32768) t_132 = true := combine_splitY2 (by decide) c_126 c_131
private def t_133 : TwoVarTree := .splitY3 t_117 t_132
private theorem c_133 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-327680) (983040) (65536) (65536) t_133 = true := combine_splitY3 (by decide) c_117 c_132
private def t_134 : TwoVarTree := .splitX3 t_34 t_133
private theorem c_134 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-393216) (983040) (131072) (65536) t_134 = true := combine_splitX3 (by decide) c_34 c_133
private def t_135 : TwoVarTree := .skip
private theorem c_135 : checkTwoVarTree true (-655360) (393216) (131072) (131072) (-393216) (983040) (131072) (65536) t_135 = true := by decide +kernel
private def t_136 : TwoVarTree := .splitX2 t_134 t_135
private theorem c_136 : checkTwoVarTree true (-786432) (393216) (262144) (131072) (-393216) (983040) (131072) (65536) t_136 = true := combine_splitX2 (by decide) c_134 c_135

def s3_tree_12 : TwoVarTree := t_136
theorem s3_cert_12 : checkTwoVarTree true (-786432) (393216) (262144) (131072) (-393216) (983040) (131072) (65536) s3_tree_12 = true := c_136

end DualSmale
