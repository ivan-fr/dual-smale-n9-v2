import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨168,54⟩ ⟨16,-19⟩ 4) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨158,28⟩ ⟨10,-23⟩ 3)))) (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨136,0⟩ ⟨10,-15⟩ 3)) .skip)))) .skip)
private theorem c_0 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-1015808) (294912) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨132,0⟩ ⟨8,-11⟩ 6) (.leaf ⟨0,-1⟩ ⟨218,-18⟩ ⟨15,-34⟩ 3)) (.leaf ⟨1,0⟩ ⟨192,-16⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨136,12⟩ ⟨11,-13⟩ 6) (.leaf ⟨1,0⟩ ⟨154,16⟩ ⟨11,-15⟩ 3)) (.leaf ⟨0,-1⟩ ⟨218,-26⟩ ⟨17,-34⟩ 8)) (.leaf ⟨1,0⟩ ⟨214,12⟩ ⟨11,-10⟩ 4)))
private theorem c_1 : checkTwoVarTree true (-376832) (925696) (16384) (8192) (-950272) (294912) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨160,0⟩ ⟨9,-11⟩ 3) (.leaf ⟨1,0⟩ ⟨144,0⟩ ⟨9,-11⟩ 4)) (.leaf ⟨1,0⟩ ⟨200,-48⟩ ⟨0,0⟩ 3)))
private theorem c_2 : checkTwoVarTree true (-376832) (942080) (16384) (8192) (-950272) (294912) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-376832) (933888) (16384) (16384) (-950272) (294912) (32768) (32768) t_3 = true := combine_splitY2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨120,16⟩ ⟨6,-7⟩ 3) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨130,2⟩ ⟨6,-12⟩ 3))) (.leaf ⟨1,0⟩ ⟨118,0⟩ ⟨5,-12⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨116,18⟩ ⟨6,-8⟩ 4) .skip) (.leaf ⟨1,0⟩ ⟨114,8⟩ ⟨6,-8⟩ 4))) (.leaf ⟨1,0⟩ ⟨188,8⟩ ⟨6,-7⟩ 4))
private theorem c_4 : checkTwoVarTree true (-344064) (925696) (16384) (8192) (-950272) (278528) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨128,16⟩ ⟨8,-13⟩ 4)) (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨142,12⟩ ⟨5,-23⟩ 5) .skip))) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5))
private theorem c_5 : checkTwoVarTree true (-344064) (925696) (16384) (8192) (-950272) (311296) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY3 t_4 t_5
private theorem c_6 : checkTwoVarTree true (-344064) (925696) (16384) (8192) (-950272) (294912) (32768) (32768) t_6 = true := combine_splitY3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨164,16⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,0⟩ ⟨188,-32⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨138,0⟩ ⟨6,-14⟩ 5) (.splitY2 (.leaf ⟨1,0⟩ ⟨118,0⟩ ⟨5,-13⟩ 4) (.leaf ⟨0,-1⟩ ⟨218,-66⟩ ⟨9,-29⟩ 3))) (.leaf ⟨1,0⟩ ⟨194,-24⟩ ⟨3,-7⟩ 3)))
private theorem c_7 : checkTwoVarTree true (-344064) (942080) (16384) (8192) (-950272) (294912) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (-344064) (933888) (16384) (16384) (-950272) (294912) (32768) (32768) t_8 = true := combine_splitY2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .splitX2 t_3 t_8
private theorem c_9 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-950272) (294912) (32768) (32768) t_9 = true := combine_splitX2 (by decide) c_3 c_8
private def t_10 : TwoVarTree := .splitX3 t_0 t_9
private theorem c_10 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-983040) (294912) (65536) (32768) t_10 = true := combine_splitX3 (by decide) c_0 c_9
private def t_11 : TwoVarTree := .skip
private theorem c_11 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-1015808) (360448) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨146,0⟩ ⟨11,-15⟩ 3)) .skip) (.splitY3 (.leaf ⟨1,0⟩ ⟨144,8⟩ ⟨11,-13⟩ 3) (.leaf ⟨1,0⟩ ⟨138,0⟩ ⟨10,-16⟩ 7))) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨146,30⟩ ⟨14,-19⟩ 4))) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨172,-12⟩ ⟨10,-18⟩ 4) (.leaf ⟨1,0⟩ ⟨176,16⟩ ⟨13,-15⟩ 4))))
private theorem c_12 : checkTwoVarTree true (-376832) (925696) (16384) (8192) (-950272) (360448) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨156,0⟩ ⟨11,-15⟩ 5) (.leaf ⟨1,0⟩ ⟨160,18⟩ ⟨12,-17⟩ 5)) (.leaf ⟨1,0⟩ ⟨192,-32⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨170,0⟩ ⟨13,-22⟩ 4) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨166,8⟩ ⟨13,-19⟩ 3))) (.leaf ⟨1,0⟩ ⟨218,0⟩ ⟨13,-15⟩ 3)))
private theorem c_13 : checkTwoVarTree true (-376832) (942080) (16384) (8192) (-950272) (360448) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (-376832) (933888) (16384) (16384) (-950272) (360448) (32768) (32768) t_14 = true := combine_splitY2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨150,0⟩ ⟨9,-11⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨132,0⟩ ⟨6,-14⟩ 3) (.leaf ⟨1,0⟩ ⟨154,4⟩ ⟨0,0⟩ 3)))) (.splitX3 .skip (.splitX2 (.leaf ⟨0,-1⟩ ⟨218,-20⟩ ⟨19,-36⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨136,18⟩ ⟨12,-14⟩ 4) (.leaf ⟨1,0⟩ ⟨188,44⟩ ⟨15,-19⟩ 3)))))
private theorem c_15 : checkTwoVarTree true (-344064) (925696) (16384) (8192) (-950272) (360448) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨140,24⟩ ⟨13,-14⟩ 4) (.leaf ⟨1,0⟩ ⟨184,48⟩ ⟨15,-19⟩ 3)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨124,0⟩ ⟨5,-13⟩ 4))) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨174,36⟩ ⟨17,-18⟩ 3)) .skip) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_16 : checkTwoVarTree true (-344064) (942080) (16384) (8192) (-950272) (360448) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (-344064) (933888) (16384) (16384) (-950272) (360448) (32768) (32768) t_17 = true := combine_splitY2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .splitX2 t_14 t_17
private theorem c_18 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-950272) (360448) (32768) (32768) t_18 = true := combine_splitX2 (by decide) c_14 c_17
private def t_19 : TwoVarTree := .splitX3 t_11 t_18
private theorem c_19 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-983040) (360448) (65536) (32768) t_19 = true := combine_splitX3 (by decide) c_11 c_18
private def t_20 : TwoVarTree := .splitY3 t_10 t_19
private theorem c_20 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-983040) (327680) (65536) (65536) t_20 = true := combine_splitY3 (by decide) c_10 c_19
private def t_21 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨152,0⟩ ⟨9,-12⟩ 3) (.leaf ⟨1,0⟩ ⟨172,32⟩ ⟨4,-5⟩ 3))) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨166,0⟩ ⟨11,-17⟩ 3) (.leaf ⟨1,0⟩ ⟨190,32⟩ ⟨14,-21⟩ 3)))) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_21 : checkTwoVarTree true (-376832) (966656) (16384) (16384) (-1015808) (294912) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨180,38⟩ ⟨9,-13⟩ 4) (.splitY2 (.leaf ⟨1,0⟩ ⟨124,0⟩ ⟨3,-14⟩ 4) (.leaf ⟨1,0⟩ ⟨156,16⟩ ⟨8,-9⟩ 3)))) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨138,0⟩ ⟨7,-14⟩ 4) .skip))) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_22 : checkTwoVarTree true (-344064) (966656) (16384) (16384) (-1015808) (294912) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (-360448) (966656) (32768) (16384) (-1015808) (294912) (32768) (32768) t_23 = true := combine_splitX2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨1,0⟩ ⟨194,-32⟩ ⟨0,0⟩ 6)))
private theorem c_24 : checkTwoVarTree true (-360448) (966656) (32768) (16384) (-950272) (294912) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX3 t_23 t_24
private theorem c_25 : checkTwoVarTree true (-360448) (966656) (32768) (16384) (-983040) (294912) (65536) (32768) t_25 = true := combine_splitX3 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨154,-16⟩ ⟨9,-19⟩ 3) (.leaf ⟨1,0⟩ ⟨180,20⟩ ⟨16,-20⟩ 3))) .skip) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨198,-8⟩ ⟨14,-21⟩ 7)))))
private theorem c_26 : checkTwoVarTree true (-360448) (966656) (32768) (16384) (-1015808) (360448) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_27 : checkTwoVarTree true (-376832) (966656) (16384) (16384) (-950272) (360448) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨170,0⟩ ⟨9,-13⟩ 3) (.leaf ⟨1,0⟩ ⟨192,38⟩ ⟨13,-13⟩ 4)) (.leaf ⟨1,0⟩ ⟨196,-48⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨204,28⟩ ⟨16,-16⟩ 3) (.leaf ⟨1,0⟩ ⟨192,16⟩ ⟨13,-20⟩ 4)) (.leaf ⟨1,0⟩ ⟨218,-32⟩ ⟨7,-11⟩ 4))) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_28 : checkTwoVarTree true (-344064) (966656) (16384) (16384) (-950272) (360448) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX2 t_27 t_28
private theorem c_29 : checkTwoVarTree true (-360448) (966656) (32768) (16384) (-950272) (360448) (32768) (32768) t_29 = true := combine_splitX2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitX3 t_26 t_29
private theorem c_30 : checkTwoVarTree true (-360448) (966656) (32768) (16384) (-983040) (360448) (65536) (32768) t_30 = true := combine_splitX3 (by decide) c_26 c_29
private def t_31 : TwoVarTree := .splitY3 t_25 t_30
private theorem c_31 : checkTwoVarTree true (-360448) (966656) (32768) (16384) (-983040) (327680) (65536) (65536) t_31 = true := combine_splitY3 (by decide) c_25 c_30
private def t_32 : TwoVarTree := .splitY2 t_20 t_31
private theorem c_32 : checkTwoVarTree true (-360448) (950272) (32768) (32768) (-983040) (327680) (65536) (65536) t_32 = true := combine_splitY2 (by decide) c_20 c_31
private def t_33 : TwoVarTree := .skip
private theorem c_33 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-1015808) (294912) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨122,4⟩ ⟨5,-11⟩ 5) .skip)) .skip) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨140,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,-1⟩ ⟨186,-12⟩ ⟨13,-23⟩ 4))))
private theorem c_34 : checkTwoVarTree true (-311296) (925696) (16384) (8192) (-950272) (294912) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨134,4⟩ ⟨5,-12⟩ 4) (.leaf ⟨1,0⟩ ⟨132,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨1,0⟩ ⟨124,8⟩ ⟨4,-11⟩ 4) (.leaf ⟨1,0⟩ ⟨132,0⟩ ⟨4,-12⟩ 3))) (.leaf ⟨1,0⟩ ⟨168,-16⟩ ⟨0,0⟩ 3))
private theorem c_35 : checkTwoVarTree true (-311296) (942080) (16384) (8192) (-950272) (278528) (32768) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨130,4⟩ ⟨5,-12⟩ 4) .skip) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 8)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨134,16⟩ ⟨8,-11⟩ 4))) (.leaf ⟨1,0⟩ ⟨150,-16⟩ ⟨0,0⟩ 4))
private theorem c_36 : checkTwoVarTree true (-311296) (942080) (16384) (8192) (-950272) (311296) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitY3 t_35 t_36
private theorem c_37 : checkTwoVarTree true (-311296) (942080) (16384) (8192) (-950272) (294912) (32768) (32768) t_37 = true := combine_splitY3 (by decide) c_35 c_36
private def t_38 : TwoVarTree := .splitY2 t_34 t_37
private theorem c_38 : checkTwoVarTree true (-311296) (933888) (16384) (16384) (-950272) (294912) (32768) (32768) t_38 = true := combine_splitY2 (by decide) c_34 c_37
private def t_39 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨152,34⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨140,2⟩ ⟨2,-12⟩ 5))) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨132,8⟩ ⟨4,-12⟩ 5) (.splitY2 (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨3,-12⟩ 3)))))
private theorem c_39 : checkTwoVarTree true (-278528) (925696) (16384) (8192) (-950272) (294912) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨112,10⟩ ⟨5,-8⟩ 4) (.leaf ⟨1,0⟩ ⟨136,16⟩ ⟨5,-12⟩ 3)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨118,4⟩ ⟨3,-10⟩ 4))) (.leaf ⟨1,0⟩ ⟨188,10⟩ ⟨6,-7⟩ 4)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨112,0⟩ ⟨5,-11⟩ 5)) .skip) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_40 : checkTwoVarTree true (-278528) (942080) (16384) (8192) (-950272) (294912) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY2 t_39 t_40
private theorem c_41 : checkTwoVarTree true (-278528) (933888) (16384) (16384) (-950272) (294912) (32768) (32768) t_41 = true := combine_splitY2 (by decide) c_39 c_40
private def t_42 : TwoVarTree := .splitX2 t_38 t_41
private theorem c_42 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-950272) (294912) (32768) (32768) t_42 = true := combine_splitX2 (by decide) c_38 c_41
private def t_43 : TwoVarTree := .splitX3 t_33 t_42
private theorem c_43 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-983040) (294912) (65536) (32768) t_43 = true := combine_splitX3 (by decide) c_33 c_42
private def t_44 : TwoVarTree := .skip
private theorem c_44 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-1015808) (360448) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨132,0⟩ ⟨4,-14⟩ 4)) .skip)) .skip) .skip)
private theorem c_45 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-966656) (344064) (16384) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨126,0⟩ ⟨5,-14⟩ 4) (.leaf ⟨1,0⟩ ⟨142,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨126,0⟩ ⟨5,-11⟩ 4) .skip) (.leaf ⟨1,0⟩ ⟨134,0⟩ ⟨5,-11⟩ 4))) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_46 : checkTwoVarTree true (-311296) (933888) (16384) (16384) (-933888) (344064) (16384) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨122,2⟩ ⟨6,-11⟩ 4)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨112,2⟩ ⟨5,-9⟩ 4))) (.splitX2 (.leaf ⟨1,0⟩ ⟨138,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨132,0⟩ ⟨5,-8⟩ 4)))
private theorem c_47 : checkTwoVarTree true (-278528) (933888) (16384) (16384) (-933888) (344064) (16384) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitX2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-933888) (344064) (16384) (16384) t_48 = true := combine_splitX2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitX3 t_45 t_48
private theorem c_49 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-950272) (344064) (32768) (16384) t_49 = true := combine_splitX3 (by decide) c_45 c_48
private def t_50 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨130,0⟩ ⟨7,-15⟩ 4)) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨172,8⟩ ⟨9,-11⟩ 5) (.leaf ⟨1,0⟩ ⟨174,22⟩ ⟨8,-21⟩ 4))) (.splitY2 .skip (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨126,0⟩ ⟨7,-11⟩ 5) (.leaf ⟨1,0⟩ ⟨138,4⟩ ⟨0,0⟩ 4)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨134,0⟩ ⟨4,-12⟩ 3))))))
private theorem c_50 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-950272) (376832) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY3 t_49 t_50
private theorem c_51 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-950272) (360448) (32768) (32768) t_51 = true := combine_splitY3 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitX3 t_44 t_51
private theorem c_52 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-983040) (360448) (65536) (32768) t_52 = true := combine_splitX3 (by decide) c_44 c_51
private def t_53 : TwoVarTree := .splitY3 t_43 t_52
private theorem c_53 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-983040) (327680) (65536) (65536) t_53 = true := combine_splitY3 (by decide) c_43 c_52
private def t_54 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨134,0⟩ ⟨6,-12⟩ 4)) .skip)) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨146,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨134,0⟩ ⟨0,0⟩ 4))) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨158,0⟩ ⟨8,-12⟩ 4) (.leaf ⟨1,0⟩ ⟨150,4⟩ ⟨8,-12⟩ 4))))) (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨126,0⟩ ⟨0,-2⟩ 7))) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨130,0⟩ ⟨0,0⟩ 5) .skip)))))
private theorem c_54 : checkTwoVarTree true (-294912) (966656) (32768) (16384) (-1015808) (294912) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨156,8⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨136,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,0⟩ ⟨196,-32⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_55 : checkTwoVarTree true (-311296) (966656) (16384) (16384) (-950272) (294912) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨138,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨134,0⟩ ⟨1,-1⟩ 4)) (.leaf ⟨1,0⟩ ⟨192,-32⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨138,0⟩ ⟨3,-12⟩ 5) (.leaf ⟨1,0⟩ ⟨130,0⟩ ⟨4,-12⟩ 6)) (.leaf ⟨1,0⟩ ⟨176,-32⟩ ⟨0,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6))
private theorem c_56 : checkTwoVarTree true (-278528) (966656) (16384) (16384) (-950272) (294912) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitX2 t_55 t_56
private theorem c_57 : checkTwoVarTree true (-294912) (966656) (32768) (16384) (-950272) (294912) (32768) (32768) t_57 = true := combine_splitX2 (by decide) c_55 c_56
private def t_58 : TwoVarTree := .splitX3 t_54 t_57
private theorem c_58 : checkTwoVarTree true (-294912) (966656) (32768) (16384) (-983040) (294912) (65536) (32768) t_58 = true := combine_splitX3 (by decide) c_54 c_57
private def t_59 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨146,-16⟩ ⟨8,-12⟩ 4) .skip)) .skip)) .skip)
private theorem c_59 : checkTwoVarTree true (-294912) (966656) (32768) (16384) (-1015808) (360448) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨170,30⟩ ⟨12,-13⟩ 5) (.splitY2 (.leaf ⟨1,0⟩ ⟨130,0⟩ ⟨7,-13⟩ 5) (.leaf ⟨1,0⟩ ⟨146,4⟩ ⟨8,-12⟩ 3))) (.leaf ⟨1,0⟩ ⟨164,-32⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨184,20⟩ ⟨12,-19⟩ 3)) .skip) (.leaf ⟨1,0⟩ ⟨180,-16⟩ ⟨6,-11⟩ 6))) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5))
private theorem c_60 : checkTwoVarTree true (-311296) (966656) (16384) (16384) (-950272) (360448) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨134,0⟩ ⟨4,-12⟩ 3)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨124,0⟩ ⟨5,-12⟩ 4))) (.leaf ⟨1,0⟩ ⟨166,-16⟩ ⟨0,0⟩ 6)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_61 : checkTwoVarTree true (-278528) (958464) (16384) (8192) (-950272) (360448) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.leaf ⟨1,0⟩ ⟨188,-56⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨164,0⟩ ⟨8,-15⟩ 4) (.leaf ⟨1,0⟩ ⟨150,0⟩ ⟨8,-12⟩ 4)) (.leaf ⟨1,0⟩ ⟨188,-32⟩ ⟨0,0⟩ 4)))
private theorem c_62 : checkTwoVarTree true (-278528) (974848) (16384) (8192) (-950272) (360448) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY2 t_61 t_62
private theorem c_63 : checkTwoVarTree true (-278528) (966656) (16384) (16384) (-950272) (360448) (32768) (32768) t_63 = true := combine_splitY2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitX2 t_60 t_63
private theorem c_64 : checkTwoVarTree true (-294912) (966656) (32768) (16384) (-950272) (360448) (32768) (32768) t_64 = true := combine_splitX2 (by decide) c_60 c_63
private def t_65 : TwoVarTree := .splitX3 t_59 t_64
private theorem c_65 : checkTwoVarTree true (-294912) (966656) (32768) (16384) (-983040) (360448) (65536) (32768) t_65 = true := combine_splitX3 (by decide) c_59 c_64
private def t_66 : TwoVarTree := .splitY3 t_58 t_65
private theorem c_66 : checkTwoVarTree true (-294912) (966656) (32768) (16384) (-983040) (327680) (65536) (65536) t_66 = true := combine_splitY3 (by decide) c_58 c_65
private def t_67 : TwoVarTree := .splitY2 t_53 t_66
private theorem c_67 : checkTwoVarTree true (-294912) (950272) (32768) (32768) (-983040) (327680) (65536) (65536) t_67 = true := combine_splitY2 (by decide) c_53 c_66
private def t_68 : TwoVarTree := .splitX2 t_32 t_67
private theorem c_68 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (-983040) (327680) (65536) (65536) t_68 = true := combine_splitX2 (by decide) c_32 c_67
private def t_69 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨218,-76⟩ ⟨0,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_69 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-851968) (327680) (65536) (65536) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨218,-26⟩ ⟨0,0⟩ 5) (.splitY2 (.leaf ⟨1,1⟩ ⟨198,8⟩ ⟨0,0⟩ 4) (.leaf ⟨1,1⟩ ⟨218,-18⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_70 : checkTwoVarTree true (-360448) (966656) (32768) (16384) (-851968) (327680) (65536) (65536) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitY2 t_69 t_70
private theorem c_71 : checkTwoVarTree true (-360448) (950272) (32768) (32768) (-851968) (327680) (65536) (65536) t_71 = true := combine_splitY2 (by decide) c_69 c_70
private def t_72 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨194,-64⟩ ⟨0,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_72 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-851968) (294912) (65536) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨150,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨144,0⟩ ⟨5,-8⟩ 4)) (.leaf ⟨1,0⟩ ⟨202,-56⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_73 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-851968) (360448) (65536) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitY3 t_72 t_73
private theorem c_74 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-851968) (327680) (65536) (65536) t_74 = true := combine_splitY3 (by decide) c_72 c_73
private def t_75 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨218,-16⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨216,-90⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨160,16⟩ ⟨0,0⟩ 6) (.leaf ⟨1,1⟩ ⟨216,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨218,-26⟩ ⟨3,-4⟩ 5)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_75 : checkTwoVarTree true (-294912) (966656) (32768) (16384) (-851968) (327680) (65536) (65536) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitY2 t_74 t_75
private theorem c_76 : checkTwoVarTree true (-294912) (950272) (32768) (32768) (-851968) (327680) (65536) (65536) t_76 = true := combine_splitY2 (by decide) c_74 c_75
private def t_77 : TwoVarTree := .splitX2 t_71 t_76
private theorem c_77 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (-851968) (327680) (65536) (65536) t_77 = true := combine_splitX2 (by decide) c_71 c_76
private def t_78 : TwoVarTree := .splitX3 t_68 t_77
private theorem c_78 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (-917504) (327680) (131072) (65536) t_78 = true := combine_splitX3 (by decide) c_68 c_77
private def t_79 : TwoVarTree := .skip
private theorem c_79 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-1015808) (425984) (32768) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨194,16⟩ ⟨16,-20⟩ 6) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨154,0⟩ ⟨12,-20⟩ 3) .skip) (.leaf ⟨1,0⟩ ⟨164,0⟩ ⟨12,-21⟩ 3)))) (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨192,0⟩ ⟨17,-21⟩ 3)) .skip))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨168,-16⟩ ⟨13,-26⟩ 4) .skip) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 7))))
private theorem c_80 : checkTwoVarTree true (-376832) (933888) (16384) (16384) (-950272) (425984) (32768) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨162,12⟩ ⟨12,-24⟩ 4)) .skip)) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨144,-16⟩ ⟨9,-14⟩ 5) (.leaf ⟨1,0⟩ ⟨200,40⟩ ⟨17,-18⟩ 6))) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨210,48⟩ ⟨22,-17⟩ 5) .skip))))
private theorem c_81 : checkTwoVarTree true (-344064) (933888) (16384) (16384) (-950272) (425984) (32768) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX2 t_80 t_81
private theorem c_82 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-950272) (425984) (32768) (32768) t_82 = true := combine_splitX2 (by decide) c_80 c_81
private def t_83 : TwoVarTree := .splitX3 t_79 t_82
private theorem c_83 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-983040) (425984) (65536) (32768) t_83 = true := combine_splitX3 (by decide) c_79 c_82
private def t_84 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) .skip)) .skip))
private theorem c_84 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-983040) (491520) (65536) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitY3 t_83 t_84
private theorem c_85 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-983040) (458752) (65536) (65536) t_85 = true := combine_splitY3 (by decide) c_83 c_84
private def t_86 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨218,-36⟩ ⟨13,-21⟩ 5)) (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨200,16⟩ ⟨18,-19⟩ 3) .skip) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_86 : checkTwoVarTree true (-360448) (966656) (32768) (16384) (-983040) (425984) (65536) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨218,-48⟩ ⟨20,-32⟩ 3))) (.leaf ⟨1,0⟩ ⟨218,-52⟩ ⟨20,-29⟩ 6)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.leaf ⟨1,0⟩ ⟨218,-12⟩ ⟨20,-25⟩ 4) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))))
private theorem c_87 : checkTwoVarTree true (-360448) (966656) (32768) (16384) (-983040) (491520) (65536) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitY3 t_86 t_87
private theorem c_88 : checkTwoVarTree true (-360448) (966656) (32768) (16384) (-983040) (458752) (65536) (65536) t_88 = true := combine_splitY3 (by decide) c_86 c_87
private def t_89 : TwoVarTree := .splitY2 t_85 t_88
private theorem c_89 : checkTwoVarTree true (-360448) (950272) (32768) (32768) (-983040) (458752) (65536) (65536) t_89 = true := combine_splitY2 (by decide) c_85 c_88
private def t_90 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨190,28⟩ ⟨14,-19⟩ 3)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨148,-2⟩ ⟨9,-15⟩ 5)))) .skip)) .skip))
private theorem c_90 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-983040) (425984) (65536) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .skip
private theorem c_91 : checkTwoVarTree true (-294912) (966656) (32768) (16384) (-1015808) (425984) (32768) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨206,12⟩ ⟨15,-17⟩ 4) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))) (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_92 : checkTwoVarTree true (-311296) (966656) (16384) (16384) (-950272) (425984) (32768) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨160,2⟩ ⟨9,-15⟩ 4) (.leaf ⟨1,0⟩ ⟨158,14⟩ ⟨9,-13⟩ 5))) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))
private theorem c_93 : checkTwoVarTree true (-278528) (966656) (16384) (16384) (-950272) (425984) (32768) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitX2 t_92 t_93
private theorem c_94 : checkTwoVarTree true (-294912) (966656) (32768) (16384) (-950272) (425984) (32768) (32768) t_94 = true := combine_splitX2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .splitX3 t_91 t_94
private theorem c_95 : checkTwoVarTree true (-294912) (966656) (32768) (16384) (-983040) (425984) (65536) (32768) t_95 = true := combine_splitX3 (by decide) c_91 c_94
private def t_96 : TwoVarTree := .splitY2 t_90 t_95
private theorem c_96 : checkTwoVarTree true (-294912) (950272) (32768) (32768) (-983040) (425984) (65536) (32768) t_96 = true := combine_splitY2 (by decide) c_90 c_95
private def t_97 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip)) (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) .skip)))))
private theorem c_97 : checkTwoVarTree true (-294912) (950272) (32768) (32768) (-983040) (491520) (65536) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := .splitY3 t_96 t_97
private theorem c_98 : checkTwoVarTree true (-294912) (950272) (32768) (32768) (-983040) (458752) (65536) (65536) t_98 = true := combine_splitY3 (by decide) c_96 c_97
private def t_99 : TwoVarTree := .splitX2 t_89 t_98
private theorem c_99 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (-983040) (458752) (65536) (65536) t_99 = true := combine_splitX2 (by decide) c_89 c_98
private def t_100 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨218,-18⟩ ⟨10,-12⟩ 4) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨180,-16⟩ ⟨10,-18⟩ 4) (.leaf ⟨1,0⟩ ⟨174,0⟩ ⟨10,-14⟩ 5)) (.leaf ⟨1,0⟩ ⟨218,-30⟩ ⟨10,-14⟩ 3))) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 7)))
private theorem c_100 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-884736) (425984) (32768) (32768) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_101 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-819200) (425984) (32768) (32768) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitX3 t_100 t_101
private theorem c_102 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-851968) (425984) (65536) (32768) t_102 = true := combine_splitX3 (by decide) c_100 c_101
private def t_103 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨196,-40⟩ ⟨10,-17⟩ 7) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨82,2⟩ ⟨8,-9⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨218,-4⟩ ⟨21,-23⟩ 3) .skip) (.leaf ⟨1,0⟩ ⟨218,-54⟩ ⟨11,-19⟩ 3)))
private theorem c_103 : checkTwoVarTree true (-376832) (925696) (16384) (8192) (-884736) (491520) (32768) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨56,0⟩ ⟨4,-5⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨212,-78⟩ ⟨10,-25⟩ 3) (.leaf ⟨1,0⟩ ⟨200,-56⟩ ⟨10,-25⟩ 4)) (.leaf ⟨0,0⟩ ⟨86,12⟩ ⟨9,-9⟩ 3)))
private theorem c_104 : checkTwoVarTree true (-376832) (942080) (16384) (8192) (-884736) (491520) (32768) (32768) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitY2 t_103 t_104
private theorem c_105 : checkTwoVarTree true (-376832) (933888) (16384) (16384) (-884736) (491520) (32768) (32768) t_105 = true := combine_splitY2 (by decide) c_103 c_104
private def t_106 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨172,-16⟩ ⟨12,-18⟩ 3)) .skip) (.leaf ⟨1,0⟩ ⟨218,-34⟩ ⟨10,-14⟩ 4)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨218,-46⟩ ⟨10,-19⟩ 3) (.leaf ⟨1,0⟩ ⟨196,-32⟩ ⟨10,-17⟩ 4)))) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨218,-42⟩ ⟨10,-16⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨186,-40⟩ ⟨10,-25⟩ 4) .skip) (.leaf ⟨1,0⟩ ⟨218,-50⟩ ⟨10,-16⟩ 3))))
private theorem c_106 : checkTwoVarTree true (-344064) (933888) (16384) (16384) (-884736) (491520) (32768) (32768) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitX2 t_105 t_106
private theorem c_107 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-884736) (491520) (32768) (32768) t_107 = true := combine_splitX2 (by decide) c_105 c_106
private def t_108 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨176,-48⟩ ⟨3,-13⟩ 4) (.leaf ⟨0,0⟩ ⟨140,-20⟩ ⟨3,-3⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨148,-42⟩ ⟨2,-13⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨50,0⟩ ⟨4,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨0,0⟩ ⟨138,-50⟩ ⟨2,-9⟩ 4)))
private theorem c_108 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-819200) (491520) (32768) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitX3 t_107 t_108
private theorem c_109 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-851968) (491520) (65536) (32768) t_109 = true := combine_splitX3 (by decide) c_107 c_108
private def t_110 : TwoVarTree := .splitY3 t_102 t_109
private theorem c_110 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-851968) (458752) (65536) (65536) t_110 = true := combine_splitY3 (by decide) c_102 c_109
private def t_111 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨134,0⟩ ⟨7,-11⟩ 3) (.leaf ⟨0,0⟩ ⟨118,0⟩ ⟨8,-11⟩ 5)) (.leaf ⟨0,0⟩ ⟨148,-72⟩ ⟨1,-14⟩ 3)) (.splitY2 (.leaf ⟨1,0⟩ ⟨218,-58⟩ ⟨6,-11⟩ 5) (.splitY3 (.leaf ⟨1,1⟩ ⟨194,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨1,1⟩ ⟨218,4⟩ ⟨0,0⟩ 4)))) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))
private theorem c_111 : checkTwoVarTree true (-360448) (966656) (32768) (16384) (-851968) (425984) (65536) (32768) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨8,-11⟩ 3) (.leaf ⟨0,0⟩ ⟨52,0⟩ ⟨4,-5⟩ 4))) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨218,-28⟩ ⟨10,-16⟩ 4) (.splitX3 (.leaf ⟨1,0⟩ ⟨218,-36⟩ ⟨14,-21⟩ 4) (.leaf ⟨1,1⟩ ⟨204,16⟩ ⟨10,-8⟩ 3))) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_112 : checkTwoVarTree true (-360448) (966656) (32768) (16384) (-884736) (491520) (32768) (32768) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨5,-4⟩ 3))
private theorem c_113 : checkTwoVarTree true (-360448) (966656) (32768) (16384) (-819200) (491520) (32768) (32768) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := .splitX3 t_112 t_113
private theorem c_114 : checkTwoVarTree true (-360448) (966656) (32768) (16384) (-851968) (491520) (65536) (32768) t_114 = true := combine_splitX3 (by decide) c_112 c_113
private def t_115 : TwoVarTree := .splitY3 t_111 t_114
private theorem c_115 : checkTwoVarTree true (-360448) (966656) (32768) (16384) (-851968) (458752) (65536) (65536) t_115 = true := combine_splitY3 (by decide) c_111 c_114
private def t_116 : TwoVarTree := .splitY2 t_110 t_115
private theorem c_116 : checkTwoVarTree true (-360448) (950272) (32768) (32768) (-851968) (458752) (65536) (65536) t_116 = true := combine_splitY2 (by decide) c_110 c_115
private def t_117 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨188,-4⟩ ⟨9,-15⟩ 4) (.leaf ⟨1,0⟩ ⟨164,0⟩ ⟨9,-13⟩ 5)) (.leaf ⟨1,0⟩ ⟨200,-56⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨192,46⟩ ⟨18,-17⟩ 4) (.leaf ⟨1,0⟩ ⟨172,0⟩ ⟨11,-14⟩ 3)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨168,0⟩ ⟨9,-18⟩ 4))) (.leaf ⟨1,0⟩ ⟨218,18⟩ ⟨11,-10⟩ 3)))
private theorem c_117 : checkTwoVarTree true (-311296) (925696) (16384) (8192) (-884736) (425984) (32768) (32768) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5))
private theorem c_118 : checkTwoVarTree true (-311296) (942080) (16384) (8192) (-884736) (425984) (32768) (32768) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := .splitY2 t_117 t_118
private theorem c_119 : checkTwoVarTree true (-311296) (933888) (16384) (16384) (-884736) (425984) (32768) (32768) t_119 = true := combine_splitY2 (by decide) c_117 c_118
private def t_120 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨176,28⟩ ⟨9,-21⟩ 5) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨140,0⟩ ⟨5,-10⟩ 3))) (.leaf ⟨1,0⟩ ⟨180,-32⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_120 : checkTwoVarTree true (-278528) (925696) (16384) (8192) (-884736) (425984) (32768) (32768) t_120 = true := by decide +kernel
private def t_121 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨218,-86⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨170,0⟩ ⟨9,-13⟩ 4) (.leaf ⟨1,0⟩ ⟨154,0⟩ ⟨9,-13⟩ 7)) (.leaf ⟨1,0⟩ ⟨184,-56⟩ ⟨0,0⟩ 4)))
private theorem c_121 : checkTwoVarTree true (-278528) (942080) (16384) (8192) (-884736) (425984) (32768) (32768) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := .splitY2 t_120 t_121
private theorem c_122 : checkTwoVarTree true (-278528) (933888) (16384) (16384) (-884736) (425984) (32768) (32768) t_122 = true := combine_splitY2 (by decide) c_120 c_121
private def t_123 : TwoVarTree := .splitX2 t_119 t_122
private theorem c_123 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-884736) (425984) (32768) (32768) t_123 = true := combine_splitX2 (by decide) c_119 c_122
private def t_124 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨214,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,1⟩ ⟨214,-38⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨218,-4⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨1,0⟩ ⟨218,-26⟩ ⟨7,-11⟩ 2) (.leaf ⟨1,1⟩ ⟨204,-52⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,1⟩ ⟨218,-22⟩ ⟨0,0⟩ 3)))
private theorem c_124 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-819200) (425984) (32768) (32768) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := .splitX3 t_123 t_124
private theorem c_125 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-851968) (425984) (65536) (32768) t_125 = true := combine_splitX3 (by decide) c_123 c_124
private def t_126 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨218,42⟩ ⟨19,-18⟩ 4) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨210,26⟩ ⟨16,-19⟩ 3))) (.leaf ⟨1,0⟩ ⟨218,-22⟩ ⟨10,-14⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨218,-16⟩ ⟨12,-20⟩ 5))))
private theorem c_126 : checkTwoVarTree true (-311296) (933888) (16384) (16384) (-884736) (491520) (32768) (32768) t_126 = true := by decide +kernel
private def t_127 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨192,8⟩ ⟨10,-12⟩ 5) (.leaf ⟨1,0⟩ ⟨180,22⟩ ⟨12,-12⟩ 7))) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨218,28⟩ ⟨13,-12⟩ 4)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨210,-8⟩ ⟨10,-14⟩ 4) (.leaf ⟨1,0⟩ ⟨192,0⟩ ⟨10,-14⟩ 5)))))
private theorem c_127 : checkTwoVarTree true (-278528) (933888) (16384) (16384) (-884736) (491520) (32768) (32768) t_127 = true := by decide +kernel
private def t_128 : TwoVarTree := .splitX2 t_126 t_127
private theorem c_128 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-884736) (491520) (32768) (32768) t_128 = true := combine_splitX2 (by decide) c_126 c_127
private def t_129 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨218,-12⟩ ⟨10,-12⟩ 2) (.leaf ⟨1,1⟩ ⟨208,-48⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨218,-28⟩ ⟨7,-10⟩ 5)) (.splitY3 (.leaf ⟨1,1⟩ ⟨218,-24⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨1,1⟩ ⟨210,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨52,-16⟩ ⟨1,-2⟩ 2))))
private theorem c_129 : checkTwoVarTree true (-311296) (933888) (16384) (16384) (-819200) (491520) (32768) (32768) t_129 = true := by decide +kernel
private def t_130 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨218,-12⟩ ⟨7,-10⟩ 3) (.splitX3 (.leaf ⟨1,0⟩ ⟨218,-6⟩ ⟨10,-13⟩ 5) (.leaf ⟨1,1⟩ ⟨208,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨1,1⟩ ⟨204,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨1,0⟩ ⟨218,-40⟩ ⟨7,-10⟩ 3) (.leaf ⟨0,0⟩ ⟨152,-60⟩ ⟨2,-13⟩ 2))))
private theorem c_130 : checkTwoVarTree true (-278528) (933888) (16384) (16384) (-819200) (491520) (32768) (32768) t_130 = true := by decide +kernel
private def t_131 : TwoVarTree := .splitX2 t_129 t_130
private theorem c_131 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-819200) (491520) (32768) (32768) t_131 = true := combine_splitX2 (by decide) c_129 c_130
private def t_132 : TwoVarTree := .splitX3 t_128 t_131
private theorem c_132 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-851968) (491520) (65536) (32768) t_132 = true := combine_splitX3 (by decide) c_128 c_131
private def t_133 : TwoVarTree := .splitY3 t_125 t_132
private theorem c_133 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-851968) (458752) (65536) (65536) t_133 = true := combine_splitY3 (by decide) c_125 c_132
private def t_134 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨218,-32⟩ ⟨7,-11⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,2⟩ ⟨218,-4⟩ ⟨0,0⟩ 5)))
private theorem c_134 : checkTwoVarTree true (-294912) (966656) (32768) (16384) (-851968) (425984) (65536) (32768) t_134 = true := by decide +kernel
private def t_135 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,1⟩ ⟨194,4⟩ ⟨9,-10⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨214,-40⟩ ⟨10,-18⟩ 4) (.leaf ⟨1,0⟩ ⟨218,18⟩ ⟨18,-19⟩ 3)) (.leaf ⟨1,0⟩ ⟨218,-36⟩ ⟨10,-14⟩ 3))) (.splitY3 (.leaf ⟨1,0⟩ ⟨218,-58⟩ ⟨5,-10⟩ 4) (.leaf ⟨1,0⟩ ⟨218,-36⟩ ⟨10,-14⟩ 5)))
private theorem c_135 : checkTwoVarTree true (-311296) (966656) (16384) (16384) (-884736) (491520) (32768) (32768) t_135 = true := by decide +kernel
private def t_136 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨188,-16⟩ ⟨9,-18⟩ 4) (.leaf ⟨1,0⟩ ⟨180,0⟩ ⟨9,-14⟩ 4)) (.splitX2 (.leaf ⟨1,0⟩ ⟨218,-54⟩ ⟨7,-10⟩ 2) (.leaf ⟨1,0⟩ ⟨202,-72⟩ ⟨0,0⟩ 3))) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨218,-20⟩ ⟨10,-14⟩ 4)))
private theorem c_136 : checkTwoVarTree true (-278528) (958464) (16384) (8192) (-884736) (491520) (32768) (32768) t_136 = true := by decide +kernel
private def t_137 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨1,0⟩ ⟨218,-66⟩ ⟨7,-14⟩ 2) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 8))))
private theorem c_137 : checkTwoVarTree true (-278528) (974848) (16384) (8192) (-884736) (491520) (32768) (32768) t_137 = true := by decide +kernel
private def t_138 : TwoVarTree := .splitY2 t_136 t_137
private theorem c_138 : checkTwoVarTree true (-278528) (966656) (16384) (16384) (-884736) (491520) (32768) (32768) t_138 = true := combine_splitY2 (by decide) c_136 c_137
private def t_139 : TwoVarTree := .splitX2 t_135 t_138
private theorem c_139 : checkTwoVarTree true (-294912) (966656) (32768) (16384) (-884736) (491520) (32768) (32768) t_139 = true := combine_splitX2 (by decide) c_135 c_138
private def t_140 : TwoVarTree := (.splitX2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨1,1⟩ ⟨218,-12⟩ ⟨0,0⟩ 6) (.leaf ⟨1,1⟩ ⟨218,-56⟩ ⟨0,0⟩ 3)))
private theorem c_140 : checkTwoVarTree true (-294912) (966656) (32768) (16384) (-819200) (491520) (32768) (32768) t_140 = true := by decide +kernel
private def t_141 : TwoVarTree := .splitX3 t_139 t_140
private theorem c_141 : checkTwoVarTree true (-294912) (966656) (32768) (16384) (-851968) (491520) (65536) (32768) t_141 = true := combine_splitX3 (by decide) c_139 c_140
private def t_142 : TwoVarTree := .splitY3 t_134 t_141
private theorem c_142 : checkTwoVarTree true (-294912) (966656) (32768) (16384) (-851968) (458752) (65536) (65536) t_142 = true := combine_splitY3 (by decide) c_134 c_141
private def t_143 : TwoVarTree := .splitY2 t_133 t_142
private theorem c_143 : checkTwoVarTree true (-294912) (950272) (32768) (32768) (-851968) (458752) (65536) (65536) t_143 = true := combine_splitY2 (by decide) c_133 c_142
private def t_144 : TwoVarTree := .splitX2 t_116 t_143
private theorem c_144 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (-851968) (458752) (65536) (65536) t_144 = true := combine_splitX2 (by decide) c_116 c_143
private def t_145 : TwoVarTree := .splitX3 t_99 t_144
private theorem c_145 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (-917504) (458752) (131072) (65536) t_145 = true := combine_splitX3 (by decide) c_99 c_144
private def t_146 : TwoVarTree := .splitY3 t_78 t_145
private theorem c_146 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (-917504) (393216) (131072) (131072) t_146 = true := combine_splitY3 (by decide) c_78 c_145

def s3_tree_74 : TwoVarTree := t_146
theorem s3_cert_74 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (-917504) (393216) (131072) (131072) s3_tree_74 = true := c_146

end DualSmale
