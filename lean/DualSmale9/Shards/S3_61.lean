import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.splitX3 .skip (.leaf ⟨118,10⟩ ⟨-2,-2⟩ ⟨-1,1⟩ 2)) (.splitX3 .skip (.leaf ⟨120,20⟩ ⟨0,0⟩ ⟨-1,1⟩ 3)))
private theorem c_0 : checkTwoVarTree true (-376832) (925696) (16384) (8192) (-1015808) (32768) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨76,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨78,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨96,16⟩ ⟨0,0⟩ 4)) (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨-2,-12⟩ 3)) (.leaf ⟨1,0⟩ ⟨82,8⟩ ⟨0,0⟩ 4)))) (.leaf ⟨1,0⟩ ⟨124,0⟩ ⟨0,0⟩ 5))
private theorem c_1 : checkTwoVarTree true (-376832) (942080) (16384) (8192) (-1015808) (16384) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨80,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,-1⟩ ⟨184,-40⟩ ⟨3,-29⟩ 3)) (.leaf ⟨1,0⟩ ⟨92,10⟩ ⟨0,0⟩ 4)) (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨126,14⟩ ⟨0,-4⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨144,22⟩ ⟨1,-10⟩ 3))))) (.leaf ⟨1,0⟩ ⟨146,16⟩ ⟨0,0⟩ 4))
private theorem c_2 : checkTwoVarTree true (-376832) (942080) (16384) (8192) (-1015808) (49152) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-376832) (942080) (16384) (8192) (-1015808) (32768) (32768) (32768) t_3 = true := combine_splitY3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitY2 t_0 t_3
private theorem c_4 : checkTwoVarTree true (-376832) (933888) (16384) (16384) (-1015808) (32768) (32768) (32768) t_4 = true := combine_splitY2 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨120,8⟩ ⟨-2,-2⟩ ⟨-1,1⟩ 2)) (.splitX3 .skip (.leaf ⟨124,16⟩ ⟨0,0⟩ ⟨-1,1⟩ 3))) (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨86,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨112,14⟩ ⟨0,0⟩ 3)))) .skip) (.leaf ⟨1,0⟩ ⟨122,16⟩ ⟨0,0⟩ 5)) (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨112,14⟩ ⟨0,0⟩ 3)) .skip)) .skip) (.leaf ⟨124,12⟩ ⟨0,0⟩ ⟨-1,1⟩ 3))))
private theorem c_5 : checkTwoVarTree true (-344064) (933888) (16384) (16384) (-1015808) (32768) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-1015808) (32768) (32768) (32768) t_6 = true := combine_splitX2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.leaf ⟨116,-28⟩ ⟨0,0⟩ ⟨0,1⟩ 2)
private theorem c_7 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-950272) (32768) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX3 t_6 t_7
private theorem c_8 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-983040) (32768) (65536) (32768) t_8 = true := combine_splitX3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitY3 (.splitX3 .skip (.leaf ⟨112,16⟩ ⟨0,0⟩ ⟨-1,1⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 6) (.splitY2 (.leaf ⟨1,0⟩ ⟨106,28⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨84,0⟩ ⟨0,0⟩ 4)))))
private theorem c_9 : checkTwoVarTree true (-376832) (925696) (16384) (8192) (-1015808) (98304) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,-1⟩ ⟨196,4⟩ ⟨5,-43⟩ 3) (.leaf ⟨1,0⟩ ⟨114,46⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 5)) (.splitY2 .skip (.leaf ⟨0,-1⟩ ⟨208,-8⟩ ⟨-1,-43⟩ 3))) (.leaf ⟨1,0⟩ ⟨116,0⟩ ⟨0,0⟩ 7))
private theorem c_10 : checkTwoVarTree true (-376832) (942080) (16384) (8192) (-1015808) (81920) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,-1⟩ ⟨196,-2⟩ ⟨9,-42⟩ 3) (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 5)) (.splitY2 .skip (.leaf ⟨0,-1⟩ ⟨204,-10⟩ ⟨3,-43⟩ 3))) (.splitX2 (.leaf ⟨1,0⟩ ⟨116,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨110,0⟩ ⟨0,0⟩ 4)))
private theorem c_11 : checkTwoVarTree true (-376832) (942080) (16384) (8192) (-1015808) (114688) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY3 t_10 t_11
private theorem c_12 : checkTwoVarTree true (-376832) (942080) (16384) (8192) (-1015808) (98304) (32768) (32768) t_12 = true := combine_splitY3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitY2 t_9 t_12
private theorem c_13 : checkTwoVarTree true (-376832) (933888) (16384) (16384) (-1015808) (98304) (32768) (32768) t_13 = true := combine_splitY2 (by decide) c_9 c_12
private def t_14 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨112,28⟩ ⟨0,0⟩ ⟨-1,1⟩ 3)) (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨102,36⟩ ⟨0,0⟩ ⟨-1,1⟩ 3) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨84,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨78,0⟩ ⟨0,0⟩ 5)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨74,0⟩ ⟨0,0⟩ 7))))) (.splitY3 (.splitX3 .skip (.leaf ⟨108,38⟩ ⟨0,0⟩ ⟨-1,1⟩ 4)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨108,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,-1⟩ ⟨208,-10⟩ ⟨-5,-39⟩ 3)))))
private theorem c_14 : checkTwoVarTree true (-344064) (933888) (16384) (16384) (-1015808) (98304) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-1015808) (98304) (32768) (32768) t_15 = true := combine_splitX2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.leaf ⟨94,16⟩ ⟨-2,-2⟩ ⟨-1,1⟩ 2)
private theorem c_16 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-950272) (98304) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX3 t_15 t_16
private theorem c_17 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-983040) (98304) (65536) (32768) t_17 = true := combine_splitX3 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .splitY3 t_8 t_17
private theorem c_18 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-983040) (65536) (65536) (65536) t_18 = true := combine_splitY3 (by decide) c_8 c_17
private def t_19 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,-1⟩ ⟨218,-6⟩ ⟨1,-35⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨80,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨128,18⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨158,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,-1⟩ ⟨218,-42⟩ ⟨4,-27⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨82,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨132,18⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨140,-16⟩ ⟨0,0⟩ 3)))
private theorem c_19 : checkTwoVarTree true (-376832) (958464) (16384) (8192) (-1015808) (32768) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_20 : checkTwoVarTree true (-376832) (974848) (16384) (8192) (-1015808) (32768) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitY2 t_19 t_20
private theorem c_21 : checkTwoVarTree true (-376832) (966656) (16384) (16384) (-1015808) (32768) (32768) (32768) t_21 = true := combine_splitY2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,0⟩ ⟨136,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨144,34⟩ ⟨2,-12⟩ 5) (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨138,0⟩ ⟨0,0⟩ 3)))
private theorem c_22 : checkTwoVarTree true (-344064) (958464) (16384) (8192) (-1015808) (32768) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨114,0⟩ ⟨0,0⟩ 6) (.leaf ⟨1,0⟩ ⟨170,-16⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨150,30⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨120,4⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨168,-16⟩ ⟨0,0⟩ 3)))
private theorem c_23 : checkTwoVarTree true (-344064) (974848) (16384) (8192) (-1015808) (32768) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (-344064) (966656) (16384) (16384) (-1015808) (32768) (32768) (32768) t_24 = true := combine_splitY2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitX2 t_21 t_24
private theorem c_25 : checkTwoVarTree true (-360448) (966656) (32768) (16384) (-1015808) (32768) (32768) (32768) t_25 = true := combine_splitX2 (by decide) c_21 c_24
private def t_26 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨202,-72⟩ ⟨0,0⟩ 4))
private theorem c_26 : checkTwoVarTree true (-360448) (966656) (32768) (16384) (-950272) (32768) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX3 t_25 t_26
private theorem c_27 : checkTwoVarTree true (-360448) (966656) (32768) (16384) (-983040) (32768) (65536) (32768) t_27 = true := combine_splitX3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,-1⟩ ⟨212,-82⟩ ⟨2,-25⟩ 3) (.leaf ⟨1,0⟩ ⟨128,12⟩ ⟨1,-6⟩ 6)) (.leaf ⟨1,0⟩ ⟨144,-16⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨120,8⟩ ⟨1,-4⟩ 4) (.leaf ⟨1,0⟩ ⟨158,28⟩ ⟨4,-12⟩ 6)) (.leaf ⟨1,0⟩ ⟨140,-16⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6))
private theorem c_28 : checkTwoVarTree true (-376832) (966656) (16384) (16384) (-1015808) (98304) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨132,16⟩ ⟨2,-12⟩ 4) (.leaf ⟨1,0⟩ ⟨112,8⟩ ⟨0,-6⟩ 4)) (.leaf ⟨1,0⟩ ⟨144,16⟩ ⟨3,-12⟩ 3)) (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨138,0⟩ ⟨0,0⟩ 4))
private theorem c_29 : checkTwoVarTree true (-344064) (958464) (16384) (8192) (-1015808) (81920) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨112,10⟩ ⟨0,-4⟩ 4) (.leaf ⟨1,0⟩ ⟨112,0⟩ ⟨-1,-12⟩ 6)) (.leaf ⟨1,0⟩ ⟨128,14⟩ ⟨0,0⟩ 3)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨136,18⟩ ⟨2,-12⟩ 3))) (.leaf ⟨1,0⟩ ⟨138,0⟩ ⟨0,0⟩ 4))
private theorem c_30 : checkTwoVarTree true (-344064) (958464) (16384) (8192) (-1015808) (114688) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitY3 t_29 t_30
private theorem c_31 : checkTwoVarTree true (-344064) (958464) (16384) (8192) (-1015808) (98304) (32768) (32768) t_31 = true := combine_splitY3 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨134,12⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨164,-16⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨0,-1⟩ ⟨210,2⟩ ⟨8,-36⟩ 5) (.leaf ⟨1,0⟩ ⟨158,-16⟩ ⟨0,0⟩ 3)))
private theorem c_32 : checkTwoVarTree true (-344064) (974848) (16384) (8192) (-1015808) (98304) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (-344064) (966656) (16384) (16384) (-1015808) (98304) (32768) (32768) t_33 = true := combine_splitY2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitX2 t_28 t_33
private theorem c_34 : checkTwoVarTree true (-360448) (966656) (32768) (16384) (-1015808) (98304) (32768) (32768) t_34 = true := combine_splitX2 (by decide) c_28 c_33
private def t_35 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨216,-78⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨218,-68⟩ ⟨0,0⟩ 4))
private theorem c_35 : checkTwoVarTree true (-360448) (966656) (32768) (16384) (-950272) (98304) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX3 t_34 t_35
private theorem c_36 : checkTwoVarTree true (-360448) (966656) (32768) (16384) (-983040) (98304) (65536) (32768) t_36 = true := combine_splitX3 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .splitY3 t_27 t_36
private theorem c_37 : checkTwoVarTree true (-360448) (966656) (32768) (16384) (-983040) (65536) (65536) (65536) t_37 = true := combine_splitY3 (by decide) c_27 c_36
private def t_38 : TwoVarTree := .splitY2 t_18 t_37
private theorem c_38 : checkTwoVarTree true (-360448) (950272) (32768) (32768) (-983040) (65536) (65536) (65536) t_38 = true := combine_splitY2 (by decide) c_18 c_37
private def t_39 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 .skip (.leaf ⟨112,0⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 2)) (.splitX3 .skip (.leaf ⟨124,38⟩ ⟨0,0⟩ ⟨-1,1⟩ 3))) (.leaf ⟨120,-32⟩ ⟨0,0⟩ ⟨0,1⟩ 2))
private theorem c_39 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-983040) (32768) (65536) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨104,52⟩ ⟨0,-2⟩ ⟨-1,1⟩ 3) (.leaf ⟨98,56⟩ ⟨0,-2⟩ ⟨-1,1⟩ 4)) (.splitY2 .skip (.splitX2 (.leaf ⟨100,52⟩ ⟨-2,-2⟩ ⟨-1,1⟩ 4) (.leaf ⟨100,54⟩ ⟨-2,-2⟩ ⟨-1,1⟩ 5)))))
private theorem c_40 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-1015808) (81920) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 5)) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 4))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨98,2⟩ ⟨0,-2⟩ 4)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨124,10⟩ ⟨1,-8⟩ 5))))))
private theorem c_41 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-1015808) (114688) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY3 t_40 t_41
private theorem c_42 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-1015808) (98304) (32768) (32768) t_42 = true := combine_splitY3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := (.leaf ⟨96,-38⟩ ⟨0,0⟩ ⟨0,1⟩ 2)
private theorem c_43 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-950272) (98304) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitX3 t_42 t_43
private theorem c_44 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-983040) (98304) (65536) (32768) t_44 = true := combine_splitX3 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .splitY3 t_39 t_44
private theorem c_45 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-983040) (65536) (65536) (65536) t_45 = true := combine_splitY3 (by decide) c_39 c_44
private def t_46 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 7) .skip) (.leaf ⟨1,0⟩ ⟨134,0⟩ ⟨0,-1⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 5) .skip) (.leaf ⟨1,0⟩ ⟨130,0⟩ ⟨0,0⟩ 4)))
private theorem c_46 : checkTwoVarTree true (-311296) (958464) (16384) (8192) (-1015808) (32768) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,16⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨116,4⟩ ⟨0,-2⟩ 4)) (.leaf ⟨1,0⟩ ⟨156,-16⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨108,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨136,16⟩ ⟨0,-4⟩ 4)) (.leaf ⟨1,0⟩ ⟨160,-16⟩ ⟨0,0⟩ 3)))
private theorem c_47 : checkTwoVarTree true (-311296) (974848) (16384) (8192) (-1015808) (32768) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitY2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (-311296) (966656) (16384) (16384) (-1015808) (32768) (32768) (32768) t_48 = true := combine_splitY2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨132,8⟩ ⟨0,-2⟩ 5)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨130,4⟩ ⟨0,-2⟩ 6))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨140,30⟩ ⟨0,-5⟩ 4) (.leaf ⟨1,0⟩ ⟨124,10⟩ ⟨1,-5⟩ 5)) (.leaf ⟨1,0⟩ ⟨156,0⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨136,12⟩ ⟨1,-6⟩ 6) (.leaf ⟨1,0⟩ ⟨124,8⟩ ⟨1,-5⟩ 7)) (.leaf ⟨1,0⟩ ⟨156,0⟩ ⟨0,-1⟩ 3))))
private theorem c_49 : checkTwoVarTree true (-278528) (966656) (16384) (16384) (-1015808) (32768) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitX2 t_48 t_49
private theorem c_50 : checkTwoVarTree true (-294912) (966656) (32768) (16384) (-1015808) (32768) (32768) (32768) t_50 = true := combine_splitX2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.leaf ⟨116,-32⟩ ⟨0,0⟩ ⟨0,1⟩ 2)
private theorem c_51 : checkTwoVarTree true (-294912) (966656) (32768) (16384) (-950272) (32768) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitX3 t_50 t_51
private theorem c_52 : checkTwoVarTree true (-294912) (966656) (32768) (16384) (-983040) (32768) (65536) (32768) t_52 = true := combine_splitX3 (by decide) c_50 c_51
private def t_53 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 5) .skip) (.leaf ⟨1,0⟩ ⟨124,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 5) .skip) (.leaf ⟨1,0⟩ ⟨120,0⟩ ⟨0,0⟩ 5)))
private theorem c_53 : checkTwoVarTree true (-311296) (958464) (16384) (8192) (-1015808) (98304) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨110,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨170,54⟩ ⟨3,-12⟩ 4)) (.leaf ⟨1,0⟩ ⟨160,-16⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨114,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨126,8⟩ ⟨0,-4⟩ 4)) (.leaf ⟨1,0⟩ ⟨144,-16⟩ ⟨0,0⟩ 3)))
private theorem c_54 : checkTwoVarTree true (-311296) (974848) (16384) (8192) (-1015808) (98304) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY2 t_53 t_54
private theorem c_55 : checkTwoVarTree true (-311296) (966656) (16384) (16384) (-1015808) (98304) (32768) (32768) t_55 = true := combine_splitY2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨130,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,0⟩ ⟨128,2⟩ ⟨0,-4⟩ 4))) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨124,0⟩ ⟨0,-2⟩ 4) (.leaf ⟨1,0⟩ ⟨132,10⟩ ⟨0,-4⟩ 4))))
private theorem c_56 : checkTwoVarTree true (-278528) (958464) (16384) (8192) (-1015808) (98304) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨130,2⟩ ⟨0,-12⟩ 4) (.leaf ⟨1,0⟩ ⟨122,0⟩ ⟨0,-2⟩ 3)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨128,2⟩ ⟨-1,-6⟩ 3))) (.leaf ⟨1,0⟩ ⟨142,-16⟩ ⟨0,-2⟩ 4)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨132,4⟩ ⟨0,-4⟩ 3)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨122,-4⟩ ⟨0,-4⟩ 4))) (.leaf ⟨1,0⟩ ⟨154,0⟩ ⟨0,-2⟩ 4)))
private theorem c_57 : checkTwoVarTree true (-278528) (974848) (16384) (8192) (-1015808) (98304) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitY2 t_56 t_57
private theorem c_58 : checkTwoVarTree true (-278528) (966656) (16384) (16384) (-1015808) (98304) (32768) (32768) t_58 = true := combine_splitY2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitX2 t_55 t_58
private theorem c_59 : checkTwoVarTree true (-294912) (966656) (32768) (16384) (-1015808) (98304) (32768) (32768) t_59 = true := combine_splitX2 (by decide) c_55 c_58
private def t_60 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨190,-48⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_60 : checkTwoVarTree true (-294912) (966656) (32768) (16384) (-950272) (98304) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitX3 t_59 t_60
private theorem c_61 : checkTwoVarTree true (-294912) (966656) (32768) (16384) (-983040) (98304) (65536) (32768) t_61 = true := combine_splitX3 (by decide) c_59 c_60
private def t_62 : TwoVarTree := .splitY3 t_52 t_61
private theorem c_62 : checkTwoVarTree true (-294912) (966656) (32768) (16384) (-983040) (65536) (65536) (65536) t_62 = true := combine_splitY3 (by decide) c_52 c_61
private def t_63 : TwoVarTree := .splitY2 t_45 t_62
private theorem c_63 : checkTwoVarTree true (-294912) (950272) (32768) (32768) (-983040) (65536) (65536) (65536) t_63 = true := combine_splitY2 (by decide) c_45 c_62
private def t_64 : TwoVarTree := .splitX2 t_38 t_63
private theorem c_64 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (-983040) (65536) (65536) (65536) t_64 = true := combine_splitX2 (by decide) c_38 c_63
private def t_65 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_65 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (-851968) (65536) (65536) (65536) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitX3 t_64 t_65
private theorem c_66 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (-917504) (65536) (131072) (65536) t_66 = true := combine_splitX3 (by decide) c_64 c_65
private def t_67 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨48,-8⟩ ⟨-1,-1⟩ ⟨0,1⟩ 3) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨150,32⟩ ⟨7,-12⟩ 3))) (.leaf ⟨1,0⟩ ⟨92,0⟩ ⟨0,0⟩ 5)) (.splitY2 (.leaf ⟨1,0⟩ ⟨108,32⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 4))))
private theorem c_67 : checkTwoVarTree true (-376832) (925696) (16384) (8192) (-1015808) (147456) (32768) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨114,8⟩ ⟨3,-4⟩ 3)) (.splitX3 .skip (.leaf ⟨0,-1⟩ ⟨218,-14⟩ ⟨12,-37⟩ 2))) (.leaf ⟨0,-1⟩ ⟨214,-12⟩ ⟨11,-37⟩ 3)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨90,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨88,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 6))))
private theorem c_68 : checkTwoVarTree true (-376832) (925696) (16384) (8192) (-1015808) (180224) (32768) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitY3 t_67 t_68
private theorem c_69 : checkTwoVarTree true (-376832) (925696) (16384) (8192) (-1015808) (163840) (32768) (32768) t_69 = true := combine_splitY3 (by decide) c_67 c_68
private def t_70 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨112,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨126,8⟩ ⟨1,-4⟩ 4))) (.splitX3 .skip (.splitX2 (.leaf ⟨0,-1⟩ ⟨218,-30⟩ ⟨10,-31⟩ 3) (.leaf ⟨1,0⟩ ⟨144,20⟩ ⟨6,-12⟩ 4))))
private theorem c_70 : checkTwoVarTree true (-376832) (942080) (16384) (8192) (-1015808) (163840) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitY2 t_69 t_70
private theorem c_71 : checkTwoVarTree true (-376832) (933888) (16384) (16384) (-1015808) (163840) (32768) (32768) t_71 = true := combine_splitY2 (by decide) c_69 c_70
private def t_72 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨84,0⟩ ⟨0,0⟩ 3)) .skip) (.leaf ⟨1,0⟩ ⟨90,8⟩ ⟨0,0⟩ 5)) (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨112,24⟩ ⟨0,0⟩ 6) (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 6))))) (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨114,8⟩ ⟨1,-4⟩ 3)))) .skip)))
private theorem c_72 : checkTwoVarTree true (-344064) (925696) (16384) (8192) (-1015808) (163840) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,-1⟩ ⟨200,-76⟩ ⟨1,-24⟩ 3) (.leaf ⟨0,-1⟩ ⟨200,-36⟩ ⟨-3,-34⟩ 3))) (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨86,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨126,8⟩ ⟨1,-4⟩ 3)) (.splitY2 (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨122,8⟩ ⟨2,-4⟩ 4)))))
private theorem c_73 : checkTwoVarTree true (-344064) (942080) (16384) (8192) (-1015808) (163840) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitY2 t_72 t_73
private theorem c_74 : checkTwoVarTree true (-344064) (933888) (16384) (16384) (-1015808) (163840) (32768) (32768) t_74 = true := combine_splitY2 (by decide) c_72 c_73
private def t_75 : TwoVarTree := .splitX2 t_71 t_74
private theorem c_75 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-1015808) (163840) (32768) (32768) t_75 = true := combine_splitX2 (by decide) c_71 c_74
private def t_76 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨104,40⟩ ⟨0,-4⟩ ⟨-1,1⟩ 5) (.leaf ⟨1,0⟩ ⟨160,-32⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨108,36⟩ ⟨0,0⟩ ⟨-1,1⟩ 4) (.leaf ⟨1,0⟩ ⟨192,26⟩ ⟨2,-2⟩ 6)))
private theorem c_76 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-950272) (163840) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitX3 t_75 t_76
private theorem c_77 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-983040) (163840) (65536) (32768) t_77 = true := combine_splitX3 (by decide) c_75 c_76
private def t_78 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,-1⟩ ⟨218,-16⟩ ⟨13,-37⟩ 2)) .skip) (.splitY3 (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨146,24⟩ ⟨8,-12⟩ 3)))) (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨120,12⟩ ⟨3,-4⟩ 3)) (.splitX3 .skip (.leaf ⟨0,-1⟩ ⟨218,-30⟩ ⟨10,-37⟩ 2)))))) (.splitX3 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨118,2⟩ ⟨6,-9⟩ 3))) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨124,18⟩ ⟨6,-6⟩ 5))) .skip)))
private theorem c_78 : checkTwoVarTree true (-376832) (925696) (16384) (8192) (-1015808) (229376) (32768) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨162,52⟩ ⟨12,-12⟩ 3) (.leaf ⟨0,-1⟩ ⟨216,-28⟩ ⟨9,-35⟩ 4))) (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨126,16⟩ ⟨9,-11⟩ 5) (.leaf ⟨1,0⟩ ⟨156,40⟩ ⟨12,-11⟩ 3)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨124,0⟩ ⟨5,-12⟩ 3)) (.splitX3 .skip (.leaf ⟨0,-1⟩ ⟨218,-36⟩ ⟨12,-37⟩ 2))) (.leaf ⟨1,0⟩ ⟨116,4⟩ ⟨7,-11⟩ 4)))))
private theorem c_79 : checkTwoVarTree true (-376832) (942080) (16384) (8192) (-1015808) (229376) (32768) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitY2 t_78 t_79
private theorem c_80 : checkTwoVarTree true (-376832) (933888) (16384) (16384) (-1015808) (229376) (32768) (32768) t_80 = true := combine_splitY2 (by decide) c_78 c_79
private def t_81 : TwoVarTree := (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨116,8⟩ ⟨1,-4⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 4) .skip) (.splitY3 (.leaf ⟨1,0⟩ ⟨128,4⟩ ⟨4,-12⟩ 4) (.leaf ⟨1,0⟩ ⟨116,8⟩ ⟨0,-4⟩ 6))))) (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨150,36⟩ ⟨8,-18⟩ 4)) (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨126,20⟩ ⟨5,-8⟩ 5) .skip))))))
private theorem c_81 : checkTwoVarTree true (-344064) (933888) (16384) (16384) (-1015808) (229376) (32768) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX2 t_80 t_81
private theorem c_82 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-1015808) (229376) (32768) (32768) t_82 = true := combine_splitX2 (by decide) c_80 c_81
private def t_83 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨144,8⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨144,16⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨174,-48⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨130,0⟩ ⟨4,-12⟩ 4)) (.leaf ⟨1,0⟩ ⟨196,-32⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_83 : checkTwoVarTree true (-376832) (933888) (16384) (16384) (-950272) (229376) (32768) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨114,0⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨1,0⟩ ⟨126,10⟩ ⟨5,-8⟩ 4) (.leaf ⟨1,0⟩ ⟨126,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨172,-16⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨148,18⟩ ⟨5,-14⟩ 5) (.splitY2 (.leaf ⟨1,0⟩ ⟨108,8⟩ ⟨1,-4⟩ 4) (.leaf ⟨1,0⟩ ⟨134,0⟩ ⟨1,-12⟩ 4))) (.leaf ⟨1,0⟩ ⟨164,-16⟩ ⟨0,0⟩ 3)))
private theorem c_84 : checkTwoVarTree true (-344064) (925696) (16384) (8192) (-950272) (229376) (32768) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨168,-48⟩ ⟨0,0⟩ 3)))
private theorem c_85 : checkTwoVarTree true (-344064) (942080) (16384) (8192) (-950272) (229376) (32768) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitY2 t_84 t_85
private theorem c_86 : checkTwoVarTree true (-344064) (933888) (16384) (16384) (-950272) (229376) (32768) (32768) t_86 = true := combine_splitY2 (by decide) c_84 c_85
private def t_87 : TwoVarTree := .splitX2 t_83 t_86
private theorem c_87 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-950272) (229376) (32768) (32768) t_87 = true := combine_splitX2 (by decide) c_83 c_86
private def t_88 : TwoVarTree := .splitX3 t_82 t_87
private theorem c_88 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-983040) (229376) (65536) (32768) t_88 = true := combine_splitX3 (by decide) c_82 c_87
private def t_89 : TwoVarTree := .splitY3 t_77 t_88
private theorem c_89 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-983040) (196608) (65536) (65536) t_89 = true := combine_splitY3 (by decide) c_77 c_88
private def t_90 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,-1⟩ ⟨218,-38⟩ ⟨5,-38⟩ 4) (.leaf ⟨1,0⟩ ⟨168,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨3,-12⟩ 4) (.leaf ⟨1,0⟩ ⟨142,16⟩ ⟨3,-12⟩ 4)) (.leaf ⟨1,0⟩ ⟨180,16⟩ ⟨0,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5))
private theorem c_90 : checkTwoVarTree true (-376832) (966656) (16384) (16384) (-1015808) (163840) (32768) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨136,8⟩ ⟨3,-8⟩ 4)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨136,16⟩ ⟨3,-12⟩ 4))) (.leaf ⟨1,0⟩ ⟨136,0⟩ ⟨0,0⟩ 6)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨134,6⟩ ⟨4,-10⟩ 3)) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨142,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))
private theorem c_91 : checkTwoVarTree true (-344064) (958464) (16384) (8192) (-1015808) (163840) (32768) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,-1⟩ ⟨218,-60⟩ ⟨1,-32⟩ 4) (.leaf ⟨1,0⟩ ⟨154,-16⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨142,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨130,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨150,-16⟩ ⟨0,0⟩ 4)))
private theorem c_92 : checkTwoVarTree true (-344064) (974848) (16384) (8192) (-1015808) (163840) (32768) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitY2 t_91 t_92
private theorem c_93 : checkTwoVarTree true (-344064) (966656) (16384) (16384) (-1015808) (163840) (32768) (32768) t_93 = true := combine_splitY2 (by decide) c_91 c_92
private def t_94 : TwoVarTree := .splitX2 t_90 t_93
private theorem c_94 : checkTwoVarTree true (-360448) (966656) (32768) (16384) (-1015808) (163840) (32768) (32768) t_94 = true := combine_splitX2 (by decide) c_90 c_93
private def t_95 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨208,-68⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨204,-48⟩ ⟨0,0⟩ 7))
private theorem c_95 : checkTwoVarTree true (-360448) (966656) (32768) (16384) (-950272) (163840) (32768) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitX3 t_94 t_95
private theorem c_96 : checkTwoVarTree true (-360448) (966656) (32768) (16384) (-983040) (163840) (65536) (32768) t_96 = true := combine_splitX3 (by decide) c_94 c_95
private def t_97 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨7,-12⟩ 4) (.leaf ⟨1,0⟩ ⟨142,16⟩ ⟨8,-14⟩ 4)) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨136,4⟩ ⟨8,-12⟩ 4) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨136,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨126,0⟩ ⟨0,0⟩ 4)))) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_97 : checkTwoVarTree true (-376832) (966656) (16384) (16384) (-1015808) (229376) (32768) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨148,8⟩ ⟨0,0⟩ 4) (.leaf ⟨0,-1⟩ ⟨208,-52⟩ ⟨7,-27⟩ 3))) (.splitX3 .skip (.splitX2 (.leaf ⟨0,-1⟩ ⟨218,-66⟩ ⟨7,-30⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨140,8⟩ ⟨5,-12⟩ 4) (.leaf ⟨1,0⟩ ⟨138,16⟩ ⟨1,-4⟩ 5)) (.leaf ⟨1,0⟩ ⟨132,0⟩ ⟨0,0⟩ 4)))))
private theorem c_98 : checkTwoVarTree true (-344064) (958464) (16384) (8192) (-1015808) (229376) (32768) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨168,16⟩ ⟨5,-7⟩ 3) (.leaf ⟨1,0⟩ ⟨134,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨146,-16⟩ ⟨0,0⟩ 5)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨168,16⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨152,14⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_99 : checkTwoVarTree true (-344064) (974848) (16384) (8192) (-1015808) (229376) (32768) (32768) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitY2 t_98 t_99
private theorem c_100 : checkTwoVarTree true (-344064) (966656) (16384) (16384) (-1015808) (229376) (32768) (32768) t_100 = true := combine_splitY2 (by decide) c_98 c_99
private def t_101 : TwoVarTree := .splitX2 t_97 t_100
private theorem c_101 : checkTwoVarTree true (-360448) (966656) (32768) (16384) (-1015808) (229376) (32768) (32768) t_101 = true := combine_splitX2 (by decide) c_97 c_100
private def t_102 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_102 : checkTwoVarTree true (-360448) (966656) (32768) (16384) (-950272) (229376) (32768) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitX3 t_101 t_102
private theorem c_103 : checkTwoVarTree true (-360448) (966656) (32768) (16384) (-983040) (229376) (65536) (32768) t_103 = true := combine_splitX3 (by decide) c_101 c_102
private def t_104 : TwoVarTree := .splitY3 t_96 t_103
private theorem c_104 : checkTwoVarTree true (-360448) (966656) (32768) (16384) (-983040) (196608) (65536) (65536) t_104 = true := combine_splitY3 (by decide) c_96 c_103
private def t_105 : TwoVarTree := .splitY2 t_89 t_104
private theorem c_105 : checkTwoVarTree true (-360448) (950272) (32768) (32768) (-983040) (196608) (65536) (65536) t_105 = true := combine_splitY2 (by decide) c_89 c_104
private def t_106 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 6))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨102,0⟩ ⟨0,-8⟩ 4)) .skip)))) (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨124,8⟩ ⟨3,-12⟩ 4)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨92,0⟩ ⟨0,0⟩ 8)))) .skip)))
private theorem c_106 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-1015808) (163840) (32768) (32768) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨106,44⟩ ⟨0,-4⟩ ⟨-1,1⟩ 3) (.leaf ⟨90,62⟩ ⟨0,-2⟩ ⟨-1,1⟩ 3)) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6))
private theorem c_107 : checkTwoVarTree true (-311296) (933888) (16384) (16384) (-950272) (163840) (32768) (32768) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨118,50⟩ ⟨0,0⟩ ⟨-1,1⟩ 2) (.splitX3 (.leaf ⟨96,64⟩ ⟨0,-4⟩ ⟨-1,1⟩ 5) (.leaf ⟨1,0⟩ ⟨146,-16⟩ ⟨0,-2⟩ 4))) (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨130,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨132,0⟩ ⟨0,-1⟩ 4)) (.leaf ⟨1,0⟩ ⟨168,-32⟩ ⟨0,0⟩ 3))))
private theorem c_108 : checkTwoVarTree true (-278528) (933888) (16384) (16384) (-950272) (163840) (32768) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitX2 t_107 t_108
private theorem c_109 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-950272) (163840) (32768) (32768) t_109 = true := combine_splitX2 (by decide) c_107 c_108
private def t_110 : TwoVarTree := .splitX3 t_106 t_109
private theorem c_110 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-983040) (163840) (65536) (32768) t_110 = true := combine_splitX3 (by decide) c_106 c_109
private def t_111 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨118,4⟩ ⟨3,-11⟩ 6) .skip)) .skip)) .skip)) .skip)
private theorem c_111 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-1015808) (229376) (32768) (32768) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨138,22⟩ ⟨4,-12⟩ 5) (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨162,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨130,32⟩ ⟨8,-11⟩ 5) (.leaf ⟨1,0⟩ ⟨134,14⟩ ⟨4,-12⟩ 4)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨150,0⟩ ⟨0,0⟩ 4)))
private theorem c_112 : checkTwoVarTree true (-311296) (925696) (16384) (8192) (-950272) (229376) (32768) (32768) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨134,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨124,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨200,-32⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨130,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨142,8⟩ ⟨3,-12⟩ 4)) (.leaf ⟨1,0⟩ ⟨160,-32⟩ ⟨0,0⟩ 3)))
private theorem c_113 : checkTwoVarTree true (-311296) (942080) (16384) (8192) (-950272) (229376) (32768) (32768) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := .splitY2 t_112 t_113
private theorem c_114 : checkTwoVarTree true (-311296) (933888) (16384) (16384) (-950272) (229376) (32768) (32768) t_114 = true := combine_splitY2 (by decide) c_112 c_113
private def t_115 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨102,10⟩ ⟨4,-8⟩ 5) (.leaf ⟨1,0⟩ ⟨100,0⟩ ⟨2,-4⟩ 4)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨104,2⟩ ⟨2,-8⟩ 4))) (.leaf ⟨1,0⟩ ⟨156,0⟩ ⟨0,-2⟩ 5)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨102,4⟩ ⟨4,-8⟩ 5)) .skip) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 7)))
private theorem c_115 : checkTwoVarTree true (-278528) (925696) (16384) (8192) (-950272) (229376) (32768) (32768) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨118,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨144,18⟩ ⟨2,-5⟩ 4)) (.leaf ⟨1,0⟩ ⟨158,-32⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨2,-12⟩ 5) (.splitY2 (.leaf ⟨1,0⟩ ⟨130,26⟩ ⟨5,-8⟩ 4) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨3,-9⟩ 3))) (.leaf ⟨1,0⟩ ⟨170,-16⟩ ⟨0,0⟩ 4)))
private theorem c_116 : checkTwoVarTree true (-278528) (942080) (16384) (8192) (-950272) (229376) (32768) (32768) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := .splitY2 t_115 t_116
private theorem c_117 : checkTwoVarTree true (-278528) (933888) (16384) (16384) (-950272) (229376) (32768) (32768) t_117 = true := combine_splitY2 (by decide) c_115 c_116
private def t_118 : TwoVarTree := .splitX2 t_114 t_117
private theorem c_118 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-950272) (229376) (32768) (32768) t_118 = true := combine_splitX2 (by decide) c_114 c_117
private def t_119 : TwoVarTree := .splitX3 t_111 t_118
private theorem c_119 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-983040) (229376) (65536) (32768) t_119 = true := combine_splitX3 (by decide) c_111 c_118
private def t_120 : TwoVarTree := .splitY3 t_110 t_119
private theorem c_120 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-983040) (196608) (65536) (65536) t_120 = true := combine_splitY3 (by decide) c_110 c_119
private def t_121 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨120,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨114,0⟩ ⟨0,0⟩ 4))) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨118,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨130,4⟩ ⟨1,-10⟩ 4))))
private theorem c_121 : checkTwoVarTree true (-311296) (958464) (16384) (8192) (-1015808) (163840) (32768) (32768) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨116,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨132,0⟩ ⟨0,-12⟩ 4)) (.leaf ⟨1,0⟩ ⟨164,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨120,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨130,0⟩ ⟨1,-12⟩ 4)) (.leaf ⟨1,0⟩ ⟨152,0⟩ ⟨0,0⟩ 4)))
private theorem c_122 : checkTwoVarTree true (-311296) (974848) (16384) (8192) (-1015808) (163840) (32768) (32768) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := .splitY2 t_121 t_122
private theorem c_123 : checkTwoVarTree true (-311296) (966656) (16384) (16384) (-1015808) (163840) (32768) (32768) t_123 = true := combine_splitY2 (by decide) c_121 c_122
private def t_124 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨120,0⟩ ⟨0,-4⟩ 4) (.leaf ⟨1,0⟩ ⟨134,18⟩ ⟨2,-4⟩ 5))) (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨120,2⟩ ⟨2,-12⟩ 4) (.leaf ⟨1,0⟩ ⟨116,0⟩ ⟨0,-2⟩ 3)) (.splitY2 (.leaf ⟨1,0⟩ ⟨136,16⟩ ⟨3,-12⟩ 5) (.leaf ⟨1,0⟩ ⟨134,10⟩ ⟨2,-4⟩ 4)))))
private theorem c_124 : checkTwoVarTree true (-278528) (958464) (16384) (8192) (-1015808) (163840) (32768) (32768) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨126,10⟩ ⟨1,-4⟩ 5) .skip) (.leaf ⟨1,0⟩ ⟨152,0⟩ ⟨0,-2⟩ 4)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_125 : checkTwoVarTree true (-278528) (974848) (16384) (8192) (-1015808) (163840) (32768) (32768) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := .splitY2 t_124 t_125
private theorem c_126 : checkTwoVarTree true (-278528) (966656) (16384) (16384) (-1015808) (163840) (32768) (32768) t_126 = true := combine_splitY2 (by decide) c_124 c_125
private def t_127 : TwoVarTree := .splitX2 t_123 t_126
private theorem c_127 : checkTwoVarTree true (-294912) (966656) (32768) (16384) (-1015808) (163840) (32768) (32768) t_127 = true := combine_splitX2 (by decide) c_123 c_126
private def t_128 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨162,-16⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨184,-40⟩ ⟨0,0⟩ 3)))
private theorem c_128 : checkTwoVarTree true (-294912) (966656) (32768) (16384) (-950272) (163840) (32768) (32768) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := .splitX3 t_127 t_128
private theorem c_129 : checkTwoVarTree true (-294912) (966656) (32768) (16384) (-983040) (163840) (65536) (32768) t_129 = true := combine_splitX3 (by decide) c_127 c_128
private def t_130 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,-1⟩ ⟨198,-74⟩ ⟨-3,-30⟩ 3) (.leaf ⟨1,0⟩ ⟨136,18⟩ ⟨4,-12⟩ 6))) (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨136,22⟩ ⟨6,-12⟩ 3) .skip) (.leaf ⟨1,0⟩ ⟨132,0⟩ ⟨4,-12⟩ 4)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨122,0⟩ ⟨3,-12⟩ 4)))))
private theorem c_130 : checkTwoVarTree true (-311296) (958464) (16384) (8192) (-1015808) (229376) (32768) (32768) t_130 = true := by decide +kernel
private def t_131 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨142,20⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨1,0⟩ ⟨148,4⟩ ⟨0,0⟩ 5)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨140,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨132,0⟩ ⟨0,0⟩ 4))))
private theorem c_131 : checkTwoVarTree true (-311296) (974848) (16384) (8192) (-1015808) (229376) (32768) (32768) t_131 = true := by decide +kernel
private def t_132 : TwoVarTree := .splitY2 t_130 t_131
private theorem c_132 : checkTwoVarTree true (-311296) (966656) (16384) (16384) (-1015808) (229376) (32768) (32768) t_132 = true := combine_splitY2 (by decide) c_130 c_131
private def t_133 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨100,2⟩ ⟨2,-4⟩ 5) (.leaf ⟨1,0⟩ ⟨120,8⟩ ⟨1,-4⟩ 3)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨-1,-12⟩ 5)))) (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨114,2⟩ ⟨3,-10⟩ 4)) .skip))) (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨136,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨152,20⟩ ⟨1,-2⟩ 4))) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨136,8⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨2,-5⟩ 6)))))
private theorem c_133 : checkTwoVarTree true (-278528) (966656) (16384) (16384) (-1015808) (229376) (32768) (32768) t_133 = true := by decide +kernel
private def t_134 : TwoVarTree := .splitX2 t_132 t_133
private theorem c_134 : checkTwoVarTree true (-294912) (966656) (32768) (16384) (-1015808) (229376) (32768) (32768) t_134 = true := combine_splitX2 (by decide) c_132 c_133
private def t_135 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,0⟩ ⟨170,-32⟩ ⟨0,0⟩ 4)))
private theorem c_135 : checkTwoVarTree true (-294912) (966656) (32768) (16384) (-950272) (229376) (32768) (32768) t_135 = true := by decide +kernel
private def t_136 : TwoVarTree := .splitX3 t_134 t_135
private theorem c_136 : checkTwoVarTree true (-294912) (966656) (32768) (16384) (-983040) (229376) (65536) (32768) t_136 = true := combine_splitX3 (by decide) c_134 c_135
private def t_137 : TwoVarTree := .splitY3 t_129 t_136
private theorem c_137 : checkTwoVarTree true (-294912) (966656) (32768) (16384) (-983040) (196608) (65536) (65536) t_137 = true := combine_splitY3 (by decide) c_129 c_136
private def t_138 : TwoVarTree := .splitY2 t_120 t_137
private theorem c_138 : checkTwoVarTree true (-294912) (950272) (32768) (32768) (-983040) (196608) (65536) (65536) t_138 = true := combine_splitY2 (by decide) c_120 c_137
private def t_139 : TwoVarTree := .splitX2 t_105 t_138
private theorem c_139 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (-983040) (196608) (65536) (65536) t_139 = true := combine_splitX2 (by decide) c_105 c_138
private def t_140 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_140 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (-851968) (196608) (65536) (65536) t_140 = true := by decide +kernel
private def t_141 : TwoVarTree := .splitX3 t_139 t_140
private theorem c_141 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (-917504) (196608) (131072) (65536) t_141 = true := combine_splitX3 (by decide) c_139 c_140
private def t_142 : TwoVarTree := .splitY3 t_66 t_141
private theorem c_142 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (-917504) (131072) (131072) (131072) t_142 = true := combine_splitY3 (by decide) c_66 c_141

def s3_tree_61 : TwoVarTree := t_142
theorem s3_cert_61 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (-917504) (131072) (131072) (131072) s3_tree_61 = true := c_142

end DualSmale
