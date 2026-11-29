import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree false (131072) (851968) (131072) (65536) (-983040) (-360448) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 .skip (.splitY3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 7) (.leaf ⟨-1,0⟩ ⟨0,1⟩ ⟨128,6⟩ 6))))) (.splitX3 .skip (.splitY3 .skip (.splitY2 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6))))))
private theorem c_1 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-1015808) (-376832) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .skip
private theorem c_2 : checkTwoVarTree false (65536) (950272) (65536) (32768) (-1015808) (-344064) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨136,-16⟩ ⟨1,0⟩ 4)) (.splitY3 (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨126,-32⟩ 4)) (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨142,-20⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨1,0⟩ 3)))))))
private theorem c_3 : checkTwoVarTree false (32768) (1015808) (32768) (32768) (-1015808) (-344064) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨126,-34⟩ 4)) (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨126,-36⟩ 3)))) (.splitY2 .skip (.splitX2 (.splitY2 (.leaf ⟨0,2⟩ ⟨180,56⟩ ⟨1,1⟩ 5) (.leaf ⟨0,0⟩ ⟨96,-8⟩ ⟨1,0⟩ 5)) (.splitY2 (.leaf ⟨0,0⟩ ⟨184,48⟩ ⟨1,1⟩ 6) (.leaf ⟨0,0⟩ ⟨122,-34⟩ ⟨1,0⟩ 4))))))
private theorem c_4 : checkTwoVarTree false (98304) (1015808) (32768) (32768) (-1015808) (-344064) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX2 t_3 t_4
private theorem c_5 : checkTwoVarTree false (65536) (1015808) (65536) (32768) (-1015808) (-344064) (32768) (16384) t_5 = true := combine_splitX2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitY2 t_2 t_5
private theorem c_6 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-1015808) (-344064) (32768) (16384) t_6 = true := combine_splitY2 (by decide) c_2 c_5
private def t_7 : TwoVarTree := .splitY3 t_1 t_6
private theorem c_7 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-1015808) (-360448) (32768) (32768) t_7 = true := combine_splitY3 (by decide) c_1 c_6
private def t_8 : TwoVarTree := (.splitY3 (.splitX2 .skip (.splitX3 .skip (.leaf ⟨176,-20⟩ ⟨0,0⟩ ⟨-1,0⟩ 2))) (.splitX2 (.splitX3 .skip (.leaf ⟨184,-22⟩ ⟨0,0⟩ ⟨-1,0⟩ 2)) (.splitX3 .skip (.leaf ⟨184,-22⟩ ⟨0,0⟩ ⟨-1,0⟩ 2))))
private theorem c_8 : checkTwoVarTree false (65536) (950272) (65536) (32768) (-950272) (-360448) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨0,2⟩ ⟨174,54⟩ ⟨1,1⟩ 4)) (.leaf ⟨0,2⟩ ⟨174,50⟩ ⟨1,1⟩ 3)) (.splitY2 (.splitY3 .skip (.leaf ⟨0,2⟩ ⟨168,48⟩ ⟨1,1⟩ 4)) (.leaf ⟨0,2⟩ ⟨174,48⟩ ⟨1,1⟩ 4)))) (.splitX3 .skip (.leaf ⟨176,-14⟩ ⟨0,0⟩ ⟨-1,0⟩ 2)))
private theorem c_9 : checkTwoVarTree false (16384) (991232) (16384) (8192) (-950272) (-360448) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 3))) (.splitX2 (.leaf ⟨0,2⟩ ⟨190,64⟩ ⟨1,1⟩ 3) (.leaf ⟨0,2⟩ ⟨194,60⟩ ⟨1,1⟩ 4)))
private theorem c_10 : checkTwoVarTree false (16384) (1007616) (16384) (8192) (-950272) (-376832) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨156,66⟩ ⟨0,1⟩ 3) (.leaf ⟨0,2⟩ ⟨190,64⟩ ⟨1,1⟩ 3)) (.splitY2 (.splitY3 .skip (.leaf ⟨0,2⟩ ⟨182,58⟩ ⟨1,1⟩ 3)) (.splitY3 (.leaf ⟨0,2⟩ ⟨182,54⟩ ⟨1,1⟩ 3) (.leaf ⟨0,0⟩ ⟨106,-8⟩ ⟨1,0⟩ 6)))) (.leaf ⟨168,-24⟩ ⟨0,0⟩ ⟨-1,0⟩ 2))
private theorem c_11 : checkTwoVarTree false (16384) (1007616) (16384) (8192) (-950272) (-344064) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY3 t_10 t_11
private theorem c_12 : checkTwoVarTree false (16384) (1007616) (16384) (8192) (-950272) (-360448) (32768) (32768) t_12 = true := combine_splitY3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitY2 t_9 t_12
private theorem c_13 : checkTwoVarTree false (16384) (999424) (16384) (16384) (-950272) (-360448) (32768) (32768) t_13 = true := combine_splitY2 (by decide) c_9 c_12
private def t_14 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2)) (.splitX2 (.leaf ⟨0,2⟩ ⟨180,38⟩ ⟨1,1⟩ 5) (.leaf ⟨0,2⟩ ⟨178,26⟩ ⟨1,1⟩ 4)))) (.splitX3 .skip (.leaf ⟨180,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2)))
private theorem c_14 : checkTwoVarTree false (49152) (991232) (16384) (8192) (-950272) (-360448) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 .skip (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 4))) (.splitX2 (.leaf ⟨0,2⟩ ⟨204,54⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨170,48⟩ ⟨1,1⟩ 4))) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,2⟩ ⟨166,48⟩ ⟨1,1⟩ 5) (.splitY3 (.leaf ⟨0,2⟩ ⟨182,52⟩ ⟨1,1⟩ 3) (.leaf ⟨140,40⟩ ⟨0,-6⟩ ⟨-1,0⟩ 3))) (.leaf ⟨0,2⟩ ⟨178,36⟩ ⟨1,1⟩ 6)) (.leaf ⟨168,-24⟩ ⟨0,0⟩ ⟨-1,0⟩ 2)))
private theorem c_15 : checkTwoVarTree false (49152) (1007616) (16384) (8192) (-950272) (-360448) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY2 t_14 t_15
private theorem c_16 : checkTwoVarTree false (49152) (999424) (16384) (16384) (-950272) (-360448) (32768) (32768) t_16 = true := combine_splitY2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitX2 t_13 t_16
private theorem c_17 : checkTwoVarTree false (32768) (999424) (32768) (16384) (-950272) (-360448) (32768) (32768) t_17 = true := combine_splitX2 (by decide) c_13 c_16
private def t_18 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,2⟩ ⟨184,58⟩ ⟨1,1⟩ 3) (.leaf ⟨0,0⟩ ⟨100,0⟩ ⟨1,0⟩ 8)) (.leaf ⟨0,2⟩ ⟨186,64⟩ ⟨1,1⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨122,-16⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨122,-16⟩ ⟨1,0⟩ 4)))
private theorem c_18 : checkTwoVarTree false (16384) (1024000) (16384) (8192) (-950272) (-376832) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨136,36⟩ ⟨0,-4⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨126,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨124,0⟩ ⟨1,0⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨106,-8⟩ ⟨1,0⟩ 6) (.leaf ⟨0,0⟩ ⟨138,-16⟩ ⟨1,0⟩ 3))) (.leaf ⟨0,0⟩ ⟨132,0⟩ ⟨1,0⟩ 4))
private theorem c_19 : checkTwoVarTree false (16384) (1024000) (16384) (8192) (-950272) (-344064) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY3 t_18 t_19
private theorem c_20 : checkTwoVarTree false (16384) (1024000) (16384) (8192) (-950272) (-360448) (32768) (32768) t_20 = true := combine_splitY3 (by decide) c_18 c_19
private def t_21 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨122,-8⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨130,-16⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4)) (.splitX3 (.leaf ⟨1,3⟩ ⟨134,-4⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 2)))
private theorem c_21 : checkTwoVarTree false (16384) (1040384) (16384) (8192) (-950272) (-360448) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY2 t_20 t_21
private theorem c_22 : checkTwoVarTree false (16384) (1032192) (16384) (16384) (-950272) (-360448) (32768) (32768) t_22 = true := combine_splitY2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨192,62⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨204,56⟩ ⟨1,1⟩ 5)) (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨76,-8⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,-28⟩ ⟨1,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨132,-34⟩ ⟨1,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨74,0⟩ ⟨1,0⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨84,-12⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨100,-16⟩ ⟨1,0⟩ 3))))
private theorem c_23 : checkTwoVarTree false (49152) (1024000) (16384) (8192) (-950272) (-376832) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨72,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨74,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨118,-16⟩ ⟨1,0⟩ 4)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨76,-8⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨72,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨136,54⟩ ⟨0,-4⟩ ⟨-1,0⟩ 3)) (.splitY3 (.leaf ⟨0,0⟩ ⟨82,-8⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨1,0⟩ 4))))
private theorem c_24 : checkTwoVarTree false (49152) (1024000) (16384) (8192) (-966656) (-344064) (16384) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.leaf ⟨0,0⟩ ⟨136,-16⟩ ⟨1,0⟩ 4)
private theorem c_25 : checkTwoVarTree false (49152) (1024000) (16384) (8192) (-933888) (-344064) (16384) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX3 t_24 t_25
private theorem c_26 : checkTwoVarTree false (49152) (1024000) (16384) (8192) (-950272) (-344064) (32768) (16384) t_26 = true := combine_splitX3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitY3 t_23 t_26
private theorem c_27 : checkTwoVarTree false (49152) (1024000) (16384) (8192) (-950272) (-360448) (32768) (32768) t_27 = true := combine_splitY3 (by decide) c_23 c_26
private def t_28 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨66,0⟩ ⟨1,0⟩ 6) (.leaf ⟨0,0⟩ ⟨76,0⟩ ⟨1,0⟩ 3)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,1⟩ ⟨120,2⟩ 3) (.leaf ⟨0,0⟩ ⟨66,0⟩ ⟨1,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨70,0⟩ ⟨1,0⟩ 6)) (.leaf ⟨0,0⟩ ⟨112,-24⟩ ⟨1,0⟩ 3))) (.leaf ⟨0,2⟩ ⟨134,-20⟩ ⟨1,0⟩ 3))
private theorem c_28 : checkTwoVarTree false (49152) (1040384) (16384) (8192) (-950272) (-376832) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitX3 (.leaf ⟨0,0⟩ ⟨130,-16⟩ ⟨1,0⟩ 6) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3))
private theorem c_29 : checkTwoVarTree false (49152) (1040384) (16384) (8192) (-950272) (-344064) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY3 t_28 t_29
private theorem c_30 : checkTwoVarTree false (49152) (1040384) (16384) (8192) (-950272) (-360448) (32768) (32768) t_30 = true := combine_splitY3 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .splitY2 t_27 t_30
private theorem c_31 : checkTwoVarTree false (49152) (1032192) (16384) (16384) (-950272) (-360448) (32768) (32768) t_31 = true := combine_splitY2 (by decide) c_27 c_30
private def t_32 : TwoVarTree := .splitX2 t_22 t_31
private theorem c_32 : checkTwoVarTree false (32768) (1032192) (32768) (16384) (-950272) (-360448) (32768) (32768) t_32 = true := combine_splitX2 (by decide) c_22 c_31
private def t_33 : TwoVarTree := .splitY2 t_17 t_32
private theorem c_33 : checkTwoVarTree false (32768) (1015808) (32768) (32768) (-950272) (-360448) (32768) (32768) t_33 = true := combine_splitY2 (by decide) c_17 c_32
private def t_34 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨208,-52⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨196,-8⟩ ⟨1,1⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨154,32⟩ ⟨1,1⟩ 6)))) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨188,32⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨186,32⟩ ⟨1,1⟩ 4))))
private theorem c_34 : checkTwoVarTree false (81920) (991232) (16384) (8192) (-950272) (-360448) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 .skip (.splitX3 .skip (.splitX2 (.leaf ⟨0,2⟩ ⟨178,30⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨166,32⟩ ⟨1,1⟩ 4)))) (.splitX2 (.leaf ⟨0,0⟩ ⟨188,32⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨184,32⟩ ⟨1,1⟩ 4))) (.splitX3 (.splitX2 (.leaf ⟨0,4⟩ ⟨184,28⟩ ⟨1,1⟩ 6) (.splitY2 (.leaf ⟨0,2⟩ ⟨170,26⟩ ⟨1,1⟩ 5) (.leaf ⟨0,4⟩ ⟨188,32⟩ ⟨1,1⟩ 4))) (.leaf ⟨0,0⟩ ⟨194,64⟩ ⟨1,1⟩ 5)))
private theorem c_35 : checkTwoVarTree false (81920) (1007616) (16384) (8192) (-950272) (-360448) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitY2 t_34 t_35
private theorem c_36 : checkTwoVarTree false (81920) (999424) (16384) (16384) (-950272) (-360448) (32768) (32768) t_36 = true := combine_splitY2 (by decide) c_34 c_35
private def t_37 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨118,0⟩ 4) (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,14⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,8⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨182,8⟩ ⟨1,1⟩ 7))))
private theorem c_37 : checkTwoVarTree false (114688) (991232) (16384) (8192) (-950272) (-376832) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 .skip (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨174,20⟩ ⟨1,1⟩ 5))) (.splitY2 .skip (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨164,16⟩ ⟨1,1⟩ 5)))) (.splitX2 (.leaf ⟨0,0⟩ ⟨196,24⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨182,32⟩ ⟨1,1⟩ 6)))
private theorem c_38 : checkTwoVarTree false (114688) (991232) (16384) (8192) (-950272) (-344064) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY3 t_37 t_38
private theorem c_39 : checkTwoVarTree false (114688) (991232) (16384) (8192) (-950272) (-360448) (32768) (32768) t_39 = true := combine_splitY3 (by decide) c_37 c_38
private def t_40 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨120,16⟩ 6)) (.splitX3 .skip (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨122,4⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨116,2⟩ 4)))) (.splitX2 (.leaf ⟨0,0⟩ ⟨188,32⟩ ⟨1,1⟩ 5) (.leaf ⟨0,0⟩ ⟨178,32⟩ ⟨1,1⟩ 5)))
private theorem c_40 : checkTwoVarTree false (114688) (1007616) (16384) (8192) (-950272) (-376832) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨180,32⟩ ⟨1,1⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨188,6⟩ ⟨1,1⟩ 5) (.leaf ⟨0,0⟩ ⟨176,32⟩ ⟨1,1⟩ 4))) (.leaf ⟨0,0⟩ ⟨196,64⟩ ⟨1,1⟩ 8))
private theorem c_41 : checkTwoVarTree false (114688) (1007616) (16384) (8192) (-950272) (-344064) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY3 t_40 t_41
private theorem c_42 : checkTwoVarTree false (114688) (1007616) (16384) (8192) (-950272) (-360448) (32768) (32768) t_42 = true := combine_splitY3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitY2 t_39 t_42
private theorem c_43 : checkTwoVarTree false (114688) (999424) (16384) (16384) (-950272) (-360448) (32768) (32768) t_43 = true := combine_splitY2 (by decide) c_39 c_42
private def t_44 : TwoVarTree := .splitX2 t_36 t_43
private theorem c_44 : checkTwoVarTree false (98304) (999424) (32768) (16384) (-950272) (-360448) (32768) (32768) t_44 = true := combine_splitX2 (by decide) c_36 c_43
private def t_45 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨184,40⟩ ⟨1,1⟩ 3) (.leaf ⟨0,0⟩ ⟨182,32⟩ ⟨1,1⟩ 4)) (.leaf ⟨0,0⟩ ⟨190,64⟩ ⟨1,1⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨192,64⟩ ⟨1,1⟩ 3) (.leaf ⟨0,0⟩ ⟨192,48⟩ ⟨1,1⟩ 3)) (.leaf ⟨3,9⟩ ⟨142,-22⟩ ⟨1,0⟩ 4)))
private theorem c_45 : checkTwoVarTree false (81920) (1024000) (16384) (8192) (-950272) (-360448) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨198,64⟩ ⟨1,1⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨92,-4⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨108,-16⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)))
private theorem c_46 : checkTwoVarTree false (81920) (1040384) (16384) (8192) (-950272) (-360448) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitY2 t_45 t_46
private theorem c_47 : checkTwoVarTree false (81920) (1032192) (16384) (16384) (-950272) (-360448) (32768) (32768) t_47 = true := combine_splitY2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨184,32⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨192,32⟩ ⟨1,1⟩ 5)) (.leaf ⟨0,0⟩ ⟨192,64⟩ ⟨1,1⟩ 6)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨180,56⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨190,56⟩ ⟨1,1⟩ 4)) (.leaf ⟨0,4⟩ ⟨110,-16⟩ ⟨1,0⟩ 5))) (.leaf ⟨-1,1⟩ ⟨218,74⟩ ⟨0,1⟩ 3))
private theorem c_48 : checkTwoVarTree false (114688) (1032192) (16384) (16384) (-950272) (-360448) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX2 t_47 t_48
private theorem c_49 : checkTwoVarTree false (98304) (1032192) (32768) (16384) (-950272) (-360448) (32768) (32768) t_49 = true := combine_splitX2 (by decide) c_47 c_48
private def t_50 : TwoVarTree := .splitY2 t_44 t_49
private theorem c_50 : checkTwoVarTree false (98304) (1015808) (32768) (32768) (-950272) (-360448) (32768) (32768) t_50 = true := combine_splitY2 (by decide) c_44 c_49
private def t_51 : TwoVarTree := .splitX2 t_33 t_50
private theorem c_51 : checkTwoVarTree false (65536) (1015808) (65536) (32768) (-950272) (-360448) (32768) (32768) t_51 = true := combine_splitX2 (by decide) c_33 c_50
private def t_52 : TwoVarTree := .splitY2 t_8 t_51
private theorem c_52 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-950272) (-360448) (32768) (32768) t_52 = true := combine_splitY2 (by decide) c_8 c_51
private def t_53 : TwoVarTree := .splitX3 t_7 t_52
private theorem c_53 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-983040) (-360448) (65536) (32768) t_53 = true := combine_splitX3 (by decide) c_7 c_52
private def t_54 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 .skip (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨0,1⟩ ⟨128,-6⟩ 6))) (.splitX3 .skip (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨0,1⟩ ⟨128,0⟩ 5)))))
private theorem c_54 : checkTwoVarTree false (196608) (983040) (65536) (65536) (-1015808) (-376832) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .skip
private theorem c_55 : checkTwoVarTree false (196608) (950272) (65536) (32768) (-1015808) (-344064) (32768) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨-1,0⟩ ⟨0,1⟩ ⟨112,-10⟩ 5) (.leaf ⟨-1,0⟩ ⟨0,1⟩ ⟨112,-16⟩ 4))) (.splitY2 .skip (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨182,40⟩ ⟨1,1⟩ 5) (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,-4⟩ 5))) (.splitY2 (.leaf ⟨0,0⟩ ⟨184,32⟩ ⟨1,1⟩ 5) (.leaf ⟨0,0⟩ ⟨188,64⟩ ⟨1,1⟩ 3))))))
private theorem c_56 : checkTwoVarTree false (163840) (1015808) (32768) (32768) (-1015808) (-344064) (32768) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitY2 (.leaf ⟨-1,0⟩ ⟨0,1⟩ ⟨120,-10⟩ 6) (.leaf ⟨-1,0⟩ ⟨0,1⟩ ⟨112,-32⟩ 5)) (.splitY2 (.splitX2 (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,10⟩ 3)) (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,8⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨190,40⟩ ⟨1,1⟩ 6) .skip) (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,-6⟩ 3))))))
private theorem c_57 : checkTwoVarTree false (229376) (1015808) (32768) (32768) (-1015808) (-344064) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX2 t_56 t_57
private theorem c_58 : checkTwoVarTree false (196608) (1015808) (65536) (32768) (-1015808) (-344064) (32768) (16384) t_58 = true := combine_splitX2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitY2 t_55 t_58
private theorem c_59 : checkTwoVarTree false (196608) (983040) (65536) (65536) (-1015808) (-344064) (32768) (16384) t_59 = true := combine_splitY2 (by decide) c_55 c_58
private def t_60 : TwoVarTree := .splitY3 t_54 t_59
private theorem c_60 : checkTwoVarTree false (196608) (983040) (65536) (65536) (-1015808) (-360448) (32768) (32768) t_60 = true := combine_splitY3 (by decide) c_54 c_59
private def t_61 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 .skip (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,18⟩ 3) (.leafQ3 6))) (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,10⟩ 4)))) (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,0⟩ 5)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,20⟩ 5) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨110,6⟩ 4))))))
private theorem c_61 : checkTwoVarTree false (163840) (950272) (32768) (32768) (-950272) (-376832) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitY2 .skip (.splitX2 .skip (.leafQ3 5)))) (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 4) (.leafQ3 4))) (.splitY2 (.splitX2 .skip (.leafQ3 4)) (.splitX2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,18⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨110,0⟩ 4)) (.leafQ3 5)))))
private theorem c_62 : checkTwoVarTree false (229376) (950272) (32768) (32768) (-950272) (-376832) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitX2 t_61 t_62
private theorem c_63 : checkTwoVarTree false (196608) (950272) (65536) (32768) (-950272) (-376832) (32768) (16384) t_63 = true := combine_splitX2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := (.splitY3 (.splitX2 (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨120,14⟩ 5)) (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨120,10⟩ 4))) (.splitX2 (.splitX3 .skip (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨120,16⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨120,-4⟩ 3))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,-4⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨120,2⟩ 6))))
private theorem c_64 : checkTwoVarTree false (163840) (999424) (32768) (16384) (-966656) (-376832) (16384) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,20⟩ 5) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,-4⟩ 4)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,18⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,-8⟩ 4)))
private theorem c_65 : checkTwoVarTree false (163840) (999424) (32768) (16384) (-933888) (-385024) (16384) (8192) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,22⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨114,14⟩ 3)) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨108,12⟩ 6)) (.leaf ⟨0,0⟩ ⟨180,32⟩ ⟨1,1⟩ 8)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,12⟩ 7) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨108,2⟩ 5)))
private theorem c_66 : checkTwoVarTree false (163840) (999424) (32768) (16384) (-933888) (-368640) (16384) (8192) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY3 t_65 t_66
private theorem c_67 : checkTwoVarTree false (163840) (999424) (32768) (16384) (-933888) (-376832) (16384) (16384) t_67 = true := combine_splitY3 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .splitX3 t_64 t_67
private theorem c_68 : checkTwoVarTree false (163840) (999424) (32768) (16384) (-950272) (-376832) (32768) (16384) t_68 = true := combine_splitX3 (by decide) c_64 c_67
private def t_69 : TwoVarTree := (.splitY2 (.splitX3 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,1⟩ ⟨124,8⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨120,4⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨176,32⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨166,32⟩ ⟨1,1⟩ 4))) (.leaf ⟨0,0⟩ ⟨190,48⟩ ⟨1,1⟩ 5)) (.splitX3 (.leaf ⟨0,0⟩ ⟨204,48⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨218,80⟩ ⟨1,1⟩ 3)))
private theorem c_69 : checkTwoVarTree false (147456) (1032192) (16384) (16384) (-950272) (-376832) (32768) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitY2 (.splitX3 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,1⟩ ⟨128,4⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨120,-4⟩ 4)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,-12⟩ 4) (.leaf ⟨0,0⟩ ⟨192,32⟩ ⟨1,1⟩ 4))) (.leaf ⟨0,0⟩ ⟨180,48⟩ ⟨1,1⟩ 6)) (.splitX3 (.leaf ⟨0,0⟩ ⟨182,48⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨196,72⟩ ⟨1,1⟩ 3)))
private theorem c_70 : checkTwoVarTree false (180224) (1032192) (16384) (16384) (-950272) (-376832) (32768) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitX2 t_69 t_70
private theorem c_71 : checkTwoVarTree false (163840) (1032192) (32768) (16384) (-950272) (-376832) (32768) (16384) t_71 = true := combine_splitX2 (by decide) c_69 c_70
private def t_72 : TwoVarTree := .splitY2 t_68 t_71
private theorem c_72 : checkTwoVarTree false (163840) (1015808) (32768) (32768) (-950272) (-376832) (32768) (16384) t_72 = true := combine_splitY2 (by decide) c_68 c_71
private def t_73 : TwoVarTree := (.splitY3 (.splitX2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,24⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨120,4⟩ 4)) (.leafQ3 5)) (.splitX2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨120,0⟩ 5)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨126,6⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,22⟩ 5))))
private theorem c_73 : checkTwoVarTree false (229376) (999424) (32768) (16384) (-966656) (-376832) (16384) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitY3 (.splitX2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,14⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨110,-8⟩ 4)) (.leafQ3 5)) (.splitX2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,8⟩ 5) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨108,-2⟩ 4)) (.leaf ⟨128,0⟩ ⟨31,-124⟩ ⟨0,0⟩ 4)))
private theorem c_74 : checkTwoVarTree false (229376) (999424) (32768) (16384) (-933888) (-376832) (16384) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitX3 t_73 t_74
private theorem c_75 : checkTwoVarTree false (229376) (999424) (32768) (16384) (-950272) (-376832) (32768) (16384) t_75 = true := combine_splitX3 (by decide) c_73 c_74
private def t_76 : TwoVarTree := (.splitY2 (.splitX3 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,16⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨118,-8⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨186,30⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨148,32⟩ ⟨1,1⟩ 4))) (.splitY3 (.leaf ⟨15,68⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.leaf ⟨8,35⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) .skip)
private theorem c_76 : checkTwoVarTree false (212992) (1032192) (16384) (16384) (-950272) (-376832) (32768) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨186,8⟩ ⟨1,1⟩ 7) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨186,32⟩ ⟨1,1⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨108,-12⟩ 3)) (.leaf ⟨16,41⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) .skip)
private theorem c_77 : checkTwoVarTree false (245760) (1032192) (16384) (16384) (-950272) (-376832) (32768) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX2 t_76 t_77
private theorem c_78 : checkTwoVarTree false (229376) (1032192) (32768) (16384) (-950272) (-376832) (32768) (16384) t_78 = true := combine_splitX2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitY2 t_75 t_78
private theorem c_79 : checkTwoVarTree false (229376) (1015808) (32768) (32768) (-950272) (-376832) (32768) (16384) t_79 = true := combine_splitY2 (by decide) c_75 c_78
private def t_80 : TwoVarTree := .splitX2 t_72 t_79
private theorem c_80 : checkTwoVarTree false (196608) (1015808) (65536) (32768) (-950272) (-376832) (32768) (16384) t_80 = true := combine_splitX2 (by decide) c_72 c_79
private def t_81 : TwoVarTree := .splitY2 t_63 t_80
private theorem c_81 : checkTwoVarTree false (196608) (983040) (65536) (65536) (-950272) (-376832) (32768) (16384) t_81 = true := combine_splitY2 (by decide) c_63 c_80
private def t_82 : TwoVarTree := .skip
private theorem c_82 : checkTwoVarTree false (163840) (950272) (32768) (32768) (-966656) (-344064) (16384) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,-34⟩ 3)) (.leaf ⟨128,0⟩ ⟨3,-25⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,-2⟩ 6) (.leaf ⟨32,0⟩ ⟨2,-11⟩ ⟨0,0⟩ 3))))
private theorem c_83 : checkTwoVarTree false (163840) (950272) (32768) (32768) (-933888) (-352256) (16384) (8192) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨108,-28⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-24⟩ 4)) (.leaf ⟨128,0⟩ ⟨3,-26⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨108,-32⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-28⟩ 4)) (.leaf ⟨128,0⟩ ⟨8,-45⟩ ⟨0,0⟩ 2))))
private theorem c_84 : checkTwoVarTree false (163840) (950272) (32768) (32768) (-933888) (-335872) (16384) (8192) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitY3 t_83 t_84
private theorem c_85 : checkTwoVarTree false (163840) (950272) (32768) (32768) (-933888) (-344064) (16384) (16384) t_85 = true := combine_splitY3 (by decide) c_83 c_84
private def t_86 : TwoVarTree := .splitX3 t_82 t_85
private theorem c_86 : checkTwoVarTree false (163840) (950272) (32768) (32768) (-950272) (-344064) (32768) (16384) t_86 = true := combine_splitX3 (by decide) c_82 c_85
private def t_87 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨120,-20⟩ 4)))) (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-44⟩ 5)) (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨108,-28⟩ 4)))))
private theorem c_87 : checkTwoVarTree false (229376) (950272) (32768) (32768) (-966656) (-344064) (16384) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitY2 (.splitX2 .skip (.leafQ3 5)) (.splitX2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨114,-4⟩ 5) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨108,4⟩ 5)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,6⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,16⟩ 5))))
private theorem c_88 : checkTwoVarTree false (229376) (950272) (32768) (32768) (-933888) (-352256) (16384) (8192) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨108,-26⟩ 6)) (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨108,-18⟩ 4))) (.splitX2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-34⟩ 6) (.leaf ⟨64,0⟩ ⟨13,-56⟩ ⟨0,0⟩ 5)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-38⟩ 5) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-26⟩ 5))))
private theorem c_89 : checkTwoVarTree false (229376) (950272) (32768) (32768) (-933888) (-335872) (16384) (8192) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitY3 t_88 t_89
private theorem c_90 : checkTwoVarTree false (229376) (950272) (32768) (32768) (-933888) (-344064) (16384) (16384) t_90 = true := combine_splitY3 (by decide) c_88 c_89
private def t_91 : TwoVarTree := .splitX3 t_87 t_90
private theorem c_91 : checkTwoVarTree false (229376) (950272) (32768) (32768) (-950272) (-344064) (32768) (16384) t_91 = true := combine_splitX3 (by decide) c_87 c_90
private def t_92 : TwoVarTree := .splitX2 t_86 t_91
private theorem c_92 : checkTwoVarTree false (196608) (950272) (65536) (32768) (-950272) (-344064) (32768) (16384) t_92 = true := combine_splitX2 (by decide) c_86 c_91
private def t_93 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,-40⟩ 7)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨176,12⟩ ⟨1,1⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-34⟩ 5)))) (.splitX2 (.leaf ⟨0,0⟩ ⟨162,32⟩ ⟨1,1⟩ 6) (.splitY2 (.leaf ⟨0,0⟩ ⟨182,8⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨172,32⟩ ⟨1,1⟩ 3))))
private theorem c_93 : checkTwoVarTree false (147456) (991232) (16384) (8192) (-950272) (-344064) (32768) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨162,14⟩ ⟨1,1⟩ 5) (.leaf ⟨0,0⟩ ⟨156,32⟩ ⟨1,1⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨166,8⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨176,16⟩ ⟨1,1⟩ 4))) (.leaf ⟨0,0⟩ ⟨198,48⟩ ⟨1,1⟩ 5))
private theorem c_94 : checkTwoVarTree false (147456) (1007616) (16384) (8192) (-950272) (-344064) (32768) (16384) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitY2 t_93 t_94
private theorem c_95 : checkTwoVarTree false (147456) (999424) (16384) (16384) (-950272) (-344064) (32768) (16384) t_95 = true := combine_splitY2 (by decide) c_93 c_94
private def t_96 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,-42⟩ 5)) (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-34⟩ 6))) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨154,32⟩ ⟨1,1⟩ 6) (.leaf ⟨0,0⟩ ⟨176,32⟩ ⟨1,1⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨186,12⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨182,32⟩ ⟨1,1⟩ 4))))
private theorem c_96 : checkTwoVarTree false (180224) (991232) (16384) (8192) (-950272) (-344064) (32768) (16384) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨160,16⟩ ⟨1,1⟩ 6) (.leaf ⟨0,0⟩ ⟨156,32⟩ ⟨1,1⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,1⟩ 7) (.leaf ⟨0,0⟩ ⟨166,32⟩ ⟨1,1⟩ 5))) (.leaf ⟨0,0⟩ ⟨190,48⟩ ⟨1,1⟩ 6))
private theorem c_97 : checkTwoVarTree false (180224) (1007616) (16384) (8192) (-950272) (-344064) (32768) (16384) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := .splitY2 t_96 t_97
private theorem c_98 : checkTwoVarTree false (180224) (999424) (16384) (16384) (-950272) (-344064) (32768) (16384) t_98 = true := combine_splitY2 (by decide) c_96 c_97
private def t_99 : TwoVarTree := .splitX2 t_95 t_98
private theorem c_99 : checkTwoVarTree false (163840) (999424) (32768) (16384) (-950272) (-344064) (32768) (16384) t_99 = true := combine_splitX2 (by decide) c_95 c_98
private def t_100 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨172,48⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨194,32⟩ ⟨1,1⟩ 4)) (.leaf ⟨0,4⟩ ⟨96,-16⟩ ⟨1,0⟩ 6)) (.leaf ⟨0,0⟩ ⟨208,72⟩ ⟨1,1⟩ 5))
private theorem c_100 : checkTwoVarTree false (147456) (1032192) (16384) (16384) (-950272) (-344064) (32768) (16384) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨192,32⟩ ⟨1,1⟩ 3) (.leaf ⟨0,0⟩ ⟨170,48⟩ ⟨1,1⟩ 5)) (.splitX2 (.leaf ⟨15,40⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨0,0⟩ ⟨204,64⟩ ⟨1,1⟩ 5))
private theorem c_101 : checkTwoVarTree false (180224) (1032192) (16384) (16384) (-950272) (-344064) (32768) (16384) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitX2 t_100 t_101
private theorem c_102 : checkTwoVarTree false (163840) (1032192) (32768) (16384) (-950272) (-344064) (32768) (16384) t_102 = true := combine_splitX2 (by decide) c_100 c_101
private def t_103 : TwoVarTree := .splitY2 t_99 t_102
private theorem c_103 : checkTwoVarTree false (163840) (1015808) (32768) (32768) (-950272) (-344064) (32768) (16384) t_103 = true := combine_splitY2 (by decide) c_99 c_102
private def t_104 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,-38⟩ 5)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,-6⟩ 5)))
private theorem c_104 : checkTwoVarTree false (229376) (999424) (32768) (16384) (-966656) (-352256) (16384) (8192) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨108,-32⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-36⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨180,24⟩ ⟨1,1⟩ 5) (.leaf ⟨0,0⟩ ⟨180,16⟩ ⟨1,1⟩ 4))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨108,-28⟩ 5) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-34⟩ 5)))
private theorem c_105 : checkTwoVarTree false (229376) (999424) (32768) (16384) (-966656) (-335872) (16384) (8192) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .splitY3 t_104 t_105
private theorem c_106 : checkTwoVarTree false (229376) (999424) (32768) (16384) (-966656) (-344064) (16384) (16384) t_106 = true := combine_splitY3 (by decide) c_104 c_105
private def t_107 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨15,62⟩ ⟨64,0⟩ ⟨0,0⟩ 5) (.leaf ⟨8,33⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨32,0⟩ ⟨8,-31⟩ ⟨0,0⟩ 3))
private theorem c_107 : checkTwoVarTree false (229376) (999424) (32768) (16384) (-933888) (-344064) (16384) (16384) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := .splitX3 t_106 t_107
private theorem c_108 : checkTwoVarTree false (229376) (999424) (32768) (16384) (-950272) (-344064) (32768) (16384) t_108 = true := combine_splitX3 (by decide) c_106 c_107
private def t_109 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨188,44⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨196,32⟩ ⟨1,1⟩ 4)) (.leaf ⟨17,72⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) .skip) (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨180,32⟩ ⟨1,1⟩ 6) (.leaf ⟨0,0⟩ ⟨218,68⟩ ⟨1,1⟩ 3)) .skip))
private theorem c_109 : checkTwoVarTree false (229376) (1032192) (32768) (16384) (-950272) (-344064) (32768) (16384) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitY2 t_108 t_109
private theorem c_110 : checkTwoVarTree false (229376) (1015808) (32768) (32768) (-950272) (-344064) (32768) (16384) t_110 = true := combine_splitY2 (by decide) c_108 c_109
private def t_111 : TwoVarTree := .splitX2 t_103 t_110
private theorem c_111 : checkTwoVarTree false (196608) (1015808) (65536) (32768) (-950272) (-344064) (32768) (16384) t_111 = true := combine_splitX2 (by decide) c_103 c_110
private def t_112 : TwoVarTree := .splitY2 t_92 t_111
private theorem c_112 : checkTwoVarTree false (196608) (983040) (65536) (65536) (-950272) (-344064) (32768) (16384) t_112 = true := combine_splitY2 (by decide) c_92 c_111
private def t_113 : TwoVarTree := .splitY3 t_81 t_112
private theorem c_113 : checkTwoVarTree false (196608) (983040) (65536) (65536) (-950272) (-360448) (32768) (32768) t_113 = true := combine_splitY3 (by decide) c_81 c_112
private def t_114 : TwoVarTree := .splitX3 t_60 t_113
private theorem c_114 : checkTwoVarTree false (196608) (983040) (65536) (65536) (-983040) (-360448) (65536) (32768) t_114 = true := combine_splitX3 (by decide) c_60 c_113
private def t_115 : TwoVarTree := .splitX2 t_53 t_114
private theorem c_115 : checkTwoVarTree false (131072) (983040) (131072) (65536) (-983040) (-360448) (65536) (32768) t_115 = true := combine_splitX2 (by decide) c_53 c_114
private def t_116 : TwoVarTree := .splitY2 t_0 t_115
private theorem c_116 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-983040) (-360448) (65536) (32768) t_116 = true := combine_splitY2 (by decide) c_0 c_115

def s2_tree_88 : TwoVarTree := t_116
theorem s2_cert_88 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-983040) (-360448) (65536) (32768) s2_tree_88 = true := c_116

end DualSmale
