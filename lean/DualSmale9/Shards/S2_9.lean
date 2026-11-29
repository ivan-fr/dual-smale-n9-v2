import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,-2⟩ ⟨1,0⟩ ⟨162,24⟩ 4) (.leafQ3 6)) (.splitY3 (.splitY2 (.leaf ⟨1,-1⟩ ⟨1,0⟩ ⟨148,0⟩ 5) (.leaf ⟨1,-1⟩ ⟨1,0⟩ ⟨144,12⟩ 6)) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 8) (.leaf ⟨1,-1⟩ ⟨1,0⟩ ⟨140,26⟩ 6))))
private theorem c_0 : checkTwoVarTree false (-1015808) (294912) (32768) (32768) (32768) (-1032192) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 7) (.splitY2 (.leaf ⟨1,-1⟩ ⟨1,0⟩ ⟨168,16⟩ 5) (.splitX2 (.leaf ⟨1,-1⟩ ⟨1,0⟩ ⟨132,0⟩ 6) .skip))) (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨0,-2⟩ ⟨1,0⟩ ⟨150,8⟩ 6) .skip)) (.splitY2 (.splitX2 (.leaf ⟨1,-1⟩ ⟨1,0⟩ ⟨156,14⟩ 5) .skip) (.splitX2 (.splitX3 (.leaf ⟨0,-2⟩ ⟨1,0⟩ ⟨130,2⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨132,16⟩ 3)) .skip))))
private theorem c_1 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (32768) (-1032192) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitX2 t_0 t_1
private theorem c_2 : checkTwoVarTree false (-983040) (294912) (65536) (32768) (32768) (-1032192) (32768) (16384) t_2 = true := combine_splitX2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 8) (.splitY2 (.splitY3 (.leafQ3 4) (.leaf ⟨-1,0⟩ ⟨124,22⟩ ⟨-1,-1⟩ 5)) (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨126,32⟩ ⟨0,0⟩ 4))))) (.splitX2 .skip (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.leaf ⟨-1,0⟩ ⟨128,-6⟩ ⟨0,-1⟩ 6)) .skip)))
private theorem c_3 : checkTwoVarTree false (-1015808) (360448) (32768) (32768) (32768) (-1032192) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY3 (.leaf ⟨1,-2⟩ ⟨0,-1⟩ ⟨218,6⟩ 4) (.splitY2 (.leaf ⟨144,4⟩ ⟨-1,0⟩ ⟨-2,4⟩ 3) (.splitX2 (.splitY2 (.leafQ3 6) (.splitX2 (.leaf ⟨-1,0⟩ ⟨134,-6⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨118,16⟩ 7))) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨112,8⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,24⟩ 4)))))
private theorem c_4 : checkTwoVarTree false (-950272) (360448) (32768) (32768) (16384) (-1032192) (16384) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨144,24⟩ 6) .skip) (.splitX2 (.splitX3 (.leafQ3 4) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨112,24⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨70,0⟩ 5))) .skip))
private theorem c_5 : checkTwoVarTree false (-950272) (360448) (32768) (32768) (49152) (-1040384) (16384) (8192) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.leaf ⟨144,6⟩ ⟨-1,0⟩ ⟨-2,4⟩ 3)
private theorem c_6 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (49152) (-1024000) (16384) (8192) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨124,20⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨68,0⟩ 5) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨70,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,6⟩ ⟨0,0⟩ 3)))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,-12⟩ ⟨0,-1⟩ 2) (.leaf ⟨-1,0⟩ ⟨128,-8⟩ ⟨0,0⟩ 4)))
private theorem c_7 : checkTwoVarTree false (-966656) (376832) (16384) (16384) (49152) (-1024000) (16384) (8192) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨70,0⟩ 6) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨70,0⟩ 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨62,0⟩ 5) .skip))) (.splitY3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨80,8⟩ 4)) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨68,0⟩ 4) .skip) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨88,16⟩ 3))))
private theorem c_8 : checkTwoVarTree false (-933888) (376832) (16384) (16384) (49152) (-1024000) (16384) (8192) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX2 t_7 t_8
private theorem c_9 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (49152) (-1024000) (16384) (8192) t_9 = true := combine_splitX2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitY2 t_6 t_9
private theorem c_10 : checkTwoVarTree false (-950272) (360448) (32768) (32768) (49152) (-1024000) (16384) (8192) t_10 = true := combine_splitY2 (by decide) c_6 c_9
private def t_11 : TwoVarTree := .splitY3 t_5 t_10
private theorem c_11 : checkTwoVarTree false (-950272) (360448) (32768) (32768) (49152) (-1032192) (16384) (16384) t_11 = true := combine_splitY3 (by decide) c_5 c_10
private def t_12 : TwoVarTree := .splitX3 t_4 t_11
private theorem c_12 : checkTwoVarTree false (-950272) (360448) (32768) (32768) (32768) (-1032192) (32768) (16384) t_12 = true := combine_splitX3 (by decide) c_4 c_11
private def t_13 : TwoVarTree := .splitX2 t_3 t_12
private theorem c_13 : checkTwoVarTree false (-983040) (360448) (65536) (32768) (32768) (-1032192) (32768) (16384) t_13 = true := combine_splitX2 (by decide) c_3 c_12
private def t_14 : TwoVarTree := .splitY2 t_2 t_13
private theorem c_14 : checkTwoVarTree false (-983040) (327680) (65536) (65536) (32768) (-1032192) (32768) (16384) t_14 = true := combine_splitY2 (by decide) c_2 c_13
private def t_15 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.splitX2 .skip (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨118,10⟩ ⟨-1,-1⟩ 5) (.leaf ⟨-1,0⟩ ⟨120,12⟩ ⟨-1,-1⟩ 5)) (.leaf ⟨-1,0⟩ ⟨126,16⟩ ⟨-1,-1⟩ 4)))) (.splitX3 (.leaf ⟨158,-8⟩ ⟨-1,0⟩ ⟨-2,6⟩ 6) (.leaf ⟨162,-22⟩ ⟨-1,0⟩ ⟨-2,6⟩ 3)))
private theorem c_15 : checkTwoVarTree false (-983040) (294912) (65536) (32768) (32768) (-999424) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY2 (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2))
private theorem c_16 : checkTwoVarTree false (-1015808) (360448) (32768) (32768) (32768) (-999424) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨64,0⟩ 8) (.leaf ⟨168,24⟩ ⟨-1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2))
private theorem c_17 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (16384) (-999424) (16384) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY3 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨120,16⟩ 4) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨72,0⟩ 5) (.splitX2 (.leaf ⟨-1,0⟩ ⟨140,40⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨120,44⟩ ⟨0,0⟩ 3)))) (.leaf ⟨164,28⟩ ⟨-1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 3))
private theorem c_18 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (49152) (-999424) (16384) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX3 t_17 t_18
private theorem c_19 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (32768) (-999424) (32768) (16384) t_19 = true := combine_splitX3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨-1,0⟩ ⟨136,-10⟩ ⟨0,-1⟩ 5))
private theorem c_20 : checkTwoVarTree false (-966656) (376832) (16384) (16384) (32768) (-999424) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨112,16⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨144,84⟩ 3)) (.leaf ⟨0,-2⟩ ⟨1,-1⟩ ⟨194,-62⟩ 5))
private theorem c_21 : checkTwoVarTree false (-933888) (376832) (16384) (16384) (16384) (-999424) (16384) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨66,0⟩ 5) (.splitX2 (.leaf ⟨-1,0⟩ ⟨124,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨76,8⟩ 3))) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨76,8⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨86,18⟩ 6)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_22 : checkTwoVarTree false (-933888) (376832) (16384) (16384) (49152) (-999424) (16384) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX3 t_21 t_22
private theorem c_23 : checkTwoVarTree false (-933888) (376832) (16384) (16384) (32768) (-999424) (32768) (16384) t_23 = true := combine_splitX3 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitX2 t_20 t_23
private theorem c_24 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (32768) (-999424) (32768) (16384) t_24 = true := combine_splitX2 (by decide) c_20 c_23
private def t_25 : TwoVarTree := .splitY2 t_19 t_24
private theorem c_25 : checkTwoVarTree false (-950272) (360448) (32768) (32768) (32768) (-999424) (32768) (16384) t_25 = true := combine_splitY2 (by decide) c_19 c_24
private def t_26 : TwoVarTree := .splitX2 t_16 t_25
private theorem c_26 : checkTwoVarTree false (-983040) (360448) (65536) (32768) (32768) (-999424) (32768) (16384) t_26 = true := combine_splitX2 (by decide) c_16 c_25
private def t_27 : TwoVarTree := .splitY2 t_15 t_26
private theorem c_27 : checkTwoVarTree false (-983040) (327680) (65536) (65536) (32768) (-999424) (32768) (16384) t_27 = true := combine_splitY2 (by decide) c_15 c_26
private def t_28 : TwoVarTree := .splitY3 t_14 t_27
private theorem c_28 : checkTwoVarTree false (-983040) (327680) (65536) (65536) (32768) (-1015808) (32768) (32768) t_28 = true := combine_splitY3 (by decide) c_14 c_27
private def t_29 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨0,-2⟩ ⟨1,0⟩ ⟨122,4⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨64,0⟩ 8)) (.splitY2 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨124,8⟩ 7)) (.splitX2 .skip (.splitX3 (.leaf ⟨0,-2⟩ ⟨1,0⟩ ⟨92,2⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨86,0⟩ 6)))))
private theorem c_29 : checkTwoVarTree false (-1015808) (294912) (32768) (32768) (81920) (-1032192) (16384) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨116,0⟩ 6)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨116,16⟩ 8)) (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨120,16⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨74,0⟩ 6))) (.leaf ⟨0,-2⟩ ⟨1,-1⟩ ⟨196,-64⟩ 5)))
private theorem c_30 : checkTwoVarTree false (-1015808) (294912) (32768) (32768) (114688) (-1032192) (16384) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitX3 t_29 t_30
private theorem c_31 : checkTwoVarTree false (-1015808) (294912) (32768) (32768) (98304) (-1032192) (32768) (16384) t_31 = true := combine_splitX3 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.splitY3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨150,44⟩ 5)) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨130,16⟩ 6) .skip) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨114,16⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨118,26⟩ 3)) .skip)))
private theorem c_32 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (81920) (-1032192) (16384) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY3 .skip (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨136,32⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨88,4⟩ 6)) .skip) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,42⟩ 3) (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,-1⟩ ⟨218,-90⟩ 2) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨66,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨202,-72⟩ 3)))) .skip)))
private theorem c_33 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (114688) (-1032192) (16384) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX3 t_32 t_33
private theorem c_34 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (98304) (-1032192) (32768) (16384) t_34 = true := combine_splitX3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitX2 t_31 t_34
private theorem c_35 : checkTwoVarTree false (-983040) (294912) (65536) (32768) (98304) (-1032192) (32768) (16384) t_35 = true := combine_splitX2 (by decide) c_31 c_34
private def t_36 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨82,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨88,4⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨138,84⟩ 4)) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨112,24⟩ 7) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨192,-48⟩ 5)))) (.splitX2 .skip (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6) .skip)))
private theorem c_36 : checkTwoVarTree false (-1015808) (360448) (32768) (32768) (98304) (-1032192) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨100,10⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨122,32⟩ 3)) .skip) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨198,-64⟩ 5))
private theorem c_37 : checkTwoVarTree false (-950272) (360448) (32768) (32768) (81920) (-1040384) (16384) (8192) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨80,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨88,8⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨188,-64⟩ 3)) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨186,-48⟩ 5) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨192,-56⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨180,-56⟩ 4))))
private theorem c_38 : checkTwoVarTree false (-950272) (360448) (32768) (32768) (81920) (-1024000) (16384) (8192) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY3 t_37 t_38
private theorem c_39 : checkTwoVarTree false (-950272) (360448) (32768) (32768) (81920) (-1032192) (16384) (16384) t_39 = true := combine_splitY3 (by decide) c_37 c_38
private def t_40 : TwoVarTree := (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,-1⟩ ⟨218,-74⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨196,-56⟩ 6) .skip) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨178,-48⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨184,-48⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨180,-56⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨210,-40⟩ 4)))))
private theorem c_40 : checkTwoVarTree false (-950272) (360448) (32768) (32768) (114688) (-1032192) (16384) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitX3 t_39 t_40
private theorem c_41 : checkTwoVarTree false (-950272) (360448) (32768) (32768) (98304) (-1032192) (32768) (16384) t_41 = true := combine_splitX3 (by decide) c_39 c_40
private def t_42 : TwoVarTree := .splitX2 t_36 t_41
private theorem c_42 : checkTwoVarTree false (-983040) (360448) (65536) (32768) (98304) (-1032192) (32768) (16384) t_42 = true := combine_splitX2 (by decide) c_36 c_41
private def t_43 : TwoVarTree := .splitY2 t_35 t_42
private theorem c_43 : checkTwoVarTree false (-983040) (327680) (65536) (65536) (98304) (-1032192) (32768) (16384) t_43 = true := combine_splitY2 (by decide) c_35 c_42
private def t_44 : TwoVarTree := .skip
private theorem c_44 : checkTwoVarTree false (-1032192) (278528) (16384) (16384) (98304) (-999424) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨124,44⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨0,-2⟩ ⟨1,0⟩ ⟨98,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨122,46⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨124,8⟩ ⟨-1,-1⟩ 3) (.leaf ⟨-1,0⟩ ⟨120,24⟩ ⟨0,0⟩ 5)))
private theorem c_45 : checkTwoVarTree false (-999424) (278528) (16384) (16384) (81920) (-999424) (16384) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨122,38⟩ ⟨0,0⟩ 3) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨82,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨72,0⟩ 4)) (.leaf ⟨-1,0⟩ ⟨120,32⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨126,8⟩ ⟨-1,-1⟩ 3) (.splitY2 (.leaf ⟨-1,0⟩ ⟨112,40⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨116,-2⟩ ⟨0,0⟩ 3))))
private theorem c_46 : checkTwoVarTree false (-999424) (278528) (16384) (16384) (114688) (-999424) (16384) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX3 t_45 t_46
private theorem c_47 : checkTwoVarTree false (-999424) (278528) (16384) (16384) (98304) (-999424) (32768) (16384) t_47 = true := combine_splitX3 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .splitX2 t_44 t_47
private theorem c_48 : checkTwoVarTree false (-1015808) (278528) (32768) (16384) (98304) (-999424) (32768) (16384) t_48 = true := combine_splitX2 (by decide) c_44 c_47
private def t_49 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨120,26⟩ ⟨-1,-1⟩ 5) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,20⟩ ⟨-1,-1⟩ 2) (.leaf ⟨-1,0⟩ ⟨120,30⟩ ⟨0,0⟩ 3))) (.leaf ⟨-1,0⟩ ⟨128,24⟩ ⟨-1,-1⟩ 6)))
private theorem c_49 : checkTwoVarTree false (-1015808) (311296) (32768) (16384) (98304) (-999424) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY2 t_48 t_49
private theorem c_50 : checkTwoVarTree false (-1015808) (294912) (32768) (32768) (98304) (-999424) (32768) (16384) t_50 = true := combine_splitY2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.leaf ⟨160,-26⟩ ⟨-1,0⟩ ⟨0,0⟩ 3)
private theorem c_51 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (81920) (-999424) (16384) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨116,16⟩ 4) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨76,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨72,0⟩ 5))) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨192,-64⟩ 6) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨122,32⟩ 5) .skip)))
private theorem c_52 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (114688) (-1007616) (16384) (8192) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨5,-11⟩ ⟨1,0⟩ ⟨150,48⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 6)) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨68,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨64,0⟩ 8))) (.splitX3 (.leaf ⟨164,28⟩ ⟨-1,0⟩ ⟨0,0⟩ 1) (.splitY3 .skip (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨1,12⟩ 3))))
private theorem c_53 : checkTwoVarTree false (-950272) (278528) (32768) (16384) (114688) (-991232) (16384) (8192) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨184,-56⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨188,-56⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨192,-64⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨202,-60⟩ 4)))
private theorem c_54 : checkTwoVarTree false (-950272) (311296) (32768) (16384) (114688) (-991232) (16384) (8192) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY2 t_53 t_54
private theorem c_55 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (114688) (-991232) (16384) (8192) t_55 = true := combine_splitY2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitY3 t_52 t_55
private theorem c_56 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (114688) (-999424) (16384) (16384) t_56 = true := combine_splitY3 (by decide) c_52 c_55
private def t_57 : TwoVarTree := .splitX3 t_51 t_56
private theorem c_57 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (98304) (-999424) (32768) (16384) t_57 = true := combine_splitX3 (by decide) c_51 c_56
private def t_58 : TwoVarTree := .splitX2 t_50 t_57
private theorem c_58 : checkTwoVarTree false (-983040) (294912) (65536) (32768) (98304) (-999424) (32768) (16384) t_58 = true := combine_splitX2 (by decide) c_50 c_57
private def t_59 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 (.leaf ⟨-1,0⟩ ⟨136,34⟩ ⟨-1,-1⟩ 4) (.leaf ⟨-1,0⟩ ⟨160,-22⟩ ⟨0,0⟩ 3))) (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2))
private theorem c_59 : checkTwoVarTree false (-1015808) (360448) (32768) (32768) (98304) (-999424) (32768) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨182,-56⟩ 5) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨198,-56⟩ 6)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨190,-32⟩ 5) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨182,-48⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨174,-48⟩ 4)))) (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 6))
private theorem c_60 : checkTwoVarTree false (-950272) (360448) (32768) (32768) (81920) (-999424) (16384) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨188,-48⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨180,-56⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨194,-56⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨204,-52⟩ 4))) (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨116,-8⟩ ⟨0,-1⟩ 6) (.leaf ⟨-1,0⟩ ⟨120,-14⟩ ⟨0,-1⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨174,-48⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨200,-32⟩ 4))))
private theorem c_61 : checkTwoVarTree false (-950272) (360448) (32768) (32768) (114688) (-1007616) (16384) (8192) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨136,46⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨180,-48⟩ 6)) (.leaf ⟨-1,0⟩ ⟨144,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨184,-48⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨168,-48⟩ 4))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,-20⟩ ⟨0,-1⟩ 4) (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 8)))
private theorem c_62 : checkTwoVarTree false (-950272) (360448) (32768) (32768) (114688) (-991232) (16384) (8192) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY3 t_61 t_62
private theorem c_63 : checkTwoVarTree false (-950272) (360448) (32768) (32768) (114688) (-999424) (16384) (16384) t_63 = true := combine_splitY3 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitX3 t_60 t_63
private theorem c_64 : checkTwoVarTree false (-950272) (360448) (32768) (32768) (98304) (-999424) (32768) (16384) t_64 = true := combine_splitX3 (by decide) c_60 c_63
private def t_65 : TwoVarTree := .splitX2 t_59 t_64
private theorem c_65 : checkTwoVarTree false (-983040) (360448) (65536) (32768) (98304) (-999424) (32768) (16384) t_65 = true := combine_splitX2 (by decide) c_59 c_64
private def t_66 : TwoVarTree := .splitY2 t_58 t_65
private theorem c_66 : checkTwoVarTree false (-983040) (327680) (65536) (65536) (98304) (-999424) (32768) (16384) t_66 = true := combine_splitY2 (by decide) c_58 c_65
private def t_67 : TwoVarTree := .splitY3 t_43 t_66
private theorem c_67 : checkTwoVarTree false (-983040) (327680) (65536) (65536) (98304) (-1015808) (32768) (32768) t_67 = true := combine_splitY3 (by decide) c_43 c_66
private def t_68 : TwoVarTree := .splitX3 t_28 t_67
private theorem c_68 : checkTwoVarTree false (-983040) (327680) (65536) (65536) (65536) (-1015808) (65536) (32768) t_68 = true := combine_splitX3 (by decide) c_28 c_67
private def t_69 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨3,12⟩ 2)) (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) .skip))) (.splitY2 .skip (.splitX2 (.splitY3 .skip (.splitX3 (.splitY3 .skip (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨0,3⟩ 3)) (.splitY3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,12⟩ 4) .skip))))) .skip)))
private theorem c_69 : checkTwoVarTree false (-851968) (327680) (65536) (65536) (65536) (-1015808) (65536) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitX2 t_68 t_69
private theorem c_70 : checkTwoVarTree false (-917504) (327680) (131072) (65536) (65536) (-1015808) (65536) (32768) t_70 = true := combine_splitX2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := .skip
private theorem c_71 : checkTwoVarTree false (-1015808) (425984) (32768) (32768) (65536) (-1015808) (65536) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.leafQ3 5) (.leaf ⟨-1,0⟩ ⟨128,-18⟩ ⟨0,-1⟩ 4)) (.splitY3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨126,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨-1,0⟩ ⟨124,4⟩ ⟨0,0⟩ 5)) (.leaf ⟨-1,0⟩ ⟨128,-6⟩ ⟨0,-1⟩ 4))) (.leaf ⟨-1,0⟩ ⟨144,-16⟩ ⟨0,-1⟩ 3))
private theorem c_72 : checkTwoVarTree false (-966656) (401408) (16384) (8192) (32768) (-1015808) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨122,16⟩ ⟨0,-1⟩ 3)) (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨120,12⟩ ⟨0,-1⟩ 3))) (.leaf ⟨-1,0⟩ ⟨160,-18⟩ ⟨0,-1⟩ 3))
private theorem c_73 : checkTwoVarTree false (-966656) (417792) (16384) (8192) (32768) (-1015808) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitY2 t_72 t_73
private theorem c_74 : checkTwoVarTree false (-966656) (409600) (16384) (16384) (32768) (-1015808) (32768) (32768) t_74 = true := combine_splitY2 (by decide) c_72 c_73
private def t_75 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨134,48⟩ 5) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨208,-64⟩ 5)) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨202,-76⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨210,-56⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨188,-56⟩ 8)))
private theorem c_75 : checkTwoVarTree false (-933888) (409600) (16384) (16384) (32768) (-1032192) (32768) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitY2 (.splitX3 (.splitY3 (.leaf ⟨0,-2⟩ ⟨1,-1⟩ ⟨194,-62⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,8⟩ ⟨0,-1⟩ 4)) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨194,-48⟩ 5) (.leaf ⟨-1,0⟩ ⟨120,-14⟩ ⟨0,-1⟩ 4))) (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,-20⟩ ⟨0,-1⟩ 2) (.leaf ⟨-1,0⟩ ⟨120,28⟩ ⟨0,-1⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,-10⟩ ⟨0,-1⟩ 2) (.leaf ⟨-1,0⟩ ⟨128,-6⟩ ⟨0,0⟩ 3))))
private theorem c_76 : checkTwoVarTree false (-933888) (409600) (16384) (16384) (32768) (-999424) (32768) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitY3 t_75 t_76
private theorem c_77 : checkTwoVarTree false (-933888) (409600) (16384) (16384) (32768) (-1015808) (32768) (32768) t_77 = true := combine_splitY3 (by decide) c_75 c_76
private def t_78 : TwoVarTree := .splitX2 t_74 t_77
private theorem c_78 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (32768) (-1015808) (32768) (32768) t_78 = true := combine_splitX2 (by decide) c_74 c_77
private def t_79 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨124,2⟩ ⟨0,-1⟩ 3) (.leaf ⟨-1,0⟩ ⟨124,4⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨126,8⟩ ⟨0,-1⟩ 3) (.leaf ⟨-1,0⟩ ⟨124,6⟩ ⟨0,0⟩ 4))) (.leaf ⟨-1,0⟩ ⟨136,4⟩ ⟨0,-1⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨126,10⟩ ⟨0,-1⟩ 5) (.leaf ⟨-1,0⟩ ⟨124,-12⟩ ⟨0,-1⟩ 5)) (.leaf ⟨-1,0⟩ ⟨144,-22⟩ ⟨0,-1⟩ 3)))
private theorem c_79 : checkTwoVarTree false (-966656) (409600) (16384) (16384) (98304) (-1015808) (32768) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨196,-48⟩ 5) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨190,-32⟩ 8)) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨194,-48⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨200,-48⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨186,-32⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨172,-32⟩ 5))))
private theorem c_80 : checkTwoVarTree false (-933888) (409600) (16384) (16384) (98304) (-1032192) (32768) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,-6⟩ ⟨0,-1⟩ 3) (.leaf ⟨-1,0⟩ ⟨112,-16⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨112,-6⟩ ⟨0,0⟩ 6))) (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨126,-14⟩ ⟨0,-1⟩ 2) (.leaf ⟨-1,0⟩ ⟨128,8⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨144,16⟩ ⟨0,-1⟩ 3) (.leaf ⟨-1,0⟩ ⟨126,16⟩ ⟨0,0⟩ 3))))
private theorem c_81 : checkTwoVarTree false (-933888) (409600) (16384) (16384) (98304) (-999424) (32768) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitY3 t_80 t_81
private theorem c_82 : checkTwoVarTree false (-933888) (409600) (16384) (16384) (98304) (-1015808) (32768) (32768) t_82 = true := combine_splitY3 (by decide) c_80 c_81
private def t_83 : TwoVarTree := .splitX2 t_79 t_82
private theorem c_83 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (98304) (-1015808) (32768) (32768) t_83 = true := combine_splitX2 (by decide) c_79 c_82
private def t_84 : TwoVarTree := .splitX3 t_78 t_83
private theorem c_84 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (65536) (-1015808) (65536) (32768) t_84 = true := combine_splitX3 (by decide) c_78 c_83
private def t_85 : TwoVarTree := (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨160,-14⟩ ⟨0,-1⟩ 4))
private theorem c_85 : checkTwoVarTree false (-966656) (442368) (16384) (16384) (32768) (-1015808) (32768) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨194,-64⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨188,-56⟩ 5)) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨188,-54⟩ 5) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨164,-48⟩ 7))) (.leaf ⟨-1,0⟩ ⟨144,16⟩ ⟨0,-1⟩ 7))
private theorem c_86 : checkTwoVarTree false (-933888) (434176) (16384) (8192) (32768) (-1015808) (32768) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨188,-56⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨180,-48⟩ 5)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨144,-14⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨176,-48⟩ 5) (.leaf ⟨-1,0⟩ ⟨144,-14⟩ ⟨0,0⟩ 3)))) (.leaf ⟨-1,0⟩ ⟨140,-46⟩ ⟨0,-1⟩ 4))
private theorem c_87 : checkTwoVarTree false (-933888) (450560) (16384) (8192) (32768) (-1015808) (32768) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitY2 t_86 t_87
private theorem c_88 : checkTwoVarTree false (-933888) (442368) (16384) (16384) (32768) (-1015808) (32768) (32768) t_88 = true := combine_splitY2 (by decide) c_86 c_87
private def t_89 : TwoVarTree := .splitX2 t_85 t_88
private theorem c_89 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (32768) (-1015808) (32768) (32768) t_89 = true := combine_splitX2 (by decide) c_85 c_88
private def t_90 : TwoVarTree := (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨166,-12⟩ ⟨0,-1⟩ 4))
private theorem c_90 : checkTwoVarTree false (-966656) (442368) (16384) (16384) (98304) (-1015808) (32768) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨182,-40⟩ 5) (.splitX2 (.leaf ⟨-1,0⟩ ⟨140,24⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨192,-16⟩ 5))) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨168,-48⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨200,-32⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨142,18⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨124,36⟩ ⟨0,0⟩ 5)))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5))
private theorem c_91 : checkTwoVarTree false (-933888) (434176) (16384) (8192) (98304) (-1015808) (32768) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨146,-14⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨132,2⟩ ⟨0,0⟩ 6)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨146,-18⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,-16⟩ ⟨0,0⟩ 5))) (.leaf ⟨-1,0⟩ ⟨160,-32⟩ ⟨0,0⟩ 4))
private theorem c_92 : checkTwoVarTree false (-933888) (450560) (16384) (8192) (98304) (-1015808) (32768) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitY2 t_91 t_92
private theorem c_93 : checkTwoVarTree false (-933888) (442368) (16384) (16384) (98304) (-1015808) (32768) (32768) t_93 = true := combine_splitY2 (by decide) c_91 c_92
private def t_94 : TwoVarTree := .splitX2 t_90 t_93
private theorem c_94 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (98304) (-1015808) (32768) (32768) t_94 = true := combine_splitX2 (by decide) c_90 c_93
private def t_95 : TwoVarTree := .splitX3 t_89 t_94
private theorem c_95 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (65536) (-1015808) (65536) (32768) t_95 = true := combine_splitX3 (by decide) c_89 c_94
private def t_96 : TwoVarTree := .splitY2 t_84 t_95
private theorem c_96 : checkTwoVarTree false (-950272) (425984) (32768) (32768) (65536) (-1015808) (65536) (32768) t_96 = true := combine_splitY2 (by decide) c_84 c_95
private def t_97 : TwoVarTree := .splitX2 t_71 t_96
private theorem c_97 : checkTwoVarTree false (-983040) (425984) (65536) (32768) (65536) (-1015808) (65536) (32768) t_97 = true := combine_splitX2 (by decide) c_71 c_96
private def t_98 : TwoVarTree := .skip
private theorem c_98 : checkTwoVarTree false (-1015808) (491520) (32768) (32768) (65536) (-1015808) (65536) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨152,-22⟩ ⟨0,-1⟩ 3) (.leaf ⟨-1,0⟩ ⟨140,-22⟩ ⟨0,0⟩ 4)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨-1,0⟩ ⟨156,-36⟩ ⟨0,-1⟩ 3)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_99 : checkTwoVarTree false (-950272) (475136) (32768) (16384) (32768) (-1015808) (32768) (32768) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨-1,0⟩ ⟨176,-24⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,0⟩ ⟨160,-22⟩ ⟨0,0⟩ 8)))
private theorem c_100 : checkTwoVarTree false (-950272) (475136) (32768) (16384) (98304) (-1015808) (32768) (32768) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitX3 t_99 t_100
private theorem c_101 : checkTwoVarTree false (-950272) (475136) (32768) (16384) (65536) (-1015808) (65536) (32768) t_101 = true := combine_splitX3 (by decide) c_99 c_100
private def t_102 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨-1,0⟩ ⟨176,-22⟩ ⟨0,0⟩ 4) .skip)) (.splitX2 .skip (.splitY2 (.leaf ⟨-1,0⟩ ⟨180,10⟩ ⟨0,0⟩ 4) .skip)))
private theorem c_102 : checkTwoVarTree false (-950272) (507904) (32768) (16384) (65536) (-1015808) (65536) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitY2 t_101 t_102
private theorem c_103 : checkTwoVarTree false (-950272) (491520) (32768) (32768) (65536) (-1015808) (65536) (32768) t_103 = true := combine_splitY2 (by decide) c_101 c_102
private def t_104 : TwoVarTree := .splitX2 t_98 t_103
private theorem c_104 : checkTwoVarTree false (-983040) (491520) (65536) (32768) (65536) (-1015808) (65536) (32768) t_104 = true := combine_splitX2 (by decide) c_98 c_103
private def t_105 : TwoVarTree := .splitY2 t_97 t_104
private theorem c_105 : checkTwoVarTree false (-983040) (458752) (65536) (65536) (65536) (-1015808) (65536) (32768) t_105 = true := combine_splitY2 (by decide) c_97 c_104
private def t_106 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 .skip (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨188,-56⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨188,-56⟩ 4)) .skip))) (.splitY3 .skip (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨176,-48⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨186,-32⟩ 4)) .skip)))) .skip)
private theorem c_106 : checkTwoVarTree false (-851968) (425984) (65536) (32768) (32768) (-1032192) (32768) (16384) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨188,-48⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨188,-48⟩ 4)) .skip) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨182,-32⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨182,-32⟩ 4)) .skip))
private theorem c_107 : checkTwoVarTree false (-884736) (491520) (32768) (32768) (16384) (-1040384) (16384) (8192) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨182,-40⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨180,-40⟩ 4)) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨172,-32⟩ 5) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨184,-24⟩ 5))))
private theorem c_108 : checkTwoVarTree false (-884736) (491520) (32768) (32768) (16384) (-1024000) (16384) (8192) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitY3 t_107 t_108
private theorem c_109 : checkTwoVarTree false (-884736) (491520) (32768) (32768) (16384) (-1032192) (16384) (16384) t_109 = true := combine_splitY3 (by decide) c_107 c_108
private def t_110 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨204,-32⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨170,-32⟩ 4)) .skip) (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨160,-32⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨176,-16⟩ 3)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) .skip))
private theorem c_110 : checkTwoVarTree false (-884736) (491520) (32768) (32768) (49152) (-1040384) (16384) (8192) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨184,-32⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨152,-32⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨144,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,-10⟩ ⟨0,0⟩ 4))) .skip) (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨152,-8⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨176,-10⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨170,-12⟩ 5) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 4))))
private theorem c_111 : checkTwoVarTree false (-884736) (491520) (32768) (32768) (49152) (-1024000) (16384) (8192) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := .splitY3 t_110 t_111
private theorem c_112 : checkTwoVarTree false (-884736) (491520) (32768) (32768) (49152) (-1032192) (16384) (16384) t_112 = true := combine_splitY3 (by decide) c_110 c_111
private def t_113 : TwoVarTree := .splitX3 t_109 t_112
private theorem c_113 : checkTwoVarTree false (-884736) (491520) (32768) (32768) (32768) (-1032192) (32768) (16384) t_113 = true := combine_splitX3 (by decide) c_109 c_112
private def t_114 : TwoVarTree := .skip
private theorem c_114 : checkTwoVarTree false (-819200) (491520) (32768) (32768) (32768) (-1032192) (32768) (16384) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := .splitX2 t_113 t_114
private theorem c_115 : checkTwoVarTree false (-851968) (491520) (65536) (32768) (32768) (-1032192) (32768) (16384) t_115 = true := combine_splitX2 (by decide) c_113 c_114
private def t_116 : TwoVarTree := .splitY2 t_106 t_115
private theorem c_116 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (32768) (-1032192) (32768) (16384) t_116 = true := combine_splitY2 (by decide) c_106 c_115
private def t_117 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨190,-64⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨188,-64⟩ 3)) .skip) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨182,-48⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨180,-48⟩ 4)) .skip)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨3,12⟩ 2))
private theorem c_117 : checkTwoVarTree false (-884736) (425984) (32768) (32768) (16384) (-999424) (16384) (16384) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨184,-56⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨166,-48⟩ 4)) .skip) (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨190,-40⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨174,-32⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨136,-28⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨120,-24⟩ ⟨0,0⟩ 5))) .skip)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_118 : checkTwoVarTree false (-884736) (425984) (32768) (32768) (49152) (-999424) (16384) (16384) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := .splitX3 t_117 t_118
private theorem c_119 : checkTwoVarTree false (-884736) (425984) (32768) (32768) (32768) (-999424) (32768) (16384) t_119 = true := combine_splitX3 (by decide) c_117 c_118
private def t_120 : TwoVarTree := .skip
private theorem c_120 : checkTwoVarTree false (-819200) (425984) (32768) (32768) (32768) (-999424) (32768) (16384) t_120 = true := by decide +kernel
private def t_121 : TwoVarTree := .splitX2 t_119 t_120
private theorem c_121 : checkTwoVarTree false (-851968) (425984) (65536) (32768) (32768) (-999424) (32768) (16384) t_121 = true := combine_splitX2 (by decide) c_119 c_120
private def t_122 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨-1,0⟩ ⟨152,-22⟩ ⟨0,0⟩ 6)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 4) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨152,-32⟩ 5) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨170,-16⟩ 4)) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 1)) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 4))))
private theorem c_122 : checkTwoVarTree false (-884736) (475136) (32768) (16384) (32768) (-999424) (32768) (16384) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨176,-10⟩ ⟨0,0⟩ 3) (.leaf ⟨0,-1⟩ ⟨114,34⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3))
private theorem c_123 : checkTwoVarTree false (-884736) (507904) (32768) (16384) (32768) (-999424) (32768) (16384) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := .splitY2 t_122 t_123
private theorem c_124 : checkTwoVarTree false (-884736) (491520) (32768) (32768) (32768) (-999424) (32768) (16384) t_124 = true := combine_splitY2 (by decide) c_122 c_123
private def t_125 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3)) (.leaf ⟨160,-28⟩ ⟨0,1⟩ ⟨3,12⟩ 4)) (.leaf ⟨140,-46⟩ ⟨0,1⟩ ⟨0,6⟩ 4))
private theorem c_125 : checkTwoVarTree false (-819200) (491520) (32768) (32768) (32768) (-999424) (32768) (16384) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := .splitX2 t_124 t_125
private theorem c_126 : checkTwoVarTree false (-851968) (491520) (65536) (32768) (32768) (-999424) (32768) (16384) t_126 = true := combine_splitX2 (by decide) c_124 c_125
private def t_127 : TwoVarTree := .splitY2 t_121 t_126
private theorem c_127 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (32768) (-999424) (32768) (16384) t_127 = true := combine_splitY2 (by decide) c_121 c_126
private def t_128 : TwoVarTree := .splitY3 t_116 t_127
private theorem c_128 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (32768) (-1015808) (32768) (32768) t_128 = true := combine_splitY3 (by decide) c_116 c_127
private def t_129 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 .skip (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨170,-32⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨168,-32⟩ 7)) .skip))) (.splitY3 .skip (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨184,-8⟩ 7)) .skip)))) .skip)
private theorem c_129 : checkTwoVarTree false (-851968) (425984) (65536) (32768) (98304) (-1032192) (32768) (16384) t_129 = true := by decide +kernel
private def t_130 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨160,-32⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨160,-32⟩ 7)) .skip) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨146,10⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,16⟩ ⟨0,0⟩ 4)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) .skip))
private theorem c_130 : checkTwoVarTree false (-884736) (491520) (32768) (32768) (81920) (-1040384) (16384) (8192) t_130 = true := by decide +kernel
private def t_131 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨174,-16⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨188,0⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨144,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨126,-10⟩ ⟨0,0⟩ 4))) .skip) (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨152,0⟩ ⟨0,0⟩ 6) (.leaf ⟨-1,0⟩ ⟨172,-20⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨126,10⟩ ⟨0,0⟩ 4) .skip) (.splitX2 (.leaf ⟨-1,0⟩ ⟨144,-12⟩ ⟨0,0⟩ 3) .skip))))
private theorem c_131 : checkTwoVarTree false (-884736) (491520) (32768) (32768) (81920) (-1024000) (16384) (8192) t_131 = true := by decide +kernel
private def t_132 : TwoVarTree := .splitY3 t_130 t_131
private theorem c_132 : checkTwoVarTree false (-884736) (491520) (32768) (32768) (81920) (-1032192) (16384) (16384) t_132 = true := combine_splitY3 (by decide) c_130 c_131
private def t_133 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨184,-12⟩ 5)) .skip) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨146,-2⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨-1,0⟩ ⟨160,8⟩ ⟨0,0⟩ 7)) .skip))
private theorem c_133 : checkTwoVarTree false (-884736) (491520) (32768) (32768) (114688) (-1040384) (16384) (8192) t_133 = true := by decide +kernel
private def t_134 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨188,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨140,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨124,-4⟩ ⟨0,0⟩ 4))) .skip) (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨148,4⟩ ⟨0,0⟩ 8) (.leaf ⟨-1,0⟩ ⟨168,-20⟩ ⟨0,0⟩ 4)) (.splitY2 .skip (.splitX2 (.leaf ⟨-1,0⟩ ⟨140,-16⟩ ⟨0,0⟩ 3) .skip))))
private theorem c_134 : checkTwoVarTree false (-884736) (491520) (32768) (32768) (114688) (-1024000) (16384) (8192) t_134 = true := by decide +kernel
private def t_135 : TwoVarTree := .splitY3 t_133 t_134
private theorem c_135 : checkTwoVarTree false (-884736) (491520) (32768) (32768) (114688) (-1032192) (16384) (16384) t_135 = true := combine_splitY3 (by decide) c_133 c_134
private def t_136 : TwoVarTree := .splitX3 t_132 t_135
private theorem c_136 : checkTwoVarTree false (-884736) (491520) (32768) (32768) (98304) (-1032192) (32768) (16384) t_136 = true := combine_splitX3 (by decide) c_132 c_135
private def t_137 : TwoVarTree := .skip
private theorem c_137 : checkTwoVarTree false (-819200) (491520) (32768) (32768) (98304) (-1032192) (32768) (16384) t_137 = true := by decide +kernel
private def t_138 : TwoVarTree := .splitX2 t_136 t_137
private theorem c_138 : checkTwoVarTree false (-851968) (491520) (65536) (32768) (98304) (-1032192) (32768) (16384) t_138 = true := combine_splitX2 (by decide) c_136 c_137
private def t_139 : TwoVarTree := .splitY2 t_129 t_138
private theorem c_139 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (98304) (-1032192) (32768) (16384) t_139 = true := combine_splitY2 (by decide) c_129 c_138
private def t_140 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨186,-32⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨190,-24⟩ 4)) .skip) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,8⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨162,-32⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨162,-32⟩ 5))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨136,-20⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨120,-16⟩ ⟨0,0⟩ 5))) .skip)) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨0,3⟩ 3))
private theorem c_140 : checkTwoVarTree false (-884736) (425984) (32768) (32768) (81920) (-999424) (16384) (16384) t_140 = true := by decide +kernel
private def t_141 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨186,-16⟩ 6)) .skip) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨126,12⟩ ⟨0,0⟩ 4) .skip) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,-32⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,0⟩ ⟨112,-26⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨112,-34⟩ ⟨0,0⟩ 3)))) .skip)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,12⟩ 4))
private theorem c_141 : checkTwoVarTree false (-884736) (425984) (32768) (32768) (114688) (-999424) (16384) (16384) t_141 = true := by decide +kernel
private def t_142 : TwoVarTree := .splitX3 t_140 t_141
private theorem c_142 : checkTwoVarTree false (-884736) (425984) (32768) (32768) (98304) (-999424) (32768) (16384) t_142 = true := combine_splitX3 (by decide) c_140 c_141
private def t_143 : TwoVarTree := .skip
private theorem c_143 : checkTwoVarTree false (-819200) (425984) (32768) (32768) (98304) (-999424) (32768) (16384) t_143 = true := by decide +kernel
private def t_144 : TwoVarTree := .splitX2 t_142 t_143
private theorem c_144 : checkTwoVarTree false (-851968) (425984) (65536) (32768) (98304) (-999424) (32768) (16384) t_144 = true := combine_splitX2 (by decide) c_142 c_143
private def t_145 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨144,-28⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,-18⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨144,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨126,-14⟩ ⟨0,0⟩ 3))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_145 : checkTwoVarTree false (-901120) (475136) (16384) (16384) (98304) (-999424) (32768) (16384) t_145 = true := by decide +kernel
private def t_146 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨120,-24⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,0⟩ ⟨112,-24⟩ ⟨0,0⟩ 3)) (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 1))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨126,-6⟩ ⟨0,0⟩ 3) (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨126,-4⟩ ⟨0,0⟩ 3))))
private theorem c_146 : checkTwoVarTree false (-868352) (475136) (16384) (16384) (81920) (-999424) (16384) (16384) t_146 = true := by decide +kernel
private def t_147 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨120,-14⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨-1,-1⟩ ⟨136,8⟩ ⟨0,0⟩ 6) (.leaf ⟨-1,0⟩ ⟨128,-8⟩ ⟨0,0⟩ 3))) (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨124,0⟩ ⟨0,0⟩ 4) (.splitY2 (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨120,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,-1⟩ ⟨132,14⟩ ⟨0,0⟩ 6))))
private theorem c_147 : checkTwoVarTree false (-868352) (475136) (16384) (16384) (114688) (-999424) (16384) (16384) t_147 = true := by decide +kernel
private def t_148 : TwoVarTree := .splitX3 t_146 t_147
private theorem c_148 : checkTwoVarTree false (-868352) (475136) (16384) (16384) (98304) (-999424) (32768) (16384) t_148 = true := combine_splitX3 (by decide) c_146 c_147
private def t_149 : TwoVarTree := .splitX2 t_145 t_148
private theorem c_149 : checkTwoVarTree false (-884736) (475136) (32768) (16384) (98304) (-999424) (32768) (16384) t_149 = true := combine_splitX2 (by decide) c_145 c_148
private def t_150 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨168,-20⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨190,-26⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨-1,0⟩ ⟨142,2⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨126,14⟩ ⟨0,0⟩ 5))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5))))
private theorem c_150 : checkTwoVarTree false (-884736) (507904) (32768) (16384) (98304) (-999424) (32768) (16384) t_150 = true := by decide +kernel
private def t_151 : TwoVarTree := .splitY2 t_149 t_150
private theorem c_151 : checkTwoVarTree false (-884736) (491520) (32768) (32768) (98304) (-999424) (32768) (16384) t_151 = true := combine_splitY2 (by decide) c_149 c_150
private def t_152 : TwoVarTree := (.splitX3 (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 5)) (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3)))
private theorem c_152 : checkTwoVarTree false (-819200) (491520) (32768) (32768) (98304) (-999424) (32768) (16384) t_152 = true := by decide +kernel
private def t_153 : TwoVarTree := .splitX2 t_151 t_152
private theorem c_153 : checkTwoVarTree false (-851968) (491520) (65536) (32768) (98304) (-999424) (32768) (16384) t_153 = true := combine_splitX2 (by decide) c_151 c_152
private def t_154 : TwoVarTree := .splitY2 t_144 t_153
private theorem c_154 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (98304) (-999424) (32768) (16384) t_154 = true := combine_splitY2 (by decide) c_144 c_153
private def t_155 : TwoVarTree := .splitY3 t_139 t_154
private theorem c_155 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (98304) (-1015808) (32768) (32768) t_155 = true := combine_splitY3 (by decide) c_139 c_154
private def t_156 : TwoVarTree := .splitX3 t_128 t_155
private theorem c_156 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (65536) (-1015808) (65536) (32768) t_156 = true := combine_splitX3 (by decide) c_128 c_155
private def t_157 : TwoVarTree := .splitX2 t_105 t_156
private theorem c_157 : checkTwoVarTree false (-917504) (458752) (131072) (65536) (65536) (-1015808) (65536) (32768) t_157 = true := combine_splitX2 (by decide) c_105 c_156
private def t_158 : TwoVarTree := .splitY2 t_70 t_157
private theorem c_158 : checkTwoVarTree false (-917504) (393216) (131072) (131072) (65536) (-1015808) (65536) (32768) t_158 = true := combine_splitY2 (by decide) c_70 c_157

def s2_tree_9 : TwoVarTree := t_158
theorem s2_cert_9 : checkTwoVarTree false (-917504) (393216) (131072) (131072) (65536) (-1015808) (65536) (32768) s2_tree_9 = true := c_158

end DualSmale
