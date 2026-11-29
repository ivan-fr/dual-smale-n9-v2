import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,-2⟩ ⟨1,0⟩ ⟨140,16⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨138,0⟩ 6)) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨114,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨114,0⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,4⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨122,0⟩ 4))))
private theorem c_0 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (278528) (-974848) (16384) (8192) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,-2⟩ ⟨1,0⟩ ⟨118,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨118,0⟩ 3)) (.leaf ⟨0,-45⟩ ⟨0,-1⟩ ⟨200,-4⟩ 3)) (.leaf ⟨-1,-27⟩ ⟨0,-1⟩ ⟨200,-42⟩ 5))
private theorem c_1 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (278528) (-958464) (16384) (8192) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY3 t_0 t_1
private theorem c_2 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (278528) (-966656) (16384) (16384) t_2 = true := combine_splitY3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨110,0⟩ 6) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨148,8⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨124,0⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨-2,-12⟩ ⟨1,0⟩ ⟨144,8⟩ 3) (.leaf ⟨1,-8⟩ ⟨1,0⟩ ⟨144,26⟩ 3)) (.splitX3 (.leaf ⟨0,-8⟩ ⟨1,0⟩ ⟨164,24⟩ 3) (.leaf ⟨-3,-12⟩ ⟨1,0⟩ ⟨130,0⟩ 4))))
private theorem c_3 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (311296) (-974848) (16384) (8192) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,-12⟩ ⟨1,0⟩ ⟨144,18⟩ 8) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨114,0⟩ 4) (.leaf ⟨-1,-4⟩ ⟨1,0⟩ ⟨128,8⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨86,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨86,0⟩ 5)) (.splitX3 (.leaf ⟨-2,-8⟩ ⟨1,0⟩ ⟨116,4⟩ 4) (.leaf ⟨-1,-8⟩ ⟨1,0⟩ ⟨108,0⟩ 4))))
private theorem c_4 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (311296) (-958464) (16384) (8192) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY3 t_3 t_4
private theorem c_5 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (311296) (-966656) (16384) (16384) t_5 = true := combine_splitY3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitX3 t_2 t_5
private theorem c_6 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (294912) (-966656) (32768) (16384) t_6 = true := combine_splitX3 (by decide) c_2 c_5
private def t_7 : TwoVarTree := .skip
private theorem c_7 : checkTwoVarTree false (-950272) (32768) (32768) (32768) (294912) (-966656) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX2 t_6 t_7
private theorem c_8 : checkTwoVarTree false (-983040) (32768) (65536) (32768) (294912) (-966656) (32768) (16384) t_8 = true := combine_splitX2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨118,16⟩ 3) (.leaf ⟨-1,-2⟩ ⟨1,0⟩ ⟨122,16⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨112,0⟩ 5) (.leaf ⟨-3,-12⟩ ⟨1,0⟩ ⟨128,0⟩ 4)))
private theorem c_9 : checkTwoVarTree false (-1015808) (81920) (32768) (16384) (278528) (-974848) (16384) (8192) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨108,14⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨98,14⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨106,8⟩ 6) (.splitY3 (.leaf ⟨-3,-10⟩ ⟨1,0⟩ ⟨110,2⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨76,0⟩ 5))))
private theorem c_10 : checkTwoVarTree false (-1015808) (114688) (32768) (16384) (278528) (-974848) (16384) (8192) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY2 t_9 t_10
private theorem c_11 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (278528) (-974848) (16384) (8192) t_11 = true := combine_splitY2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨11,-46⟩ ⟨0,0⟩ ⟨64,0⟩ 5) (.leaf ⟨23,-92⟩ ⟨0,0⟩ ⟨128,0⟩ 7)) (.splitX2 (.splitY2 (.leaf ⟨11,-46⟩ ⟨0,0⟩ ⟨64,0⟩ 5) (.leaf ⟨21,-91⟩ ⟨0,0⟩ ⟨128,0⟩ 6)) (.splitX3 (.leaf ⟨-1,-6⟩ ⟨1,0⟩ ⟨116,20⟩ 4) (.leaf ⟨27,-90⟩ ⟨0,0⟩ ⟨128,0⟩ 3))))
private theorem c_12 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (278528) (-958464) (16384) (8192) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitY3 t_11 t_12
private theorem c_13 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (278528) (-966656) (16384) (16384) t_13 = true := combine_splitY3 (by decide) c_11 c_12
private def t_14 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨82,0⟩ 6) (.splitY3 (.leaf ⟨1,-19⟩ ⟨1,0⟩ ⟨172,40⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨84,0⟩ 4))) (.splitX3 (.splitY3 (.leaf ⟨-2,-4⟩ ⟨1,0⟩ ⟨120,8⟩ 3) (.leaf ⟨-2,-4⟩ ⟨1,0⟩ ⟨112,8⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨112,16⟩ 4)))
private theorem c_14 : checkTwoVarTree false (-1015808) (81920) (32768) (16384) (311296) (-974848) (16384) (8192) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨72,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨68,0⟩ 6)) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨98,16⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨96,16⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨80,8⟩ 4)))) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨100,16⟩ 5) (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨76,0⟩ 4) .skip) .skip)) (.leaf ⟨-1,-16⟩ ⟨0,0⟩ ⟨32,0⟩ 3))))
private theorem c_15 : checkTwoVarTree false (-1015808) (114688) (32768) (16384) (311296) (-974848) (16384) (8192) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY2 t_14 t_15
private theorem c_16 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (311296) (-974848) (16384) (8192) t_16 = true := combine_splitY2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨98,16⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨96,16⟩ 4)) (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨94,4⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨82,0⟩ 4)) (.leaf ⟨-5,-96⟩ ⟨0,0⟩ ⟨128,0⟩ 8)))
private theorem c_17 : checkTwoVarTree false (-1015808) (81920) (32768) (16384) (311296) (-958464) (16384) (8192) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨-1,1⟩ ⟨112,-8⟩ ⟨-1,-1⟩ 3) (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨70,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨104,-14⟩ ⟨-1,-1⟩ 3)) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨72,0⟩ 6) (.leaf ⟨-1,1⟩ ⟨126,-8⟩ ⟨0,0⟩ 6)))) (.splitX2 (.leaf ⟨-1,1⟩ ⟨118,0⟩ ⟨-1,-1⟩ 3) (.splitY2 (.leaf ⟨-1,1⟩ ⟨120,-4⟩ ⟨-2,0⟩ 6) (.leaf ⟨-1,1⟩ ⟨122,-2⟩ ⟨-2,0⟩ 4))))
private theorem c_18 : checkTwoVarTree false (-1032192) (114688) (16384) (16384) (311296) (-958464) (16384) (8192) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨76,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨82,8⟩ 4)) (.leaf ⟨9,-22⟩ ⟨0,0⟩ ⟨32,0⟩ 3)) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨96,16⟩ 4) (.leaf ⟨-1,-24⟩ ⟨0,0⟩ ⟨32,0⟩ 3)))
private theorem c_19 : checkTwoVarTree false (-999424) (114688) (16384) (16384) (311296) (-958464) (16384) (8192) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX2 t_18 t_19
private theorem c_20 : checkTwoVarTree false (-1015808) (114688) (32768) (16384) (311296) (-958464) (16384) (8192) t_20 = true := combine_splitX2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitY2 t_17 t_20
private theorem c_21 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (311296) (-958464) (16384) (8192) t_21 = true := combine_splitY2 (by decide) c_17 c_20
private def t_22 : TwoVarTree := .splitY3 t_16 t_21
private theorem c_22 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (311296) (-966656) (16384) (16384) t_22 = true := combine_splitY3 (by decide) c_16 c_21
private def t_23 : TwoVarTree := .splitX3 t_13 t_22
private theorem c_23 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (294912) (-966656) (32768) (16384) t_23 = true := combine_splitX3 (by decide) c_13 c_22
private def t_24 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨-2,-4⟩ ⟨1,0⟩ ⟨126,8⟩ 5) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨19,-93⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨28,-89⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) .skip))) .skip)
private theorem c_24 : checkTwoVarTree false (-950272) (98304) (32768) (32768) (294912) (-966656) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX2 t_23 t_24
private theorem c_25 : checkTwoVarTree false (-983040) (98304) (65536) (32768) (294912) (-966656) (32768) (16384) t_25 = true := combine_splitX2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitY2 t_8 t_25
private theorem c_26 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (294912) (-966656) (32768) (16384) t_26 = true := combine_splitY2 (by decide) c_8 c_25
private def t_27 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨24,-91⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨25,-90⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitX2 (.leaf ⟨12,-45⟩ ⟨0,0⟩ ⟨64,0⟩ 6) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨45,120⟩ 4))) (.leaf ⟨36,-123⟩ ⟨0,0⟩ ⟨128,0⟩ 3))
private theorem c_27 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (278528) (-933888) (16384) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨64,0⟩ 5) (.splitX3 (.leaf ⟨0,-4⟩ ⟨1,0⟩ ⟨106,0⟩ 4) (.leaf ⟨-1,-10⟩ ⟨1,0⟩ ⟨114,0⟩ 4))) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨78,0⟩ 6) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨64,0⟩ 7)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨64,0⟩ 5) (.leaf ⟨-1,-47⟩ ⟨0,0⟩ ⟨64,0⟩ 2))))
private theorem c_28 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (311296) (-942080) (16384) (8192) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨64,0⟩ 6) (.splitX2 (.leaf ⟨-1,1⟩ ⟨104,4⟩ ⟨-2,-1⟩ 2) (.leaf ⟨-1,1⟩ ⟨118,-2⟩ ⟨0,0⟩ 4))) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨64,0⟩ 4) (.leaf ⟨112,6⟩ ⟨0,0⟩ ⟨-12,143⟩ 2))) (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨106,4⟩ ⟨-2,-1⟩ 5) (.leaf ⟨-1,1⟩ ⟨110,14⟩ ⟨-2,-1⟩ 4)) (.leaf ⟨108,4⟩ ⟨0,0⟩ ⟨-8,127⟩ 3)))
private theorem c_29 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (311296) (-925696) (16384) (8192) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY3 t_28 t_29
private theorem c_30 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (311296) (-933888) (16384) (16384) t_30 = true := combine_splitY3 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .splitX3 t_27 t_30
private theorem c_31 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (294912) (-933888) (32768) (16384) t_31 = true := combine_splitX3 (by decide) c_27 c_30
private def t_32 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨130,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨126,4⟩ 4)) .skip) (.splitX2 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨23,60⟩ 4) .skip)) (.leaf ⟨39,-122⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨-1,-12⟩ ⟨1,0⟩ ⟨132,0⟩ 4) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨-4,-20⟩ ⟨1,0⟩ ⟨128,4⟩ 4) (.leaf ⟨-3,-94⟩ ⟨0,0⟩ ⟨130,0⟩ 3)) .skip)) (.leaf ⟨108,6⟩ ⟨0,0⟩ ⟨-12,127⟩ 4)))
private theorem c_32 : checkTwoVarTree false (-950272) (32768) (32768) (32768) (294912) (-933888) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX2 t_31 t_32
private theorem c_33 : checkTwoVarTree false (-983040) (32768) (65536) (32768) (294912) (-933888) (32768) (16384) t_33 = true := combine_splitX2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,56⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨112,-4⟩ ⟨-1,-1⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,34⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨110,-22⟩ ⟨-1,-1⟩ 3))) (.splitY3 (.leaf ⟨34,-123⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨36,-123⟩ ⟨0,0⟩ ⟨128,0⟩ 3))) (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 3))
private theorem c_34 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (278528) (-933888) (16384) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,1⟩ ⟨120,-4⟩ ⟨-1,-1⟩ 2) (.splitY2 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨-1,1⟩ ⟨108,12⟩ ⟨-1,-1⟩ 3))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,16⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨-1,1⟩ ⟨104,-22⟩ ⟨-1,-1⟩ 3) (.leaf ⟨-1,1⟩ ⟨104,-12⟩ ⟨-1,-1⟩ 3)))) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨102,22⟩ 4) (.leaf ⟨-4,-97⟩ ⟨0,0⟩ ⟨130,0⟩ 3)))
private theorem c_35 : checkTwoVarTree false (-1015808) (81920) (32768) (16384) (311296) (-942080) (16384) (8192) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨94,46⟩ ⟨0,0⟩ 8) (.leaf ⟨-1,0⟩ ⟨98,6⟩ ⟨0,0⟩ 5)) (.leaf ⟨112,16⟩ ⟨0,0⟩ ⟨-14,127⟩ 3))
private theorem c_36 : checkTwoVarTree false (-1015808) (81920) (32768) (16384) (311296) (-925696) (16384) (8192) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitY3 t_35 t_36
private theorem c_37 : checkTwoVarTree false (-1015808) (81920) (32768) (16384) (311296) (-933888) (16384) (16384) t_37 = true := combine_splitY3 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,44⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨104,-16⟩ ⟨-1,-1⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨102,38⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨112,-4⟩ ⟨-1,-1⟩ 3)))
private theorem c_38 : checkTwoVarTree false (-1032192) (114688) (16384) (16384) (311296) (-933888) (16384) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.leaf ⟨37,-86⟩ ⟨0,0⟩ ⟨128,0⟩ 3)
private theorem c_39 : checkTwoVarTree false (-999424) (114688) (16384) (16384) (303104) (-946176) (8192) (4096) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨72,4⟩ 6)
private theorem c_40 : checkTwoVarTree false (-999424) (106496) (16384) (8192) (303104) (-937984) (8192) (4096) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitX2 (.leaf ⟨-1,1⟩ ⟨104,-8⟩ ⟨-1,-1⟩ 3) (.splitX3 (.leaf ⟨-2,-6⟩ ⟨1,0⟩ ⟨64,0⟩ 6) (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨64,0⟩ 5) (.splitX2 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨64,0⟩ 8) (.leaf ⟨-5,-60⟩ ⟨0,0⟩ ⟨72,0⟩ 5)))) (.splitY2 (.leaf ⟨-5,-64⟩ ⟨0,0⟩ ⟨64,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))))
private theorem c_41 : checkTwoVarTree false (-999424) (122880) (16384) (8192) (303104) (-937984) (8192) (4096) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY2 t_40 t_41
private theorem c_42 : checkTwoVarTree false (-999424) (114688) (16384) (16384) (303104) (-937984) (8192) (4096) t_42 = true := combine_splitY2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitY3 t_39 t_42
private theorem c_43 : checkTwoVarTree false (-999424) (114688) (16384) (16384) (303104) (-942080) (8192) (8192) t_43 = true := combine_splitY3 (by decide) c_39 c_42
private def t_44 : TwoVarTree := (.leaf ⟨-2,-93⟩ ⟨0,0⟩ ⟨128,0⟩ 3)
private theorem c_44 : checkTwoVarTree false (-999424) (114688) (16384) (16384) (319488) (-942080) (8192) (8192) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitX3 t_43 t_44
private theorem c_45 : checkTwoVarTree false (-999424) (114688) (16384) (16384) (311296) (-942080) (16384) (8192) t_45 = true := combine_splitX3 (by decide) c_43 c_44
private def t_46 : TwoVarTree := (.leaf ⟨-5,-128⟩ ⟨0,0⟩ ⟨128,0⟩ 5)
private theorem c_46 : checkTwoVarTree false (-999424) (114688) (16384) (16384) (311296) (-925696) (16384) (8192) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitY3 t_45 t_46
private theorem c_47 : checkTwoVarTree false (-999424) (114688) (16384) (16384) (311296) (-933888) (16384) (16384) t_47 = true := combine_splitY3 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .splitX2 t_38 t_47
private theorem c_48 : checkTwoVarTree false (-1015808) (114688) (32768) (16384) (311296) (-933888) (16384) (16384) t_48 = true := combine_splitX2 (by decide) c_38 c_47
private def t_49 : TwoVarTree := .splitY2 t_37 t_48
private theorem c_49 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (311296) (-933888) (16384) (16384) t_49 = true := combine_splitY2 (by decide) c_37 c_48
private def t_50 : TwoVarTree := .splitX3 t_34 t_49
private theorem c_50 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (294912) (-933888) (32768) (16384) t_50 = true := combine_splitX3 (by decide) c_34 c_49
private def t_51 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨36,-123⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨19,-61⟩ ⟨0,0⟩ ⟨64,0⟩ 6)) (.splitY3 (.leaf ⟨128,8⟩ ⟨0,0⟩ ⟨-13,159⟩ 4) (.leaf ⟨-3,-128⟩ ⟨0,0⟩ ⟨128,0⟩ 3)))
private theorem c_51 : checkTwoVarTree false (-950272) (98304) (32768) (32768) (294912) (-933888) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitX2 t_50 t_51
private theorem c_52 : checkTwoVarTree false (-983040) (98304) (65536) (32768) (294912) (-933888) (32768) (16384) t_52 = true := combine_splitX2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := .splitY2 t_33 t_52
private theorem c_53 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (294912) (-933888) (32768) (16384) t_53 = true := combine_splitY2 (by decide) c_33 c_52
private def t_54 : TwoVarTree := .splitY3 t_26 t_53
private theorem c_54 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (294912) (-950272) (32768) (32768) t_54 = true := combine_splitY3 (by decide) c_26 c_53
private def t_55 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,-32⟩ ⟨0,-1⟩ ⟨218,-26⟩ 3) .skip) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨132,34⟩ 3) (.leaf ⟨1,-18⟩ ⟨0,-1⟩ ⟨218,-74⟩ 3)) .skip))
private theorem c_55 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (344064) (-974848) (16384) (8192) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨132,32⟩ 3) (.leaf ⟨1,-12⟩ ⟨1,0⟩ ⟨128,0⟩ 4)) (.splitX3 (.leaf ⟨0,-4⟩ ⟨1,0⟩ ⟨120,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨132,14⟩ 4))) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨64,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨112,18⟩ 4)) (.splitX3 (.leaf ⟨1,-4⟩ ⟨1,0⟩ ⟨124,16⟩ 4) (.leaf ⟨0,-4⟩ ⟨1,0⟩ ⟨140,36⟩ 4))))
private theorem c_56 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (344064) (-958464) (16384) (8192) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitY3 t_55 t_56
private theorem c_57 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (344064) (-966656) (16384) (16384) t_57 = true := combine_splitY3 (by decide) c_55 c_56
private def t_58 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨156,42⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨156,24⟩ 3)) .skip) (.leaf ⟨-10,-67⟩ ⟨0,0⟩ ⟨128,0⟩ 5))
private theorem c_58 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (376832) (-974848) (16384) (8192) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,-8⟩ ⟨1,0⟩ ⟨126,4⟩ 5) (.leaf ⟨1,-4⟩ ⟨1,0⟩ ⟨116,12⟩ 4)) (.splitX3 (.leaf ⟨-2,-8⟩ ⟨1,0⟩ ⟨134,4⟩ 6) .skip)) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,-4⟩ ⟨1,0⟩ ⟨126,16⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨124,26⟩ 3)) (.leaf ⟨-5,-34⟩ ⟨0,0⟩ ⟨64,2⟩ 3)) (.splitX3 (.leaf ⟨-9,-59⟩ ⟨0,0⟩ ⟨108,2⟩ 4) .skip)))
private theorem c_59 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (376832) (-958464) (16384) (8192) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitY3 t_58 t_59
private theorem c_60 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (376832) (-966656) (16384) (16384) t_60 = true := combine_splitY3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitX3 t_57 t_60
private theorem c_61 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (360448) (-966656) (32768) (16384) t_61 = true := combine_splitX3 (by decide) c_57 c_60
private def t_62 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨9,-96⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨3,-105⟩ ⟨0,0⟩ ⟨140,16⟩ 4)) (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨-9,-78⟩ ⟨0,0⟩ ⟨132,4⟩ 3) (.leaf ⟨-6,-79⟩ ⟨0,0⟩ ⟨134,6⟩ 3)) (.leaf ⟨-9,-94⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.leaf ⟨-10,-93⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY2 (.leaf ⟨-3,-44⟩ ⟨0,0⟩ ⟨62,-2⟩ 5) (.leaf ⟨48,0⟩ ⟨0,0⟩ ⟨1,64⟩ 4))))
private theorem c_62 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (360448) (-933888) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY3 t_61 t_62
private theorem c_63 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (360448) (-950272) (32768) (32768) t_63 = true := combine_splitY3 (by decide) c_61 c_62
private def t_64 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitY3 .skip (.leaf ⟨28,0⟩ ⟨0,0⟩ ⟨-3,36⟩ 4)) .skip))
private theorem c_64 : checkTwoVarTree false (-950272) (32768) (32768) (32768) (360448) (-950272) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX2 t_63 t_64
private theorem c_65 : checkTwoVarTree false (-983040) (32768) (65536) (32768) (360448) (-950272) (32768) (32768) t_65 = true := combine_splitX2 (by decide) c_63 c_64
private def t_66 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,-65⟩ ⟨0,0⟩ ⟨132,0⟩ 4) (.leaf ⟨5,-50⟩ ⟨0,0⟩ ⟨104,16⟩ 4)) .skip) (.splitX2 (.splitX3 (.leaf ⟨0,-32⟩ ⟨0,0⟩ ⟨59,4⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨198,-56⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨116,34⟩ 5) .skip)))
private theorem c_66 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (344064) (-974848) (16384) (8192) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨98,18⟩ 5) (.leaf ⟨-12,-81⟩ ⟨0,0⟩ ⟨140,-6⟩ 3)) (.splitX3 (.leaf ⟨1,-44⟩ ⟨0,0⟩ ⟨76,0⟩ 3) (.leaf ⟨2,-6⟩ ⟨1,0⟩ ⟨134,38⟩ 5)))
private theorem c_67 : checkTwoVarTree false (-1015808) (81920) (32768) (16384) (344064) (-958464) (16384) (8192) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨9,-79⟩ ⟨0,0⟩ ⟨124,22⟩ 3) (.leaf ⟨1,-78⟩ ⟨0,0⟩ ⟨128,16⟩ 4)) (.splitX2 (.leaf ⟨-1,1⟩ ⟨108,0⟩ ⟨-1,-1⟩ 3) (.splitX3 (.leaf ⟨1,-48⟩ ⟨0,0⟩ ⟨74,6⟩ 3) (.leaf ⟨11,-78⟩ ⟨0,0⟩ ⟨124,30⟩ 3)))) (.splitX3 (.leaf ⟨2,-79⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨0,-77⟩ ⟨0,0⟩ ⟨124,12⟩ 3)))
private theorem c_68 : checkTwoVarTree false (-1015808) (114688) (32768) (16384) (344064) (-958464) (16384) (8192) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitY2 t_67 t_68
private theorem c_69 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (344064) (-958464) (16384) (8192) t_69 = true := combine_splitY2 (by decide) c_67 c_68
private def t_70 : TwoVarTree := .splitY3 t_66 t_69
private theorem c_70 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (344064) (-966656) (16384) (16384) t_70 = true := combine_splitY3 (by decide) c_66 c_69
private def t_71 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨-1,-8⟩ ⟨1,0⟩ ⟨122,12⟩ 7) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,30⟩ 3)) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨-1,-8⟩ ⟨1,0⟩ ⟨120,18⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨196,-64⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨208,-76⟩ 3)) .skip))
private theorem c_71 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (376832) (-974848) (16384) (8192) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨198,-64⟩ 4) (.leaf ⟨-20,-63⟩ ⟨0,0⟩ ⟨116,-16⟩ 3)) (.splitX3 (.leaf ⟨-11,-86⟩ ⟨0,0⟩ ⟨148,4⟩ 3) .skip)) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨-12,-63⟩ ⟨0,0⟩ ⟨112,-6⟩ 3) (.leaf ⟨-11,-78⟩ ⟨0,0⟩ ⟨128,-6⟩ 2)) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨198,-48⟩ 4)) (.splitX3 (.leaf ⟨-9,-78⟩ ⟨0,0⟩ ⟨128,2⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨192,-56⟩ 6))))
private theorem c_72 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (376832) (-958464) (16384) (8192) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitY3 t_71 t_72
private theorem c_73 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (376832) (-966656) (16384) (16384) t_73 = true := combine_splitY3 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitX3 t_70 t_73
private theorem c_74 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (360448) (-966656) (32768) (16384) t_74 = true := combine_splitX3 (by decide) c_70 c_73
private def t_75 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-7,128⟩ 4) (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨-1,16⟩ 3)) (.splitY3 (.splitY2 (.leaf ⟨-5,-46⟩ ⟨0,0⟩ ⟨64,0⟩ 5) (.splitX2 (.leaf ⟨-24,-91⟩ ⟨0,0⟩ ⟨136,-14⟩ 6) (.leaf ⟨-5,-91⟩ ⟨0,0⟩ ⟨128,0⟩ 6))) (.leaf ⟨2,-111⟩ ⟨0,0⟩ ⟨140,6⟩ 6)))
private theorem c_75 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (360448) (-933888) (32768) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitY3 t_74 t_75
private theorem c_76 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (360448) (-950272) (32768) (32768) t_76 = true := combine_splitY3 (by decide) c_74 c_75
private def t_77 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-5,128⟩ 4) (.leaf ⟨56,0⟩ ⟨0,0⟩ ⟨-3,64⟩ 4)) (.splitY3 .skip (.leaf ⟨4,-105⟩ ⟨0,0⟩ ⟨128,8⟩ 7))))
private theorem c_77 : checkTwoVarTree false (-950272) (98304) (32768) (32768) (360448) (-950272) (32768) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX2 t_76 t_77
private theorem c_78 : checkTwoVarTree false (-983040) (98304) (65536) (32768) (360448) (-950272) (32768) (32768) t_78 = true := combine_splitX2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitY2 t_65 t_78
private theorem c_79 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (360448) (-950272) (32768) (32768) t_79 = true := combine_splitY2 (by decide) c_65 c_78
private def t_80 : TwoVarTree := .splitX3 t_54 t_79
private theorem c_80 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (327680) (-950272) (65536) (32768) t_80 = true := combine_splitX3 (by decide) c_54 c_79
private def t_81 : TwoVarTree := .skip
private theorem c_81 : checkTwoVarTree false (-851968) (65536) (65536) (65536) (327680) (-950272) (65536) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX2 t_80 t_81
private theorem c_82 : checkTwoVarTree false (-917504) (65536) (131072) (65536) (327680) (-950272) (65536) (32768) t_82 = true := combine_splitX2 (by decide) c_80 c_81

def s2_tree_18 : TwoVarTree := t_82
theorem s2_cert_18 : checkTwoVarTree false (-917504) (65536) (131072) (65536) (327680) (-950272) (65536) (32768) s2_tree_18 = true := c_82

end DualSmale
