import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-1032192) (-245760) (16384) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 .skip (.splitY3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨118,16⟩ 3) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,18⟩ 3))) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨120,0⟩ 4) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,16⟩ 4))))
private theorem c_1 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-999424) (-253952) (16384) (8192) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,12⟩ 8) (.splitY3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,2⟩ 4) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨108,8⟩ 4))) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,0⟩ 5) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨108,0⟩ 7))))
private theorem c_2 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-999424) (-237568) (16384) (8192) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY3 t_1 t_2
private theorem c_3 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-999424) (-245760) (16384) (16384) t_3 = true := combine_splitY3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitX3 t_0 t_3
private theorem c_4 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-1015808) (-245760) (32768) (16384) t_4 = true := combine_splitX3 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitY3 .skip (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,12⟩ 6)))))
private theorem c_5 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-1032192) (-212992) (16384) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .skip
private theorem c_6 : checkTwoVarTree false (294912) (933888) (32768) (16384) (-999424) (-221184) (16384) (8192) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨10,63⟩ ⟨64,0⟩ ⟨0,0⟩ 2))) (.splitY2 .skip (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨178,16⟩ ⟨1,1⟩ 4)))) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨184,0⟩ ⟨1,1⟩ 5) (.splitX3 .skip (.leaf ⟨15,95⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.leaf ⟨0,0⟩ ⟨186,6⟩ ⟨1,1⟩ 6) (.leaf ⟨0,0⟩ ⟨168,32⟩ ⟨1,1⟩ 4))))
private theorem c_7 : checkTwoVarTree false (278528) (966656) (16384) (16384) (-999424) (-221184) (16384) (8192) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨148,16⟩ ⟨1,1⟩ 5)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨184,8⟩ ⟨1,1⟩ 3))) (.splitX3 .skip (.splitY3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,4⟩ 3) (.leaf ⟨-1,-1⟩ ⟨-2,0⟩ ⟨122,8⟩ 5))))
private theorem c_8 : checkTwoVarTree false (311296) (958464) (16384) (8192) (-999424) (-221184) (16384) (8192) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨164,16⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨158,32⟩ ⟨1,1⟩ 4)) (.splitY2 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,14⟩ 4) (.leaf ⟨-4,63⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,14⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,1⟩ 2))))
private theorem c_9 : checkTwoVarTree false (311296) (974848) (16384) (8192) (-999424) (-221184) (16384) (8192) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY2 t_8 t_9
private theorem c_10 : checkTwoVarTree false (311296) (966656) (16384) (16384) (-999424) (-221184) (16384) (8192) t_10 = true := combine_splitY2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitX2 t_7 t_10
private theorem c_11 : checkTwoVarTree false (294912) (966656) (32768) (16384) (-999424) (-221184) (16384) (8192) t_11 = true := combine_splitX2 (by decide) c_7 c_10
private def t_12 : TwoVarTree := .splitY2 t_6 t_11
private theorem c_12 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-999424) (-221184) (16384) (8192) t_12 = true := combine_splitY2 (by decide) c_6 c_11
private def t_13 : TwoVarTree := (.splitX2 .skip (.splitX3 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨-1,-1⟩ ⟨-2,0⟩ ⟨118,16⟩ 7)) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨-1,-1⟩ ⟨-2,0⟩ ⟨114,22⟩ 6))))))
private theorem c_13 : checkTwoVarTree false (294912) (933888) (32768) (16384) (-999424) (-204800) (16384) (8192) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨21,126⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨182,8⟩ ⟨1,1⟩ 4)) (.splitX3 .skip (.leaf ⟨12,43⟩ ⟨64,0⟩ ⟨0,0⟩ 4)))) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨166,32⟩ ⟨1,1⟩ 6) (.leaf ⟨0,0⟩ ⟨184,32⟩ ⟨1,1⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨156,32⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨188,40⟩ ⟨1,1⟩ 4))))
private theorem c_14 : checkTwoVarTree false (278528) (966656) (16384) (16384) (-999424) (-204800) (16384) (8192) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,12⟩ 4) (.splitY2 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨96,28⟩ 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨178,32⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,1⟩ 4))))
private theorem c_15 : checkTwoVarTree false (311296) (966656) (16384) (16384) (-1007616) (-204800) (8192) (8192) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨0,0⟩ ⟨176,16⟩ ⟨1,1⟩ 4) (.leaf ⟨-1,-1⟩ ⟨-2,0⟩ ⟨114,22⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨156,32⟩ ⟨1,1⟩ 4) (.leaf ⟨-4,93⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,1⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,1⟩ 3)))
private theorem c_16 : checkTwoVarTree false (311296) (966656) (16384) (16384) (-991232) (-204800) (8192) (8192) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX3 t_15 t_16
private theorem c_17 : checkTwoVarTree false (311296) (966656) (16384) (16384) (-999424) (-204800) (16384) (8192) t_17 = true := combine_splitX3 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .splitX2 t_14 t_17
private theorem c_18 : checkTwoVarTree false (294912) (966656) (32768) (16384) (-999424) (-204800) (16384) (8192) t_18 = true := combine_splitX2 (by decide) c_14 c_17
private def t_19 : TwoVarTree := .splitY2 t_13 t_18
private theorem c_19 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-999424) (-204800) (16384) (8192) t_19 = true := combine_splitY2 (by decide) c_13 c_18
private def t_20 : TwoVarTree := .splitY3 t_12 t_19
private theorem c_20 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-999424) (-212992) (16384) (16384) t_20 = true := combine_splitY3 (by decide) c_12 c_19
private def t_21 : TwoVarTree := .splitX3 t_5 t_20
private theorem c_21 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-1015808) (-212992) (32768) (16384) t_21 = true := combine_splitX3 (by decide) c_5 c_20
private def t_22 : TwoVarTree := .splitY3 t_4 t_21
private theorem c_22 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-1015808) (-229376) (32768) (32768) t_22 = true := combine_splitY3 (by decide) c_4 c_21
private def t_23 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitX3 .skip (.splitY3 .skip (.leaf ⟨-1,-1⟩ ⟨-2,0⟩ ⟨122,8⟩ 5)))) (.splitX2 (.leaf ⟨128,0⟩ ⟨27,-73⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨-7,-46⟩ ⟨0,0⟩ 2)))
private theorem c_23 : checkTwoVarTree false (278528) (925696) (16384) (8192) (-950272) (-245760) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨128,0⟩ ⟨23,-66⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨24,-67⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨26,-67⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨128,0⟩ ⟨25,-65⟩ ⟨0,0⟩ 6) (.leaf ⟨128,0⟩ ⟨25,-66⟩ ⟨0,0⟩ 3)))) (.leaf ⟨128,0⟩ ⟨-7,-47⟩ ⟨0,0⟩ 4))
private theorem c_24 : checkTwoVarTree false (278528) (925696) (16384) (8192) (-950272) (-212992) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY3 t_23 t_24
private theorem c_25 : checkTwoVarTree false (278528) (925696) (16384) (8192) (-950272) (-229376) (32768) (32768) t_25 = true := combine_splitY3 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,6⟩ 5)) (.splitX3 .skip (.leaf ⟨26,125⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨128,0⟩ ⟨33,-97⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,10⟩ 4)) (.leaf ⟨128,0⟩ ⟨37,-98⟩ ⟨0,0⟩ 6)) (.splitY3 (.leaf ⟨128,0⟩ ⟨35,-95⟩ ⟨0,0⟩ 4) (.leaf ⟨39,122⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))) (.leaf ⟨128,0⟩ ⟨40,-109⟩ ⟨0,0⟩ 3))
private theorem c_26 : checkTwoVarTree false (278528) (942080) (16384) (8192) (-950272) (-245760) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.leaf ⟨160,20⟩ ⟨20,-115⟩ ⟨0,1⟩ 4)
private theorem c_27 : checkTwoVarTree false (278528) (942080) (16384) (8192) (-950272) (-212992) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitY3 t_26 t_27
private theorem c_28 : checkTwoVarTree false (278528) (942080) (16384) (8192) (-950272) (-229376) (32768) (32768) t_28 = true := combine_splitY3 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitY2 t_25 t_28
private theorem c_29 : checkTwoVarTree false (278528) (933888) (16384) (16384) (-950272) (-229376) (32768) (32768) t_29 = true := combine_splitY2 (by decide) c_25 c_28
private def t_30 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨110,6⟩ 4)) (.splitX3 .skip (.leaf ⟨-1,64⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨-3,128⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_30 : checkTwoVarTree false (311296) (925696) (16384) (8192) (-950272) (-245760) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,1⟩ 4) (.leaf ⟨128,0⟩ ⟨-9,-74⟩ ⟨0,0⟩ 3))) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,1⟩ 3) (.leaf ⟨-17,148⟩ ⟨128,4⟩ ⟨0,0⟩ 4)))) (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨53,117⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨51,117⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨-11,140⟩ ⟨128,0⟩ ⟨0,0⟩ 7))) (.leaf ⟨108,-8⟩ ⟨-9,-101⟩ ⟨0,0⟩ 3)))
private theorem c_31 : checkTwoVarTree false (303104) (925696) (8192) (8192) (-966656) (-212992) (16384) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.leaf ⟨5,127⟩ ⟨128,0⟩ ⟨0,0⟩ 4)
private theorem c_32 : checkTwoVarTree false (319488) (925696) (8192) (8192) (-966656) (-212992) (16384) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX2 t_31 t_32
private theorem c_33 : checkTwoVarTree false (311296) (925696) (16384) (8192) (-966656) (-212992) (16384) (16384) t_33 = true := combine_splitX2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.leaf ⟨136,-4⟩ ⟨-13,-118⟩ ⟨0,0⟩ 5)
private theorem c_34 : checkTwoVarTree false (311296) (925696) (16384) (8192) (-933888) (-212992) (16384) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX3 t_33 t_34
private theorem c_35 : checkTwoVarTree false (311296) (925696) (16384) (8192) (-950272) (-212992) (32768) (16384) t_35 = true := combine_splitX3 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitY3 t_30 t_35
private theorem c_36 : checkTwoVarTree false (311296) (925696) (16384) (8192) (-950272) (-229376) (32768) (32768) t_36 = true := combine_splitY3 (by decide) c_30 c_35
private def t_37 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,6⟩ 4) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,22⟩ 6)) (.splitX2 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,4⟩ 4) (.leaf ⟨128,0⟩ ⟨41,-101⟩ ⟨0,0⟩ 3)) (.leaf ⟨126,-2⟩ ⟨-9,-133⟩ ⟨0,0⟩ 4))) (.leaf ⟨-1,16⟩ ⟨16,0⟩ ⟨0,0⟩ 5))
private theorem c_37 : checkTwoVarTree false (311296) (942080) (16384) (8192) (-950272) (-245760) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨50,139⟩ ⟨214,-44⟩ ⟨-1,1⟩ 2) (.leaf ⟨116,-10⟩ ⟨-14,-127⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,16⟩ ⟨16,0⟩ ⟨0,0⟩ 3))
private theorem c_38 : checkTwoVarTree false (311296) (942080) (16384) (8192) (-950272) (-212992) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY3 t_37 t_38
private theorem c_39 : checkTwoVarTree false (311296) (942080) (16384) (8192) (-950272) (-229376) (32768) (32768) t_39 = true := combine_splitY3 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitY2 t_36 t_39
private theorem c_40 : checkTwoVarTree false (311296) (933888) (16384) (16384) (-950272) (-229376) (32768) (32768) t_40 = true := combine_splitY2 (by decide) c_36 c_39
private def t_41 : TwoVarTree := .splitX2 t_29 t_40
private theorem c_41 : checkTwoVarTree false (294912) (933888) (32768) (16384) (-950272) (-229376) (32768) (32768) t_41 = true := combine_splitX2 (by decide) c_29 c_40
private def t_42 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨11,63⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨36,123⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨33,124⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨31,124⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY3 (.splitX3 (.leaf ⟨21,94⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨3,109⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨24,97⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_42 : checkTwoVarTree false (278528) (966656) (16384) (16384) (-950272) (-229376) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨47,-119⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,23⟩ ⟨32,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨39,93⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-9,109⟩ ⟨132,-2⟩ ⟨0,0⟩ 3))) (.splitX3 (.leaf ⟨128,0⟩ ⟨49,-118⟩ ⟨0,0⟩ 7) (.splitX2 (.leaf ⟨106,34⟩ ⟨32,-135⟩ ⟨0,0⟩ 4) (.leaf ⟨-3,59⟩ ⟨78,0⟩ ⟨0,0⟩ 2))))
private theorem c_43 : checkTwoVarTree false (311296) (958464) (16384) (8192) (-950272) (-229376) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨35,92⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨108,16⟩ 4) (.leaf ⟨-8,103⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,0⟩ 4) (.leaf ⟨-8,89⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,1⟩ 3))) (.leaf ⟨96,32⟩ ⟨40,-143⟩ ⟨0,0⟩ 2))
private theorem c_44 : checkTwoVarTree false (311296) (974848) (16384) (8192) (-950272) (-245760) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitX3 (.leaf ⟨0,0⟩ ⟨208,60⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 6))
private theorem c_45 : checkTwoVarTree false (311296) (974848) (16384) (8192) (-950272) (-212992) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY3 t_44 t_45
private theorem c_46 : checkTwoVarTree false (311296) (974848) (16384) (8192) (-950272) (-229376) (32768) (32768) t_46 = true := combine_splitY3 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitY2 t_43 t_46
private theorem c_47 : checkTwoVarTree false (311296) (966656) (16384) (16384) (-950272) (-229376) (32768) (32768) t_47 = true := combine_splitY2 (by decide) c_43 c_46
private def t_48 : TwoVarTree := .splitX2 t_42 t_47
private theorem c_48 : checkTwoVarTree false (294912) (966656) (32768) (16384) (-950272) (-229376) (32768) (32768) t_48 = true := combine_splitX2 (by decide) c_42 c_47
private def t_49 : TwoVarTree := .splitY2 t_41 t_48
private theorem c_49 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-950272) (-229376) (32768) (32768) t_49 = true := combine_splitY2 (by decide) c_41 c_48
private def t_50 : TwoVarTree := .splitX3 t_22 t_49
private theorem c_50 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-983040) (-229376) (65536) (32768) t_50 = true := combine_splitX3 (by decide) c_22 c_49
private def t_51 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitX2 .skip (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨112,-8⟩ ⟨-14,-127⟩ ⟨0,0⟩ 4))) (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-2,0⟩ ⟨114,26⟩ 3)) (.leaf ⟨-9,118⟩ ⟨136,4⟩ ⟨0,0⟩ 5)))))) (.splitX2 .skip (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-2,0⟩ ⟨114,28⟩ 3)) (.leaf ⟨-9,118⟩ ⟨138,4⟩ ⟨0,0⟩ 4))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨158,32⟩ ⟨1,1⟩ 3)) (.leaf ⟨-1,64⟩ ⟨64,0⟩ ⟨0,0⟩ 2))))))))
private theorem c_51 : checkTwoVarTree false (294912) (933888) (32768) (16384) (-1015808) (-180224) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨178,32⟩ ⟨1,1⟩ 4)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨166,48⟩ ⟨1,1⟩ 4)))))) (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 .skip (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,1⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨170,10⟩ ⟨1,1⟩ 6) (.leaf ⟨0,0⟩ ⟨154,32⟩ ⟨1,1⟩ 5))) (.splitY2 (.leaf ⟨1,64⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,104⟩ ⟨130,0⟩ ⟨0,0⟩ 3))))))
private theorem c_52 : checkTwoVarTree false (294912) (933888) (32768) (16384) (-1015808) (-147456) (32768) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitY3 t_51 t_52
private theorem c_53 : checkTwoVarTree false (294912) (933888) (32768) (16384) (-1015808) (-163840) (32768) (32768) t_53 = true := combine_splitY3 (by decide) c_51 c_52
private def t_54 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 .skip (.splitX3 .skip (.leaf ⟨23,126⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.splitX3 .skip (.leaf ⟨11,63⟩ ⟨64,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨176,32⟩ ⟨1,1⟩ 5))) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨160,32⟩ ⟨1,1⟩ 4)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,1⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨184,16⟩ ⟨1,1⟩ 5) (.leaf ⟨0,0⟩ ⟨178,32⟩ ⟨1,1⟩ 4)))))
private theorem c_54 : checkTwoVarTree false (278528) (958464) (16384) (8192) (-1015808) (-180224) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨184,16⟩ ⟨1,1⟩ 6) (.leaf ⟨0,0⟩ ⟨180,32⟩ ⟨1,1⟩ 4)) (.leaf ⟨0,0⟩ ⟨174,48⟩ ⟨1,1⟩ 5)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨164,32⟩ ⟨1,1⟩ 5) (.leaf ⟨0,0⟩ ⟨190,32⟩ ⟨1,1⟩ 4)) (.leaf ⟨0,0⟩ ⟨182,48⟩ ⟨1,1⟩ 4))))
private theorem c_55 : checkTwoVarTree false (278528) (958464) (16384) (8192) (-1015808) (-147456) (32768) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitY3 t_54 t_55
private theorem c_56 : checkTwoVarTree false (278528) (958464) (16384) (8192) (-1015808) (-163840) (32768) (32768) t_56 = true := combine_splitY3 (by decide) c_54 c_55
private def t_57 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨184,32⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨186,48⟩ ⟨1,1⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨186,40⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨190,56⟩ ⟨1,1⟩ 3)))) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨180,48⟩ ⟨1,1⟩ 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨196,56⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨202,64⟩ ⟨1,1⟩ 4))))
private theorem c_57 : checkTwoVarTree false (278528) (974848) (16384) (8192) (-1015808) (-163840) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitY2 t_56 t_57
private theorem c_58 : checkTwoVarTree false (278528) (966656) (16384) (16384) (-1015808) (-163840) (32768) (32768) t_58 = true := combine_splitY2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .skip
private theorem c_59 : checkTwoVarTree false (311296) (958464) (16384) (8192) (-1032192) (-180224) (16384) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨196,-24⟩ ⟨1,1⟩ 5) (.leaf ⟨0,2⟩ ⟨200,-8⟩ ⟨1,1⟩ 4)) (.leaf ⟨0,0⟩ ⟨156,32⟩ ⟨1,1⟩ 5))
private theorem c_60 : checkTwoVarTree false (303104) (958464) (8192) (8192) (-999424) (-180224) (16384) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨-1,23⟩ ⟨32,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitY3 .skip (.leaf ⟨-3,88⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨-4,93⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,1⟩ 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,1⟩ 2) (.leaf ⟨-1,24⟩ ⟨32,0⟩ ⟨0,0⟩ 2))) (.leaf ⟨0,0⟩ ⟨176,32⟩ ⟨1,1⟩ 3)))
private theorem c_61 : checkTwoVarTree false (319488) (958464) (8192) (8192) (-999424) (-180224) (16384) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitX2 t_60 t_61
private theorem c_62 : checkTwoVarTree false (311296) (958464) (16384) (8192) (-999424) (-180224) (16384) (16384) t_62 = true := combine_splitX2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := .splitX3 t_59 t_62
private theorem c_63 : checkTwoVarTree false (311296) (958464) (16384) (8192) (-1015808) (-180224) (32768) (16384) t_63 = true := combine_splitX3 (by decide) c_59 c_62
private def t_64 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨170,32⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨172,48⟩ ⟨1,1⟩ 4)) (.leaf ⟨0,0⟩ ⟨188,32⟩ ⟨1,1⟩ 5)))
private theorem c_64 : checkTwoVarTree false (311296) (958464) (16384) (8192) (-1015808) (-147456) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitY3 t_63 t_64
private theorem c_65 : checkTwoVarTree false (311296) (958464) (16384) (8192) (-1015808) (-163840) (32768) (32768) t_65 = true := combine_splitY3 (by decide) c_63 c_64
private def t_66 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 .skip (.splitY3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨108,20⟩ 5) (.splitX2 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨108,10⟩ 5)))) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨170,32⟩ ⟨1,1⟩ 5) (.leaf ⟨0,0⟩ ⟨172,32⟩ ⟨1,1⟩ 4)))) (.splitX2 (.leaf ⟨0,0⟩ ⟨174,48⟩ ⟨1,1⟩ 5) (.leaf ⟨0,0⟩ ⟨176,48⟩ ⟨1,1⟩ 4)))
private theorem c_66 : checkTwoVarTree false (311296) (974848) (16384) (8192) (-1015808) (-180224) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨176,48⟩ ⟨1,1⟩ 4)) (.leaf ⟨0,0⟩ ⟨186,32⟩ ⟨1,1⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨204,56⟩ ⟨1,1⟩ 3) (.leaf ⟨23,60⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨198,56⟩ ⟨1,1⟩ 3) (.leaf ⟨0,0⟩ ⟨96,-16⟩ ⟨1,0⟩ 4))))
private theorem c_67 : checkTwoVarTree false (311296) (974848) (16384) (8192) (-1015808) (-147456) (32768) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY3 t_66 t_67
private theorem c_68 : checkTwoVarTree false (311296) (974848) (16384) (8192) (-1015808) (-163840) (32768) (32768) t_68 = true := combine_splitY3 (by decide) c_66 c_67
private def t_69 : TwoVarTree := .splitY2 t_65 t_68
private theorem c_69 : checkTwoVarTree false (311296) (966656) (16384) (16384) (-1015808) (-163840) (32768) (32768) t_69 = true := combine_splitY2 (by decide) c_65 c_68
private def t_70 : TwoVarTree := .splitX2 t_58 t_69
private theorem c_70 : checkTwoVarTree false (294912) (966656) (32768) (16384) (-1015808) (-163840) (32768) (32768) t_70 = true := combine_splitX2 (by decide) c_58 c_69
private def t_71 : TwoVarTree := .splitY2 t_53 t_70
private theorem c_71 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-1015808) (-163840) (32768) (32768) t_71 = true := combine_splitY2 (by decide) c_53 c_70
private def t_72 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨59,145⟩ ⟨160,-32⟩ ⟨-1,1⟩ 4) (.leaf ⟨128,0⟩ ⟨-7,-48⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨45,166⟩ ⟨168,-32⟩ ⟨-1,1⟩ 3) (.leaf ⟨128,0⟩ ⟨-7,-48⟩ ⟨0,0⟩ 2))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨26,125⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨20,61⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨36,123⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨35,123⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))
private theorem c_72 : checkTwoVarTree false (278528) (933888) (16384) (16384) (-950272) (-163840) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨-1,64⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨132,-10⟩ ⟨-17,-120⟩ ⟨0,0⟩ 2)) (.leaf ⟨-1,64⟩ ⟨64,0⟩ ⟨0,0⟩ 3))
private theorem c_73 : checkTwoVarTree false (311296) (925696) (16384) (8192) (-950272) (-163840) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.leaf ⟨53,116⟩ ⟨128,0⟩ ⟨0,0⟩ 4)
private theorem c_74 : checkTwoVarTree false (303104) (937984) (8192) (4096) (-966656) (-180224) (16384) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitX3 (.leaf ⟨106,32⟩ ⟨32,-119⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,1⟩ 2))
private theorem c_75 : checkTwoVarTree false (303104) (946176) (8192) (4096) (-966656) (-188416) (16384) (8192) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨47,-119⟩ ⟨0,0⟩ 2)
private theorem c_76 : checkTwoVarTree false (299008) (946176) (4096) (4096) (-974848) (-172032) (8192) (8192) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨126,-8⟩ ⟨-17,-143⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.splitX2 (.splitY2 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨128,0⟩ 8) (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) (.leaf ⟨-5,64⟩ ⟨64,0⟩ ⟨0,0⟩ 3)))) (.leaf ⟨128,0⟩ ⟨-9,-68⟩ ⟨0,0⟩ 3))
private theorem c_77 : checkTwoVarTree false (307200) (946176) (4096) (4096) (-974848) (-172032) (8192) (8192) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX2 t_76 t_77
private theorem c_78 : checkTwoVarTree false (303104) (946176) (8192) (4096) (-974848) (-172032) (8192) (8192) t_78 = true := combine_splitX2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,1⟩ 2)
private theorem c_79 : checkTwoVarTree false (303104) (946176) (8192) (4096) (-958464) (-172032) (8192) (8192) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitX3 t_78 t_79
private theorem c_80 : checkTwoVarTree false (303104) (946176) (8192) (4096) (-966656) (-172032) (16384) (8192) t_80 = true := combine_splitX3 (by decide) c_78 c_79
private def t_81 : TwoVarTree := .splitY3 t_75 t_80
private theorem c_81 : checkTwoVarTree false (303104) (946176) (8192) (4096) (-966656) (-180224) (16384) (16384) t_81 = true := combine_splitY3 (by decide) c_75 c_80
private def t_82 : TwoVarTree := .splitY2 t_74 t_81
private theorem c_82 : checkTwoVarTree false (303104) (942080) (8192) (8192) (-966656) (-180224) (16384) (16384) t_82 = true := combine_splitY2 (by decide) c_74 c_81
private def t_83 : TwoVarTree := (.leaf ⟨1,70⟩ ⟨80,-6⟩ ⟨0,0⟩ 2)
private theorem c_83 : checkTwoVarTree false (319488) (942080) (8192) (8192) (-966656) (-180224) (16384) (16384) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitX2 t_82 t_83
private theorem c_84 : checkTwoVarTree false (311296) (942080) (16384) (8192) (-966656) (-180224) (16384) (16384) t_84 = true := combine_splitX2 (by decide) c_82 c_83
private def t_85 : TwoVarTree := (.leaf ⟨108,-6⟩ ⟨-15,-119⟩ ⟨0,0⟩ 3)
private theorem c_85 : checkTwoVarTree false (311296) (942080) (16384) (8192) (-933888) (-180224) (16384) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitX3 t_84 t_85
private theorem c_86 : checkTwoVarTree false (311296) (942080) (16384) (8192) (-950272) (-180224) (32768) (16384) t_86 = true := combine_splitX3 (by decide) c_84 c_85
private def t_87 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,1⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,1⟩ 2)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,1⟩ 3) (.splitX2 (.leaf ⟨128,0⟩ ⟨-10,-75⟩ ⟨0,0⟩ 3) (.leaf ⟨-7,56⟩ ⟨64,2⟩ ⟨0,0⟩ 4))))
private theorem c_87 : checkTwoVarTree false (303104) (937984) (8192) (4096) (-966656) (-147456) (16384) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,1⟩ 3) (.splitX2 (.leaf ⟨37,91⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-9,99⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨128,0⟩ ⟨-9,-69⟩ ⟨0,0⟩ 4))
private theorem c_88 : checkTwoVarTree false (303104) (946176) (8192) (4096) (-966656) (-147456) (16384) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitY2 t_87 t_88
private theorem c_89 : checkTwoVarTree false (303104) (942080) (8192) (8192) (-966656) (-147456) (16384) (16384) t_89 = true := combine_splitY2 (by decide) c_87 c_88
private def t_90 : TwoVarTree := (.leaf ⟨2,107⟩ ⟨128,-12⟩ ⟨0,0⟩ 3)
private theorem c_90 : checkTwoVarTree false (319488) (942080) (8192) (8192) (-966656) (-147456) (16384) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitX2 t_89 t_90
private theorem c_91 : checkTwoVarTree false (311296) (942080) (16384) (8192) (-966656) (-147456) (16384) (16384) t_91 = true := combine_splitX2 (by decide) c_89 c_90
private def t_92 : TwoVarTree := (.leaf ⟨108,-2⟩ ⟨-14,-127⟩ ⟨0,0⟩ 4)
private theorem c_92 : checkTwoVarTree false (311296) (942080) (16384) (8192) (-933888) (-147456) (16384) (16384) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitX3 t_91 t_92
private theorem c_93 : checkTwoVarTree false (311296) (942080) (16384) (8192) (-950272) (-147456) (32768) (16384) t_93 = true := combine_splitX3 (by decide) c_91 c_92
private def t_94 : TwoVarTree := .splitY3 t_86 t_93
private theorem c_94 : checkTwoVarTree false (311296) (942080) (16384) (8192) (-950272) (-163840) (32768) (32768) t_94 = true := combine_splitY3 (by decide) c_86 c_93
private def t_95 : TwoVarTree := .splitY2 t_73 t_94
private theorem c_95 : checkTwoVarTree false (311296) (933888) (16384) (16384) (-950272) (-163840) (32768) (32768) t_95 = true := combine_splitY2 (by decide) c_73 c_94
private def t_96 : TwoVarTree := .splitX2 t_72 t_95
private theorem c_96 : checkTwoVarTree false (294912) (933888) (32768) (16384) (-950272) (-163840) (32768) (32768) t_96 = true := combine_splitX2 (by decide) c_72 c_95
private def t_97 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨8,31⟩ ⟨32,0⟩ ⟨0,0⟩ 3) (.leaf ⟨25,94⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨17,66⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitY2 (.leaf ⟨64,0⟩ ⟨-4,-33⟩ ⟨0,0⟩ 6) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-3,24⟩ ⟨136,-16⟩ ⟨1,0⟩ 3) (.leaf ⟨-5,70⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨-3,7⟩ ⟨182,-16⟩ ⟨1,0⟩ 3)) (.leaf ⟨-2,5⟩ ⟨130,-10⟩ ⟨1,0⟩ 5))))
private theorem c_97 : checkTwoVarTree false (294912) (966656) (32768) (16384) (-950272) (-163840) (32768) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := .splitY2 t_96 t_97
private theorem c_98 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-950272) (-163840) (32768) (32768) t_98 = true := combine_splitY2 (by decide) c_96 c_97
private def t_99 : TwoVarTree := .splitX3 t_71 t_98
private theorem c_99 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-983040) (-163840) (65536) (32768) t_99 = true := combine_splitX3 (by decide) c_71 c_98
private def t_100 : TwoVarTree := .splitY3 t_50 t_99
private theorem c_100 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-983040) (-196608) (65536) (65536) t_100 = true := combine_splitY3 (by decide) c_50 c_99
private def t_101 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitX2 (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,2⟩ 4)) (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨108,8⟩ 3))) (.splitX2 (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,8⟩ 4)) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,12⟩ 3) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,0⟩ 4)))))
private theorem c_101 : checkTwoVarTree false (360448) (933888) (32768) (16384) (-1015808) (-245760) (32768) (16384) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .skip
private theorem c_102 : checkTwoVarTree false (360448) (933888) (32768) (16384) (-1032192) (-212992) (16384) (16384) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := (.splitX2 (.splitX3 .skip (.splitY3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨100,8⟩ 3) (.leaf ⟨-1,-1⟩ ⟨-2,0⟩ ⟨122,8⟩ 5))) (.splitX3 (.splitY3 (.leaf ⟨-1,-1⟩ ⟨-2,1⟩ ⟨124,-8⟩ 4) (.leaf ⟨-1,-1⟩ ⟨-2,1⟩ ⟨128,4⟩ 4)) (.splitY3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨96,14⟩ 3) (.leaf ⟨-1,-1⟩ ⟨-2,0⟩ ⟨120,14⟩ 4))))
private theorem c_103 : checkTwoVarTree false (360448) (933888) (32768) (16384) (-999424) (-221184) (16384) (8192) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := (.splitX2 (.splitX3 .skip (.splitY3 (.leaf ⟨-1,-1⟩ ⟨-2,0⟩ ⟨118,14⟩ 6) (.splitY2 .skip (.leaf ⟨-1,-1⟩ ⟨-2,0⟩ ⟨114,16⟩ 6)))) (.splitX3 (.splitY3 (.leaf ⟨-1,-1⟩ ⟨-2,1⟩ ⟨128,8⟩ 5) (.leaf ⟨-1,-1⟩ ⟨-2,0⟩ ⟨122,16⟩ 6)) (.leaf ⟨128,0⟩ ⟨-1,-128⟩ ⟨0,0⟩ 6)))
private theorem c_104 : checkTwoVarTree false (360448) (933888) (32768) (16384) (-999424) (-204800) (16384) (8192) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitY3 t_103 t_104
private theorem c_105 : checkTwoVarTree false (360448) (933888) (32768) (16384) (-999424) (-212992) (16384) (16384) t_105 = true := combine_splitY3 (by decide) c_103 c_104
private def t_106 : TwoVarTree := .splitX3 t_102 t_105
private theorem c_106 : checkTwoVarTree false (360448) (933888) (32768) (16384) (-1015808) (-212992) (32768) (16384) t_106 = true := combine_splitX3 (by decide) c_102 c_105
private def t_107 : TwoVarTree := .splitY3 t_101 t_106
private theorem c_107 : checkTwoVarTree false (360448) (933888) (32768) (16384) (-1015808) (-229376) (32768) (32768) t_107 = true := combine_splitY3 (by decide) c_101 c_106
private def t_108 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨64,0⟩ ⟨-3,-51⟩ ⟨0,0⟩ 4) (.leaf ⟨16,0⟩ ⟨-1,-16⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨-7,128⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨-11,108⟩ ⟨128,16⟩ ⟨0,0⟩ 4)))
private theorem c_108 : checkTwoVarTree false (360448) (933888) (32768) (16384) (-950272) (-229376) (32768) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitX3 t_107 t_108
private theorem c_109 : checkTwoVarTree false (360448) (933888) (32768) (16384) (-983040) (-229376) (65536) (32768) t_109 = true := combine_splitX3 (by decide) c_107 c_108
private def t_110 : TwoVarTree := .skip
private theorem c_110 : checkTwoVarTree false (360448) (933888) (32768) (16384) (-1032192) (-180224) (16384) (16384) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨114,-2⟩ ⟨-17,-136⟩ ⟨0,0⟩ 5)))) (.splitY3 (.splitY2 (.leaf ⟨128,0⟩ ⟨-7,-128⟩ ⟨0,0⟩ 6) (.leaf ⟨16,0⟩ ⟨-1,-16⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨128,8⟩ ⟨1,-128⟩ ⟨0,0⟩ 4) (.leaf ⟨16,0⟩ ⟨-1,-16⟩ ⟨0,0⟩ 3)))) (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨-1,-1⟩ ⟨-2,0⟩ ⟨118,18⟩ 7)) (.splitY2 .skip (.leaf ⟨-9,97⟩ ⟨124,4⟩ ⟨0,0⟩ 6))) (.leaf ⟨128,0⟩ ⟨-1,-128⟩ ⟨0,0⟩ 4)))
private theorem c_111 : checkTwoVarTree false (360448) (933888) (32768) (16384) (-999424) (-188416) (16384) (8192) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨-7,-128⟩ ⟨0,0⟩ 5)) (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨-7,-128⟩ ⟨0,0⟩ 4))) (.splitY3 (.splitY2 (.leaf ⟨126,0⟩ ⟨-11,-128⟩ ⟨0,0⟩ 4) (.leaf ⟨16,0⟩ ⟨-1,-16⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨124,4⟩ ⟨-7,-128⟩ ⟨0,0⟩ 3) (.leaf ⟨16,0⟩ ⟨-1,-16⟩ ⟨0,0⟩ 2))))
private theorem c_112 : checkTwoVarTree false (344064) (933888) (16384) (16384) (-999424) (-172032) (16384) (8192) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨-7,92⟩ ⟨120,-4⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨-4,63⟩ ⟨64,0⟩ ⟨0,0⟩ 5) (.splitX2 (.leaf ⟨-18,99⟩ ⟨128,14⟩ ⟨0,0⟩ 3) (.leaf ⟨-31,91⟩ ⟨128,24⟩ ⟨0,0⟩ 3)))) (.leaf ⟨128,0⟩ ⟨-1,-128⟩ ⟨0,0⟩ 3))
private theorem c_113 : checkTwoVarTree false (376832) (933888) (16384) (16384) (-999424) (-172032) (16384) (8192) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := .splitX2 t_112 t_113
private theorem c_114 : checkTwoVarTree false (360448) (933888) (32768) (16384) (-999424) (-172032) (16384) (8192) t_114 = true := combine_splitX2 (by decide) c_112 c_113
private def t_115 : TwoVarTree := .splitY3 t_111 t_114
private theorem c_115 : checkTwoVarTree false (360448) (933888) (32768) (16384) (-999424) (-180224) (16384) (16384) t_115 = true := combine_splitY3 (by decide) c_111 c_114
private def t_116 : TwoVarTree := .splitX3 t_110 t_115
private theorem c_116 : checkTwoVarTree false (360448) (933888) (32768) (16384) (-1015808) (-180224) (32768) (16384) t_116 = true := combine_splitX3 (by decide) c_110 c_115
private def t_117 : TwoVarTree := (.splitY3 (.splitX2 .skip (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨-19,109⟩ ⟨148,8⟩ ⟨0,0⟩ 6))))) (.splitX2 .skip (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨-9,95⟩ ⟨130,-2⟩ ⟨0,0⟩ 4))) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨-27,95⟩ ⟨136,18⟩ ⟨0,0⟩ 4)))))))
private theorem c_117 : checkTwoVarTree false (360448) (933888) (32768) (16384) (-1032192) (-147456) (16384) (16384) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨-5,121⟩ ⟨128,-4⟩ ⟨0,0⟩ 5)) (.leaf ⟨32,0⟩ ⟨-1,-32⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨16,0⟩ ⟨-1,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨-5,-128⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨1,116⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,54⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨100,10⟩ ⟨-3,-136⟩ ⟨0,0⟩ 6)))
private theorem c_118 : checkTwoVarTree false (360448) (933888) (32768) (16384) (-999424) (-147456) (16384) (16384) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := .splitX3 t_117 t_118
private theorem c_119 : checkTwoVarTree false (360448) (933888) (32768) (16384) (-1015808) (-147456) (32768) (16384) t_119 = true := combine_splitX3 (by decide) c_117 c_118
private def t_120 : TwoVarTree := .splitY3 t_116 t_119
private theorem c_120 : checkTwoVarTree false (360448) (933888) (32768) (16384) (-1015808) (-163840) (32768) (32768) t_120 = true := combine_splitY3 (by decide) c_116 c_119
private def t_121 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨-7,-128⟩ ⟨0,0⟩ 5) (.splitY2 (.leaf ⟨14,1⟩ ⟨0,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨7,93⟩ ⟨128,-16⟩ ⟨0,0⟩ 3)))
private theorem c_121 : checkTwoVarTree false (360448) (933888) (32768) (16384) (-950272) (-163840) (32768) (32768) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := .splitX3 t_120 t_121
private theorem c_122 : checkTwoVarTree false (360448) (933888) (32768) (16384) (-983040) (-163840) (65536) (32768) t_122 = true := combine_splitX3 (by decide) c_120 c_121
private def t_123 : TwoVarTree := .splitY3 t_109 t_122
private theorem c_123 : checkTwoVarTree false (360448) (933888) (32768) (16384) (-983040) (-196608) (65536) (65536) t_123 = true := combine_splitY3 (by decide) c_109 c_122
private def t_124 : TwoVarTree := (.splitY3 (.splitX2 (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-56⟩ 3)) (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-56⟩ 3))) (.splitX2 (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨100,-26⟩ 4)) (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,-42⟩ 4))))
private theorem c_124 : checkTwoVarTree false (360448) (966656) (32768) (16384) (-1032192) (-245760) (16384) (16384) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨120,-6⟩ 4) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,12⟩ 4)) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,14⟩ 4) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨108,16⟩ 4)))
private theorem c_125 : checkTwoVarTree false (360448) (966656) (32768) (16384) (-999424) (-253952) (16384) (8192) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,2⟩ 3) (.leaf ⟨-1,-1⟩ ⟨-2,1⟩ ⟨126,0⟩ 4)) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,10⟩ 5)) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨108,2⟩ 4) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,4⟩ 4)))
private theorem c_126 : checkTwoVarTree false (360448) (966656) (32768) (16384) (-999424) (-237568) (16384) (8192) t_126 = true := by decide +kernel
private def t_127 : TwoVarTree := .splitY3 t_125 t_126
private theorem c_127 : checkTwoVarTree false (360448) (966656) (32768) (16384) (-999424) (-245760) (16384) (16384) t_127 = true := combine_splitY3 (by decide) c_125 c_126
private def t_128 : TwoVarTree := .splitX3 t_124 t_127
private theorem c_128 : checkTwoVarTree false (360448) (966656) (32768) (16384) (-1015808) (-245760) (32768) (16384) t_128 = true := combine_splitX3 (by decide) c_124 c_127
private def t_129 : TwoVarTree := (.splitY3 (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,14⟩ 3)) (.splitX3 .skip (.splitY3 (.leaf ⟨-1,-1⟩ ⟨-2,1⟩ ⟨128,6⟩ 4) (.leaf ⟨-1,-1⟩ ⟨-2,1⟩ ⟨128,12⟩ 5))))
private theorem c_129 : checkTwoVarTree false (344064) (966656) (16384) (16384) (-1032192) (-212992) (16384) (16384) t_129 = true := by decide +kernel
private def t_130 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨-10,87⟩ ⟨112,8⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨108,-4⟩ ⟨-7,-144⟩ ⟨0,0⟩ 2))) (.leaf ⟨-8,91⟩ ⟨128,4⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨128,0⟩ ⟨-5,-128⟩ ⟨0,0⟩ 5) (.leaf ⟨52,4⟩ ⟨-1,-74⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨0,79⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨184,32⟩ ⟨1,1⟩ 5)))
private theorem c_130 : checkTwoVarTree false (344064) (966656) (16384) (16384) (-999424) (-212992) (16384) (16384) t_130 = true := by decide +kernel
private def t_131 : TwoVarTree := .splitX3 t_129 t_130
private theorem c_131 : checkTwoVarTree false (344064) (966656) (16384) (16384) (-1015808) (-212992) (32768) (16384) t_131 = true := combine_splitX3 (by decide) c_129 c_130
private def t_132 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,6⟩ 3)) (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,16⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨-17,90⟩ ⟨128,10⟩ ⟨0,0⟩ 3) (.leaf ⟨-13,93⟩ ⟨136,8⟩ ⟨0,0⟩ 3)) (.leaf ⟨-11,65⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))
private theorem c_132 : checkTwoVarTree false (376832) (966656) (16384) (16384) (-1015808) (-212992) (32768) (16384) t_132 = true := by decide +kernel
private def t_133 : TwoVarTree := .splitX2 t_131 t_132
private theorem c_133 : checkTwoVarTree false (360448) (966656) (32768) (16384) (-1015808) (-212992) (32768) (16384) t_133 = true := combine_splitX2 (by decide) c_131 c_132
private def t_134 : TwoVarTree := .splitY3 t_128 t_133
private theorem c_134 : checkTwoVarTree false (360448) (966656) (32768) (16384) (-1015808) (-229376) (32768) (32768) t_134 = true := combine_splitY3 (by decide) c_128 c_133
private def t_135 : TwoVarTree := (.splitX2 (.leaf ⟨5,102⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨96,-8⟩ ⟨-27,-154⟩ ⟨0,0⟩ 5))
private theorem c_135 : checkTwoVarTree false (360448) (966656) (32768) (16384) (-950272) (-229376) (32768) (32768) t_135 = true := by decide +kernel
private def t_136 : TwoVarTree := .splitX3 t_134 t_135
private theorem c_136 : checkTwoVarTree false (360448) (966656) (32768) (16384) (-983040) (-229376) (65536) (32768) t_136 = true := combine_splitX3 (by decide) c_134 c_135
private def t_137 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.splitX3 .skip (.splitY3 .skip (.splitX2 .skip (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,16⟩ 3))))) (.splitX3 .skip (.splitY3 (.splitX2 .skip (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,10⟩ 3))) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨168,32⟩ ⟨1,1⟩ 4)))))) (.splitX2 (.leaf ⟨86,-2⟩ ⟨-9,-120⟩ ⟨0,0⟩ 3) (.leaf ⟨48,4⟩ ⟨-1,-70⟩ ⟨0,0⟩ 3))) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨158,32⟩ ⟨1,1⟩ 6)) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨172,32⟩ ⟨1,1⟩ 5))) (.leaf ⟨-5,85⟩ ⟨130,2⟩ ⟨0,0⟩ 6)))
private theorem c_137 : checkTwoVarTree false (344064) (958464) (16384) (8192) (-1015808) (-163840) (32768) (32768) t_137 = true := by decide +kernel
private def t_138 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitX2 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-2,1⟩ ⟨128,12⟩ 3) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,22⟩ 3)) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨98,30⟩ 4)) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,16⟩ 6)))
private theorem c_138 : checkTwoVarTree false (344064) (974848) (16384) (8192) (-1032192) (-188416) (16384) (8192) t_138 = true := by decide +kernel
private def t_139 : TwoVarTree := (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨120,-6⟩ 4) (.splitY3 (.splitX2 (.leaf ⟨0,33⟩ ⟨58,0⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,2⟩ 5)) (.splitX2 (.leaf ⟨0,79⟩ ⟨134,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨5,67⟩ ⟨118,-20⟩ ⟨0,0⟩ 3))))
private theorem c_139 : checkTwoVarTree false (344064) (974848) (16384) (8192) (-1032192) (-172032) (16384) (8192) t_139 = true := by decide +kernel
private def t_140 : TwoVarTree := .splitY3 t_138 t_139
private theorem c_140 : checkTwoVarTree false (344064) (974848) (16384) (8192) (-1032192) (-180224) (16384) (16384) t_140 = true := combine_splitY3 (by decide) c_138 c_139
private def t_141 : TwoVarTree := (.leaf ⟨12,1⟩ ⟨0,-20⟩ ⟨0,0⟩ 6)
private theorem c_141 : checkTwoVarTree false (344064) (974848) (16384) (8192) (-999424) (-180224) (16384) (16384) t_141 = true := by decide +kernel
private def t_142 : TwoVarTree := .splitX3 t_140 t_141
private theorem c_142 : checkTwoVarTree false (344064) (974848) (16384) (8192) (-1015808) (-180224) (32768) (16384) t_142 = true := combine_splitX3 (by decide) c_140 c_141
private def t_143 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨180,40⟩ ⟨1,1⟩ 4) (.splitY2 (.leaf ⟨5,64⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨180,56⟩ ⟨1,1⟩ 3))) (.leaf ⟨48,-5⟩ ⟨-15,-84⟩ ⟨0,0⟩ 3))
private theorem c_143 : checkTwoVarTree false (344064) (974848) (16384) (8192) (-1015808) (-147456) (32768) (16384) t_143 = true := by decide +kernel
private def t_144 : TwoVarTree := .splitY3 t_142 t_143
private theorem c_144 : checkTwoVarTree false (344064) (974848) (16384) (8192) (-1015808) (-163840) (32768) (32768) t_144 = true := combine_splitY3 (by decide) c_142 c_143
private def t_145 : TwoVarTree := .splitY2 t_137 t_144
private theorem c_145 : checkTwoVarTree false (344064) (966656) (16384) (16384) (-1015808) (-163840) (32768) (32768) t_145 = true := combine_splitY2 (by decide) c_137 c_144
private def t_146 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 .skip (.splitY3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨92,34⟩ 3) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨92,28⟩ 3))) (.splitX3 .skip (.splitY3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,0⟩ 5) (.splitX2 (.leaf ⟨-10,79⟩ ⟨118,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-21,77⟩ ⟨124,12⟩ ⟨0,0⟩ 3))))) (.leaf ⟨-13,79⟩ ⟨120,12⟩ ⟨0,0⟩ 4))
private theorem c_146 : checkTwoVarTree false (376832) (958464) (16384) (8192) (-1015808) (-180224) (32768) (16384) t_146 = true := by decide +kernel
private def t_147 : TwoVarTree := (.splitX3 (.splitY3 (.splitX2 (.splitY2 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨154,32⟩ ⟨1,1⟩ 4)) (.leaf ⟨0,0⟩ ⟨184,32⟩ ⟨1,1⟩ 4)) (.leaf ⟨0,0⟩ ⟨172,28⟩ ⟨1,1⟩ 8)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨162,32⟩ ⟨1,1⟩ 5) (.leaf ⟨0,0⟩ ⟨180,44⟩ ⟨1,1⟩ 4)) (.leaf ⟨-22,77⟩ ⟨128,16⟩ ⟨0,0⟩ 4))) (.leaf ⟨-2,20⟩ ⟨33,-1⟩ ⟨0,0⟩ 3))
private theorem c_147 : checkTwoVarTree false (376832) (958464) (16384) (8192) (-1015808) (-147456) (32768) (16384) t_147 = true := by decide +kernel
private def t_148 : TwoVarTree := .splitY3 t_146 t_147
private theorem c_148 : checkTwoVarTree false (376832) (958464) (16384) (8192) (-1015808) (-163840) (32768) (32768) t_148 = true := combine_splitY3 (by decide) c_146 c_147
private def t_149 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,-38⟩ 4) (.splitY3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨90,38⟩ 4) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨88,32⟩ 4))) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,12⟩ 3) (.splitY3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,0⟩ 6) (.leaf ⟨-11,65⟩ ⟨128,0⟩ ⟨0,0⟩ 7)))) (.leaf ⟨0,0⟩ ⟨208,64⟩ ⟨1,1⟩ 7))
private theorem c_149 : checkTwoVarTree false (376832) (974848) (16384) (8192) (-1015808) (-180224) (32768) (16384) t_149 = true := by decide +kernel
private def t_150 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-4,35⟩ ⟨68,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨-4,33⟩ ⟨64,-4⟩ ⟨0,0⟩ 3)) (.leaf ⟨-3,23⟩ ⟨150,-24⟩ ⟨1,0⟩ 4))
private theorem c_150 : checkTwoVarTree false (376832) (974848) (16384) (8192) (-1015808) (-147456) (32768) (16384) t_150 = true := by decide +kernel
private def t_151 : TwoVarTree := .splitY3 t_149 t_150
private theorem c_151 : checkTwoVarTree false (376832) (974848) (16384) (8192) (-1015808) (-163840) (32768) (32768) t_151 = true := combine_splitY3 (by decide) c_149 c_150
private def t_152 : TwoVarTree := .splitY2 t_148 t_151
private theorem c_152 : checkTwoVarTree false (376832) (966656) (16384) (16384) (-1015808) (-163840) (32768) (32768) t_152 = true := combine_splitY2 (by decide) c_148 c_151
private def t_153 : TwoVarTree := .splitX2 t_145 t_152
private theorem c_153 : checkTwoVarTree false (360448) (966656) (32768) (16384) (-1015808) (-163840) (32768) (32768) t_153 = true := combine_splitX2 (by decide) c_145 c_152
private def t_154 : TwoVarTree := (.splitX2 (.leaf ⟨96,-16⟩ ⟨-21,-160⟩ ⟨0,0⟩ 4) (.leaf ⟨80,0⟩ ⟨5,-152⟩ ⟨0,0⟩ 3))
private theorem c_154 : checkTwoVarTree false (360448) (966656) (32768) (16384) (-950272) (-163840) (32768) (32768) t_154 = true := by decide +kernel
private def t_155 : TwoVarTree := .splitX3 t_153 t_154
private theorem c_155 : checkTwoVarTree false (360448) (966656) (32768) (16384) (-983040) (-163840) (65536) (32768) t_155 = true := combine_splitX3 (by decide) c_153 c_154
private def t_156 : TwoVarTree := .splitY3 t_136 t_155
private theorem c_156 : checkTwoVarTree false (360448) (966656) (32768) (16384) (-983040) (-196608) (65536) (65536) t_156 = true := combine_splitY3 (by decide) c_136 c_155
private def t_157 : TwoVarTree := .splitY2 t_123 t_156
private theorem c_157 : checkTwoVarTree false (360448) (950272) (32768) (32768) (-983040) (-196608) (65536) (65536) t_157 = true := combine_splitY2 (by decide) c_123 c_156
private def t_158 : TwoVarTree := .splitX2 t_100 t_157
private theorem c_158 : checkTwoVarTree false (327680) (950272) (65536) (32768) (-983040) (-196608) (65536) (65536) t_158 = true := combine_splitX2 (by decide) c_100 c_157

def s2_tree_103 : TwoVarTree := t_158
theorem s2_cert_103 : checkTwoVarTree false (327680) (950272) (65536) (32768) (-983040) (-196608) (65536) (65536) s2_tree_103 = true := c_158

end DualSmale
