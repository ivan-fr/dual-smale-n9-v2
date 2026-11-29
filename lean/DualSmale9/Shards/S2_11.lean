import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨116,16⟩ 5) (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨76,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨100,16⟩ 2)) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨76,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨96,16⟩ 3))))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨112,16⟩ 5) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨190,-56⟩ 5)))
private theorem c_0 : checkTwoVarTree false (-1015808) (278528) (32768) (16384) (163840) (-1032192) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree false (-1032192) (278528) (16384) (16384) (163840) (-999424) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,0⟩ ⟨0,0⟩ 4) (.splitY3 (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨100,16⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨70,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨80,6⟩ 6)) (.leaf ⟨-1,0⟩ ⟨114,8⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,4⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨-1,0⟩ ⟨112,26⟩ ⟨0,0⟩ 7) (.leaf ⟨-1,0⟩ ⟨124,8⟩ ⟨0,0⟩ 3))))
private theorem c_2 : checkTwoVarTree false (-999424) (278528) (16384) (16384) (147456) (-999424) (16384) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨192,-48⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨168,-48⟩ 5)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨124,8⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨180,-48⟩ 5) (.leaf ⟨-1,0⟩ ⟨112,-18⟩ ⟨0,0⟩ 3))))
private theorem c_3 : checkTwoVarTree false (-999424) (278528) (16384) (16384) (180224) (-999424) (16384) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX3 t_2 t_3
private theorem c_4 : checkTwoVarTree false (-999424) (278528) (16384) (16384) (163840) (-999424) (32768) (16384) t_4 = true := combine_splitX3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitX2 t_1 t_4
private theorem c_5 : checkTwoVarTree false (-1015808) (278528) (32768) (16384) (163840) (-999424) (32768) (16384) t_5 = true := combine_splitX2 (by decide) c_1 c_4
private def t_6 : TwoVarTree := .splitY3 t_0 t_5
private theorem c_6 : checkTwoVarTree false (-1015808) (278528) (32768) (16384) (163840) (-1015808) (32768) (32768) t_6 = true := combine_splitY3 (by decide) c_0 c_5
private def t_7 : TwoVarTree := (.splitX3 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨192,-64⟩ 6)) (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨196,-56⟩ 4)))
private theorem c_7 : checkTwoVarTree false (-1015808) (278528) (32768) (16384) (229376) (-1032192) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .skip
private theorem c_8 : checkTwoVarTree false (-1032192) (278528) (16384) (16384) (229376) (-999424) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨190,-48⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨168,-48⟩ 4)) (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨124,30⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨106,40⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,2⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨112,2⟩ ⟨0,0⟩ 4))))
private theorem c_9 : checkTwoVarTree false (-999424) (278528) (16384) (16384) (212992) (-999424) (16384) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨188,-32⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨180,-32⟩ 4)) (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨118,26⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨170,-32⟩ 6) (.leaf ⟨-1,0⟩ ⟨104,30⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨124,16⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨108,12⟩ ⟨0,0⟩ 5))))
private theorem c_10 : checkTwoVarTree false (-999424) (278528) (16384) (16384) (245760) (-999424) (16384) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX3 t_9 t_10
private theorem c_11 : checkTwoVarTree false (-999424) (278528) (16384) (16384) (229376) (-999424) (32768) (16384) t_11 = true := combine_splitX3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitX2 t_8 t_11
private theorem c_12 : checkTwoVarTree false (-1015808) (278528) (32768) (16384) (229376) (-999424) (32768) (16384) t_12 = true := combine_splitX2 (by decide) c_8 c_11
private def t_13 : TwoVarTree := .splitY3 t_7 t_12
private theorem c_13 : checkTwoVarTree false (-1015808) (278528) (32768) (16384) (229376) (-1015808) (32768) (32768) t_13 = true := combine_splitY3 (by decide) c_7 c_12
private def t_14 : TwoVarTree := .splitX3 t_6 t_13
private theorem c_14 : checkTwoVarTree false (-1015808) (278528) (32768) (16384) (196608) (-1015808) (65536) (32768) t_14 = true := combine_splitX3 (by decide) c_6 c_13
private def t_15 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨112,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,12⟩ ⟨0,0⟩ 4)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))))
private theorem c_15 : checkTwoVarTree false (-1015808) (278528) (32768) (16384) (196608) (-950272) (65536) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY3 t_14 t_15
private theorem c_16 : checkTwoVarTree false (-1015808) (278528) (32768) (16384) (196608) (-983040) (65536) (65536) t_16 = true := combine_splitY3 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .skip
private theorem c_17 : checkTwoVarTree false (-1032192) (311296) (16384) (16384) (163840) (-1015808) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨66,0⟩ 6)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨102,18⟩ 3)) (.splitY2 (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨66,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨62,0⟩ 6)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨108,42⟩ 3)) (.splitX3 (.leaf ⟨0,-2⟩ ⟨1,0⟩ ⟨82,16⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨188,-48⟩ 3))))
private theorem c_18 : checkTwoVarTree false (-999424) (311296) (16384) (16384) (147456) (-1032192) (16384) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨92,10⟩ 4) (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨202,-64⟩ 2))) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨180,-48⟩ 6))
private theorem c_19 : checkTwoVarTree false (-999424) (311296) (16384) (16384) (180224) (-1032192) (16384) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX3 t_18 t_19
private theorem c_20 : checkTwoVarTree false (-999424) (311296) (16384) (16384) (163840) (-1032192) (32768) (16384) t_20 = true := combine_splitX3 (by decide) c_18 c_19
private def t_21 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,8⟩ ⟨0,-1⟩ 2) (.leaf ⟨-1,0⟩ ⟨112,-14⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,6⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨112,6⟩ ⟨0,0⟩ 5))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨112,14⟩ ⟨0,-1⟩ 4) (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,10⟩ ⟨0,-1⟩ 2) (.leaf ⟨-1,0⟩ ⟨112,-16⟩ ⟨0,0⟩ 3))))
private theorem c_21 : checkTwoVarTree false (-999424) (311296) (16384) (16384) (163840) (-999424) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY3 t_20 t_21
private theorem c_22 : checkTwoVarTree false (-999424) (311296) (16384) (16384) (163840) (-1015808) (32768) (32768) t_22 = true := combine_splitY3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitX2 t_17 t_22
private theorem c_23 : checkTwoVarTree false (-1015808) (311296) (32768) (16384) (163840) (-1015808) (32768) (32768) t_23 = true := combine_splitX2 (by decide) c_17 c_22
private def t_24 : TwoVarTree := .skip
private theorem c_24 : checkTwoVarTree false (-1032192) (311296) (16384) (16384) (229376) (-1015808) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨192,-48⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨200,-48⟩ 3))) (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨170,-48⟩ 5)))
private theorem c_25 : checkTwoVarTree false (-999424) (311296) (16384) (16384) (229376) (-1032192) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitX2 (.leaf ⟨-1,0⟩ ⟨124,16⟩ ⟨0,0⟩ 3) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨176,-48⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨180,-32⟩ 3)) (.leaf ⟨-1,0⟩ ⟨112,-16⟩ ⟨0,0⟩ 3)))
private theorem c_26 : checkTwoVarTree false (-999424) (303104) (16384) (8192) (212992) (-999424) (16384) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,-12⟩ ⟨0,0⟩ 4) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨166,-32⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨164,-32⟩ 4)) (.leaf ⟨-1,0⟩ ⟨112,16⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,0⟩ ⟨104,22⟩ ⟨0,0⟩ 4)))
private theorem c_27 : checkTwoVarTree false (-999424) (303104) (16384) (8192) (245760) (-999424) (16384) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX3 t_26 t_27
private theorem c_28 : checkTwoVarTree false (-999424) (303104) (16384) (8192) (229376) (-999424) (32768) (16384) t_28 = true := combine_splitX3 (by decide) c_26 c_27
private def t_29 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨112,4⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨124,28⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨108,28⟩ ⟨0,0⟩ 4)))
private theorem c_29 : checkTwoVarTree false (-999424) (319488) (16384) (8192) (229376) (-999424) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY2 t_28 t_29
private theorem c_30 : checkTwoVarTree false (-999424) (311296) (16384) (16384) (229376) (-999424) (32768) (16384) t_30 = true := combine_splitY2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .splitY3 t_25 t_30
private theorem c_31 : checkTwoVarTree false (-999424) (311296) (16384) (16384) (229376) (-1015808) (32768) (32768) t_31 = true := combine_splitY3 (by decide) c_25 c_30
private def t_32 : TwoVarTree := .splitX2 t_24 t_31
private theorem c_32 : checkTwoVarTree false (-1015808) (311296) (32768) (16384) (229376) (-1015808) (32768) (32768) t_32 = true := combine_splitX2 (by decide) c_24 c_31
private def t_33 : TwoVarTree := .splitX3 t_23 t_32
private theorem c_33 : checkTwoVarTree false (-1015808) (311296) (32768) (16384) (196608) (-1015808) (65536) (32768) t_33 = true := combine_splitX3 (by decide) c_23 c_32
private def t_34 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.splitX2 .skip (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_34 : checkTwoVarTree false (-1015808) (311296) (32768) (16384) (196608) (-950272) (65536) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitY3 t_33 t_34
private theorem c_35 : checkTwoVarTree false (-1015808) (311296) (32768) (16384) (196608) (-983040) (65536) (65536) t_35 = true := combine_splitY3 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitY2 t_16 t_35
private theorem c_36 : checkTwoVarTree false (-1015808) (294912) (32768) (32768) (196608) (-983040) (65536) (65536) t_36 = true := combine_splitY2 (by decide) c_16 c_35
private def t_37 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitY2 (.splitX2 (.splitX3 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨78,0⟩ 5)) .skip) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨200,-56⟩ 6) .skip))) (.splitY3 .skip (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨180,-56⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨186,-56⟩ 4)) .skip))))
private theorem c_37 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (163840) (-1032192) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨102,18⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨104,20⟩ 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨66,0⟩ 6) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨68,0⟩ 4) (.leaf ⟨0,-2⟩ ⟨1,0⟩ ⟨82,8⟩ 3))))) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨124,58⟩ 3)) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨188,-48⟩ 8) .skip))
private theorem c_38 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (147456) (-1007616) (16384) (8192) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,-2⟩ ⟨1,0⟩ ⟨72,0⟩ 4) (.splitX2 (.leaf ⟨-1,0⟩ ⟨110,8⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨64,0⟩ 4) (.leaf ⟨0,-2⟩ ⟨1,0⟩ ⟨82,10⟩ 3)))) (.splitY2 (.leaf ⟨0,-4⟩ ⟨1,0⟩ ⟨70,0⟩ 4) (.leaf ⟨0,-4⟩ ⟨1,0⟩ ⟨66,2⟩ 5))) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨192,-48⟩ 3))
private theorem c_39 : checkTwoVarTree false (-966656) (278528) (16384) (16384) (147456) (-991232) (16384) (8192) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitX3 (.splitY3 .skip (.leaf ⟨0,-2⟩ ⟨1,0⟩ ⟨84,10⟩ 5)) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨192,-56⟩ 4))
private theorem c_40 : checkTwoVarTree false (-933888) (278528) (16384) (16384) (147456) (-991232) (16384) (8192) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitX2 t_39 t_40
private theorem c_41 : checkTwoVarTree false (-950272) (278528) (32768) (16384) (147456) (-991232) (16384) (8192) t_41 = true := combine_splitX2 (by decide) c_39 c_40
private def t_42 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨188,-48⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨170,-48⟩ 4)))
private theorem c_42 : checkTwoVarTree false (-950272) (311296) (32768) (16384) (147456) (-991232) (16384) (8192) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitY2 t_41 t_42
private theorem c_43 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (147456) (-991232) (16384) (8192) t_43 = true := combine_splitY2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .splitY3 t_38 t_43
private theorem c_44 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (147456) (-999424) (16384) (16384) t_44 = true := combine_splitY3 (by decide) c_38 c_43
private def t_45 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨192,-56⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨192,-56⟩ 4)) .skip) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨174,-48⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨176,-48⟩ 5)) .skip))
private theorem c_45 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (180224) (-1007616) (16384) (8192) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨182,-48⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨184,-48⟩ 4)) .skip) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨182,-30⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨180,-32⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨182,-40⟩ 5) (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨176,-48⟩ 4)))))
private theorem c_46 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (180224) (-991232) (16384) (8192) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitY3 t_45 t_46
private theorem c_47 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (180224) (-999424) (16384) (16384) t_47 = true := combine_splitY3 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .splitX3 t_44 t_47
private theorem c_48 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (163840) (-999424) (32768) (16384) t_48 = true := combine_splitX3 (by decide) c_44 c_47
private def t_49 : TwoVarTree := .splitY3 t_37 t_48
private theorem c_49 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (163840) (-1015808) (32768) (32768) t_49 = true := combine_splitY3 (by decide) c_37 c_48
private def t_50 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨198,-56⟩ 4) .skip) .skip))) .skip)
private theorem c_50 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (229376) (-1032192) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨200,-56⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨180,-48⟩ 4)) .skip) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨192,-40⟩ 5) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨174,-32⟩ 5)) .skip))
private theorem c_51 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (212992) (-1007616) (16384) (8192) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨196,-44⟩ 5) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨190,-32⟩ 4)) .skip) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,16⟩ ⟨0,0⟩ 5) (.splitY2 (.leaf ⟨-1,1⟩ ⟨112,-24⟩ ⟨-2,0⟩ 6) (.leaf ⟨-1,1⟩ ⟨112,-16⟩ ⟨-2,0⟩ 3))) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨174,-16⟩ 4))) (.splitX3 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 6)) .skip)))
private theorem c_52 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (212992) (-991232) (16384) (8192) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitY3 t_51 t_52
private theorem c_53 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (212992) (-999424) (16384) (16384) t_53 = true := combine_splitY3 (by decide) c_51 c_52
private def t_54 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨184,-40⟩ 4) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨160,-32⟩ 8) (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨162,-32⟩ 4))) .skip))
private theorem c_54 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (245760) (-1007616) (16384) (8192) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨174,-32⟩ 5) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨174,-32⟩ 8)) .skip) (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨178,-16⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨176,-16⟩ 5)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,28⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨-1,1⟩ ⟨116,-18⟩ ⟨-2,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨166,-16⟩ 7)))) .skip))
private theorem c_55 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (245760) (-991232) (16384) (8192) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitY3 t_54 t_55
private theorem c_56 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (245760) (-999424) (16384) (16384) t_56 = true := combine_splitY3 (by decide) c_54 c_55
private def t_57 : TwoVarTree := .splitX3 t_53 t_56
private theorem c_57 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (229376) (-999424) (32768) (16384) t_57 = true := combine_splitX3 (by decide) c_53 c_56
private def t_58 : TwoVarTree := .splitY3 t_50 t_57
private theorem c_58 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (229376) (-1015808) (32768) (32768) t_58 = true := combine_splitY3 (by decide) c_50 c_57
private def t_59 : TwoVarTree := .splitX3 t_49 t_58
private theorem c_59 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (196608) (-1015808) (65536) (32768) t_59 = true := combine_splitX3 (by decide) c_49 c_58
private def t_60 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨7,43⟩ 5)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨3,25⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨7,43⟩ 5)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_60 : checkTwoVarTree false (-966656) (278528) (16384) (16384) (163840) (-950272) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨7,42⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,14⟩ 2))
private theorem c_61 : checkTwoVarTree false (-933888) (278528) (16384) (16384) (163840) (-950272) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitX2 t_60 t_61
private theorem c_62 : checkTwoVarTree false (-950272) (278528) (32768) (16384) (163840) (-950272) (32768) (32768) t_62 = true := combine_splitX2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨104,32⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨108,8⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨8,-31⟩ ⟨0,0⟩ ⟨32,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨102,10⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,1⟩ ⟨112,-10⟩ ⟨-2,0⟩ 4)))
private theorem c_63 : checkTwoVarTree false (-966656) (270336) (16384) (8192) (212992) (-966656) (16384) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨96,38⟩ ⟨0,0⟩ 6) (.leaf ⟨-1,0⟩ ⟨102,6⟩ ⟨0,0⟩ 5)) (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨34,123⟩ 3) (.leaf ⟨-1,1⟩ ⟨112,-36⟩ ⟨-1,-1⟩ 3)) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨34,123⟩ 3) (.leaf ⟨-1,0⟩ ⟨96,0⟩ ⟨0,0⟩ 4))))
private theorem c_64 : checkTwoVarTree false (-966656) (270336) (16384) (8192) (245760) (-966656) (16384) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX3 t_63 t_64
private theorem c_65 : checkTwoVarTree false (-966656) (270336) (16384) (8192) (229376) (-966656) (32768) (16384) t_65 = true := combine_splitX3 (by decide) c_63 c_64
private def t_66 : TwoVarTree := (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨23,75⟩ 4))
private theorem c_66 : checkTwoVarTree false (-966656) (270336) (16384) (8192) (229376) (-933888) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY3 t_65 t_66
private theorem c_67 : checkTwoVarTree false (-966656) (270336) (16384) (8192) (229376) (-950272) (32768) (32768) t_67 = true := combine_splitY3 (by decide) c_65 c_66
private def t_68 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨110,8⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨116,-12⟩ ⟨-2,0⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,22⟩ ⟨0,0⟩ 4) (.splitY2 (.splitY3 (.leaf ⟨-1,1⟩ ⟨112,-16⟩ ⟨-1,-1⟩ 5) (.leaf ⟨-1,0⟩ ⟨96,32⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,1⟩ ⟨106,-52⟩ ⟨-1,0⟩ 4)))) (.leaf ⟨-1,0⟩ ⟨120,28⟩ ⟨0,0⟩ 6))
private theorem c_68 : checkTwoVarTree false (-966656) (286720) (16384) (8192) (229376) (-950272) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitY2 t_67 t_68
private theorem c_69 : checkTwoVarTree false (-966656) (278528) (16384) (16384) (229376) (-950272) (32768) (32768) t_69 = true := combine_splitY2 (by decide) c_67 c_68
private def t_70 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.leaf ⟨33,-124⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨27,112⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨33,124⟩ 3) .skip) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨31,105⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_70 : checkTwoVarTree false (-933888) (278528) (16384) (16384) (229376) (-950272) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitX2 t_69 t_70
private theorem c_71 : checkTwoVarTree false (-950272) (278528) (32768) (16384) (229376) (-950272) (32768) (32768) t_71 = true := combine_splitX2 (by decide) c_69 c_70
private def t_72 : TwoVarTree := .splitX3 t_62 t_71
private theorem c_72 : checkTwoVarTree false (-950272) (278528) (32768) (16384) (196608) (-950272) (65536) (32768) t_72 = true := combine_splitX3 (by decide) c_62 c_71
private def t_73 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨3,25⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨7,43⟩ 6)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,4⟩ ⟨0,0⟩ 5) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨112,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_73 : checkTwoVarTree false (-966656) (311296) (16384) (16384) (163840) (-950272) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨118,-6⟩ ⟨-2,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨96,30⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨8,43⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,14⟩ 2))
private theorem c_74 : checkTwoVarTree false (-933888) (303104) (16384) (8192) (163840) (-950272) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,24⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨3,25⟩ 2)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨8,43⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,14⟩ 2))
private theorem c_75 : checkTwoVarTree false (-933888) (319488) (16384) (8192) (163840) (-950272) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitY2 t_74 t_75
private theorem c_76 : checkTwoVarTree false (-933888) (311296) (16384) (16384) (163840) (-950272) (32768) (32768) t_76 = true := combine_splitY2 (by decide) c_74 c_75
private def t_77 : TwoVarTree := .splitX2 t_73 t_76
private theorem c_77 : checkTwoVarTree false (-950272) (311296) (32768) (16384) (163840) (-950272) (32768) (32768) t_77 = true := combine_splitX2 (by decide) c_73 c_76
private def t_78 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨102,16⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨110,16⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨120,-40⟩ ⟨-1,0⟩ 5))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_78 : checkTwoVarTree false (-966656) (303104) (16384) (8192) (229376) (-950272) (32768) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,24⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨110,24⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,-14⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨104,24⟩ ⟨0,0⟩ 4))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_79 : checkTwoVarTree false (-966656) (319488) (16384) (8192) (229376) (-950272) (32768) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitY2 t_78 t_79
private theorem c_80 : checkTwoVarTree false (-966656) (311296) (16384) (16384) (229376) (-950272) (32768) (32768) t_80 = true := combine_splitY2 (by decide) c_78 c_79
private def t_81 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.leaf ⟨33,-124⟩ ⟨0,0⟩ ⟨128,0⟩ 7) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨17,74⟩ 2)) (.splitY3 (.splitX3 (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨8,31⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨36,123⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨31,106⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_81 : checkTwoVarTree false (-933888) (311296) (16384) (16384) (229376) (-950272) (32768) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX2 t_80 t_81
private theorem c_82 : checkTwoVarTree false (-950272) (311296) (32768) (16384) (229376) (-950272) (32768) (32768) t_82 = true := combine_splitX2 (by decide) c_80 c_81
private def t_83 : TwoVarTree := .splitX3 t_77 t_82
private theorem c_83 : checkTwoVarTree false (-950272) (311296) (32768) (16384) (196608) (-950272) (65536) (32768) t_83 = true := combine_splitX3 (by decide) c_77 c_82
private def t_84 : TwoVarTree := .splitY2 t_72 t_83
private theorem c_84 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (196608) (-950272) (65536) (32768) t_84 = true := combine_splitY2 (by decide) c_72 c_83
private def t_85 : TwoVarTree := .splitY3 t_59 t_84
private theorem c_85 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (196608) (-983040) (65536) (65536) t_85 = true := combine_splitY3 (by decide) c_59 c_84
private def t_86 : TwoVarTree := .splitX2 t_36 t_85
private theorem c_86 : checkTwoVarTree false (-983040) (294912) (65536) (32768) (196608) (-983040) (65536) (65536) t_86 = true := combine_splitX2 (by decide) c_36 c_85

def s2_tree_11 : TwoVarTree := t_86
theorem s2_cert_11 : checkTwoVarTree false (-983040) (294912) (65536) (32768) (196608) (-983040) (65536) (65536) s2_tree_11 = true := c_86

end DualSmale
