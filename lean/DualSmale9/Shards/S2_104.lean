import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨98,-26⟩ 5))) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨168,28⟩ ⟨1,1⟩ 8) (.leaf ⟨0,0⟩ ⟨180,32⟩ ⟨1,1⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨176,24⟩ ⟨1,1⟩ 5) (.leaf ⟨0,0⟩ ⟨184,40⟩ ⟨1,1⟩ 4))))
private theorem c_0 : checkTwoVarTree false (278528) (991232) (16384) (8192) (-1015808) (-245760) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨176,32⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨188,32⟩ ⟨1,1⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨182,48⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨186,56⟩ ⟨1,1⟩ 5)))
private theorem c_1 : checkTwoVarTree false (278528) (991232) (16384) (8192) (-1015808) (-212992) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY3 t_0 t_1
private theorem c_2 : checkTwoVarTree false (278528) (991232) (16384) (8192) (-1015808) (-229376) (32768) (32768) t_2 = true := combine_splitY3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨180,48⟩ ⟨1,1⟩ 5) (.splitX2 (.leaf ⟨0,0⟩ ⟨192,48⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨192,56⟩ ⟨1,1⟩ 3))) (.leaf ⟨0,0⟩ ⟨192,64⟩ ⟨1,1⟩ 6))
private theorem c_3 : checkTwoVarTree false (278528) (1007616) (16384) (8192) (-1015808) (-229376) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY2 t_2 t_3
private theorem c_4 : checkTwoVarTree false (278528) (999424) (16384) (16384) (-1015808) (-229376) (32768) (32768) t_4 = true := combine_splitY2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-48⟩ 3)) (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,-40⟩ 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨184,24⟩ ⟨1,1⟩ 5) (.leaf ⟨0,0⟩ ⟨166,32⟩ ⟨1,1⟩ 5))) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨180,40⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨192,32⟩ ⟨1,1⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨204,48⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨194,48⟩ ⟨1,1⟩ 4))))
private theorem c_5 : checkTwoVarTree false (311296) (991232) (16384) (8192) (-1015808) (-229376) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨212,52⟩ ⟨1,1⟩ 6) (.leaf ⟨0,0⟩ ⟨218,72⟩ ⟨1,1⟩ 5))
private theorem c_6 : checkTwoVarTree false (311296) (1007616) (16384) (8192) (-1015808) (-229376) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY2 t_5 t_6
private theorem c_7 : checkTwoVarTree false (311296) (999424) (16384) (16384) (-1015808) (-229376) (32768) (32768) t_7 = true := combine_splitY2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitX2 t_4 t_7
private theorem c_8 : checkTwoVarTree false (294912) (999424) (32768) (16384) (-1015808) (-229376) (32768) (32768) t_8 = true := combine_splitX2 (by decide) c_4 c_7
private def t_9 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨16,67⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitY3 (.leaf ⟨0,6⟩ ⟨164,-60⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨122,0⟩ ⟨1,0⟩ 6))) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨218,66⟩ ⟨1,1⟩ 5) (.leaf ⟨-2,9⟩ ⟨114,-16⟩ ⟨1,0⟩ 7)) (.leaf ⟨-2,10⟩ ⟨168,-32⟩ ⟨1,0⟩ 4)))
private theorem c_9 : checkTwoVarTree false (294912) (999424) (32768) (16384) (-950272) (-229376) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX3 t_8 t_9
private theorem c_10 : checkTwoVarTree false (294912) (999424) (32768) (16384) (-983040) (-229376) (65536) (32768) t_10 = true := combine_splitX3 (by decide) c_8 c_9
private def t_11 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨176,48⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨190,48⟩ ⟨1,1⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨200,56⟩ ⟨1,1⟩ 3) (.splitY3 (.leaf ⟨1,1⟩ ⟨108,-16⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨112,-16⟩ ⟨1,0⟩ 3))) (.leaf ⟨2,16⟩ ⟨160,-78⟩ ⟨1,0⟩ 3)))
private theorem c_11 : checkTwoVarTree false (278528) (991232) (16384) (8192) (-1015808) (-180224) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨188,56⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨190,64⟩ ⟨1,1⟩ 3)) (.leaf ⟨15,67⟩ ⟨128,0⟩ ⟨0,0⟩ 5))
private theorem c_12 : checkTwoVarTree false (278528) (991232) (16384) (8192) (-1015808) (-147456) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitY3 t_11 t_12
private theorem c_13 : checkTwoVarTree false (278528) (991232) (16384) (8192) (-1015808) (-163840) (32768) (32768) t_13 = true := combine_splitY3 (by decide) c_11 c_12
private def t_14 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨104,-16⟩ ⟨1,0⟩ 4) (.leaf ⟨-1,4⟩ ⟨118,-20⟩ ⟨1,0⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨128,-16⟩ ⟨1,0⟩ 3))) (.leaf ⟨0,0⟩ ⟨136,-32⟩ ⟨1,0⟩ 5))
private theorem c_14 : checkTwoVarTree false (278528) (1007616) (16384) (8192) (-1015808) (-163840) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitY2 t_13 t_14
private theorem c_15 : checkTwoVarTree false (278528) (999424) (16384) (16384) (-1015808) (-163840) (32768) (32768) t_15 = true := combine_splitY2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨188,56⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨200,48⟩ ⟨1,1⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨212,80⟩ ⟨1,1⟩ 3) (.leaf ⟨-1,2⟩ ⟨120,-40⟩ ⟨1,0⟩ 3)))
private theorem c_16 : checkTwoVarTree false (311296) (991232) (16384) (8192) (-1015808) (-180224) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨202,56⟩ ⟨1,1⟩ 3) (.leaf ⟨0,0⟩ ⟨80,-12⟩ ⟨1,0⟩ 4)) (.splitY3 (.leaf ⟨0,0⟩ ⟨70,-4⟩ ⟨1,0⟩ 5) (.leaf ⟨-1,3⟩ ⟨212,82⟩ ⟨0,1⟩ 2))) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨188,56⟩ ⟨1,1⟩ 3) (.leaf ⟨0,0⟩ ⟨84,-12⟩ ⟨1,0⟩ 4)) (.leaf ⟨-1,10⟩ ⟨32,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨-1,12⟩ ⟨112,0⟩ ⟨1,0⟩ 7))
private theorem c_17 : checkTwoVarTree false (311296) (991232) (16384) (8192) (-1015808) (-147456) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitY3 t_16 t_17
private theorem c_18 : checkTwoVarTree false (311296) (991232) (16384) (8192) (-1015808) (-163840) (32768) (32768) t_18 = true := combine_splitY3 (by decide) c_16 c_17
private def t_19 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-3,12⟩ ⟨128,-16⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨84,-8⟩ ⟨1,0⟩ 5)) (.leaf ⟨-2,5⟩ ⟨132,-16⟩ ⟨1,0⟩ 4)) (.leaf ⟨-2,4⟩ ⟨154,-32⟩ ⟨1,0⟩ 5))
private theorem c_19 : checkTwoVarTree false (311296) (1007616) (16384) (8192) (-1015808) (-163840) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY2 t_18 t_19
private theorem c_20 : checkTwoVarTree false (311296) (999424) (16384) (16384) (-1015808) (-163840) (32768) (32768) t_20 = true := combine_splitY2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitX2 t_15 t_20
private theorem c_21 : checkTwoVarTree false (294912) (999424) (32768) (16384) (-1015808) (-163840) (32768) (32768) t_21 = true := combine_splitX2 (by decide) c_15 c_20
private def t_22 : TwoVarTree := (.splitX2 (.leaf ⟨0,45⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-3,23⟩ ⟨54,4⟩ ⟨0,0⟩ 3))
private theorem c_22 : checkTwoVarTree false (294912) (999424) (32768) (16384) (-950272) (-163840) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX3 t_21 t_22
private theorem c_23 : checkTwoVarTree false (294912) (999424) (32768) (16384) (-983040) (-163840) (65536) (32768) t_23 = true := combine_splitX3 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitY3 t_10 t_23
private theorem c_24 : checkTwoVarTree false (294912) (999424) (32768) (16384) (-983040) (-196608) (65536) (65536) t_24 = true := combine_splitY3 (by decide) c_10 c_23
private def t_25 : TwoVarTree := .skip
private theorem c_25 : checkTwoVarTree false (294912) (1032192) (32768) (16384) (-983040) (-196608) (65536) (65536) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY2 t_24 t_25
private theorem c_26 : checkTwoVarTree false (294912) (1015808) (32768) (32768) (-983040) (-196608) (65536) (65536) t_26 = true := combine_splitY2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := (.splitX3 (.splitY3 (.splitX2 (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-44⟩ 3)) (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-48⟩ 3))) (.splitX2 (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨124,0⟩ 3)) (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨120,8⟩ 3)))) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨120,-8⟩ 5) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,12⟩ 5)) (.splitY2 (.leaf ⟨1,71⟩ ⟨132,-8⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 (.leaf ⟨-13,69⟩ ⟨142,16⟩ ⟨0,0⟩ 3) .skip)))
private theorem c_27 : checkTwoVarTree false (360448) (999424) (32768) (16384) (-1015808) (-245760) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,16⟩ 4)) (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨110,8⟩ 8))) (.splitY2 (.leaf ⟨0,0⟩ ⟨184,56⟩ ⟨1,1⟩ 5) .skip)) (.splitY2 (.leaf ⟨-11,69⟩ ⟨146,6⟩ ⟨0,0⟩ 3) .skip))
private theorem c_28 : checkTwoVarTree false (360448) (999424) (32768) (16384) (-1015808) (-212992) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitY3 t_27 t_28
private theorem c_29 : checkTwoVarTree false (360448) (999424) (32768) (16384) (-1015808) (-229376) (32768) (32768) t_29 = true := combine_splitY3 (by decide) c_27 c_28
private def t_30 : TwoVarTree := (.splitX2 (.leaf ⟨0,61⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨5,47⟩ ⟨118,-4⟩ ⟨0,0⟩ 3))
private theorem c_30 : checkTwoVarTree false (360448) (999424) (32768) (16384) (-950272) (-229376) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitX3 t_29 t_30
private theorem c_31 : checkTwoVarTree false (360448) (999424) (32768) (16384) (-983040) (-229376) (65536) (32768) t_31 = true := combine_splitX3 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,68⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,68⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) .skip) (.splitY2 (.leaf ⟨-4,21⟩ ⟨48,2⟩ ⟨0,0⟩ 4) .skip)) (.splitX2 (.leaf ⟨0,47⟩ ⟨118,-2⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨1,0⟩ 4)))
private theorem c_32 : checkTwoVarTree false (360448) (999424) (32768) (16384) (-983040) (-163840) (65536) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY3 t_31 t_32
private theorem c_33 : checkTwoVarTree false (360448) (999424) (32768) (16384) (-983040) (-196608) (65536) (65536) t_33 = true := combine_splitY3 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .skip
private theorem c_34 : checkTwoVarTree false (360448) (1032192) (32768) (16384) (-983040) (-196608) (65536) (65536) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitY2 t_33 t_34
private theorem c_35 : checkTwoVarTree false (360448) (1015808) (32768) (32768) (-983040) (-196608) (65536) (65536) t_35 = true := combine_splitY2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitX2 t_26 t_35
private theorem c_36 : checkTwoVarTree false (327680) (1015808) (65536) (32768) (-983040) (-196608) (65536) (65536) t_36 = true := combine_splitX2 (by decide) c_26 c_35

def s2_tree_104 : TwoVarTree := t_36
theorem s2_cert_104 : checkTwoVarTree false (327680) (1015808) (65536) (32768) (-983040) (-196608) (65536) (65536) s2_tree_104 = true := c_36

end DualSmale
