import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (294912) (-1032192) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨142,0⟩ 7) (.leaf ⟨4,-27⟩ ⟨0,-1⟩ ⟨210,-22⟩ 4))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨162,-16⟩ 5) (.leaf ⟨3,-32⟩ ⟨0,-1⟩ ⟨218,-16⟩ 4))) .skip)
private theorem c_1 : checkTwoVarTree false (-983040) (32768) (65536) (32768) (294912) (-999424) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨136,0⟩ 5) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨114,0⟩ 6) .skip)) (.splitY2 (.leaf ⟨4,-21⟩ ⟨0,-1⟩ ⟨216,-34⟩ 4) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨98,0⟩ 5) (.leaf ⟨1,-4⟩ ⟨1,0⟩ ⟨150,70⟩ 3)) (.splitX3 (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨116,4⟩ 5) (.splitY3 .skip (.leaf ⟨-3,-8⟩ ⟨1,0⟩ ⟨130,8⟩ 3))))))
private theorem c_2 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (278528) (-999424) (16384) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨144,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨120,4⟩ 5)) (.splitY2 (.splitX2 (.leaf ⟨0,-6⟩ ⟨1,0⟩ ⟨158,36⟩ 7) .skip) (.splitX2 (.splitX3 (.leaf ⟨-1,-3⟩ ⟨0,-1⟩ ⟨212,-78⟩ 3) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨84,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨78,0⟩ 5))) .skip)))
private theorem c_3 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (311296) (-999424) (16384) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX3 t_2 t_3
private theorem c_4 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (294912) (-999424) (32768) (16384) t_4 = true := combine_splitX3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .skip
private theorem c_5 : checkTwoVarTree false (-950272) (98304) (32768) (32768) (294912) (-999424) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX2 t_4 t_5
private theorem c_6 : checkTwoVarTree false (-983040) (98304) (65536) (32768) (294912) (-999424) (32768) (16384) t_6 = true := combine_splitX2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitY2 t_1 t_6
private theorem c_7 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (294912) (-999424) (32768) (16384) t_7 = true := combine_splitY2 (by decide) c_1 c_6
private def t_8 : TwoVarTree := .splitY3 t_0 t_7
private theorem c_8 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (294912) (-1015808) (32768) (32768) t_8 = true := combine_splitY3 (by decide) c_0 c_7
private def t_9 : TwoVarTree := (.splitY3 .skip (.splitY2 (.splitX2 (.splitX3 (.splitY3 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨146,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨126,0⟩ 8))) (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨156,0⟩ 6))) .skip) (.splitX2 (.splitX3 (.splitY3 .skip (.splitY2 (.splitX2 (.leaf ⟨-2,-5⟩ ⟨1,0⟩ ⟨122,8⟩ 4) .skip) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨98,8⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨104,8⟩ 4)) .skip))) (.splitY3 .skip (.leaf ⟨3,-22⟩ ⟨0,0⟩ ⟨60,8⟩ 5))) .skip)))
private theorem c_9 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (360448) (-1015808) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX3 t_8 t_9
private theorem c_10 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (327680) (-1015808) (65536) (32768) t_10 = true := combine_splitX3 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .skip
private theorem c_11 : checkTwoVarTree false (-851968) (65536) (65536) (65536) (327680) (-1015808) (65536) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX2 t_10 t_11
private theorem c_12 : checkTwoVarTree false (-917504) (65536) (131072) (65536) (327680) (-1015808) (65536) (32768) t_12 = true := combine_splitX2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .skip
private theorem c_13 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (294912) (-1032192) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨136,32⟩ 5) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨104,16⟩ 4) (.leaf ⟨-1,-4⟩ ⟨1,0⟩ ⟨118,20⟩ 4)) (.splitX3 (.splitY3 .skip (.splitY2 .skip (.leaf ⟨1,-1⟩ ⟨1,0⟩ ⟨120,30⟩ 3))) .skip)))
private theorem c_14 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (278528) (-1007616) (16384) (8192) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨116,24⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨106,16⟩ 3)) (.splitY3 (.leaf ⟨-1,-2⟩ ⟨1,0⟩ ⟨118,20⟩ 3) (.leaf ⟨1,-4⟩ ⟨0,0⟩ ⟨8,0⟩ 3))) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨114,18⟩ 5) (.splitY3 .skip (.leaf ⟨17,-63⟩ ⟨0,0⟩ ⟨128,0⟩ 3))))
private theorem c_15 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (278528) (-991232) (16384) (8192) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨184,-56⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨190,-56⟩ 3)) (.splitX3 (.splitY3 (.leaf ⟨1,-1⟩ ⟨1,0⟩ ⟨116,24⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨112,24⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨188,-64⟩ 3))) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨202,-64⟩ 4)))
private theorem c_16 : checkTwoVarTree false (-1015808) (180224) (32768) (16384) (278528) (-991232) (16384) (8192) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY2 t_15 t_16
private theorem c_17 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (278528) (-991232) (16384) (8192) t_17 = true := combine_splitY2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .splitY3 t_14 t_17
private theorem c_18 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (278528) (-999424) (16384) (16384) t_18 = true := combine_splitY3 (by decide) c_14 c_17
private def t_19 : TwoVarTree := (.splitY2 (.leaf ⟨-2,-4⟩ ⟨1,0⟩ ⟨154,32⟩ 5) (.splitX2 (.splitX3 (.leaf ⟨-3,-12⟩ ⟨1,0⟩ ⟨128,16⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨84,8⟩ 5)) .skip))
private theorem c_19 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (311296) (-1007616) (16384) (8192) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨74,4⟩ 5) (.leaf ⟨22,-61⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leaf ⟨-1,-10⟩ ⟨0,0⟩ ⟨32,0⟩ 4) (.leaf ⟨-4,-39⟩ ⟨0,0⟩ ⟨128,0⟩ 6))) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨218,-78⟩ 4) .skip))
private theorem c_20 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (311296) (-991232) (16384) (8192) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨200,-56⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨200,-48⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨202,-60⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨196,-56⟩ 4)))
private theorem c_21 : checkTwoVarTree false (-1015808) (180224) (32768) (16384) (311296) (-991232) (16384) (8192) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY2 t_20 t_21
private theorem c_22 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (311296) (-991232) (16384) (8192) t_22 = true := combine_splitY2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitY3 t_19 t_22
private theorem c_23 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (311296) (-999424) (16384) (16384) t_23 = true := combine_splitY3 (by decide) c_19 c_22
private def t_24 : TwoVarTree := .splitX3 t_18 t_23
private theorem c_24 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (294912) (-999424) (32768) (16384) t_24 = true := combine_splitX3 (by decide) c_18 c_23
private def t_25 : TwoVarTree := .skip
private theorem c_25 : checkTwoVarTree false (-950272) (163840) (32768) (32768) (294912) (-999424) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX2 t_24 t_25
private theorem c_26 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (294912) (-999424) (32768) (16384) t_26 = true := combine_splitX2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := (.splitY2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨192,-64⟩ 6) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨180,-48⟩ 5) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨192,-48⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨192,-56⟩ 3))))
private theorem c_27 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (278528) (-1007616) (16384) (8192) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨172,-48⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨178,-48⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨190,-48⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨186,-56⟩ 5))) (.splitX2 (.splitY2 (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨102,32⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,0⟩ ⟨120,42⟩ ⟨0,0⟩ 6)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨186,-32⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨184,-40⟩ 7))))
private theorem c_28 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (278528) (-991232) (16384) (8192) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitY3 t_27 t_28
private theorem c_29 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (278528) (-999424) (16384) (16384) t_29 = true := combine_splitY3 (by decide) c_27 c_28
private def t_30 : TwoVarTree := (.splitY2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨218,-72⟩ 5) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨212,-52⟩ 6))
private theorem c_30 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (311296) (-1007616) (16384) (8192) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨190,-40⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨192,-32⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨172,-48⟩ 5) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨164,-48⟩ 5))) (.splitX2 (.splitY2 (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨96,40⟩ ⟨0,0⟩ 4)) (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨104,48⟩ ⟨0,0⟩ 3))) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨192,-24⟩ 5) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨166,-32⟩ 5))))
private theorem c_31 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (311296) (-991232) (16384) (8192) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitY3 t_30 t_31
private theorem c_32 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (311296) (-999424) (16384) (16384) t_32 = true := combine_splitY3 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .splitX3 t_29 t_32
private theorem c_33 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (294912) (-999424) (32768) (16384) t_33 = true := combine_splitX3 (by decide) c_29 c_32
private def t_34 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨184,-48⟩ 3)) .skip) .skip))) .skip)
private theorem c_34 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (294912) (-999424) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX2 t_33 t_34
private theorem c_35 : checkTwoVarTree false (-983040) (229376) (65536) (32768) (294912) (-999424) (32768) (16384) t_35 = true := combine_splitX2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitY2 t_26 t_35
private theorem c_36 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (294912) (-999424) (32768) (16384) t_36 = true := combine_splitY2 (by decide) c_26 c_35
private def t_37 : TwoVarTree := .splitY3 t_13 t_36
private theorem c_37 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (294912) (-1015808) (32768) (32768) t_37 = true := combine_splitY3 (by decide) c_13 c_36
private def t_38 : TwoVarTree := .skip
private theorem c_38 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (360448) (-1032192) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 .skip (.splitY2 (.leaf ⟨1,-68⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,-68⟩ ⟨0,0⟩ ⟨128,0⟩ 5))) (.splitY3 .skip (.leaf ⟨-4,-21⟩ ⟨0,0⟩ ⟨48,-2⟩ 4))) .skip)
private theorem c_39 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (360448) (-999424) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitX2 .skip (.leaf ⟨-1,1⟩ ⟨110,-8⟩ ⟨-1,-1⟩ 8)) (.splitX2 .skip (.leaf ⟨-1,1⟩ ⟨112,-16⟩ ⟨-1,-1⟩ 4))) (.splitY3 .skip (.leaf ⟨1,-67⟩ ⟨0,0⟩ ⟨128,0⟩ 5))) (.splitY3 .skip (.leaf ⟨-11,-69⟩ ⟨0,0⟩ ⟨146,-6⟩ 3)))
private theorem c_40 : checkTwoVarTree false (-1015808) (212992) (32768) (16384) (360448) (-999424) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨-1,1⟩ ⟨124,0⟩ ⟨-1,-1⟩ 3)) (.splitX2 .skip (.leaf ⟨-1,1⟩ ⟨120,-8⟩ ⟨-1,-1⟩ 3))) (.splitX3 (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨104,44⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨104,48⟩ ⟨0,0⟩ 3)))) (.splitX3 (.splitY2 (.splitY3 .skip (.leaf ⟨1,-71⟩ ⟨0,0⟩ ⟨132,8⟩ 4)) (.splitX2 (.leaf ⟨-1,1⟩ ⟨120,8⟩ ⟨-1,-1⟩ 5) .skip)) (.splitY3 .skip (.leaf ⟨-13,-69⟩ ⟨0,0⟩ ⟨142,-16⟩ 3))))
private theorem c_41 : checkTwoVarTree false (-1015808) (245760) (32768) (16384) (360448) (-999424) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY2 t_40 t_41
private theorem c_42 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (360448) (-999424) (32768) (16384) t_42 = true := combine_splitY2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .skip
private theorem c_43 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (360448) (-999424) (32768) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitX2 t_42 t_43
private theorem c_44 : checkTwoVarTree false (-983040) (229376) (65536) (32768) (360448) (-999424) (32768) (16384) t_44 = true := combine_splitX2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .splitY2 t_39 t_44
private theorem c_45 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (360448) (-999424) (32768) (16384) t_45 = true := combine_splitY2 (by decide) c_39 c_44
private def t_46 : TwoVarTree := .splitY3 t_38 t_45
private theorem c_46 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (360448) (-1015808) (32768) (32768) t_46 = true := combine_splitY3 (by decide) c_38 c_45
private def t_47 : TwoVarTree := .splitX3 t_37 t_46
private theorem c_47 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (327680) (-1015808) (65536) (32768) t_47 = true := combine_splitX3 (by decide) c_37 c_46
private def t_48 : TwoVarTree := .skip
private theorem c_48 : checkTwoVarTree false (-851968) (196608) (65536) (65536) (327680) (-1015808) (65536) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX2 t_47 t_48
private theorem c_49 : checkTwoVarTree false (-917504) (196608) (131072) (65536) (327680) (-1015808) (65536) (32768) t_49 = true := combine_splitX2 (by decide) c_47 c_48
private def t_50 : TwoVarTree := .splitY2 t_12 t_49
private theorem c_50 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (327680) (-1015808) (65536) (32768) t_50 = true := combine_splitY2 (by decide) c_12 c_49

def s2_tree_17 : TwoVarTree := t_50
theorem s2_cert_17 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (327680) (-1015808) (65536) (32768) s2_tree_17 = true := c_50

end DualSmale
