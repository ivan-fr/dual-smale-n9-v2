import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,-2⟩ ⟨1,0⟩ ⟨172,-14⟩ 4) (.splitY2 (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨148,0⟩ 5) (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨152,20⟩ 5))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨162,2⟩ 4) (.splitY2 (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨132,0⟩ 5) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨112,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨118,0⟩ 7))))) .skip)
private theorem c_0 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (163840) (-1032192) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨120,0⟩ 7) (.splitY2 (.leaf ⟨0,-2⟩ ⟨1,0⟩ ⟨132,18⟩ 6) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨86,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨80,0⟩ 4)) (.splitX3 (.leaf ⟨0,-2⟩ ⟨1,0⟩ ⟨126,22⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨86,0⟩ 6)))))
private theorem c_1 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (147456) (-1032192) (16384) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨126,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,16⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨124,24⟩ 6) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨64,0⟩ 7) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨104,18⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨122,34⟩ 6))))
private theorem c_2 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (180224) (-1032192) (16384) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX3 t_1 t_2
private theorem c_3 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (163840) (-1032192) (32768) (16384) t_3 = true := combine_splitX3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .skip
private theorem c_4 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (163840) (-1032192) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX2 t_3 t_4
private theorem c_5 : checkTwoVarTree false (-983040) (229376) (65536) (32768) (163840) (-1032192) (32768) (16384) t_5 = true := combine_splitX2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitY2 t_0 t_5
private theorem c_6 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (163840) (-1032192) (32768) (16384) t_6 = true := combine_splitY2 (by decide) c_0 c_5
private def t_7 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨130,0⟩ 5) (.leaf ⟨0,-2⟩ ⟨1,0⟩ ⟨116,2⟩ 7)) (.splitY2 (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨114,0⟩ 6) (.leaf ⟨3,-8⟩ ⟨1,0⟩ ⟨148,30⟩ 6)))
private theorem c_7 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (147456) (-999424) (16384) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨0,-2⟩ ⟨1,0⟩ ⟨120,0⟩ 8) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨64,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨136,32⟩ 4))) (.splitY2 (.leaf ⟨0,-2⟩ ⟨1,0⟩ ⟨118,8⟩ 8) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨64,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨64,0⟩ 8)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨98,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨116,16⟩ 4)))))
private theorem c_8 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (180224) (-999424) (16384) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX3 t_7 t_8
private theorem c_9 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (163840) (-999424) (32768) (16384) t_9 = true := combine_splitX3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitY2 (.splitX2 (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨128,0⟩ 5) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,16⟩ 5) .skip))) (.splitY3 .skip (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨122,0⟩ 4) .skip) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨136,34⟩ 6) .skip))))
private theorem c_10 : checkTwoVarTree false (-950272) (163840) (32768) (32768) (163840) (-999424) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX2 t_9 t_10
private theorem c_11 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (163840) (-999424) (32768) (16384) t_11 = true := combine_splitX2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨64,0⟩ 5) (.splitX3 (.leaf ⟨0,-4⟩ ⟨1,0⟩ ⟨130,16⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨92,0⟩ 4))) (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨120,40⟩ ⟨0,0⟩ 8) (.leaf ⟨-1,0⟩ ⟨128,4⟩ ⟨0,0⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨80,0⟩ 5) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨84,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨80,0⟩ 4)))))
private theorem c_12 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (147456) (-1007616) (16384) (8192) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨122,26⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,28⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨86,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨84,0⟩ 5))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨114,30⟩ ⟨-1,-1⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨96,16⟩ 7) (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,36⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨104,36⟩ ⟨0,0⟩ 4)))))
private theorem c_13 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (147456) (-991232) (16384) (8192) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY3 t_12 t_13
private theorem c_14 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (147456) (-999424) (16384) (16384) t_14 = true := combine_splitY3 (by decide) c_12 c_13
private def t_15 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨86,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨106,16⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨92,0⟩ 6) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨124,24⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨76,0⟩ 3))))
private theorem c_15 : checkTwoVarTree false (-1015808) (212992) (32768) (16384) (180224) (-1007616) (16384) (8192) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨118,32⟩ ⟨0,0⟩ 6) (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨108,32⟩ ⟨0,0⟩ 3))) (.leaf ⟨-1,0⟩ ⟨124,50⟩ ⟨0,0⟩ 5)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨100,16⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨190,-64⟩ 3)))
private theorem c_16 : checkTwoVarTree false (-1015808) (245760) (32768) (16384) (180224) (-1007616) (16384) (8192) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY2 t_15 t_16
private theorem c_17 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (180224) (-1007616) (16384) (8192) t_17 = true := combine_splitY2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨110,24⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,0⟩ ⟨122,30⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨90,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨86,0⟩ 4)) (.splitY2 (.leaf ⟨5,-11⟩ ⟨1,0⟩ ⟨152,90⟩ 5) (.splitY3 (.leaf ⟨5,-19⟩ ⟨1,0⟩ ⟨144,26⟩ 3) (.leaf ⟨3,-13⟩ ⟨1,0⟩ ⟨136,38⟩ 4))))) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨182,-48⟩ 6))
private theorem c_18 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (180224) (-991232) (16384) (8192) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY3 t_17 t_18
private theorem c_19 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (180224) (-999424) (16384) (16384) t_19 = true := combine_splitY3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitX3 t_14 t_19
private theorem c_20 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (163840) (-999424) (32768) (16384) t_20 = true := combine_splitX3 (by decide) c_14 c_19
private def t_21 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨152,48⟩ 5) .skip) (.splitX2 (.splitX3 (.leaf ⟨146,-20⟩ ⟨-1,0⟩ ⟨0,16⟩ 4) (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨96,8⟩ 3))) .skip))
private theorem c_21 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (147456) (-1007616) (16384) (8192) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨144,-32⟩ ⟨-1,0⟩ ⟨-3,6⟩ 2) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨82,0⟩ 4) (.leaf ⟨0,-2⟩ ⟨1,0⟩ ⟨78,0⟩ 4)) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨82,0⟩ 6) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨82,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨96,16⟩ 3)))) .skip))
private theorem c_22 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (147456) (-991232) (16384) (8192) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitY3 t_21 t_22
private theorem c_23 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (147456) (-999424) (16384) (16384) t_23 = true := combine_splitY3 (by decide) c_21 c_22
private def t_24 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨106,16⟩ 7) (.splitY3 .skip (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨28,-61⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4))) .skip)))) .skip))
private theorem c_24 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (180224) (-1007616) (16384) (8192) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨112,18⟩ 4) (.splitY3 (.leaf ⟨0,-2⟩ ⟨1,0⟩ ⟨120,16⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨70,2⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5)) .skip)))) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨198,-56⟩ 7) .skip))
private theorem c_25 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (180224) (-991232) (16384) (8192) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY3 t_24 t_25
private theorem c_26 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (180224) (-999424) (16384) (16384) t_26 = true := combine_splitY3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitX3 t_23 t_26
private theorem c_27 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (163840) (-999424) (32768) (16384) t_27 = true := combine_splitX3 (by decide) c_23 c_26
private def t_28 : TwoVarTree := .splitX2 t_20 t_27
private theorem c_28 : checkTwoVarTree false (-983040) (229376) (65536) (32768) (163840) (-999424) (32768) (16384) t_28 = true := combine_splitX2 (by decide) c_20 c_27
private def t_29 : TwoVarTree := .splitY2 t_11 t_28
private theorem c_29 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (163840) (-999424) (32768) (16384) t_29 = true := combine_splitY2 (by decide) c_11 c_28
private def t_30 : TwoVarTree := .splitY3 t_6 t_29
private theorem c_30 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (163840) (-1015808) (32768) (32768) t_30 = true := combine_splitY3 (by decide) c_6 c_29
private def t_31 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨154,16⟩ 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨104,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨108,0⟩ 6)))) (.splitY3 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨122,0⟩ 5) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 6) .skip)))) .skip)
private theorem c_31 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (229376) (-1032192) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY3 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨136,28⟩ 7) (.leaf ⟨0,-4⟩ ⟨1,0⟩ ⟨138,44⟩ 7)))
private theorem c_32 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (212992) (-1032192) (16384) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY3 .skip (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨78,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨82,0⟩ 5)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨100,8⟩ 4) .skip)) (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨82,8⟩ 4) (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨102,44⟩ ⟨0,0⟩ 4))) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨114,36⟩ 3)) (.splitX3 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨122,48⟩ 3)) (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨208,-64⟩ 2))))))
private theorem c_33 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (245760) (-1032192) (16384) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX3 t_32 t_33
private theorem c_34 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (229376) (-1032192) (32768) (16384) t_34 = true := combine_splitX3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .skip
private theorem c_35 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (229376) (-1032192) (32768) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX2 t_34 t_35
private theorem c_36 : checkTwoVarTree false (-983040) (229376) (65536) (32768) (229376) (-1032192) (32768) (16384) t_36 = true := combine_splitX2 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .splitY2 t_31 t_36
private theorem c_37 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (229376) (-1032192) (32768) (16384) t_37 = true := combine_splitY2 (by decide) c_31 c_36
private def t_38 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨132,16⟩ 6) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨136,16⟩ 6)) (.splitX2 (.splitX3 (.leaf ⟨0,-5⟩ ⟨1,0⟩ ⟨120,8⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨76,0⟩ 6)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨134,24⟩ 4) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨156,48⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨100,8⟩ 3)))))
private theorem c_38 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (212992) (-1007616) (16384) (8192) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨64,0⟩ 7) (.leaf ⟨1,-4⟩ ⟨1,0⟩ ⟨158,78⟩ 4)) (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨76,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨72,0⟩ 5)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨100,44⟩ ⟨0,0⟩ 6))) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨64,0⟩ 7) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨100,16⟩ 4))))
private theorem c_39 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (212992) (-991232) (16384) (8192) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitY3 t_38 t_39
private theorem c_40 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (212992) (-999424) (16384) (16384) t_40 = true := combine_splitY3 (by decide) c_38 c_39
private def t_41 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨114,16⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨92,0⟩ 5)) (.splitX3 (.splitY3 .skip (.leaf ⟨-2,-8⟩ ⟨1,0⟩ ⟨128,8⟩ 5)) .skip))
private theorem c_41 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (245760) (-1007616) (16384) (8192) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨82,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨78,0⟩ 4)) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨84,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨80,0⟩ 5))) (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨88,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨84,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨120,32⟩ 4)))
private theorem c_42 : checkTwoVarTree false (-1015808) (180224) (32768) (16384) (245760) (-1007616) (16384) (8192) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitY2 t_41 t_42
private theorem c_43 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (245760) (-1007616) (16384) (8192) t_43 = true := combine_splitY2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨82,0⟩ 5) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨88,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨84,0⟩ 3))) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨64,0⟩ 5) (.leaf ⟨-1,-18⟩ ⟨1,0⟩ ⟨124,0⟩ 5)))
private theorem c_44 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (245760) (-991232) (16384) (8192) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨100,52⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨96,16⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,40⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨96,46⟩ ⟨0,0⟩ 7))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨88,8⟩ 4) (.leaf ⟨-1,-6⟩ ⟨1,0⟩ ⟨80,0⟩ 5)))
private theorem c_45 : checkTwoVarTree false (-1032192) (180224) (16384) (16384) (245760) (-991232) (16384) (8192) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨80,0⟩ 6) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨88,8⟩ 4)) (.leaf ⟨-1,-6⟩ ⟨1,0⟩ ⟨104,16⟩ 6))
private theorem c_46 : checkTwoVarTree false (-999424) (180224) (16384) (16384) (245760) (-991232) (16384) (8192) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX2 t_45 t_46
private theorem c_47 : checkTwoVarTree false (-1015808) (180224) (32768) (16384) (245760) (-991232) (16384) (8192) t_47 = true := combine_splitX2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .splitY2 t_44 t_47
private theorem c_48 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (245760) (-991232) (16384) (8192) t_48 = true := combine_splitY2 (by decide) c_44 c_47
private def t_49 : TwoVarTree := .splitY3 t_43 t_48
private theorem c_49 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (245760) (-999424) (16384) (16384) t_49 = true := combine_splitY3 (by decide) c_43 c_48
private def t_50 : TwoVarTree := .splitX3 t_40 t_49
private theorem c_50 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (229376) (-999424) (32768) (16384) t_50 = true := combine_splitX3 (by decide) c_40 c_49
private def t_51 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨0,-6⟩ ⟨1,0⟩ ⟨152,42⟩ 4) .skip) .skip))) .skip)
private theorem c_51 : checkTwoVarTree false (-950272) (163840) (32768) (32768) (229376) (-999424) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitX2 t_50 t_51
private theorem c_52 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (229376) (-999424) (32768) (16384) t_52 = true := combine_splitX2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨88,8⟩ 3) (.splitX2 .skip (.leaf ⟨1,-12⟩ ⟨1,0⟩ ⟨124,16⟩ 4))) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨70,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨68,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨74,8⟩ 5))) (.splitX3 (.leaf ⟨5,-11⟩ ⟨1,0⟩ ⟨164,86⟩ 3) (.splitY3 (.leaf ⟨9,-32⟩ ⟨0,0⟩ ⟨64,0⟩ 3) (.leaf ⟨18,-63⟩ ⟨0,0⟩ ⟨128,0⟩ 3))))
private theorem c_53 : checkTwoVarTree false (-1015808) (212992) (32768) (16384) (212992) (-1007616) (16384) (8192) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨186,-56⟩ 6) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨194,-64⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨210,-56⟩ 4)))
private theorem c_54 : checkTwoVarTree false (-1015808) (245760) (32768) (16384) (212992) (-1007616) (16384) (8192) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY2 t_53 t_54
private theorem c_55 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (212992) (-1007616) (16384) (8192) t_55 = true := combine_splitY2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨104,36⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨184,-56⟩ 5)) (.splitX3 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨70,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨66,0⟩ 4)) (.leaf ⟨0,-2⟩ ⟨1,0⟩ ⟨84,12⟩ 5)) (.splitY3 (.leaf ⟨9,-31⟩ ⟨0,0⟩ ⟨64,0⟩ 4) (.leaf ⟨18,-61⟩ ⟨0,0⟩ ⟨128,0⟩ 4))))
private theorem c_56 : checkTwoVarTree false (-1015808) (212992) (32768) (16384) (212992) (-991232) (16384) (8192) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨124,32⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨112,40⟩ ⟨-1,-1⟩ 2)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨186,-56⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨186,-48⟩ 4)))
private theorem c_57 : checkTwoVarTree false (-1015808) (245760) (32768) (16384) (212992) (-991232) (16384) (8192) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitY2 t_56 t_57
private theorem c_58 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (212992) (-991232) (16384) (8192) t_58 = true := combine_splitY2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitY3 t_55 t_58
private theorem c_59 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (212992) (-999424) (16384) (16384) t_59 = true := combine_splitY3 (by decide) c_55 c_58
private def t_60 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨72,0⟩ 4) (.splitX2 .skip (.leaf ⟨-1,1⟩ ⟨124,-16⟩ ⟨-1,-1⟩ 4))) (.leaf ⟨23,-61⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨184,-56⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨204,-56⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨182,-40⟩ 5) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨194,-48⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨184,-48⟩ 4))))
private theorem c_60 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (245760) (-1007616) (16384) (8192) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨172,-48⟩ 6) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨188,-48⟩ 7)) (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨116,8⟩ ⟨0,0⟩ 7) (.leaf ⟨-1,0⟩ ⟨128,54⟩ ⟨0,0⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨180,-40⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨186,-32⟩ 4))))
private theorem c_61 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (245760) (-991232) (16384) (8192) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitY3 t_60 t_61
private theorem c_62 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (245760) (-999424) (16384) (16384) t_62 = true := combine_splitY3 (by decide) c_60 c_61
private def t_63 : TwoVarTree := .splitX3 t_59 t_62
private theorem c_63 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (229376) (-999424) (32768) (16384) t_63 = true := combine_splitX3 (by decide) c_59 c_62
private def t_64 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨4,-7⟩ ⟨1,0⟩ ⟨156,90⟩ 3) (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨84,10⟩ 5))) .skip) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨196,-64⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨200,-48⟩ 4)) .skip))) (.splitY2 (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨204,-56⟩ 3) .skip)) .skip) (.splitY3 .skip (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨180,-48⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨176,-48⟩ 5)) .skip))))
private theorem c_64 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (229376) (-999424) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX2 t_63 t_64
private theorem c_65 : checkTwoVarTree false (-983040) (229376) (65536) (32768) (229376) (-999424) (32768) (16384) t_65 = true := combine_splitX2 (by decide) c_63 c_64
private def t_66 : TwoVarTree := .splitY2 t_52 t_65
private theorem c_66 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (229376) (-999424) (32768) (16384) t_66 = true := combine_splitY2 (by decide) c_52 c_65
private def t_67 : TwoVarTree := .splitY3 t_37 t_66
private theorem c_67 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (229376) (-1015808) (32768) (32768) t_67 = true := combine_splitY3 (by decide) c_37 c_66
private def t_68 : TwoVarTree := .splitX3 t_30 t_67
private theorem c_68 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (196608) (-1015808) (65536) (32768) t_68 = true := combine_splitX3 (by decide) c_30 c_67
private def t_69 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 4)
private theorem c_69 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (163840) (-966656) (32768) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,-2⟩ ⟨1,0⟩ ⟨122,4⟩ 6) .skip) (.splitX2 (.leaf ⟨3,-8⟩ ⟨1,0⟩ ⟨138,24⟩ 6) .skip))
private theorem c_70 : checkTwoVarTree false (-950272) (163840) (32768) (32768) (147456) (-974848) (16384) (8192) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨2,-6⟩ ⟨1,0⟩ ⟨150,30⟩ 3) (.leaf ⟨3,-8⟩ ⟨1,0⟩ ⟨144,32⟩ 3)) (.leaf ⟨1,-8⟩ ⟨1,0⟩ ⟨136,12⟩ 7)) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨88,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨88,0⟩ 6)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨8,47⟩ 3))))
private theorem c_71 : checkTwoVarTree false (-950272) (163840) (32768) (32768) (147456) (-958464) (16384) (8192) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitY3 t_70 t_71
private theorem c_72 : checkTwoVarTree false (-950272) (163840) (32768) (32768) (147456) (-966656) (16384) (16384) t_72 = true := combine_splitY3 (by decide) c_70 c_71
private def t_73 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨112,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨118,4⟩ 5)) .skip) (.splitX2 (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 4) .skip)) (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))
private theorem c_73 : checkTwoVarTree false (-950272) (163840) (32768) (32768) (180224) (-966656) (16384) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitX3 t_72 t_73
private theorem c_74 : checkTwoVarTree false (-950272) (163840) (32768) (32768) (163840) (-966656) (32768) (16384) t_74 = true := combine_splitX3 (by decide) c_72 c_73
private def t_75 : TwoVarTree := .splitX2 t_69 t_74
private theorem c_75 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (163840) (-966656) (32768) (16384) t_75 = true := combine_splitX2 (by decide) c_69 c_74
private def t_76 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_76 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (163840) (-933888) (32768) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitY3 t_75 t_76
private theorem c_77 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (163840) (-950272) (32768) (32768) t_77 = true := combine_splitY3 (by decide) c_75 c_76
private def t_78 : TwoVarTree := (.leaf ⟨160,-14⟩ ⟨-1,0⟩ ⟨0,0⟩ 4)
private theorem c_78 : checkTwoVarTree false (-983040) (229376) (65536) (32768) (163840) (-950272) (32768) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitY2 t_77 t_78
private theorem c_79 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (163840) (-950272) (32768) (32768) t_79 = true := combine_splitY2 (by decide) c_77 c_78
private def t_80 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,40⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨120,-4⟩ ⟨-2,-1⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨110,50⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨96,40⟩ ⟨0,0⟩ 4))) (.splitY3 (.splitX3 (.leaf ⟨0,-6⟩ ⟨1,0⟩ ⟨116,10⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨80,0⟩ 8)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨29,125⟩ 3)))
private theorem c_80 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (212992) (-966656) (16384) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitY3 (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,42⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨112,8⟩ ⟨-2,-1⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨102,48⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨120,8⟩ ⟨-2,-1⟩ 3))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨33,124⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨106,20⟩ 5))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨35,123⟩ 3))
private theorem c_81 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (245760) (-966656) (16384) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX3 t_80 t_81
private theorem c_82 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (229376) (-966656) (32768) (16384) t_82 = true := combine_splitX3 (by decide) c_80 c_81
private def t_83 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨124,48⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨104,48⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨116,52⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨92,60⟩ ⟨0,0⟩ 4))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨122,22⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨-1,0⟩ ⟨124,24⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨108,20⟩ ⟨0,0⟩ 3))))
private theorem c_83 : checkTwoVarTree false (-1032192) (180224) (16384) (16384) (229376) (-966656) (32768) (16384) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨72,0⟩ 6) (.leaf ⟨28,-91⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨29,125⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,44⟩ ⟨0,0⟩ 5) (.splitY2 (.splitY3 (.leaf ⟨24,-91⟩ ⟨0,0⟩ ⟨128,0⟩ 8) (.leaf ⟨-1,0⟩ ⟨96,16⟩ ⟨0,0⟩ 4)) (.leaf ⟨-1,1⟩ ⟨110,-22⟩ ⟨-1,-1⟩ 8))))
private theorem c_84 : checkTwoVarTree false (-999424) (180224) (16384) (16384) (212992) (-966656) (16384) (16384) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨194,-48⟩ 6) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨35,123⟩ 3))
private theorem c_85 : checkTwoVarTree false (-999424) (180224) (16384) (16384) (245760) (-966656) (16384) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitX3 t_84 t_85
private theorem c_86 : checkTwoVarTree false (-999424) (180224) (16384) (16384) (229376) (-966656) (32768) (16384) t_86 = true := combine_splitX3 (by decide) c_84 c_85
private def t_87 : TwoVarTree := .splitX2 t_83 t_86
private theorem c_87 : checkTwoVarTree false (-1015808) (180224) (32768) (16384) (229376) (-966656) (32768) (16384) t_87 = true := combine_splitX2 (by decide) c_83 c_86
private def t_88 : TwoVarTree := .splitY2 t_82 t_87
private theorem c_88 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (229376) (-966656) (32768) (16384) t_88 = true := combine_splitY2 (by decide) c_82 c_87
private def t_89 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨29,125⟩ 5) .skip) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨29,125⟩ 4)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨31,124⟩ 4)) (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨34,123⟩ 3) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨17,62⟩ 2) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨190,-64⟩ 4)) .skip)) (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨37,122⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨37,123⟩ 5))))
private theorem c_89 : checkTwoVarTree false (-950272) (163840) (32768) (32768) (229376) (-966656) (32768) (16384) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitX2 t_88 t_89
private theorem c_90 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (229376) (-966656) (32768) (16384) t_90 = true := combine_splitX2 (by decide) c_88 c_89
private def t_91 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨126,24⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨112,-10⟩ ⟨0,0⟩ 6)) (.leaf ⟨-1,0⟩ ⟨126,32⟩ ⟨0,0⟩ 4))
private theorem c_91 : checkTwoVarTree false (-1032192) (212992) (16384) (16384) (229376) (-966656) (32768) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨102,24⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨-1,1⟩ ⟨112,-20⟩ ⟨-1,-1⟩ 4) (.leaf ⟨-1,1⟩ ⟨112,-24⟩ ⟨-1,-1⟩ 3))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,26⟩ ⟨0,0⟩ 5) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨176,-48⟩ 5) (.leaf ⟨-1,1⟩ ⟨112,-24⟩ ⟨-1,-1⟩ 3))))
private theorem c_92 : checkTwoVarTree false (-999424) (204800) (16384) (8192) (229376) (-966656) (32768) (16384) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,44⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨118,-16⟩ ⟨-1,-1⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,48⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨112,-8⟩ ⟨-1,-1⟩ 6)))
private theorem c_93 : checkTwoVarTree false (-999424) (221184) (16384) (8192) (229376) (-966656) (32768) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitY2 t_92 t_93
private theorem c_94 : checkTwoVarTree false (-999424) (212992) (16384) (16384) (229376) (-966656) (32768) (16384) t_94 = true := combine_splitY2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .splitX2 t_91 t_94
private theorem c_95 : checkTwoVarTree false (-1015808) (212992) (32768) (16384) (229376) (-966656) (32768) (16384) t_95 = true := combine_splitX2 (by decide) c_91 c_94
private def t_96 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 5)
private theorem c_96 : checkTwoVarTree false (-1032192) (245760) (16384) (16384) (229376) (-966656) (32768) (16384) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,2⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨96,44⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨108,32⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨120,-6⟩ ⟨-1,-1⟩ 4))) (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,40⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨108,44⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,40⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨102,40⟩ ⟨0,0⟩ 4))))
private theorem c_97 : checkTwoVarTree false (-999424) (245760) (16384) (16384) (229376) (-966656) (32768) (16384) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := .splitX2 t_96 t_97
private theorem c_98 : checkTwoVarTree false (-1015808) (245760) (32768) (16384) (229376) (-966656) (32768) (16384) t_98 = true := combine_splitX2 (by decide) c_96 c_97
private def t_99 : TwoVarTree := .splitY2 t_95 t_98
private theorem c_99 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (229376) (-966656) (32768) (16384) t_99 = true := combine_splitY2 (by decide) c_95 c_98
private def t_100 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨29,125⟩ 6) (.leaf ⟨33,-124⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨15,62⟩ 5))
private theorem c_100 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (212992) (-966656) (16384) (16384) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨33,124⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨186,-48⟩ 4)) .skip) (.splitX2 (.splitX3 (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨8,31⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨36,123⟩ 3)) .skip)) (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨36,123⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨37,123⟩ 5)) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨15,52⟩ 3)))
private theorem c_101 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (245760) (-966656) (16384) (16384) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitX3 t_100 t_101
private theorem c_102 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (229376) (-966656) (32768) (16384) t_102 = true := combine_splitX3 (by decide) c_100 c_101
private def t_103 : TwoVarTree := .splitX2 t_99 t_102
private theorem c_103 : checkTwoVarTree false (-983040) (229376) (65536) (32768) (229376) (-966656) (32768) (16384) t_103 = true := combine_splitX2 (by decide) c_99 c_102
private def t_104 : TwoVarTree := .splitY2 t_90 t_103
private theorem c_104 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (229376) (-966656) (32768) (16384) t_104 = true := combine_splitY2 (by decide) c_90 c_103
private def t_105 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨21,77⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨23,73⟩ 4))) (.splitX2 (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)))
private theorem c_105 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (229376) (-933888) (32768) (16384) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .splitY3 t_104 t_105
private theorem c_106 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (229376) (-950272) (32768) (32768) t_106 = true := combine_splitY3 (by decide) c_104 c_105
private def t_107 : TwoVarTree := .splitX3 t_79 t_106
private theorem c_107 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (196608) (-950272) (65536) (32768) t_107 = true := combine_splitX3 (by decide) c_79 c_106
private def t_108 : TwoVarTree := .splitY3 t_68 t_107
private theorem c_108 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (196608) (-983040) (65536) (65536) t_108 = true := combine_splitY3 (by decide) c_68 c_107
private def t_109 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-4,13⟩ 5)) (.splitY3 .skip (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨22,77⟩ 5) .skip) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) .skip)))))
private theorem c_109 : checkTwoVarTree false (-851968) (196608) (65536) (65536) (196608) (-983040) (65536) (65536) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitX2 t_108 t_109
private theorem c_110 : checkTwoVarTree false (-917504) (196608) (131072) (65536) (196608) (-983040) (65536) (65536) t_110 = true := combine_splitX2 (by decide) c_108 c_109

def s2_tree_7 : TwoVarTree := t_110
theorem s2_cert_7 : checkTwoVarTree false (-917504) (196608) (131072) (65536) (196608) (-983040) (65536) (65536) s2_tree_7 = true := c_110

end DualSmale
