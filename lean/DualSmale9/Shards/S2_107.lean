import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨124,0⟩ ⟨1,-128⟩ ⟨0,0⟩ 3)) (.leaf ⟨5,123⟩ ⟨128,0⟩ ⟨0,0⟩ 7)))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨27,124⟩ ⟨178,0⟩ ⟨-1,1⟩ 4))) (.splitY2 .skip (.splitX2 (.leaf ⟨-26,119⟩ ⟨128,14⟩ ⟨0,0⟩ 5) (.leaf ⟨110,4⟩ ⟨5,-124⟩ ⟨0,0⟩ 4)))))))))
private theorem c_0 : checkTwoVarTree false (327680) (851968) (65536) (65536) (-1015808) (-98304) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨0,-49⟩ ⟨0,0⟩ 5)) (.leaf ⟨128,0⟩ ⟨3,-48⟩ ⟨0,0⟩ 6))))
private theorem c_1 : checkTwoVarTree false (327680) (819200) (65536) (32768) (-950272) (-98304) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨-6,-53⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨-3,-47⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨160,-12⟩ ⟨0,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨128,0⟩ ⟨-7,-75⟩ ⟨0,0⟩ 4)))
private theorem c_2 : checkTwoVarTree false (294912) (884736) (32768) (32768) (-950272) (-114688) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨102,2⟩ ⟨-3,-54⟩ ⟨0,0⟩ 5) (.leaf ⟨55,0⟩ ⟨-3,-34⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨166,58⟩ ⟨0,-2⟩ ⟨-1,0⟩ 2) (.splitY2 (.leaf ⟨52,0⟩ ⟨-3,-38⟩ ⟨0,0⟩ 6) (.leaf ⟨3,128⟩ ⟨128,0⟩ ⟨0,0⟩ 5))))
private theorem c_3 : checkTwoVarTree false (294912) (884736) (32768) (32768) (-950272) (-81920) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY3 t_2 t_3
private theorem c_4 : checkTwoVarTree false (294912) (884736) (32768) (32768) (-950272) (-98304) (32768) (32768) t_4 = true := combine_splitY3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨24,0⟩ ⟨0,-13⟩ ⟨0,0⟩ 2)) (.leaf ⟨112,12⟩ ⟨1,-69⟩ ⟨0,0⟩ 5)) (.leaf ⟨128,0⟩ ⟨-2,-77⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨122,2⟩ ⟨3,-77⟩ ⟨0,0⟩ 6) (.leaf ⟨96,4⟩ ⟨2,-75⟩ ⟨0,0⟩ 5)))
private theorem c_5 : checkTwoVarTree false (360448) (868352) (32768) (16384) (-950272) (-98304) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨142,2⟩ ⟨-3,-114⟩ ⟨0,0⟩ 4) (.leaf ⟨9,134⟩ ⟨128,-16⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨122,0⟩ ⟨3,-112⟩ ⟨0,0⟩ 4) (.leaf ⟨60,0⟩ ⟨1,-64⟩ ⟨0,0⟩ 3)))
private theorem c_6 : checkTwoVarTree false (360448) (901120) (32768) (16384) (-950272) (-98304) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY2 t_5 t_6
private theorem c_7 : checkTwoVarTree false (360448) (884736) (32768) (32768) (-950272) (-98304) (32768) (32768) t_7 = true := combine_splitY2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitX2 t_4 t_7
private theorem c_8 : checkTwoVarTree false (327680) (884736) (65536) (32768) (-950272) (-98304) (32768) (32768) t_8 = true := combine_splitX2 (by decide) c_4 c_7
private def t_9 : TwoVarTree := .splitY2 t_1 t_8
private theorem c_9 : checkTwoVarTree false (327680) (851968) (65536) (65536) (-950272) (-98304) (32768) (32768) t_9 = true := combine_splitY2 (by decide) c_1 c_8
private def t_10 : TwoVarTree := .splitX3 t_0 t_9
private theorem c_10 : checkTwoVarTree false (327680) (851968) (65536) (65536) (-983040) (-98304) (65536) (32768) t_10 = true := combine_splitX3 (by decide) c_0 c_9
private def t_11 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨62,0⟩ ⟨-1,-64⟩ ⟨0,0⟩ 7))) (.splitY2 .skip (.splitX2 (.leaf ⟨-13,115⟩ ⟨128,2⟩ ⟨0,0⟩ 4) (.leaf ⟨6,55⟩ ⟨65,-6⟩ ⟨0,0⟩ 4)))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨3,118⟩ ⟨128,-8⟩ ⟨0,0⟩ 5))) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨116,4⟩ ⟨7,-128⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨112,-8⟩ ⟨-13,-128⟩ ⟨0,0⟩ 4) (.leaf ⟨3,124⟩ ⟨152,-4⟩ ⟨0,0⟩ 3)))))))))
private theorem c_11 : checkTwoVarTree false (327680) (851968) (65536) (65536) (-1015808) (-32768) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨128,0⟩ ⟨0,-49⟩ ⟨0,0⟩ 5) (.leaf ⟨128,0⟩ ⟨3,-48⟩ ⟨0,0⟩ 4))))
private theorem c_12 : checkTwoVarTree false (327680) (819200) (65536) (32768) (-950272) (-32768) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.leaf ⟨148,-12⟩ ⟨0,0⟩ ⟨-1,0⟩ 4) (.splitX2 (.leaf ⟨64,0⟩ ⟨-3,-23⟩ ⟨0,0⟩ 5) (.splitY2 (.splitY3 (.leaf ⟨64,0⟩ ⟨-3,-38⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨-5,75⟩ ⟨64,0⟩ ⟨0,0⟩ 5) (.leaf ⟨100,-4⟩ ⟨-6,-85⟩ ⟨0,0⟩ 2))) (.leaf ⟨1,64⟩ ⟨64,0⟩ ⟨0,0⟩ 3))))
private theorem c_13 : checkTwoVarTree false (294912) (884736) (32768) (32768) (-950272) (-32768) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,-79⟩ ⟨0,0⟩ 5) (.leaf ⟨102,2⟩ ⟨-1,-77⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨3,-77⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨128,6⟩ ⟨-3,-115⟩ ⟨0,0⟩ 3) (.leaf ⟨7,118⟩ ⟨128,-16⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨3,-128⟩ ⟨0,0⟩ 4)))
private theorem c_14 : checkTwoVarTree false (360448) (884736) (32768) (32768) (-950272) (-32768) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX2 t_13 t_14
private theorem c_15 : checkTwoVarTree false (327680) (884736) (65536) (32768) (-950272) (-32768) (32768) (32768) t_15 = true := combine_splitX2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitY2 t_12 t_15
private theorem c_16 : checkTwoVarTree false (327680) (851968) (65536) (65536) (-950272) (-32768) (32768) (32768) t_16 = true := combine_splitY2 (by decide) c_12 c_15
private def t_17 : TwoVarTree := .splitX3 t_11 t_16
private theorem c_17 : checkTwoVarTree false (327680) (851968) (65536) (65536) (-983040) (-32768) (65536) (32768) t_17 = true := combine_splitX3 (by decide) c_11 c_16
private def t_18 : TwoVarTree := .splitY3 t_10 t_17
private theorem c_18 : checkTwoVarTree false (327680) (851968) (65536) (65536) (-983040) (-65536) (65536) (65536) t_18 = true := combine_splitY3 (by decide) c_10 c_17
private def t_19 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨144,-12⟩ ⟨-3,-127⟩ ⟨0,0⟩ 5) (.leaf ⟨27,132⟩ ⟨128,-16⟩ ⟨0,0⟩ 4)))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨116,-10⟩ ⟨-1,-102⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨120,-10⟩ ⟨-2,-111⟩ ⟨0,0⟩ 4) (.leaf ⟨126,-22⟩ ⟨-14,-127⟩ ⟨0,0⟩ 3))))))))
private theorem c_19 : checkTwoVarTree false (458752) (819200) (65536) (32768) (-1015808) (-98304) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨5,100⟩ ⟨128,-16⟩ ⟨0,0⟩ 4))) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨7,97⟩ ⟨124,-20⟩ ⟨0,0⟩ 3))))))) (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨-9,108⟩ ⟨142,0⟩ ⟨0,0⟩ 3))) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨-11,108⟩ ⟨146,4⟩ ⟨0,0⟩ 3))))))))
private theorem c_20 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-1032192) (-114688) (16384) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨136,14⟩ ⟨18,-127⟩ ⟨0,0⟩ 3)) (.leaf ⟨6,131⟩ ⟨128,0⟩ ⟨0,0⟩ 7))))
private theorem c_21 : checkTwoVarTree false (425984) (868352) (32768) (16384) (-999424) (-114688) (16384) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨37,129⟩ ⟨210,0⟩ ⟨-1,1⟩ 4) (.leaf ⟨128,12⟩ ⟨13,-127⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨-2,111⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨120,10⟩ ⟨12,-143⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨120,16⟩ ⟨17,-127⟩ ⟨0,0⟩ 4) (.leaf ⟨56,8⟩ ⟨10,-63⟩ ⟨0,0⟩ 3)) (.leaf ⟨112,22⟩ ⟨22,-147⟩ ⟨0,0⟩ 5)))
private theorem c_22 : checkTwoVarTree false (425984) (901120) (32768) (16384) (-999424) (-114688) (16384) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitY2 t_21 t_22
private theorem c_23 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-999424) (-114688) (16384) (16384) t_23 = true := combine_splitY2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitX3 t_20 t_23
private theorem c_24 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-1015808) (-114688) (32768) (16384) t_24 = true := combine_splitX3 (by decide) c_20 c_23
private def t_25 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨-21,79⟩ ⟨110,18⟩ ⟨0,0⟩ 3))) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨-7,99⟩ ⟨136,-2⟩ ⟨0,0⟩ 3))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨-17,94⟩ ⟨136,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨-5,92⟩ ⟨128,-6⟩ ⟨0,0⟩ 3)))))))
private theorem c_25 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-1032192) (-81920) (16384) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨124,12⟩ ⟨10,-119⟩ ⟨0,0⟩ 6) (.leaf ⟨124,16⟩ ⟨21,-126⟩ ⟨0,0⟩ 4)))) (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨66,16⟩ ⟨13,-72⟩ ⟨0,0⟩ 3)) (.leaf ⟨120,14⟩ ⟨13,-127⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨11,-128⟩ ⟨0,0⟩ 5)) (.splitY2 (.leaf ⟨-1,32⟩ ⟨32,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-9,92⟩ ⟨128,6⟩ ⟨0,0⟩ 4))))
private theorem c_26 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-999424) (-81920) (16384) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX3 t_25 t_26
private theorem c_27 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-1015808) (-81920) (32768) (16384) t_27 = true := combine_splitX3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitY3 t_24 t_27
private theorem c_28 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-1015808) (-98304) (32768) (32768) t_28 = true := combine_splitY3 (by decide) c_24 c_27
private def t_29 : TwoVarTree := (.splitX2 .skip (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨-1,100⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,99⟩ ⟨128,-6⟩ ⟨0,0⟩ 4))))))
private theorem c_29 : checkTwoVarTree false (491520) (868352) (32768) (16384) (-1032192) (-122880) (16384) (8192) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨120,-8⟩ 4) (.splitY2 .skip (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨116,8⟩ 8))) (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨112,-4⟩ 3))) (.splitX2 (.leaf ⟨5,89⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-3,93⟩ ⟨144,16⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX2 .skip (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨108,-8⟩ 3))) (.splitX2 (.leaf ⟨-3,89⟩ ⟨128,8⟩ ⟨0,0⟩ 4) (.leaf ⟨-3,77⟩ ⟨120,12⟩ ⟨0,0⟩ 3)))))
private theorem c_30 : checkTwoVarTree false (475136) (901120) (16384) (16384) (-1032192) (-122880) (16384) (8192) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨118,-8⟩ 4) (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨112,18⟩ 8)) (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨1,90⟩ ⟨128,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨-5,73⟩ ⟨110,2⟩ ⟨0,0⟩ 3)) (.leaf ⟨-5,46⟩ ⟨64,0⟩ ⟨0,0⟩ 8)) (.leaf ⟨15,68⟩ ⟨130,-2⟩ ⟨0,0⟩ 8)))
private theorem c_31 : checkTwoVarTree false (507904) (901120) (16384) (16384) (-1032192) (-122880) (16384) (8192) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX2 t_30 t_31
private theorem c_32 : checkTwoVarTree false (491520) (901120) (32768) (16384) (-1032192) (-122880) (16384) (8192) t_32 = true := combine_splitX2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .splitY2 t_29 t_32
private theorem c_33 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-1032192) (-122880) (16384) (8192) t_33 = true := combine_splitY2 (by decide) c_29 c_32
private def t_34 : TwoVarTree := (.splitX2 .skip (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨-11,92⟩ ⟨120,6⟩ ⟨0,0⟩ 4))) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨-19,94⟩ ⟨126,18⟩ ⟨0,0⟩ 4))))))
private theorem c_34 : checkTwoVarTree false (491520) (868352) (32768) (16384) (-1032192) (-106496) (16384) (8192) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨13,90⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨-1,30⟩ ⟨48,4⟩ ⟨0,0⟩ 8)))) (.splitY2 (.splitY3 (.splitX2 .skip (.leaf ⟨17,86⟩ ⟨120,-16⟩ ⟨0,0⟩ 6)) (.splitX2 .skip (.leaf ⟨29,89⟩ ⟨130,-28⟩ ⟨0,0⟩ 7))) (.leaf ⟨9,92⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))
private theorem c_35 : checkTwoVarTree false (475136) (901120) (16384) (16384) (-1032192) (-106496) (16384) (8192) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY2 (.splitX3 (.splitY3 (.splitX2 .skip (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨112,12⟩ 5)) (.splitX2 .skip (.leaf ⟨-8,75⟩ ⟨120,8⟩ ⟨0,0⟩ 5))) (.leaf ⟨-10,93⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨13,62⟩ ⟨112,-8⟩ ⟨0,0⟩ 5) (.leaf ⟨-3,64⟩ ⟨116,4⟩ ⟨0,0⟩ 3)))
private theorem c_36 : checkTwoVarTree false (507904) (901120) (16384) (16384) (-1032192) (-106496) (16384) (8192) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX2 t_35 t_36
private theorem c_37 : checkTwoVarTree false (491520) (901120) (32768) (16384) (-1032192) (-106496) (16384) (8192) t_37 = true := combine_splitX2 (by decide) c_35 c_36
private def t_38 : TwoVarTree := .splitY2 t_34 t_37
private theorem c_38 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-1032192) (-106496) (16384) (8192) t_38 = true := combine_splitY2 (by decide) c_34 c_37
private def t_39 : TwoVarTree := .splitY3 t_33 t_38
private theorem c_39 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-1032192) (-114688) (16384) (16384) t_39 = true := combine_splitY3 (by decide) c_33 c_38
private def t_40 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨154,-8⟩ ⟨20,-133⟩ ⟨0,1⟩ 3) (.leaf ⟨128,-8⟩ ⟨-9,-125⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨1,60⟩ ⟨64,2⟩ ⟨0,0⟩ 4) (.leaf ⟨-8,111⟩ ⟨128,14⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨29,122⟩ ⟨128,-20⟩ ⟨0,0⟩ 3) (.leaf ⟨112,-24⟩ ⟨-17,-127⟩ ⟨0,0⟩ 3)) (.leaf ⟨-14,93⟩ ⟨120,16⟩ ⟨0,0⟩ 5)))
private theorem c_40 : checkTwoVarTree false (491520) (868352) (32768) (16384) (-999424) (-114688) (16384) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨13,89⟩ ⟨112,-16⟩ ⟨0,0⟩ 5) (.leaf ⟨96,-28⟩ ⟨-43,-141⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨56,0⟩ ⟨10,-87⟩ ⟨0,0⟩ 3) (.leaf ⟨96,-24⟩ ⟨-31,-173⟩ ⟨0,0⟩ 3)))
private theorem c_41 : checkTwoVarTree false (491520) (901120) (32768) (16384) (-999424) (-114688) (16384) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY2 t_40 t_41
private theorem c_42 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-999424) (-114688) (16384) (16384) t_42 = true := combine_splitY2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitX3 t_39 t_42
private theorem c_43 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-1015808) (-114688) (32768) (16384) t_43 = true := combine_splitX3 (by decide) c_39 c_42
private def t_44 : TwoVarTree := (.splitX2 .skip (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨0,0⟩ ⟨104,18⟩ 4)) (.leaf ⟨-1,0⟩ ⟨0,1⟩ ⟨44,-26⟩ 6))) (.splitY2 .skip (.splitX2 (.leaf ⟨-18,99⟩ ⟨128,16⟩ ⟨0,0⟩ 5) (.leaf ⟨-3,83⟩ ⟨112,-4⟩ ⟨0,0⟩ 3))))))
private theorem c_44 : checkTwoVarTree false (491520) (868352) (32768) (16384) (-1032192) (-90112) (16384) (8192) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨11,75⟩ ⟨112,-28⟩ ⟨0,0⟩ 4))) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨4,27⟩ ⟨196,60⟩ ⟨0,1⟩ 3)))) (.splitY2 (.splitY3 (.splitX2 .skip (.leaf ⟨19,87⟩ ⟨120,-24⟩ ⟨0,0⟩ 4)) (.splitX2 .skip (.leaf ⟨1,88⟩ ⟨128,16⟩ ⟨0,0⟩ 6))) (.leaf ⟨9,93⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_45 : checkTwoVarTree false (475136) (901120) (16384) (16384) (-1032192) (-90112) (16384) (8192) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY2 (.splitX3 (.splitY3 (.splitX2 .skip (.leaf ⟨-6,67⟩ ⟨106,2⟩ ⟨0,0⟩ 5)) (.splitX2 .skip (.leaf ⟨-3,46⟩ ⟨76,4⟩ ⟨0,0⟩ 6))) (.leaf ⟨-9,94⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨13,62⟩ ⟨110,-18⟩ ⟨0,0⟩ 4) (.leaf ⟨1,64⟩ ⟨128,22⟩ ⟨0,0⟩ 3)))
private theorem c_46 : checkTwoVarTree false (507904) (901120) (16384) (16384) (-1032192) (-90112) (16384) (8192) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX2 t_45 t_46
private theorem c_47 : checkTwoVarTree false (491520) (901120) (32768) (16384) (-1032192) (-90112) (16384) (8192) t_47 = true := combine_splitX2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .splitY2 t_44 t_47
private theorem c_48 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-1032192) (-90112) (16384) (8192) t_48 = true := combine_splitY2 (by decide) c_44 c_47
private def t_49 : TwoVarTree := (.splitX2 .skip (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨-1,64⟩ ⟨84,-2⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,96⟩ ⟨132,-8⟩ ⟨0,0⟩ 3))) (.splitY2 .skip (.splitX2 (.leaf ⟨-9,64⟩ ⟨86,8⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,89⟩ ⟨124,-8⟩ ⟨0,0⟩ 3))))))
private theorem c_49 : checkTwoVarTree false (491520) (868352) (32768) (16384) (-1032192) (-73728) (16384) (8192) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 .skip (.leaf ⟨48,-20⟩ ⟨-27,-61⟩ ⟨0,0⟩ 5)) (.splitY2 (.splitX3 .skip (.leaf ⟨20,87⟩ ⟨120,-26⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨-12,45⟩ ⟨64,12⟩ ⟨0,0⟩ 3)))) (.splitX2 (.splitY2 (.splitX3 .skip (.leaf ⟨9,45⟩ ⟨64,-16⟩ ⟨0,0⟩ 3)) (.leaf ⟨-12,93⟩ ⟨146,14⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨-2,89⟩ ⟨144,16⟩ ⟨0,0⟩ 5) (.leaf ⟨3,11⟩ ⟨192,24⟩ ⟨1,1⟩ 3))))
private theorem c_50 : checkTwoVarTree false (475136) (901120) (16384) (16384) (-1032192) (-73728) (16384) (8192) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨-5,46⟩ ⟨74,2⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨15,70⟩ ⟨136,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,64⟩ ⟨128,14⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX2 (.splitX3 .skip (.leaf ⟨-15,91⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨5,46⟩ ⟨76,-10⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨13,62⟩ ⟨120,-4⟩ ⟨0,0⟩ 4) (.leaf ⟨1,64⟩ ⟨128,10⟩ ⟨0,0⟩ 3))))
private theorem c_51 : checkTwoVarTree false (507904) (901120) (16384) (16384) (-1040384) (-73728) (8192) (8192) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY2 (.leaf ⟨-9,95⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,66⟩ ⟨128,20⟩ ⟨0,0⟩ 3))
private theorem c_52 : checkTwoVarTree false (507904) (901120) (16384) (16384) (-1024000) (-73728) (8192) (8192) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX3 t_51 t_52
private theorem c_53 : checkTwoVarTree false (507904) (901120) (16384) (16384) (-1032192) (-73728) (16384) (8192) t_53 = true := combine_splitX3 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitX2 t_50 t_53
private theorem c_54 : checkTwoVarTree false (491520) (901120) (32768) (16384) (-1032192) (-73728) (16384) (8192) t_54 = true := combine_splitX2 (by decide) c_50 c_53
private def t_55 : TwoVarTree := .splitY2 t_49 t_54
private theorem c_55 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-1032192) (-73728) (16384) (8192) t_55 = true := combine_splitY2 (by decide) c_49 c_54
private def t_56 : TwoVarTree := .splitY3 t_48 t_55
private theorem c_56 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-1032192) (-81920) (16384) (16384) t_56 = true := combine_splitY3 (by decide) c_48 c_55
private def t_57 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨126,20⟩ ⟨26,-125⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,63⟩ ⟨64,4⟩ ⟨0,0⟩ 4)) (.leaf ⟨26,125⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitY2 (.leaf ⟨1,128⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨118,-14⟩ ⟨-17,-160⟩ ⟨0,0⟩ 4))) (.splitX2 (.splitY2 (.leaf ⟨116,-20⟩ ⟨-21,-156⟩ ⟨0,0⟩ 4) (.leaf ⟨96,-16⟩ ⟨-16,-155⟩ ⟨0,0⟩ 3)) (.leaf ⟨96,-16⟩ ⟨-19,-166⟩ ⟨0,0⟩ 5)))
private theorem c_57 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-999424) (-81920) (16384) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX3 t_56 t_57
private theorem c_58 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-1015808) (-81920) (32768) (16384) t_58 = true := combine_splitX3 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitY3 t_43 t_58
private theorem c_59 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-1015808) (-98304) (32768) (32768) t_59 = true := combine_splitY3 (by decide) c_43 c_58
private def t_60 : TwoVarTree := .splitX2 t_28 t_59
private theorem c_60 : checkTwoVarTree false (458752) (884736) (65536) (32768) (-1015808) (-98304) (32768) (32768) t_60 = true := combine_splitX2 (by decide) c_28 c_59
private def t_61 : TwoVarTree := .splitY2 t_19 t_60
private theorem c_61 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-1015808) (-98304) (32768) (32768) t_61 = true := combine_splitY2 (by decide) c_19 c_60
private def t_62 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨128,0⟩ ⟨9,-48⟩ ⟨0,0⟩ 5)) (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨5,-48⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨112,0⟩ ⟨5,-68⟩ ⟨0,0⟩ 5) (.leaf ⟨62,0⟩ ⟨4,-39⟩ ⟨0,0⟩ 4))) (.splitY2 (.leaf ⟨112,8⟩ ⟨9,-67⟩ ⟨0,0⟩ 5) (.leaf ⟨110,0⟩ ⟨12,-75⟩ ⟨0,0⟩ 4))))
private theorem c_62 : checkTwoVarTree false (425984) (819200) (32768) (32768) (-950272) (-98304) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨11,-46⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨70,0⟩ ⟨11,-38⟩ ⟨0,0⟩ 3) (.leaf ⟨108,8⟩ ⟨21,-74⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨64,0⟩ ⟨8,-37⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨25,136⟩ ⟨112,6⟩ ⟨0,0⟩ 3) (.leaf ⟨120,4⟩ ⟨28,-109⟩ ⟨0,0⟩ 3))))
private theorem c_63 : checkTwoVarTree false (491520) (819200) (32768) (32768) (-950272) (-98304) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitX2 t_62 t_63
private theorem c_64 : checkTwoVarTree false (458752) (819200) (65536) (32768) (-950272) (-98304) (32768) (32768) t_64 = true := combine_splitX2 (by decide) c_62 c_63
private def t_65 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨7,-74⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨136,2⟩ ⟨16,-113⟩ ⟨0,0⟩ 3) (.leaf ⟨7,132⟩ ⟨128,8⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨128,0⟩ ⟨9,-128⟩ ⟨0,0⟩ 4) (.leaf ⟨112,4⟩ ⟨16,-143⟩ ⟨0,0⟩ 4)))
private theorem c_65 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-950272) (-98304) (32768) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨64,0⟩ ⟨12,-63⟩ ⟨0,0⟩ 5) (.leaf ⟨13,104⟩ ⟨132,2⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨13,88⟩ ⟨130,0⟩ ⟨0,0⟩ 3) (.leaf ⟨98,10⟩ ⟨46,-165⟩ ⟨0,0⟩ 3)))
private theorem c_66 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-950272) (-98304) (32768) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitX2 t_65 t_66
private theorem c_67 : checkTwoVarTree false (458752) (884736) (65536) (32768) (-950272) (-98304) (32768) (32768) t_67 = true := combine_splitX2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .splitY2 t_64 t_67
private theorem c_68 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-950272) (-98304) (32768) (32768) t_68 = true := combine_splitY2 (by decide) c_64 c_67
private def t_69 : TwoVarTree := .splitX3 t_61 t_68
private theorem c_69 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-983040) (-98304) (65536) (32768) t_69 = true := combine_splitX3 (by decide) c_61 c_68
private def t_70 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨122,-32⟩ ⟨-21,-110⟩ ⟨0,0⟩ 4))) (.splitY2 (.splitX2 .skip (.leaf ⟨138,-24⟩ ⟨-11,-128⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨130,-26⟩ ⟨-19,-127⟩ ⟨0,0⟩ 3) (.leaf ⟨-9,123⟩ ⟨128,16⟩ ⟨0,0⟩ 3)))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨132,-28⟩ ⟨-21,-126⟩ ⟨0,0⟩ 5))) (.splitY2 (.splitX2 .skip (.leaf ⟨66,-14⟩ ⟨-9,-64⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨124,-22⟩ ⟨-17,-127⟩ ⟨0,0⟩ 3) (.leaf ⟨-3,116⟩ ⟨128,10⟩ ⟨0,0⟩ 3))))))))
private theorem c_70 : checkTwoVarTree false (458752) (819200) (65536) (32768) (-1015808) (-32768) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨-26,101⟩ ⟨144,14⟩ ⟨0,0⟩ 5) (.leaf ⟨5,89⟩ ⟨128,-16⟩ ⟨0,0⟩ 3)))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨-8,47⟩ ⟨68,0⟩ ⟨0,0⟩ 5) (.leaf ⟨5,90⟩ ⟨136,-8⟩ ⟨0,0⟩ 3)))))))
private theorem c_71 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-1032192) (-49152) (16384) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨-13,65⟩ ⟨64,15⟩ ⟨0,0⟩ 4) (.leaf ⟨1,128⟩ ⟨136,4⟩ ⟨0,0⟩ 4)))) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨14,121⟩ ⟨128,-16⟩ ⟨0,0⟩ 6) (.leaf ⟨112,18⟩ ⟨14,-127⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨11,-128⟩ ⟨0,0⟩ 5)) (.splitY2 (.leaf ⟨-1,32⟩ ⟨32,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-7,94⟩ ⟨138,6⟩ ⟨0,0⟩ 4))))
private theorem c_72 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-999424) (-49152) (16384) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitX3 t_71 t_72
private theorem c_73 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-1015808) (-49152) (32768) (16384) t_73 = true := combine_splitX3 (by decide) c_71 c_72
private def t_74 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨-12,87⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-3,95⟩ ⟨146,-2⟩ ⟨0,0⟩ 3)))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨-8,87⟩ ⟨130,-4⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,7⟩ ⟨206,56⟩ ⟨1,1⟩ 7)))))))
private theorem c_74 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-1032192) (-16384) (16384) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨122,18⟩ ⟨21,-127⟩ ⟨0,0⟩ 4) (.leaf ⟨-11,114⟩ ⟨128,16⟩ ⟨0,0⟩ 4)))) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨112,16⟩ ⟨11,-128⟩ ⟨0,0⟩ 6) (.leaf ⟨-2,109⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨48,10⟩ ⟨13,-64⟩ ⟨0,0⟩ 3) (.leaf ⟨96,16⟩ ⟨25,-139⟩ ⟨0,0⟩ 3))) (.splitY2 (.leaf ⟨50,24⟩ ⟨30,-63⟩ ⟨0,0⟩ 6) (.leaf ⟨88,28⟩ ⟨29,-143⟩ ⟨0,0⟩ 4))))
private theorem c_75 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-999424) (-16384) (16384) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitX3 t_74 t_75
private theorem c_76 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-1015808) (-16384) (32768) (16384) t_76 = true := combine_splitX3 (by decide) c_74 c_75
private def t_77 : TwoVarTree := .splitY3 t_73 t_76
private theorem c_77 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-1015808) (-32768) (32768) (32768) t_77 = true := combine_splitY3 (by decide) c_73 c_76
private def t_78 : TwoVarTree := (.splitX3 .skip (.splitY2 (.splitX2 (.leaf ⟨13,126⟩ ⟨128,-8⟩ ⟨0,0⟩ 5) (.leaf ⟨58,-10⟩ ⟨-10,-63⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨-28,-125⟩ ⟨0,0⟩ 3)))
private theorem c_78 : checkTwoVarTree false (475136) (868352) (16384) (16384) (-1015808) (-49152) (32768) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨2,101⟩ ⟨136,-8⟩ ⟨0,0⟩ 5) (.leaf ⟨40,16⟩ ⟨17,-59⟩ ⟨0,0⟩ 3))) (.splitY2 .skip (.splitX2 (.leaf ⟨4,93⟩ ⟨124,-12⟩ ⟨0,0⟩ 4) (.leaf ⟨-3,89⟩ ⟨128,-4⟩ ⟨0,0⟩ 3))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨92,-20⟩ ⟨-26,-129⟩ ⟨0,0⟩ 4) (.leaf ⟨-4,45⟩ ⟨66,2⟩ ⟨0,0⟩ 3))))) (.splitY2 (.leaf ⟨5,100⟩ ⟨120,-4⟩ ⟨0,0⟩ 7) (.leaf ⟨5,90⟩ ⟨130,-2⟩ ⟨0,0⟩ 3)))
private theorem c_79 : checkTwoVarTree false (507904) (868352) (16384) (16384) (-1015808) (-49152) (32768) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitX2 t_78 t_79
private theorem c_80 : checkTwoVarTree false (491520) (868352) (32768) (16384) (-1015808) (-49152) (32768) (16384) t_80 = true := combine_splitX2 (by decide) c_78 c_79
private def t_81 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨-2,91⟩ ⟨128,-2⟩ ⟨0,0⟩ 4) (.leaf ⟨96,-14⟩ ⟨-33,-142⟩ ⟨0,0⟩ 3)))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨96,-14⟩ ⟨-22,-141⟩ ⟨0,0⟩ 4) (.leaf ⟨92,-20⟩ ⟨-37,-142⟩ ⟨0,0⟩ 3))))))
private theorem c_81 : checkTwoVarTree false (491520) (868352) (32768) (16384) (-1032192) (-16384) (16384) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨132,-14⟩ ⟨-11,-141⟩ ⟨0,0⟩ 5) (.leaf ⟨110,-22⟩ ⟨-23,-126⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨-28,-125⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨3,101⟩ ⟨126,-2⟩ ⟨0,0⟩ 5) (.leaf ⟨92,-20⟩ ⟨-23,-143⟩ ⟨0,0⟩ 3)))
private theorem c_82 : checkTwoVarTree false (491520) (868352) (32768) (16384) (-999424) (-16384) (16384) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitX3 t_81 t_82
private theorem c_83 : checkTwoVarTree false (491520) (868352) (32768) (16384) (-1015808) (-16384) (32768) (16384) t_83 = true := combine_splitX3 (by decide) c_81 c_82
private def t_84 : TwoVarTree := .splitY3 t_80 t_83
private theorem c_84 : checkTwoVarTree false (491520) (868352) (32768) (16384) (-1015808) (-32768) (32768) (32768) t_84 = true := combine_splitY3 (by decide) c_80 c_83
private def t_85 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨48,-10⟩ ⟨-19,-61⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.leaf ⟨112,-18⟩ ⟨-23,-154⟩ ⟨0,0⟩ 4))) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨2,87⟩ ⟨128,16⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨49,-15⟩ ⟨-21,-70⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 .skip (.leaf ⟨96,-20⟩ ⟨-36,-139⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨2,38⟩ ⟨56,-7⟩ ⟨0,0⟩ 3))))) (.leaf ⟨-1,93⟩ ⟨130,2⟩ ⟨0,0⟩ 3))
private theorem c_85 : checkTwoVarTree false (475136) (892928) (16384) (8192) (-1015808) (-49152) (32768) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨50,-16⟩ ⟨-29,-69⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨-6,89⟩ ⟨130,-2⟩ ⟨0,0⟩ 3)))) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨48,-7⟩ ⟨-11,-70⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨48,-7⟩ ⟨-14,-70⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 .skip (.leaf ⟨96,-18⟩ ⟨-41,-142⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨10,45⟩ ⟨218,38⟩ ⟨0,1⟩ 2))))) (.leaf ⟨40,-24⟩ ⟨-35,-60⟩ ⟨0,0⟩ 3))
private theorem c_86 : checkTwoVarTree false (475136) (892928) (16384) (8192) (-1015808) (-16384) (32768) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitY3 t_85 t_86
private theorem c_87 : checkTwoVarTree false (475136) (892928) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_87 = true := combine_splitY3 (by decide) c_85 c_86
private def t_88 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨48,-16⟩ ⟨-28,-69⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨96,-18⟩ ⟨-39,-142⟩ ⟨0,0⟩ 3))) (.leaf ⟨2,45⟩ ⟨72,-8⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨9,39⟩ ⟨218,42⟩ ⟨0,1⟩ 3) (.leaf ⟨-3,17⟩ ⟨188,48⟩ ⟨1,1⟩ 4))) (.leaf ⟨94,-18⟩ ⟨-31,-156⟩ ⟨0,0⟩ 3))
private theorem c_88 : checkTwoVarTree false (475136) (909312) (16384) (8192) (-1015808) (-49152) (32768) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨6,87⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.leaf ⟨-1,7⟩ ⟨208,48⟩ ⟨1,1⟩ 3))) (.leaf ⟨3,35⟩ ⟨208,60⟩ ⟨0,1⟩ 3)) (.splitY2 (.leaf ⟨9,43⟩ ⟨218,30⟩ ⟨0,1⟩ 2) (.leaf ⟨-2,9⟩ ⟨190,56⟩ ⟨1,1⟩ 3))) (.leaf ⟨3,33⟩ ⟨58,-6⟩ ⟨0,0⟩ 3))
private theorem c_89 : checkTwoVarTree false (475136) (909312) (16384) (8192) (-1015808) (-16384) (32768) (16384) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitY3 t_88 t_89
private theorem c_90 : checkTwoVarTree false (475136) (909312) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_90 = true := combine_splitY3 (by decide) c_88 c_89
private def t_91 : TwoVarTree := .splitY2 t_87 t_90
private theorem c_91 : checkTwoVarTree false (475136) (901120) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_91 = true := combine_splitY2 (by decide) c_87 c_90
private def t_92 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨94,-18⟩ ⟨-28,-141⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨-9,92⟩ ⟨144,18⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨-9,74⟩ ⟨116,4⟩ ⟨0,0⟩ 4) (.leaf ⟨15,43⟩ ⟨218,18⟩ ⟨0,1⟩ 2))) (.splitY2 (.leaf ⟨-2,45⟩ ⟨72,-4⟩ ⟨0,0⟩ 4) (.leaf ⟨6,31⟩ ⟨58,-8⟩ ⟨0,0⟩ 3))) (.leaf ⟨96,-16⟩ ⟨-25,-158⟩ ⟨0,0⟩ 3))
private theorem c_92 : checkTwoVarTree false (507904) (892928) (16384) (8192) (-1015808) (-49152) (32768) (16384) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨-7,44⟩ ⟨64,0⟩ ⟨0,0⟩ 7) (.leaf ⟨15,40⟩ ⟨218,28⟩ ⟨0,1⟩ 2)) (.splitY2 (.leaf ⟨-7,76⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨12,63⟩ ⟨122,-16⟩ ⟨0,0⟩ 3))) (.leaf ⟨17,66⟩ ⟨126,-14⟩ ⟨0,0⟩ 3))
private theorem c_93 : checkTwoVarTree false (507904) (892928) (16384) (8192) (-1015808) (-16384) (32768) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitY3 t_92 t_93
private theorem c_94 : checkTwoVarTree false (507904) (892928) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_94 = true := combine_splitY3 (by decide) c_92 c_93
private def t_95 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨14,69⟩ ⟨132,-4⟩ ⟨0,0⟩ 4) (.leaf ⟨0,7⟩ ⟨192,48⟩ ⟨1,1⟩ 3)) (.leaf ⟨0,7⟩ ⟨194,56⟩ ⟨1,1⟩ 7)) (.leaf ⟨4,5⟩ ⟨152,-56⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,7⟩ ⟨192,56⟩ ⟨1,1⟩ 6) (.leaf ⟨1,2⟩ ⟨218,56⟩ ⟨1,1⟩ 3)) (.leaf ⟨2,12⟩ ⟨144,-18⟩ ⟨1,0⟩ 3)))
private theorem c_95 : checkTwoVarTree false (507904) (909312) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitY2 t_94 t_95
private theorem c_96 : checkTwoVarTree false (507904) (901120) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_96 = true := combine_splitY2 (by decide) c_94 c_95
private def t_97 : TwoVarTree := .splitX2 t_91 t_96
private theorem c_97 : checkTwoVarTree false (491520) (901120) (32768) (16384) (-1015808) (-32768) (32768) (32768) t_97 = true := combine_splitX2 (by decide) c_91 c_96
private def t_98 : TwoVarTree := .splitY2 t_84 t_97
private theorem c_98 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-1015808) (-32768) (32768) (32768) t_98 = true := combine_splitY2 (by decide) c_84 c_97
private def t_99 : TwoVarTree := .splitX2 t_77 t_98
private theorem c_99 : checkTwoVarTree false (458752) (884736) (65536) (32768) (-1015808) (-32768) (32768) (32768) t_99 = true := combine_splitX2 (by decide) c_77 c_98
private def t_100 : TwoVarTree := .splitY2 t_70 t_99
private theorem c_100 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-1015808) (-32768) (32768) (32768) t_100 = true := combine_splitY2 (by decide) c_70 c_99
private def t_101 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨9,-48⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨96,0⟩ ⟨6,-53⟩ ⟨0,0⟩ 4) (.leaf ⟨136,0⟩ ⟨9,-80⟩ ⟨0,0⟩ 5)) (.leaf ⟨58,0⟩ ⟨4,-39⟩ ⟨0,0⟩ 5)) (.leaf ⟨128,0⟩ ⟨13,-77⟩ ⟨0,0⟩ 5)))
private theorem c_101 : checkTwoVarTree false (425984) (819200) (32768) (32768) (-950272) (-32768) (32768) (32768) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨112,2⟩ ⟨12,-63⟩ ⟨0,0⟩ 5) (.leaf ⟨126,8⟩ ⟨26,-77⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨22,-75⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨64,0⟩ ⟨8,-37⟩ ⟨0,0⟩ 3) (.leaf ⟨38,127⟩ ⟨128,-8⟩ ⟨0,0⟩ 5)))
private theorem c_102 : checkTwoVarTree false (491520) (819200) (32768) (32768) (-950272) (-32768) (32768) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitX2 t_101 t_102
private theorem c_103 : checkTwoVarTree false (458752) (819200) (65536) (32768) (-950272) (-32768) (32768) (32768) t_103 = true := combine_splitX2 (by decide) c_101 c_102
private def t_104 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨-33,137⟩ ⟨112,24⟩ ⟨0,0⟩ 3) (.leaf ⟨120,0⟩ ⟨10,-113⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨-7,72⟩ ⟨64,18⟩ ⟨0,0⟩ 3) (.leaf ⟨53,112⟩ ⟨128,-42⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨5,50⟩ ⟨64,-2⟩ ⟨0,0⟩ 5) (.leaf ⟨96,-6⟩ ⟨0,-143⟩ ⟨0,0⟩ 3)))
private theorem c_104 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-950272) (-32768) (32768) (32768) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨108,0⟩ ⟨23,-126⟩ ⟨0,0⟩ 5) (.leaf ⟨3,59⟩ ⟨84,12⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨26,-125⟩ ⟨0,0⟩ 5))
private theorem c_105 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-950272) (-32768) (32768) (32768) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .splitX2 t_104 t_105
private theorem c_106 : checkTwoVarTree false (458752) (884736) (65536) (32768) (-950272) (-32768) (32768) (32768) t_106 = true := combine_splitX2 (by decide) c_104 c_105
private def t_107 : TwoVarTree := .splitY2 t_103 t_106
private theorem c_107 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-950272) (-32768) (32768) (32768) t_107 = true := combine_splitY2 (by decide) c_103 c_106
private def t_108 : TwoVarTree := .splitX3 t_100 t_107
private theorem c_108 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-983040) (-32768) (65536) (32768) t_108 = true := combine_splitX3 (by decide) c_100 c_107
private def t_109 : TwoVarTree := .splitY3 t_69 t_108
private theorem c_109 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-983040) (-65536) (65536) (65536) t_109 = true := combine_splitY3 (by decide) c_69 c_108
private def t_110 : TwoVarTree := .splitX2 t_18 t_109
private theorem c_110 : checkTwoVarTree false (393216) (851968) (131072) (65536) (-983040) (-65536) (65536) (65536) t_110 = true := combine_splitX2 (by decide) c_18 c_109

def s2_tree_107 : TwoVarTree := t_110
theorem s2_cert_107 : checkTwoVarTree false (393216) (851968) (131072) (65536) (-983040) (-65536) (65536) (65536) s2_tree_107 = true := c_110

end DualSmale
