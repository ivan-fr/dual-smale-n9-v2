import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree false (131072) (851968) (131072) (65536) (-983040) (-491520) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-1015808) (-491520) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 .skip (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨176,22⟩ 4))) (.splitX3 .skip (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨176,28⟩ 4)))))
private theorem c_2 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-950272) (-507904) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 .skip (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,1⟩ ⟨152,22⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨140,24⟩ 4)) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6))))) (.splitX3 .skip (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨160,22⟩ 8) (.splitY2 .skip (.splitX2 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)))))))
private theorem c_3 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-950272) (-475136) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY3 t_2 t_3
private theorem c_4 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-950272) (-491520) (32768) (32768) t_4 = true := combine_splitY3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitX3 t_1 t_4
private theorem c_5 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-983040) (-491520) (65536) (32768) t_5 = true := combine_splitX3 (by decide) c_1 c_4
private def t_6 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leafQ3 4)) (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)))) (.splitY2 .skip (.splitX2 (.splitX3 .skip (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨160,22⟩ 5) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 8))) (.splitX3 .skip (.leafQ3 4))))))
private theorem c_6 : checkTwoVarTree false (196608) (983040) (65536) (65536) (-983040) (-491520) (65536) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX2 t_5 t_6
private theorem c_7 : checkTwoVarTree false (131072) (983040) (131072) (65536) (-983040) (-491520) (65536) (32768) t_7 = true := combine_splitX2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitY2 t_0 t_7
private theorem c_8 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-983040) (-491520) (65536) (32768) t_8 = true := combine_splitY2 (by decide) c_0 c_7
private def t_9 : TwoVarTree := .skip
private theorem c_9 : checkTwoVarTree false (131072) (851968) (131072) (65536) (-983040) (-425984) (65536) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .skip
private theorem c_10 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-1015808) (-425984) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .skip
private theorem c_11 : checkTwoVarTree false (65536) (950272) (65536) (32768) (-950272) (-442368) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,1⟩ ⟨160,14⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4))
private theorem c_12 : checkTwoVarTree false (32768) (1015808) (32768) (32768) (-966656) (-442368) (16384) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨140,-12⟩ 4)) (.leaf ⟨0,0⟩ ⟨188,56⟩ ⟨1,1⟩ 4)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨144,14⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨140,-4⟩ 4))))
private theorem c_13 : checkTwoVarTree false (32768) (1015808) (32768) (32768) (-933888) (-450560) (16384) (8192) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,6⟩ 4)) (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,10⟩ 4))) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨0,2⟩ ⟨178,46⟩ ⟨1,1⟩ 4) (.leaf ⟨0,2⟩ ⟨178,48⟩ ⟨1,1⟩ 5)) (.leaf ⟨0,0⟩ ⟨194,64⟩ ⟨1,1⟩ 4)) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨186,32⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨154,32⟩ ⟨1,1⟩ 5)) (.leaf ⟨0,0⟩ ⟨184,56⟩ ⟨1,1⟩ 5))))
private theorem c_14 : checkTwoVarTree false (32768) (1015808) (32768) (32768) (-933888) (-434176) (16384) (8192) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitY3 t_13 t_14
private theorem c_15 : checkTwoVarTree false (32768) (1015808) (32768) (32768) (-933888) (-442368) (16384) (16384) t_15 = true := combine_splitY3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitX3 t_12 t_15
private theorem c_16 : checkTwoVarTree false (32768) (1015808) (32768) (32768) (-950272) (-442368) (32768) (16384) t_16 = true := combine_splitX3 (by decide) c_12 c_15
private def t_17 : TwoVarTree := (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,1⟩ ⟨160,28⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4))
private theorem c_17 : checkTwoVarTree false (98304) (1015808) (32768) (32768) (-966656) (-442368) (16384) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨142,12⟩ 4)) (.leafQ3 4)) (.splitX2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨146,14⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨140,8⟩ 4)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨146,18⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨136,20⟩ 4))))
private theorem c_18 : checkTwoVarTree false (98304) (1015808) (32768) (32768) (-933888) (-450560) (16384) (8192) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX2 (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,12⟩ 4)) (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,16⟩ 3)))
private theorem c_19 : checkTwoVarTree false (98304) (999424) (32768) (16384) (-933888) (-434176) (16384) (8192) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨172,16⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨188,0⟩ ⟨1,1⟩ 4)) (.leaf ⟨0,0⟩ ⟨182,40⟩ ⟨1,1⟩ 5)) (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,14⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,8⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨168,48⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨200,32⟩ ⟨1,1⟩ 3))))
private theorem c_20 : checkTwoVarTree false (98304) (1032192) (32768) (16384) (-933888) (-434176) (16384) (8192) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitY2 t_19 t_20
private theorem c_21 : checkTwoVarTree false (98304) (1015808) (32768) (32768) (-933888) (-434176) (16384) (8192) t_21 = true := combine_splitY2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .splitY3 t_18 t_21
private theorem c_22 : checkTwoVarTree false (98304) (1015808) (32768) (32768) (-933888) (-442368) (16384) (16384) t_22 = true := combine_splitY3 (by decide) c_18 c_21
private def t_23 : TwoVarTree := .splitX3 t_17 t_22
private theorem c_23 : checkTwoVarTree false (98304) (1015808) (32768) (32768) (-950272) (-442368) (32768) (16384) t_23 = true := combine_splitX3 (by decide) c_17 c_22
private def t_24 : TwoVarTree := .splitX2 t_16 t_23
private theorem c_24 : checkTwoVarTree false (65536) (1015808) (65536) (32768) (-950272) (-442368) (32768) (16384) t_24 = true := combine_splitX2 (by decide) c_16 c_23
private def t_25 : TwoVarTree := .splitY2 t_11 t_24
private theorem c_25 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-950272) (-442368) (32768) (16384) t_25 = true := combine_splitY2 (by decide) c_11 c_24
private def t_26 : TwoVarTree := .skip
private theorem c_26 : checkTwoVarTree false (65536) (950272) (65536) (32768) (-950272) (-409600) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,1⟩ ⟨122,-16⟩ 3)) (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,1⟩ ⟨120,-12⟩ 3)))) (.splitY2 .skip (.splitX2 (.splitY2 (.leaf ⟨0,2⟩ ⟨186,50⟩ ⟨1,1⟩ 8) (.splitX2 (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨116,-16⟩ ⟨1,0⟩ 4))) (.splitY2 (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨126,-4⟩ 5)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,1⟩ ⟨126,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨124,-4⟩ 5))))))
private theorem c_27 : checkTwoVarTree false (32768) (1015808) (32768) (32768) (-966656) (-409600) (16384) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,1⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,1⟩ 4))) (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨124,-12⟩ 4)))
private theorem c_28 : checkTwoVarTree false (32768) (999424) (32768) (16384) (-933888) (-417792) (16384) (8192) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2)) (.splitX2 (.leaf ⟨0,2⟩ ⟨176,50⟩ ⟨1,1⟩ 4) (.leaf ⟨0,2⟩ ⟨178,50⟩ ⟨1,1⟩ 5))) (.splitY2 (.splitX2 (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,20⟩ 4)) (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,20⟩ 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨202,40⟩ ⟨1,1⟩ 7) (.leaf ⟨0,0⟩ ⟨160,32⟩ ⟨1,1⟩ 4))))
private theorem c_29 : checkTwoVarTree false (32768) (999424) (32768) (16384) (-933888) (-401408) (16384) (8192) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY3 t_28 t_29
private theorem c_30 : checkTwoVarTree false (32768) (999424) (32768) (16384) (-933888) (-409600) (16384) (16384) t_30 = true := combine_splitY3 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨196,64⟩ ⟨1,1⟩ 3) (.leaf ⟨0,2⟩ ⟨190,62⟩ ⟨1,1⟩ 4)) (.leaf ⟨0,0⟩ ⟨118,-20⟩ ⟨1,0⟩ 6)) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨196,56⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨184,40⟩ ⟨1,1⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨130,-42⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨84,-12⟩ ⟨1,0⟩ 6))))
private theorem c_31 : checkTwoVarTree false (32768) (1032192) (32768) (16384) (-933888) (-409600) (16384) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitY2 t_30 t_31
private theorem c_32 : checkTwoVarTree false (32768) (1015808) (32768) (32768) (-933888) (-409600) (16384) (16384) t_32 = true := combine_splitY2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .splitX3 t_27 t_32
private theorem c_33 : checkTwoVarTree false (32768) (1015808) (32768) (32768) (-950272) (-409600) (32768) (16384) t_33 = true := combine_splitX3 (by decide) c_27 c_32
private def t_34 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨-1,0⟩ ⟨0,1⟩ ⟨126,-10⟩ 5) (.leaf ⟨-1,0⟩ ⟨0,1⟩ ⟨124,12⟩ 5))) (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,1⟩ ⟨124,-2⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨124,-4⟩ 5)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,1⟩ ⟨126,-8⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨124,-6⟩ 4)))))
private theorem c_34 : checkTwoVarTree false (98304) (1015808) (32768) (32768) (-966656) (-409600) (16384) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY3 (.splitX2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,-12⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨124,-16⟩ 4)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,-16⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨124,-16⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨120,8⟩ 5) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,18⟩ 5)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨120,4⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,16⟩ 4))))
private theorem c_35 : checkTwoVarTree false (98304) (999424) (32768) (16384) (-933888) (-409600) (16384) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨186,30⟩ ⟨1,1⟩ 3) (.leaf ⟨0,0⟩ ⟨180,32⟩ ⟨1,1⟩ 4)) (.leaf ⟨0,0⟩ ⟨202,56⟩ ⟨1,1⟩ 4)) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨182,32⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨168,32⟩ ⟨1,1⟩ 5)) (.leaf ⟨0,0⟩ ⟨198,56⟩ ⟨1,1⟩ 5)))
private theorem c_36 : checkTwoVarTree false (98304) (1032192) (32768) (16384) (-933888) (-409600) (16384) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitY2 t_35 t_36
private theorem c_37 : checkTwoVarTree false (98304) (1015808) (32768) (32768) (-933888) (-409600) (16384) (16384) t_37 = true := combine_splitY2 (by decide) c_35 c_36
private def t_38 : TwoVarTree := .splitX3 t_34 t_37
private theorem c_38 : checkTwoVarTree false (98304) (1015808) (32768) (32768) (-950272) (-409600) (32768) (16384) t_38 = true := combine_splitX3 (by decide) c_34 c_37
private def t_39 : TwoVarTree := .splitX2 t_33 t_38
private theorem c_39 : checkTwoVarTree false (65536) (1015808) (65536) (32768) (-950272) (-409600) (32768) (16384) t_39 = true := combine_splitX2 (by decide) c_33 c_38
private def t_40 : TwoVarTree := .splitY2 t_26 t_39
private theorem c_40 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-950272) (-409600) (32768) (16384) t_40 = true := combine_splitY2 (by decide) c_26 c_39
private def t_41 : TwoVarTree := .splitY3 t_25 t_40
private theorem c_41 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-950272) (-425984) (32768) (32768) t_41 = true := combine_splitY3 (by decide) c_25 c_40
private def t_42 : TwoVarTree := .splitX3 t_10 t_41
private theorem c_42 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-983040) (-425984) (65536) (32768) t_42 = true := combine_splitX3 (by decide) c_10 c_41
private def t_43 : TwoVarTree := .skip
private theorem c_43 : checkTwoVarTree false (196608) (983040) (65536) (65536) (-1015808) (-425984) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitX2 .skip (.splitX3 .skip (.leafQ3 4)))
private theorem c_44 : checkTwoVarTree false (196608) (950272) (65536) (32768) (-950272) (-442368) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,1⟩ ⟨168,46⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,1⟩ ⟨160,8⟩ 6)) (.splitY3 (.splitY2 (.leafQ3 4) (.leafQ3 5)) (.splitY2 (.leafQ3 6) (.splitX2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,12⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,8⟩ 3)) (.leafQ3 4)))))
private theorem c_45 : checkTwoVarTree false (163840) (1015808) (32768) (32768) (-950272) (-442368) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.splitY3 (.leafQ3 4) (.leafQ3 5)))
private theorem c_46 : checkTwoVarTree false (229376) (1015808) (32768) (32768) (-950272) (-442368) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX2 t_45 t_46
private theorem c_47 : checkTwoVarTree false (196608) (1015808) (65536) (32768) (-950272) (-442368) (32768) (16384) t_47 = true := combine_splitX2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .splitY2 t_44 t_47
private theorem c_48 : checkTwoVarTree false (196608) (983040) (65536) (65536) (-950272) (-442368) (32768) (16384) t_48 = true := combine_splitY2 (by decide) c_44 c_47
private def t_49 : TwoVarTree := (.splitX2 (.splitX3 .skip (.splitY3 .skip (.splitY2 .skip (.splitX2 .skip (.leafQ3 4))))) (.splitX3 .skip (.splitY3 (.leafQ3 4) (.leafQ3 5))))
private theorem c_49 : checkTwoVarTree false (196608) (950272) (65536) (32768) (-950272) (-409600) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY3 (.splitY2 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitY2 (.splitX2 (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨126,-6⟩ 4)) (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨126,-8⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,1⟩ ⟨128,4⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨124,-8⟩ 4)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,1⟩ ⟨128,16⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨124,-8⟩ 4)))))
private theorem c_50 : checkTwoVarTree false (163840) (1015808) (32768) (32768) (-966656) (-409600) (16384) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,-16⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨124,-12⟩ 3)) (.leafQ3 4)) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨176,16⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨192,0⟩ ⟨1,1⟩ 4)) (.leaf ⟨0,0⟩ ⟨186,40⟩ ⟨1,1⟩ 4)) (.splitY2 (.leafQ3 5) (.leaf ⟨0,0⟩ ⟨192,32⟩ ⟨1,1⟩ 4))))
private theorem c_51 : checkTwoVarTree false (163840) (1015808) (32768) (32768) (-933888) (-417792) (16384) (8192) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨120,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,16⟩ 4)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨120,-8⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,14⟩ 4)))
private theorem c_52 : checkTwoVarTree false (163840) (999424) (32768) (16384) (-933888) (-401408) (16384) (8192) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨172,32⟩ ⟨1,1⟩ 7) (.leaf ⟨0,0⟩ ⟨208,54⟩ ⟨1,1⟩ 4)) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨168,32⟩ ⟨1,1⟩ 3) (.leaf ⟨0,0⟩ ⟨176,32⟩ ⟨1,1⟩ 4)) (.leaf ⟨0,0⟩ ⟨198,48⟩ ⟨1,1⟩ 3)))
private theorem c_53 : checkTwoVarTree false (163840) (1032192) (32768) (16384) (-933888) (-401408) (16384) (8192) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitY2 t_52 t_53
private theorem c_54 : checkTwoVarTree false (163840) (1015808) (32768) (32768) (-933888) (-401408) (16384) (8192) t_54 = true := combine_splitY2 (by decide) c_52 c_53
private def t_55 : TwoVarTree := .splitY3 t_51 t_54
private theorem c_55 : checkTwoVarTree false (163840) (1015808) (32768) (32768) (-933888) (-409600) (16384) (16384) t_55 = true := combine_splitY3 (by decide) c_51 c_54
private def t_56 : TwoVarTree := .splitX3 t_50 t_55
private theorem c_56 : checkTwoVarTree false (163840) (1015808) (32768) (32768) (-950272) (-409600) (32768) (16384) t_56 = true := combine_splitX3 (by decide) c_50 c_55
private def t_57 : TwoVarTree := (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.splitY2 (.splitX2 (.leafQ3 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 7)) (.splitX2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,1⟩ ⟨136,-12⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨120,10⟩ 3)) (.leafQ3 5))))
private theorem c_57 : checkTwoVarTree false (229376) (1015808) (32768) (32768) (-966656) (-409600) (16384) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 4) (.leafQ3 4))) (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 4)) (.splitX2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,16⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,4⟩ 3)) (.leafQ3 5))))
private theorem c_58 : checkTwoVarTree false (229376) (1015808) (32768) (32768) (-933888) (-409600) (16384) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX3 t_57 t_58
private theorem c_59 : checkTwoVarTree false (229376) (1015808) (32768) (32768) (-950272) (-409600) (32768) (16384) t_59 = true := combine_splitX3 (by decide) c_57 c_58
private def t_60 : TwoVarTree := .splitX2 t_56 t_59
private theorem c_60 : checkTwoVarTree false (196608) (1015808) (65536) (32768) (-950272) (-409600) (32768) (16384) t_60 = true := combine_splitX2 (by decide) c_56 c_59
private def t_61 : TwoVarTree := .splitY2 t_49 t_60
private theorem c_61 : checkTwoVarTree false (196608) (983040) (65536) (65536) (-950272) (-409600) (32768) (16384) t_61 = true := combine_splitY2 (by decide) c_49 c_60
private def t_62 : TwoVarTree := .splitY3 t_48 t_61
private theorem c_62 : checkTwoVarTree false (196608) (983040) (65536) (65536) (-950272) (-425984) (32768) (32768) t_62 = true := combine_splitY3 (by decide) c_48 c_61
private def t_63 : TwoVarTree := .splitX3 t_43 t_62
private theorem c_63 : checkTwoVarTree false (196608) (983040) (65536) (65536) (-983040) (-425984) (65536) (32768) t_63 = true := combine_splitX3 (by decide) c_43 c_62
private def t_64 : TwoVarTree := .splitX2 t_42 t_63
private theorem c_64 : checkTwoVarTree false (131072) (983040) (131072) (65536) (-983040) (-425984) (65536) (32768) t_64 = true := combine_splitX2 (by decide) c_42 c_63
private def t_65 : TwoVarTree := .splitY2 t_9 t_64
private theorem c_65 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-983040) (-425984) (65536) (32768) t_65 = true := combine_splitY2 (by decide) c_9 c_64
private def t_66 : TwoVarTree := .splitY3 t_8 t_65
private theorem c_66 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-983040) (-458752) (65536) (65536) t_66 = true := combine_splitY3 (by decide) c_8 c_65
private def t_67 : TwoVarTree := (.splitX2 (.splitX3 .skip (.leaf ⟨174,-16⟩ ⟨0,0⟩ ⟨0,-1⟩ 2)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)))
private theorem c_67 : checkTwoVarTree false (131072) (851968) (131072) (65536) (-851968) (-491520) (65536) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitX2 (.splitX3 .skip (.leaf ⟨134,60⟩ ⟨0,-2⟩ ⟨0,-1⟩ 2)) (.splitX3 .skip (.leafQ3 4)))
private theorem c_68 : checkTwoVarTree false (65536) (950272) (65536) (32768) (-884736) (-507904) (32768) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 6) (.splitY2 (.leafQ3 5) (.splitX2 (.leafQ3 6) (.leafQ3 4)))) (.splitY3 (.leafQ3 5) (.splitY2 (.leafQ3 5) (.splitX2 (.leafQ3 5) (.leafQ3 4)))))
private theorem c_69 : checkTwoVarTree false (32768) (1015808) (32768) (32768) (-884736) (-507904) (32768) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leafQ3 4)) (.splitY3 (.leafQ3 3) (.leafQ3 4)))
private theorem c_70 : checkTwoVarTree false (98304) (1015808) (32768) (32768) (-884736) (-507904) (32768) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitX2 t_69 t_70
private theorem c_71 : checkTwoVarTree false (65536) (1015808) (65536) (32768) (-884736) (-507904) (32768) (16384) t_71 = true := combine_splitX2 (by decide) c_69 c_70
private def t_72 : TwoVarTree := .splitY2 t_68 t_71
private theorem c_72 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-884736) (-507904) (32768) (16384) t_72 = true := combine_splitY2 (by decide) c_68 c_71
private def t_73 : TwoVarTree := (.splitX2 (.splitX3 .skip (.leaf ⟨130,38⟩ ⟨0,-4⟩ ⟨0,-1⟩ 2)) (.splitX3 .skip (.leaf ⟨120,12⟩ ⟨0,-4⟩ ⟨0,-1⟩ 3)))
private theorem c_73 : checkTwoVarTree false (65536) (950272) (65536) (32768) (-884736) (-475136) (32768) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitY3 (.splitX2 (.leafQ3 8) (.leafQ3 4)) (.splitX2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨136,22⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,24⟩ 3)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨136,20⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,24⟩ 3))))
private theorem c_74 : checkTwoVarTree false (32768) (999424) (32768) (16384) (-901120) (-475136) (16384) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨192,32⟩ ⟨1,1⟩ 3) (.leaf ⟨0,0⟩ ⟨192,32⟩ ⟨1,1⟩ 4))) (.splitY3 (.leafQ3 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 2)))
private theorem c_75 : checkTwoVarTree false (32768) (999424) (32768) (16384) (-868352) (-475136) (16384) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitX3 t_74 t_75
private theorem c_76 : checkTwoVarTree false (32768) (999424) (32768) (16384) (-884736) (-475136) (32768) (16384) t_76 = true := combine_splitX3 (by decide) c_74 c_75
private def t_77 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨178,32⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨180,32⟩ ⟨1,1⟩ 5)) (.leaf ⟨0,0⟩ ⟨192,64⟩ ⟨1,1⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨190,56⟩ ⟨1,1⟩ 5) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,2⟩ ⟨126,-34⟩ ⟨1,0⟩ 2))))
private theorem c_77 : checkTwoVarTree false (16384) (1032192) (16384) (16384) (-884736) (-475136) (32768) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨184,16⟩ ⟨1,1⟩ 5) (.leaf ⟨0,0⟩ ⟨164,16⟩ ⟨1,1⟩ 5)) (.leaf ⟨0,0⟩ ⟨206,44⟩ ⟨1,1⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨192,40⟩ ⟨1,1⟩ 6) (.leaf ⟨0,0⟩ ⟨218,84⟩ ⟨1,1⟩ 3)))
private theorem c_78 : checkTwoVarTree false (49152) (1032192) (16384) (16384) (-884736) (-475136) (32768) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitX2 t_77 t_78
private theorem c_79 : checkTwoVarTree false (32768) (1032192) (32768) (16384) (-884736) (-475136) (32768) (16384) t_79 = true := combine_splitX2 (by decide) c_77 c_78
private def t_80 : TwoVarTree := .splitY2 t_76 t_79
private theorem c_80 : checkTwoVarTree false (32768) (1015808) (32768) (32768) (-884736) (-475136) (32768) (16384) t_80 = true := combine_splitY2 (by decide) c_76 c_79
private def t_81 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 5)) (.splitY3 (.leafQ3 4) (.leafQ3 5)))
private theorem c_81 : checkTwoVarTree false (98304) (999424) (32768) (16384) (-884736) (-475136) (32768) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitY2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 4)) (.leaf ⟨0,0⟩ ⟨188,32⟩ ⟨1,1⟩ 5)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨178,32⟩ ⟨1,1⟩ 3) (.leaf ⟨0,0⟩ ⟨174,32⟩ ⟨1,1⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,1⟩ 2)))
private theorem c_82 : checkTwoVarTree false (81920) (1032192) (16384) (16384) (-884736) (-475136) (32768) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitY2 (.splitX3 (.leafQ3 4) (.leafQ3 4)) (.splitX3 (.leafQ3 5) (.leafQ3 5)))
private theorem c_83 : checkTwoVarTree false (114688) (1032192) (16384) (16384) (-884736) (-475136) (32768) (16384) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitX2 t_82 t_83
private theorem c_84 : checkTwoVarTree false (98304) (1032192) (32768) (16384) (-884736) (-475136) (32768) (16384) t_84 = true := combine_splitX2 (by decide) c_82 c_83
private def t_85 : TwoVarTree := .splitY2 t_81 t_84
private theorem c_85 : checkTwoVarTree false (98304) (1015808) (32768) (32768) (-884736) (-475136) (32768) (16384) t_85 = true := combine_splitY2 (by decide) c_81 c_84
private def t_86 : TwoVarTree := .splitX2 t_80 t_85
private theorem c_86 : checkTwoVarTree false (65536) (1015808) (65536) (32768) (-884736) (-475136) (32768) (16384) t_86 = true := combine_splitX2 (by decide) c_80 c_85
private def t_87 : TwoVarTree := .splitY2 t_73 t_86
private theorem c_87 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-884736) (-475136) (32768) (16384) t_87 = true := combine_splitY2 (by decide) c_73 c_86
private def t_88 : TwoVarTree := .splitY3 t_72 t_87
private theorem c_88 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-884736) (-491520) (32768) (32768) t_88 = true := combine_splitY3 (by decide) c_72 c_87
private def t_89 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 7)
private theorem c_89 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-819200) (-491520) (32768) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitX3 t_88 t_89
private theorem c_90 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-851968) (-491520) (65536) (32768) t_90 = true := combine_splitX3 (by decide) c_88 c_89
private def t_91 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 .skip (.leafQ3 3)) (.leafQ3 5)) (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_91 : checkTwoVarTree false (196608) (983040) (65536) (65536) (-884736) (-507904) (32768) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 4)) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_92 : checkTwoVarTree false (196608) (950272) (65536) (32768) (-884736) (-475136) (32768) (16384) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 4)) (.splitY3 (.leafQ3 3) (.leafQ3 4))) (.splitX3 (.leafQ3 4) (.leafQ3 4)))
private theorem c_93 : checkTwoVarTree false (196608) (1015808) (65536) (32768) (-884736) (-475136) (32768) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitY2 t_92 t_93
private theorem c_94 : checkTwoVarTree false (196608) (983040) (65536) (65536) (-884736) (-475136) (32768) (16384) t_94 = true := combine_splitY2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .splitY3 t_91 t_94
private theorem c_95 : checkTwoVarTree false (196608) (983040) (65536) (65536) (-884736) (-491520) (32768) (32768) t_95 = true := combine_splitY3 (by decide) c_91 c_94
private def t_96 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨144,-14⟩ ⟨0,0⟩ ⟨0,-1⟩ 2) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_96 : checkTwoVarTree false (196608) (983040) (65536) (65536) (-819200) (-507904) (32768) (16384) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.splitY2 (.leaf ⟨136,4⟩ ⟨-3,-7⟩ ⟨0,-1⟩ 2) (.leaf ⟨128,0⟩ ⟨53,-117⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨27,-116⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨35,-123⟩ ⟨0,0⟩ 2)) (.leaf ⟨26,77⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))
private theorem c_97 : checkTwoVarTree false (196608) (983040) (65536) (65536) (-819200) (-475136) (32768) (16384) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := .splitY3 t_96 t_97
private theorem c_98 : checkTwoVarTree false (196608) (983040) (65536) (65536) (-819200) (-491520) (32768) (32768) t_98 = true := combine_splitY3 (by decide) c_96 c_97
private def t_99 : TwoVarTree := .splitX3 t_95 t_98
private theorem c_99 : checkTwoVarTree false (196608) (983040) (65536) (65536) (-851968) (-491520) (65536) (32768) t_99 = true := combine_splitX3 (by decide) c_95 c_98
private def t_100 : TwoVarTree := .splitX2 t_90 t_99
private theorem c_100 : checkTwoVarTree false (131072) (983040) (131072) (65536) (-851968) (-491520) (65536) (32768) t_100 = true := combine_splitX2 (by decide) c_90 c_99
private def t_101 : TwoVarTree := .splitY2 t_67 t_100
private theorem c_101 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-851968) (-491520) (65536) (32768) t_101 = true := combine_splitY2 (by decide) c_67 c_100
private def t_102 : TwoVarTree := (.splitX2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.leafQ3 3)))) (.leaf ⟨148,36⟩ ⟨0,0⟩ ⟨0,-1⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_102 : checkTwoVarTree false (131072) (851968) (131072) (65536) (-851968) (-425984) (65536) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 .skip (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,8⟩ 4)) (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,14⟩ 4))))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 2)) (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 5)) (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨126,22⟩ 4)) (.leafQ3 4)))) (.leaf ⟨140,36⟩ ⟨0,-8⟩ ⟨0,-1⟩ 3)))
private theorem c_103 : checkTwoVarTree false (65536) (950272) (65536) (32768) (-884736) (-442368) (32768) (16384) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))) (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨120,2⟩ 4)) (.leaf ⟨128,0⟩ ⟨1,-12⟩ ⟨0,0⟩ 4))) (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨1,-12⟩ ⟨0,0⟩ 4))) (.leaf ⟨158,80⟩ ⟨0,-8⟩ ⟨0,-1⟩ 2)))
private theorem c_104 : checkTwoVarTree false (65536) (950272) (65536) (32768) (-884736) (-409600) (32768) (16384) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitY3 t_103 t_104
private theorem c_105 : checkTwoVarTree false (65536) (950272) (65536) (32768) (-884736) (-425984) (32768) (32768) t_105 = true := combine_splitY3 (by decide) c_103 c_104
private def t_106 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,20⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨164,32⟩ ⟨1,1⟩ 6) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,1⟩ 3))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))
private theorem c_106 : checkTwoVarTree false (16384) (991232) (16384) (8192) (-884736) (-425984) (32768) (32768) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨188,32⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨188,32⟩ ⟨1,1⟩ 5)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨204,64⟩ ⟨1,1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,64⟩ ⟨1,1⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 6)))
private theorem c_107 : checkTwoVarTree false (16384) (1007616) (16384) (8192) (-884736) (-425984) (32768) (32768) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := .splitY2 t_106 t_107
private theorem c_108 : checkTwoVarTree false (16384) (999424) (16384) (16384) (-884736) (-425984) (32768) (32768) t_108 = true := combine_splitY2 (by decide) c_106 c_107
private def t_109 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,16⟩ 3)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,6⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,8⟩ 4))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 1)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨176,32⟩ ⟨1,1⟩ 5) (.leaf ⟨0,0⟩ ⟨156,32⟩ ⟨1,1⟩ 7)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 1)))
private theorem c_109 : checkTwoVarTree false (49152) (991232) (16384) (8192) (-884736) (-425984) (32768) (32768) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨162,32⟩ ⟨1,1⟩ 6) (.leaf ⟨0,0⟩ ⟨174,16⟩ ⟨1,1⟩ 5)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨210,60⟩ ⟨1,1⟩ 3) (.leaf ⟨0,0⟩ ⟨192,48⟩ ⟨1,1⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 1)))
private theorem c_110 : checkTwoVarTree false (49152) (1007616) (16384) (8192) (-884736) (-425984) (32768) (32768) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := .splitY2 t_109 t_110
private theorem c_111 : checkTwoVarTree false (49152) (999424) (16384) (16384) (-884736) (-425984) (32768) (32768) t_111 = true := combine_splitY2 (by decide) c_109 c_110
private def t_112 : TwoVarTree := .splitX2 t_108 t_111
private theorem c_112 : checkTwoVarTree false (32768) (999424) (32768) (16384) (-884736) (-425984) (32768) (32768) t_112 = true := combine_splitX2 (by decide) c_108 c_111
private def t_113 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨188,64⟩ ⟨1,1⟩ 5) (.splitX2 (.leaf ⟨4,12⟩ ⟨130,0⟩ ⟨1,0⟩ 6) (.leaf ⟨0,2⟩ ⟨122,-22⟩ ⟨1,0⟩ 2))) (.splitX3 (.leaf ⟨0,0⟩ ⟨138,-32⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨116,-16⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4)))
private theorem c_113 : checkTwoVarTree false (16384) (1032192) (16384) (16384) (-884736) (-425984) (32768) (32768) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨192,48⟩ ⟨1,1⟩ 6) (.splitX2 (.leaf ⟨0,2⟩ ⟨148,-52⟩ ⟨1,0⟩ 2) (.leaf ⟨1,6⟩ ⟨64,0⟩ ⟨0,0⟩ 6))) (.splitX3 (.leaf ⟨0,0⟩ ⟨144,-52⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨218,80⟩ ⟨1,1⟩ 4) (.leaf ⟨0,2⟩ ⟨148,-26⟩ ⟨1,0⟩ 4)))
private theorem c_114 : checkTwoVarTree false (49152) (1032192) (16384) (16384) (-884736) (-425984) (32768) (32768) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := .splitX2 t_113 t_114
private theorem c_115 : checkTwoVarTree false (32768) (1032192) (32768) (16384) (-884736) (-425984) (32768) (32768) t_115 = true := combine_splitX2 (by decide) c_113 c_114
private def t_116 : TwoVarTree := .splitY2 t_112 t_115
private theorem c_116 : checkTwoVarTree false (32768) (1015808) (32768) (32768) (-884736) (-425984) (32768) (32768) t_116 = true := combine_splitY2 (by decide) c_112 c_115
private def t_117 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.leafQ3 4) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,12⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨124,20⟩ 4))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 1)) (.leaf ⟨32,0⟩ ⟨0,-3⟩ ⟨0,0⟩ 4))
private theorem c_117 : checkTwoVarTree false (81920) (991232) (16384) (8192) (-884736) (-425984) (32768) (32768) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.leafQ3 6) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,6⟩ 4) (.leaf ⟨0,0⟩ ⟨194,32⟩ ⟨1,1⟩ 4))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 1)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨174,48⟩ ⟨1,1⟩ 3) (.leaf ⟨0,0⟩ ⟨170,48⟩ ⟨1,1⟩ 4)) (.leaf ⟨32,0⟩ ⟨1,-3⟩ ⟨0,0⟩ 2)))
private theorem c_118 : checkTwoVarTree false (81920) (1007616) (16384) (8192) (-884736) (-425984) (32768) (32768) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := .splitY2 t_117 t_118
private theorem c_119 : checkTwoVarTree false (81920) (999424) (16384) (16384) (-884736) (-425984) (32768) (32768) t_119 = true := combine_splitY2 (by decide) c_117 c_118
private def t_120 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 4)) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 1) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 1))) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,1⟩ 4)) (.leaf ⟨128,0⟩ ⟨-2,-13⟩ ⟨0,0⟩ 2)))
private theorem c_120 : checkTwoVarTree false (114688) (991232) (16384) (8192) (-884736) (-425984) (32768) (32768) t_120 = true := by decide +kernel
private def t_121 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 7)) (.splitY3 (.leafQ3 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 1))) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨176,48⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨196,32⟩ ⟨1,1⟩ 4)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 1)))
private theorem c_121 : checkTwoVarTree false (114688) (1007616) (16384) (8192) (-884736) (-425984) (32768) (32768) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := .splitY2 t_120 t_121
private theorem c_122 : checkTwoVarTree false (114688) (999424) (16384) (16384) (-884736) (-425984) (32768) (32768) t_122 = true := combine_splitY2 (by decide) c_120 c_121
private def t_123 : TwoVarTree := .splitX2 t_119 t_122
private theorem c_123 : checkTwoVarTree false (98304) (999424) (32768) (16384) (-884736) (-425984) (32768) (32768) t_123 = true := combine_splitX2 (by decide) c_119 c_122
private def t_124 : TwoVarTree := (.splitY2 (.leaf ⟨-1,2⟩ ⟨218,42⟩ ⟨0,1⟩ 4) (.leaf ⟨0,0⟩ ⟨204,72⟩ ⟨1,1⟩ 8))
private theorem c_124 : checkTwoVarTree false (81920) (1032192) (16384) (16384) (-884736) (-425984) (32768) (32768) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨190,32⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨210,22⟩ ⟨1,1⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,1⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨206,64⟩ ⟨1,1⟩ 4) (.leaf ⟨29,71⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨186,64⟩ ⟨1,1⟩ 4) (.leaf ⟨17,44⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨17,42⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_125 : checkTwoVarTree false (114688) (1032192) (16384) (16384) (-884736) (-425984) (32768) (32768) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := .splitX2 t_124 t_125
private theorem c_126 : checkTwoVarTree false (98304) (1032192) (32768) (16384) (-884736) (-425984) (32768) (32768) t_126 = true := combine_splitX2 (by decide) c_124 c_125
private def t_127 : TwoVarTree := .splitY2 t_123 t_126
private theorem c_127 : checkTwoVarTree false (98304) (1015808) (32768) (32768) (-884736) (-425984) (32768) (32768) t_127 = true := combine_splitY2 (by decide) c_123 c_126
private def t_128 : TwoVarTree := .splitX2 t_116 t_127
private theorem c_128 : checkTwoVarTree false (65536) (1015808) (65536) (32768) (-884736) (-425984) (32768) (32768) t_128 = true := combine_splitX2 (by decide) c_116 c_127
private def t_129 : TwoVarTree := .splitY2 t_105 t_128
private theorem c_129 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-884736) (-425984) (32768) (32768) t_129 = true := combine_splitY2 (by decide) c_105 c_128
private def t_130 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_130 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-819200) (-425984) (32768) (32768) t_130 = true := by decide +kernel
private def t_131 : TwoVarTree := .splitX3 t_129 t_130
private theorem c_131 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-851968) (-425984) (65536) (32768) t_131 = true := combine_splitX3 (by decide) c_129 c_130
private def t_132 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 4)) (.leaf ⟨152,46⟩ ⟨-1,-11⟩ ⟨0,-1⟩ 6)) (.splitX3 (.leafQ3 4) (.leafQ3 4)))
private theorem c_132 : checkTwoVarTree false (196608) (950272) (65536) (32768) (-884736) (-442368) (32768) (16384) t_132 = true := by decide +kernel
private def t_133 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 6)) (.splitY3 (.leafQ3 4) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 2) (.leaf ⟨51,117⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))
private theorem c_133 : checkTwoVarTree false (163840) (999424) (32768) (16384) (-884736) (-442368) (32768) (16384) t_133 = true := by decide +kernel
private def t_134 : TwoVarTree := (.splitY2 (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨184,10⟩ ⟨1,1⟩ 5) (.leaf ⟨0,0⟩ ⟨180,32⟩ ⟨1,1⟩ 4)) (.splitY3 (.leafQ3 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨11,36⟩ ⟨64,0⟩ ⟨0,0⟩ 3)))) (.leaf ⟨0,0⟩ ⟨210,40⟩ ⟨1,1⟩ 5))
private theorem c_134 : checkTwoVarTree false (147456) (1032192) (16384) (16384) (-884736) (-442368) (32768) (16384) t_134 = true := by decide +kernel
private def t_135 : TwoVarTree := (.splitY2 (.splitX3 (.leafQ3 5) (.leaf ⟨28,69⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨17,41⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨9,22⟩ ⟨64,0⟩ ⟨0,0⟩ 2)))
private theorem c_135 : checkTwoVarTree false (180224) (1032192) (16384) (16384) (-884736) (-442368) (32768) (16384) t_135 = true := by decide +kernel
private def t_136 : TwoVarTree := .splitX2 t_134 t_135
private theorem c_136 : checkTwoVarTree false (163840) (1032192) (32768) (16384) (-884736) (-442368) (32768) (16384) t_136 = true := combine_splitX2 (by decide) c_134 c_135
private def t_137 : TwoVarTree := .splitY2 t_133 t_136
private theorem c_137 : checkTwoVarTree false (163840) (1015808) (32768) (32768) (-884736) (-442368) (32768) (16384) t_137 = true := combine_splitY2 (by decide) c_133 c_136
private def t_138 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 5)) (.splitY2 (.leafQ3 4) (.leaf ⟨128,0⟩ ⟨28,-125⟩ ⟨0,0⟩ 3)))
private theorem c_138 : checkTwoVarTree false (229376) (1015808) (32768) (32768) (-884736) (-442368) (32768) (16384) t_138 = true := by decide +kernel
private def t_139 : TwoVarTree := .splitX2 t_137 t_138
private theorem c_139 : checkTwoVarTree false (196608) (1015808) (65536) (32768) (-884736) (-442368) (32768) (16384) t_139 = true := combine_splitX2 (by decide) c_137 c_138
private def t_140 : TwoVarTree := .splitY2 t_132 t_139
private theorem c_140 : checkTwoVarTree false (196608) (983040) (65536) (65536) (-884736) (-442368) (32768) (16384) t_140 = true := combine_splitY2 (by decide) c_132 c_139
private def t_141 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 7)) (.splitY2 (.splitX2 .skip (.leafQ3 3)) (.splitX2 (.leaf ⟨128,0⟩ ⟨3,-25⟩ ⟨0,0⟩ 3) (.leafQ3 4)))) (.leaf ⟨122,12⟩ ⟨-1,-10⟩ ⟨0,-1⟩ 2)) (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 5)) (.leaf ⟨154,30⟩ ⟨0,-14⟩ ⟨0,-1⟩ 2)))
private theorem c_141 : checkTwoVarTree false (196608) (950272) (65536) (32768) (-884736) (-409600) (32768) (16384) t_141 = true := by decide +kernel
private def t_142 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 5) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,6⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,-16⟩ 4))) (.leaf ⟨128,0⟩ ⟨-1,-13⟩ ⟨0,0⟩ 2))
private theorem c_142 : checkTwoVarTree false (147456) (991232) (16384) (8192) (-884736) (-409600) (32768) (16384) t_142 = true := by decide +kernel
private def t_143 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨120,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨120,-12⟩ 4)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,-8⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨110,-14⟩ 4))) (.leaf ⟨128,0⟩ ⟨51,-117⟩ ⟨0,0⟩ 2))
private theorem c_143 : checkTwoVarTree false (147456) (1007616) (16384) (8192) (-884736) (-409600) (32768) (16384) t_143 = true := by decide +kernel
private def t_144 : TwoVarTree := .splitY2 t_142 t_143
private theorem c_144 : checkTwoVarTree false (147456) (999424) (16384) (16384) (-884736) (-409600) (32768) (16384) t_144 = true := combine_splitY2 (by decide) c_142 c_143
private def t_145 : TwoVarTree := (.splitY2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 5)) (.leaf ⟨52,117⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨19,48⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨0,0⟩ ⟨162,32⟩ ⟨1,1⟩ 5) (.leaf ⟨0,0⟩ ⟨192,32⟩ ⟨1,1⟩ 3))) (.leaf ⟨44,103⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_145 : checkTwoVarTree false (180224) (999424) (16384) (16384) (-884736) (-409600) (32768) (16384) t_145 = true := by decide +kernel
private def t_146 : TwoVarTree := .splitX2 t_144 t_145
private theorem c_146 : checkTwoVarTree false (163840) (999424) (32768) (16384) (-884736) (-409600) (32768) (16384) t_146 = true := combine_splitX2 (by decide) c_144 c_145
private def t_147 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨208,48⟩ ⟨1,1⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨6,25⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨13,44⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,17⟩ ⟨170,-30⟩ ⟨1,0⟩ 7))) (.splitY2 (.leaf ⟨0,0⟩ ⟨192,48⟩ ⟨1,1⟩ 7) (.leaf ⟨17,43⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_147 : checkTwoVarTree false (163840) (1032192) (32768) (16384) (-884736) (-409600) (32768) (16384) t_147 = true := by decide +kernel
private def t_148 : TwoVarTree := .splitY2 t_146 t_147
private theorem c_148 : checkTwoVarTree false (163840) (1015808) (32768) (32768) (-884736) (-409600) (32768) (16384) t_148 = true := combine_splitY2 (by decide) c_146 c_147
private def t_149 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨15,62⟩ ⟨64,0⟩ ⟨0,0⟩ 8) (.leaf ⟨32,0⟩ ⟨8,-31⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨9,37⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨64,0⟩ ⟨15,-62⟩ ⟨0,0⟩ 2)))
private theorem c_149 : checkTwoVarTree false (229376) (1015808) (32768) (32768) (-884736) (-409600) (32768) (16384) t_149 = true := by decide +kernel
private def t_150 : TwoVarTree := .splitX2 t_148 t_149
private theorem c_150 : checkTwoVarTree false (196608) (1015808) (65536) (32768) (-884736) (-409600) (32768) (16384) t_150 = true := combine_splitX2 (by decide) c_148 c_149
private def t_151 : TwoVarTree := .splitY2 t_141 t_150
private theorem c_151 : checkTwoVarTree false (196608) (983040) (65536) (65536) (-884736) (-409600) (32768) (16384) t_151 = true := combine_splitY2 (by decide) c_141 c_150
private def t_152 : TwoVarTree := .splitY3 t_140 t_151
private theorem c_152 : checkTwoVarTree false (196608) (983040) (65536) (65536) (-884736) (-425984) (32768) (32768) t_152 = true := combine_splitY3 (by decide) c_140 c_151
private def t_153 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_153 : checkTwoVarTree false (196608) (983040) (65536) (65536) (-819200) (-425984) (32768) (32768) t_153 = true := by decide +kernel
private def t_154 : TwoVarTree := .splitX3 t_152 t_153
private theorem c_154 : checkTwoVarTree false (196608) (983040) (65536) (65536) (-851968) (-425984) (65536) (32768) t_154 = true := combine_splitX3 (by decide) c_152 c_153
private def t_155 : TwoVarTree := .splitX2 t_131 t_154
private theorem c_155 : checkTwoVarTree false (131072) (983040) (131072) (65536) (-851968) (-425984) (65536) (32768) t_155 = true := combine_splitX2 (by decide) c_131 c_154
private def t_156 : TwoVarTree := .splitY2 t_102 t_155
private theorem c_156 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-851968) (-425984) (65536) (32768) t_156 = true := combine_splitY2 (by decide) c_102 c_155
private def t_157 : TwoVarTree := .splitY3 t_101 t_156
private theorem c_157 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-851968) (-458752) (65536) (65536) t_157 = true := combine_splitY3 (by decide) c_101 c_156
private def t_158 : TwoVarTree := .splitX3 t_66 t_157
private theorem c_158 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-917504) (-458752) (131072) (65536) t_158 = true := combine_splitX3 (by decide) c_66 c_157

def s2_tree_85 : TwoVarTree := t_158
theorem s2_cert_85 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-917504) (-458752) (131072) (65536) s2_tree_85 = true := c_158

end DualSmale
