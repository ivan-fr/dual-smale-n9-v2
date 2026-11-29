import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leaf ⟨142,-46⟩ ⟨0,0⟩ ⟨-1,0⟩ 6)) (.splitX3 .skip (.splitY3 (.leaf ⟨158,-10⟩ ⟨0,0⟩ ⟨-1,0⟩ 6) (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 4)) (.splitX3 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6)) (.splitY2 .skip (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 6) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,1⟩ ⟨142,28⟩ 2) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨142,18⟩ 4))))))))))))
private theorem c_0 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (-983040) (-491520) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree false (-131072) (851968) (131072) (65536) (-983040) (-425984) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 .skip (.splitY2 (.leaf ⟨156,-16⟩ ⟨0,0⟩ ⟨-1,0⟩ 4) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 4) (.splitY2 (.leaf ⟨146,-14⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨178,22⟩ ⟨1,0⟩ 5) (.leaf ⟨1,2⟩ ⟨206,52⟩ ⟨1,0⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨164,-18⟩ ⟨1,0⟩ 4) (.leaf ⟨1,0⟩ ⟨180,-16⟩ ⟨1,0⟩ 4)) (.leaf ⟨1,2⟩ ⟨178,24⟩ ⟨1,0⟩ 5)))))))
private theorem c_2 : checkTwoVarTree false (-196608) (983040) (65536) (65536) (-983040) (-425984) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .skip
private theorem c_3 : checkTwoVarTree false (-65536) (983040) (65536) (65536) (-1015808) (-425984) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .skip
private theorem c_4 : checkTwoVarTree false (-65536) (950272) (65536) (32768) (-950272) (-442368) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY2 (.leaf ⟨156,28⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 4) (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨152,-82⟩ ⟨1,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 6))) (.leaf ⟨1,1⟩ ⟨154,-32⟩ ⟨1,0⟩ 4))))
private theorem c_5 : checkTwoVarTree false (-98304) (1015808) (32768) (32768) (-950272) (-442368) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 4)
private theorem c_6 : checkTwoVarTree false (-32768) (1015808) (32768) (32768) (-966656) (-442368) (16384) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨-1,0⟩ ⟨128,8⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨136,-36⟩ 6)) (.splitX2 (.leaf ⟨0,0⟩ ⟨138,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨150,-24⟩ ⟨1,0⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨206,72⟩ ⟨1,1⟩ 5) (.leaf ⟨0,2⟩ ⟨174,44⟩ ⟨1,1⟩ 4)) (.leaf ⟨0,0⟩ ⟨108,-26⟩ ⟨1,0⟩ 6))))
private theorem c_7 : checkTwoVarTree false (-32768) (1015808) (32768) (32768) (-933888) (-450560) (16384) (8192) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,-10⟩ 5))) (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,2⟩ 5)))
private theorem c_8 : checkTwoVarTree false (-32768) (999424) (32768) (16384) (-933888) (-434176) (16384) (8192) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨134,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨156,-16⟩ ⟨1,0⟩ 4)) (.splitY2 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨80,-2⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨76,0⟩ ⟨1,0⟩ 5))) (.splitX2 (.leaf ⟨1,1⟩ ⟨152,-32⟩ ⟨1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨124,-8⟩ ⟨1,0⟩ 3)))
private theorem c_9 : checkTwoVarTree false (-49152) (1032192) (16384) (16384) (-933888) (-434176) (16384) (8192) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨0,4⟩ ⟨182,60⟩ ⟨1,1⟩ 4) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,6⟩ 4) (.leaf ⟨0,0⟩ ⟨76,0⟩ ⟨1,0⟩ 3))) (.leaf ⟨0,2⟩ ⟨182,48⟩ ⟨1,1⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨90,-8⟩ ⟨1,0⟩ 4)))
private theorem c_10 : checkTwoVarTree false (-16384) (1032192) (16384) (16384) (-933888) (-434176) (16384) (8192) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX2 t_9 t_10
private theorem c_11 : checkTwoVarTree false (-32768) (1032192) (32768) (16384) (-933888) (-434176) (16384) (8192) t_11 = true := combine_splitX2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitY2 t_8 t_11
private theorem c_12 : checkTwoVarTree false (-32768) (1015808) (32768) (32768) (-933888) (-434176) (16384) (8192) t_12 = true := combine_splitY2 (by decide) c_8 c_11
private def t_13 : TwoVarTree := .splitY3 t_7 t_12
private theorem c_13 : checkTwoVarTree false (-32768) (1015808) (32768) (32768) (-933888) (-442368) (16384) (16384) t_13 = true := combine_splitY3 (by decide) c_7 c_12
private def t_14 : TwoVarTree := .splitX3 t_6 t_13
private theorem c_14 : checkTwoVarTree false (-32768) (1015808) (32768) (32768) (-950272) (-442368) (32768) (16384) t_14 = true := combine_splitX3 (by decide) c_6 c_13
private def t_15 : TwoVarTree := .splitX2 t_5 t_14
private theorem c_15 : checkTwoVarTree false (-65536) (1015808) (65536) (32768) (-950272) (-442368) (32768) (16384) t_15 = true := combine_splitX2 (by decide) c_5 c_14
private def t_16 : TwoVarTree := .splitY2 t_4 t_15
private theorem c_16 : checkTwoVarTree false (-65536) (983040) (65536) (65536) (-950272) (-442368) (32768) (16384) t_16 = true := combine_splitY2 (by decide) c_4 c_15
private def t_17 : TwoVarTree := .skip
private theorem c_17 : checkTwoVarTree false (-65536) (950272) (65536) (32768) (-950272) (-409600) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY2 (.leaf ⟨144,-10⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨1,0⟩ ⟨148,-4⟩ ⟨1,0⟩ 6) (.leaf ⟨1,0⟩ ⟨160,0⟩ ⟨1,0⟩ 5)) (.leaf ⟨1,0⟩ ⟨196,0⟩ ⟨1,0⟩ 4)) (.splitY2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 4)) (.leaf ⟨1,1⟩ ⟨150,-6⟩ ⟨1,0⟩ 4))))
private theorem c_18 : checkTwoVarTree false (-98304) (1015808) (32768) (32768) (-950272) (-409600) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 5))
private theorem c_19 : checkTwoVarTree false (-32768) (1015808) (32768) (32768) (-966656) (-409600) (16384) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨160,-12⟩ ⟨0,0⟩ ⟨-1,0⟩ 2) (.splitX2 (.leaf ⟨2,4⟩ ⟨206,78⟩ ⟨1,1⟩ 6) (.splitY2 (.leaf ⟨0,0⟩ ⟨188,-48⟩ ⟨0,1⟩ 5) (.leaf ⟨0,4⟩ ⟨214,86⟩ ⟨1,1⟩ 4)))) (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2)) (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 6) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨0,2⟩ ⟨182,56⟩ ⟨1,1⟩ 4)))))
private theorem c_20 : checkTwoVarTree false (-32768) (999424) (32768) (16384) (-933888) (-409600) (16384) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨140,-24⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,0⟩ 5)) (.leaf ⟨1,1⟩ ⟨148,0⟩ ⟨1,0⟩ 5))
private theorem c_21 : checkTwoVarTree false (-49152) (1032192) (16384) (16384) (-933888) (-409600) (16384) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨108,-16⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨82,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨92,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨90,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨104,-16⟩ ⟨1,0⟩ 7)) (.leaf ⟨0,0⟩ ⟨150,-32⟩ ⟨1,0⟩ 4))
private theorem c_22 : checkTwoVarTree false (-16384) (1032192) (16384) (16384) (-933888) (-409600) (16384) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX2 t_21 t_22
private theorem c_23 : checkTwoVarTree false (-32768) (1032192) (32768) (16384) (-933888) (-409600) (16384) (16384) t_23 = true := combine_splitX2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitY2 t_20 t_23
private theorem c_24 : checkTwoVarTree false (-32768) (1015808) (32768) (32768) (-933888) (-409600) (16384) (16384) t_24 = true := combine_splitY2 (by decide) c_20 c_23
private def t_25 : TwoVarTree := .splitX3 t_19 t_24
private theorem c_25 : checkTwoVarTree false (-32768) (1015808) (32768) (32768) (-950272) (-409600) (32768) (16384) t_25 = true := combine_splitX3 (by decide) c_19 c_24
private def t_26 : TwoVarTree := .splitX2 t_18 t_25
private theorem c_26 : checkTwoVarTree false (-65536) (1015808) (65536) (32768) (-950272) (-409600) (32768) (16384) t_26 = true := combine_splitX2 (by decide) c_18 c_25
private def t_27 : TwoVarTree := .splitY2 t_17 t_26
private theorem c_27 : checkTwoVarTree false (-65536) (983040) (65536) (65536) (-950272) (-409600) (32768) (16384) t_27 = true := combine_splitY2 (by decide) c_17 c_26
private def t_28 : TwoVarTree := .splitY3 t_16 t_27
private theorem c_28 : checkTwoVarTree false (-65536) (983040) (65536) (65536) (-950272) (-425984) (32768) (32768) t_28 = true := combine_splitY3 (by decide) c_16 c_27
private def t_29 : TwoVarTree := .splitX3 t_3 t_28
private theorem c_29 : checkTwoVarTree false (-65536) (983040) (65536) (65536) (-983040) (-425984) (65536) (32768) t_29 = true := combine_splitX3 (by decide) c_3 c_28
private def t_30 : TwoVarTree := .splitX2 t_2 t_29
private theorem c_30 : checkTwoVarTree false (-131072) (983040) (131072) (65536) (-983040) (-425984) (65536) (32768) t_30 = true := combine_splitX2 (by decide) c_2 c_29
private def t_31 : TwoVarTree := .splitY2 t_1 t_30
private theorem c_31 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (-983040) (-425984) (65536) (32768) t_31 = true := combine_splitY2 (by decide) c_1 c_30
private def t_32 : TwoVarTree := .splitY3 t_0 t_31
private theorem c_32 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (-983040) (-458752) (65536) (65536) t_32 = true := combine_splitY3 (by decide) c_0 c_31
private def t_33 : TwoVarTree := (.splitX2 (.splitX3 .skip (.leaf ⟨160,0⟩ ⟨0,-1⟩ ⟨0,-1⟩ 2)) (.splitX3 .skip (.leaf ⟨178,-12⟩ ⟨0,0⟩ ⟨0,-1⟩ 2)))
private theorem c_33 : checkTwoVarTree false (-131072) (851968) (131072) (65536) (-851968) (-491520) (65536) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitX3 (.leaf ⟨176,-52⟩ ⟨0,0⟩ ⟨-1,0⟩ 5) (.leaf ⟨104,0⟩ ⟨0,-1⟩ ⟨0,-1⟩ 4))
private theorem c_34 : checkTwoVarTree false (-196608) (983040) (65536) (65536) (-851968) (-491520) (65536) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.leaf ⟨186,-42⟩ ⟨0,0⟩ ⟨-1,0⟩ 4)
private theorem c_35 : checkTwoVarTree false (-65536) (950272) (65536) (32768) (-884736) (-491520) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.leaf ⟨180,-36⟩ ⟨0,0⟩ ⟨-1,0⟩ 2)
private theorem c_36 : checkTwoVarTree false (-114688) (991232) (16384) (8192) (-884736) (-491520) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨170,66⟩ ⟨0,1⟩ 3) (.leaf ⟨1,0⟩ ⟨172,56⟩ ⟨0,1⟩ 3)) (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨144,16⟩ 3) (.leaf ⟨0,0⟩ ⟨74,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨88,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨84,0⟩ ⟨1,0⟩ 4)) (.splitY2 (.leaf ⟨0,2⟩ ⟨206,82⟩ ⟨1,1⟩ 3) (.leaf ⟨0,0⟩ ⟨114,-24⟩ ⟨1,0⟩ 3))))
private theorem c_37 : checkTwoVarTree false (-114688) (1007616) (16384) (8192) (-884736) (-507904) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨144,-8⟩ ⟨1,0⟩ 5))
private theorem c_38 : checkTwoVarTree false (-114688) (1007616) (16384) (8192) (-884736) (-475136) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY3 t_37 t_38
private theorem c_39 : checkTwoVarTree false (-114688) (1007616) (16384) (8192) (-884736) (-491520) (32768) (32768) t_39 = true := combine_splitY3 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitY2 t_36 t_39
private theorem c_40 : checkTwoVarTree false (-114688) (999424) (16384) (16384) (-884736) (-491520) (32768) (32768) t_40 = true := combine_splitY2 (by decide) c_36 c_39
private def t_41 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨144,64⟩ ⟨0,-2⟩ ⟨0,-1⟩ 1)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 2))) (.splitX3 (.splitY3 (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨136,14⟩ 4)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 3)) (.leaf ⟨118,34⟩ ⟨0,-2⟩ ⟨0,-1⟩ 1)))
private theorem c_41 : checkTwoVarTree false (-81920) (991232) (16384) (8192) (-884736) (-491520) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨140,14⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨194,64⟩ ⟨1,1⟩ 3) (.leaf ⟨0,0⟩ ⟨194,56⟩ ⟨1,1⟩ 4))) (.splitX3 (.leaf ⟨2,0⟩ ⟨218,-86⟩ ⟨1,1⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 2)))
private theorem c_42 : checkTwoVarTree false (-81920) (1007616) (16384) (8192) (-884736) (-491520) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitY2 t_41 t_42
private theorem c_43 : checkTwoVarTree false (-81920) (999424) (16384) (16384) (-884736) (-491520) (32768) (32768) t_43 = true := combine_splitY2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .splitX2 t_40 t_43
private theorem c_44 : checkTwoVarTree false (-98304) (999424) (32768) (16384) (-884736) (-491520) (32768) (32768) t_44 = true := combine_splitX2 (by decide) c_40 c_43
private def t_45 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨2,2⟩ ⟨218,90⟩ ⟨1,1⟩ 3) (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.splitY2 (.leaf ⟨2,2⟩ ⟨206,78⟩ ⟨1,1⟩ 3) (.leaf ⟨0,0⟩ ⟨128,-16⟩ ⟨1,0⟩ 3)))) (.splitX2 (.leaf ⟨0,0⟩ ⟨160,-16⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨84,0⟩ ⟨1,0⟩ 4)))
private theorem c_45 : checkTwoVarTree false (-114688) (1024000) (16384) (8192) (-884736) (-507904) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨148,-18⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨120,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3))
private theorem c_46 : checkTwoVarTree false (-114688) (1024000) (16384) (8192) (-884736) (-475136) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitY3 t_45 t_46
private theorem c_47 : checkTwoVarTree false (-114688) (1024000) (16384) (8192) (-884736) (-491520) (32768) (32768) t_47 = true := combine_splitY3 (by decide) c_45 c_46
private def t_48 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨160,0⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨98,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨164,0⟩ ⟨1,0⟩ 5))
private theorem c_48 : checkTwoVarTree false (-114688) (1040384) (16384) (8192) (-884736) (-491520) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitY2 t_47 t_48
private theorem c_49 : checkTwoVarTree false (-114688) (1032192) (16384) (16384) (-884736) (-491520) (32768) (32768) t_49 = true := combine_splitY2 (by decide) c_47 c_48
private def t_50 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨160,8⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨144,22⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨216,84⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨208,72⟩ ⟨1,1⟩ 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨106,-16⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨98,-18⟩ ⟨1,0⟩ 4)))
private theorem c_50 : checkTwoVarTree false (-81920) (1024000) (16384) (8192) (-884736) (-507904) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨98,0⟩ ⟨1,0⟩ 7) (.leaf ⟨0,0⟩ ⟨104,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨122,-16⟩ ⟨1,0⟩ 7)) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨1,0⟩ 4))
private theorem c_51 : checkTwoVarTree false (-81920) (1024000) (16384) (8192) (-884736) (-475136) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitY3 t_50 t_51
private theorem c_52 : checkTwoVarTree false (-81920) (1024000) (16384) (8192) (-884736) (-491520) (32768) (32768) t_52 = true := combine_splitY3 (by decide) c_50 c_51
private def t_53 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨92,0⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨114,-16⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨124,-16⟩ ⟨1,0⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨126,-4⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 2)))
private theorem c_53 : checkTwoVarTree false (-81920) (1040384) (16384) (8192) (-884736) (-491520) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitY2 t_52 t_53
private theorem c_54 : checkTwoVarTree false (-81920) (1032192) (16384) (16384) (-884736) (-491520) (32768) (32768) t_54 = true := combine_splitY2 (by decide) c_52 c_53
private def t_55 : TwoVarTree := .splitX2 t_49 t_54
private theorem c_55 : checkTwoVarTree false (-98304) (1032192) (32768) (16384) (-884736) (-491520) (32768) (32768) t_55 = true := combine_splitX2 (by decide) c_49 c_54
private def t_56 : TwoVarTree := .splitY2 t_44 t_55
private theorem c_56 : checkTwoVarTree false (-98304) (1015808) (32768) (32768) (-884736) (-491520) (32768) (32768) t_56 = true := combine_splitY2 (by decide) c_44 c_55
private def t_57 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitX2 (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨-1,0⟩ ⟨126,10⟩ 3)) (.leafQ3 8))) (.splitY3 (.splitX2 (.leafQ3 7) (.leafQ3 4)) (.splitX2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨-1,0⟩ ⟨124,8⟩ 3) (.leaf ⟨128,24⟩ ⟨0,-4⟩ ⟨0,-1⟩ 2)) (.leafQ3 6))))
private theorem c_57 : checkTwoVarTree false (-32768) (999424) (32768) (16384) (-884736) (-507904) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨-1,0⟩ ⟨120,12⟩ 3)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨-1,0⟩ ⟨124,16⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨124,36⟩ 4))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 3))
private theorem c_58 : checkTwoVarTree false (-49152) (999424) (16384) (16384) (-884736) (-475136) (32768) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitY2 (.splitX3 (.splitY3 .skip (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨-1,0⟩ ⟨118,14⟩ 3))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitY3 (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,32⟩ 3)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨-1,0⟩ ⟨120,16⟩ 3) (.leaf ⟨0,0⟩ ⟨182,40⟩ ⟨1,1⟩ 5))) (.leaf ⟨0,0⟩ ⟨180,48⟩ ⟨1,1⟩ 8)))
private theorem c_59 : checkTwoVarTree false (-16384) (999424) (16384) (16384) (-884736) (-475136) (32768) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX2 t_58 t_59
private theorem c_60 : checkTwoVarTree false (-32768) (999424) (32768) (16384) (-884736) (-475136) (32768) (16384) t_60 = true := combine_splitX2 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitY3 t_57 t_60
private theorem c_61 : checkTwoVarTree false (-32768) (999424) (32768) (16384) (-884736) (-491520) (32768) (32768) t_61 = true := combine_splitY3 (by decide) c_57 c_60
private def t_62 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.splitX3 (.leaf ⟨-1,0⟩ ⟨-1,0⟩ ⟨128,16⟩ 3) (.leaf ⟨0,2⟩ ⟨198,62⟩ ⟨1,1⟩ 5))) (.leaf ⟨0,0⟩ ⟨204,64⟩ ⟨1,1⟩ 7)) (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨186,76⟩ ⟨1,1⟩ 4) (.leaf ⟨0,4⟩ ⟨208,58⟩ ⟨1,1⟩ 4)) (.leaf ⟨0,0⟩ ⟨144,-32⟩ ⟨1,0⟩ 4)))
private theorem c_62 : checkTwoVarTree false (-49152) (1024000) (16384) (8192) (-884736) (-491520) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,2⟩ ⟨204,68⟩ ⟨1,1⟩ 6) (.leaf ⟨0,0⟩ ⟨136,-38⟩ ⟨1,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨136,-16⟩ ⟨1,0⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨76,-8⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨132,-32⟩ ⟨1,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨128,-32⟩ ⟨1,0⟩ 2))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)))
private theorem c_63 : checkTwoVarTree false (-49152) (1040384) (16384) (8192) (-884736) (-491520) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitY2 t_62 t_63
private theorem c_64 : checkTwoVarTree false (-49152) (1032192) (16384) (16384) (-884736) (-491520) (32768) (32768) t_64 = true := combine_splitY2 (by decide) c_62 c_63
private def t_65 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.leaf ⟨-1,0⟩ ⟨-1,0⟩ ⟨136,10⟩ 6) (.splitX3 (.leaf ⟨-1,0⟩ ⟨-1,0⟩ ⟨126,18⟩ 3) (.leaf ⟨0,0⟩ ⟨182,32⟩ ⟨1,1⟩ 5))) (.leaf ⟨0,0⟩ ⟨192,32⟩ ⟨1,1⟩ 6)) (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨190,42⟩ ⟨1,1⟩ 3) (.leaf ⟨0,0⟩ ⟨182,32⟩ ⟨1,1⟩ 4)) (.leaf ⟨0,0⟩ ⟨216,72⟩ ⟨1,1⟩ 4)))
private theorem c_65 : checkTwoVarTree false (-16384) (1024000) (16384) (8192) (-884736) (-491520) (32768) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨182,40⟩ ⟨1,1⟩ 5) (.leaf ⟨0,0⟩ ⟨200,64⟩ ⟨1,1⟩ 4)) (.leaf ⟨0,0⟩ ⟨204,64⟩ ⟨1,1⟩ 5))
private theorem c_66 : checkTwoVarTree false (-16384) (1040384) (16384) (8192) (-884736) (-491520) (32768) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY2 t_65 t_66
private theorem c_67 : checkTwoVarTree false (-16384) (1032192) (16384) (16384) (-884736) (-491520) (32768) (32768) t_67 = true := combine_splitY2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .splitX2 t_64 t_67
private theorem c_68 : checkTwoVarTree false (-32768) (1032192) (32768) (16384) (-884736) (-491520) (32768) (32768) t_68 = true := combine_splitX2 (by decide) c_64 c_67
private def t_69 : TwoVarTree := .splitY2 t_61 t_68
private theorem c_69 : checkTwoVarTree false (-32768) (1015808) (32768) (32768) (-884736) (-491520) (32768) (32768) t_69 = true := combine_splitY2 (by decide) c_61 c_68
private def t_70 : TwoVarTree := .splitX2 t_56 t_69
private theorem c_70 : checkTwoVarTree false (-65536) (1015808) (65536) (32768) (-884736) (-491520) (32768) (32768) t_70 = true := combine_splitX2 (by decide) c_56 c_69
private def t_71 : TwoVarTree := .splitY2 t_35 t_70
private theorem c_71 : checkTwoVarTree false (-65536) (983040) (65536) (65536) (-884736) (-491520) (32768) (32768) t_71 = true := combine_splitY2 (by decide) c_35 c_70
private def t_72 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 3)
private theorem c_72 : checkTwoVarTree false (-65536) (983040) (65536) (65536) (-819200) (-491520) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitX3 t_71 t_72
private theorem c_73 : checkTwoVarTree false (-65536) (983040) (65536) (65536) (-851968) (-491520) (65536) (32768) t_73 = true := combine_splitX3 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitX2 t_34 t_73
private theorem c_74 : checkTwoVarTree false (-131072) (983040) (131072) (65536) (-851968) (-491520) (65536) (32768) t_74 = true := combine_splitX2 (by decide) c_34 c_73
private def t_75 : TwoVarTree := .splitY2 t_33 t_74
private theorem c_75 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (-851968) (-491520) (65536) (32768) t_75 = true := combine_splitY2 (by decide) c_33 c_74
private def t_76 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨130,52⟩ ⟨0,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY2 .skip (.splitX2 (.leaf ⟨146,90⟩ ⟨0,0⟩ ⟨0,-1⟩ 3) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))))
private theorem c_76 : checkTwoVarTree false (-131072) (851968) (131072) (65536) (-851968) (-425984) (65536) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.leaf ⟨130,90⟩ ⟨0,0⟩ ⟨0,-1⟩ 5)
private theorem c_77 : checkTwoVarTree false (-196608) (950272) (65536) (32768) (-851968) (-425984) (65536) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨164,-48⟩ ⟨1,-1⟩ 6) (.leaf ⟨1,0⟩ ⟨184,-12⟩ ⟨1,-1⟩ 4)) (.leaf ⟨1,0⟩ ⟨188,-14⟩ ⟨1,-1⟩ 6)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨186,16⟩ ⟨1,0⟩ 5) (.leaf ⟨1,0⟩ ⟨192,64⟩ ⟨1,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨202,64⟩ ⟨1,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_78 : checkTwoVarTree false (-229376) (999424) (32768) (16384) (-851968) (-425984) (65536) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 5) (.splitY2 (.leaf ⟨0,0⟩ ⟨200,84⟩ ⟨1,0⟩ 3) .skip)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_79 : checkTwoVarTree false (-229376) (1032192) (32768) (16384) (-851968) (-425984) (65536) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitY2 t_78 t_79
private theorem c_80 : checkTwoVarTree false (-229376) (1015808) (32768) (32768) (-851968) (-425984) (65536) (32768) t_80 = true := combine_splitY2 (by decide) c_78 c_79
private def t_81 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨208,16⟩ ⟨0,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨1,0⟩ ⟨188,22⟩ ⟨1,0⟩ 5)) (.leaf ⟨210,10⟩ ⟨0,-2⟩ ⟨-1,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 1)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 6)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_81 : checkTwoVarTree false (-163840) (1015808) (32768) (32768) (-851968) (-425984) (65536) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX2 t_80 t_81
private theorem c_82 : checkTwoVarTree false (-196608) (1015808) (65536) (32768) (-851968) (-425984) (65536) (32768) t_82 = true := combine_splitX2 (by decide) c_80 c_81
private def t_83 : TwoVarTree := .splitY2 t_77 t_82
private theorem c_83 : checkTwoVarTree false (-196608) (983040) (65536) (65536) (-851968) (-425984) (65536) (32768) t_83 = true := combine_splitY2 (by decide) c_77 c_82
private def t_84 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨200,-64⟩ ⟨0,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.leaf ⟨202,-60⟩ ⟨0,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨108,0⟩ ⟨-1,-4⟩ ⟨0,-1⟩ 4)))
private theorem c_84 : checkTwoVarTree false (-65536) (950272) (65536) (32768) (-851968) (-425984) (65536) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨190,-54⟩ ⟨0,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 1)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 8) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨136,-8⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 1)))
private theorem c_85 : checkTwoVarTree false (-98304) (1015808) (32768) (32768) (-851968) (-425984) (65536) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.leaf ⟨194,-48⟩ ⟨0,0⟩ ⟨-1,0⟩ 2)
private theorem c_86 : checkTwoVarTree false (-49152) (999424) (16384) (16384) (-884736) (-425984) (32768) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,1⟩ 8) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,1⟩ 4)) (.leaf ⟨2,2⟩ ⟨218,-74⟩ ⟨1,1⟩ 4)) (.leaf ⟨124,54⟩ ⟨0,-4⟩ ⟨0,-1⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_87 : checkTwoVarTree false (-16384) (991232) (16384) (8192) (-884736) (-425984) (32768) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨190,50⟩ ⟨1,1⟩ 3) (.leaf ⟨0,2⟩ ⟨188,40⟩ ⟨1,1⟩ 4)) (.leaf ⟨114,44⟩ ⟨0,-4⟩ ⟨0,-1⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))
private theorem c_88 : checkTwoVarTree false (-16384) (1007616) (16384) (8192) (-884736) (-425984) (32768) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitY2 t_87 t_88
private theorem c_89 : checkTwoVarTree false (-16384) (999424) (16384) (16384) (-884736) (-425984) (32768) (32768) t_89 = true := combine_splitY2 (by decide) c_87 c_88
private def t_90 : TwoVarTree := .splitX2 t_86 t_89
private theorem c_90 : checkTwoVarTree false (-32768) (999424) (32768) (16384) (-884736) (-425984) (32768) (32768) t_90 = true := combine_splitX2 (by decide) c_86 c_89
private def t_91 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 1)
private theorem c_91 : checkTwoVarTree false (-32768) (999424) (32768) (16384) (-819200) (-425984) (32768) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitX3 t_90 t_91
private theorem c_92 : checkTwoVarTree false (-32768) (999424) (32768) (16384) (-851968) (-425984) (65536) (32768) t_92 = true := combine_splitX3 (by decide) c_90 c_91
private def t_93 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨160,-32⟩ ⟨1,0⟩ 6) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 6))
private theorem c_93 : checkTwoVarTree false (-49152) (1032192) (16384) (16384) (-884736) (-425984) (32768) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨102,-18⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨206,64⟩ ⟨1,1⟩ 3)) (.leaf ⟨0,0⟩ ⟨144,-24⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨144,-24⟩ ⟨1,0⟩ 4)) (.splitY3 (.leaf ⟨0,0⟩ ⟨144,-32⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)))
private theorem c_94 : checkTwoVarTree false (-16384) (1032192) (16384) (16384) (-884736) (-425984) (32768) (32768) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitX2 t_93 t_94
private theorem c_95 : checkTwoVarTree false (-32768) (1032192) (32768) (16384) (-884736) (-425984) (32768) (32768) t_95 = true := combine_splitX2 (by decide) c_93 c_94
private def t_96 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 1)
private theorem c_96 : checkTwoVarTree false (-32768) (1032192) (32768) (16384) (-819200) (-425984) (32768) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitX3 t_95 t_96
private theorem c_97 : checkTwoVarTree false (-32768) (1032192) (32768) (16384) (-851968) (-425984) (65536) (32768) t_97 = true := combine_splitX3 (by decide) c_95 c_96
private def t_98 : TwoVarTree := .splitY2 t_92 t_97
private theorem c_98 : checkTwoVarTree false (-32768) (1015808) (32768) (32768) (-851968) (-425984) (65536) (32768) t_98 = true := combine_splitY2 (by decide) c_92 c_97
private def t_99 : TwoVarTree := .splitX2 t_85 t_98
private theorem c_99 : checkTwoVarTree false (-65536) (1015808) (65536) (32768) (-851968) (-425984) (65536) (32768) t_99 = true := combine_splitX2 (by decide) c_85 c_98
private def t_100 : TwoVarTree := .splitY2 t_84 t_99
private theorem c_100 : checkTwoVarTree false (-65536) (983040) (65536) (65536) (-851968) (-425984) (65536) (32768) t_100 = true := combine_splitY2 (by decide) c_84 c_99
private def t_101 : TwoVarTree := .splitX2 t_83 t_100
private theorem c_101 : checkTwoVarTree false (-131072) (983040) (131072) (65536) (-851968) (-425984) (65536) (32768) t_101 = true := combine_splitX2 (by decide) c_83 c_100
private def t_102 : TwoVarTree := .splitY2 t_76 t_101
private theorem c_102 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (-851968) (-425984) (65536) (32768) t_102 = true := combine_splitY2 (by decide) c_76 c_101
private def t_103 : TwoVarTree := .splitY3 t_75 t_102
private theorem c_103 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (-851968) (-458752) (65536) (65536) t_103 = true := combine_splitY3 (by decide) c_75 c_102
private def t_104 : TwoVarTree := .splitX3 t_32 t_103
private theorem c_104 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (-917504) (-458752) (131072) (65536) t_104 = true := combine_splitX3 (by decide) c_32 c_103
private def t_105 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 .skip (.splitX3 .skip (.splitX2 (.leaf ⟨144,-16⟩ ⟨-1,-1⟩ ⟨-1,0⟩ 3) .skip)))) .skip)
private theorem c_105 : checkTwoVarTree false (-131072) (851968) (131072) (65536) (-983040) (-327680) (65536) (65536) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨152,14⟩ ⟨0,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨152,16⟩ ⟨0,0⟩ ⟨-1,0⟩ 5))) (.splitX3 (.splitY3 .skip (.splitX2 (.splitX3 .skip (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 5)) .skip)) (.splitX2 (.leaf ⟨154,38⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨152,30⟩ ⟨0,0⟩ ⟨-1,0⟩ 3))))
private theorem c_106 : checkTwoVarTree false (-196608) (950272) (65536) (32768) (-983040) (-327680) (65536) (65536) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨122,18⟩ ⟨0,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨144,16⟩ ⟨0,0⟩ ⟨-1,0⟩ 4)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨112,46⟩ ⟨0,0⟩ ⟨-1,0⟩ 7) (.leaf ⟨1,0⟩ ⟨152,-16⟩ ⟨1,-1⟩ 4)) (.splitY2 (.splitY3 .skip (.leaf ⟨102,66⟩ ⟨0,-2⟩ ⟨-1,0⟩ 8)) (.leaf ⟨1,0⟩ ⟨174,12⟩ ⟨1,0⟩ 5))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 4)))
private theorem c_107 : checkTwoVarTree false (-229376) (999424) (32768) (16384) (-983040) (-327680) (65536) (65536) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨192,-48⟩ ⟨1,-1⟩ 4) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨144,36⟩ ⟨1,0⟩ 3)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨160,48⟩ ⟨1,0⟩ 3))) .skip)) (.splitX2 (.leaf ⟨1,1⟩ ⟨214,56⟩ ⟨1,0⟩ 5) (.leaf ⟨1,1⟩ ⟨218,64⟩ ⟨1,0⟩ 5)))
private theorem c_108 : checkTwoVarTree false (-229376) (1032192) (32768) (16384) (-983040) (-360448) (65536) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨186,-56⟩ ⟨1,-1⟩ 5) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨202,-82⟩ ⟨2,-2⟩ 4) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨128,16⟩ ⟨1,0⟩ 4))) .skip)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 5))
private theorem c_109 : checkTwoVarTree false (-229376) (1032192) (32768) (16384) (-983040) (-294912) (65536) (32768) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitY3 t_108 t_109
private theorem c_110 : checkTwoVarTree false (-229376) (1032192) (32768) (16384) (-983040) (-327680) (65536) (65536) t_110 = true := combine_splitY3 (by decide) c_108 c_109
private def t_111 : TwoVarTree := .splitY2 t_107 t_110
private theorem c_111 : checkTwoVarTree false (-229376) (1015808) (32768) (32768) (-983040) (-327680) (65536) (65536) t_111 = true := combine_splitY2 (by decide) c_107 c_110
private def t_112 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨140,54⟩ ⟨0,-2⟩ ⟨-1,0⟩ 4) (.splitY2 (.leaf ⟨144,12⟩ ⟨0,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨120,-16⟩ ⟨-1,-2⟩ ⟨-1,0⟩ 4)))) (.splitX3 (.splitY3 (.splitX3 .skip (.leaf ⟨116,6⟩ ⟨0,0⟩ ⟨-1,0⟩ 6)) (.splitX3 .skip (.splitX2 (.leaf ⟨108,52⟩ ⟨0,-2⟩ ⟨-1,0⟩ 4) (.leaf ⟨108,52⟩ ⟨0,-2⟩ ⟨-1,0⟩ 5)))) (.leaf ⟨128,14⟩ ⟨-1,-2⟩ ⟨-1,0⟩ 4)))
private theorem c_112 : checkTwoVarTree false (-163840) (999424) (32768) (16384) (-983040) (-327680) (65536) (65536) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨180,52⟩ ⟨1,0⟩ 4) (.leaf ⟨1,1⟩ ⟨218,60⟩ ⟨1,0⟩ 3)) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨198,4⟩ ⟨1,0⟩ 5)) (.splitX3 .skip (.splitY2 (.leaf ⟨1,0⟩ ⟨168,32⟩ ⟨1,0⟩ 4) (.leaf ⟨1,0⟩ ⟨174,-26⟩ ⟨1,-1⟩ 3)))))
private theorem c_113 : checkTwoVarTree false (-163840) (1032192) (32768) (16384) (-1015808) (-360448) (32768) (32768) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨188,-64⟩ ⟨1,-1⟩ 5) (.leaf ⟨1,0⟩ ⟨204,-30⟩ ⟨1,-1⟩ 4)) (.splitY2 (.leaf ⟨1,0⟩ ⟨184,16⟩ ⟨1,0⟩ 5) (.leaf ⟨1,2⟩ ⟨202,50⟩ ⟨1,0⟩ 3)))
private theorem c_114 : checkTwoVarTree false (-163840) (1032192) (32768) (16384) (-950272) (-360448) (32768) (32768) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := .splitX3 t_113 t_114
private theorem c_115 : checkTwoVarTree false (-163840) (1032192) (32768) (16384) (-983040) (-360448) (65536) (32768) t_115 = true := combine_splitX3 (by decide) c_113 c_114
private def t_116 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨186,66⟩ ⟨1,0⟩ 8) (.splitY2 (.leaf ⟨1,1⟩ ⟨154,22⟩ ⟨1,0⟩ 6) (.leaf ⟨1,1⟩ ⟨192,16⟩ ⟨1,0⟩ 3))) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 5) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨192,-30⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,0⟩ ⟨190,12⟩ ⟨1,-1⟩ 4)) (.leaf ⟨1,2⟩ ⟨178,18⟩ ⟨1,-1⟩ 5))))
private theorem c_116 : checkTwoVarTree false (-163840) (1032192) (32768) (16384) (-983040) (-294912) (65536) (32768) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := .splitY3 t_115 t_116
private theorem c_117 : checkTwoVarTree false (-163840) (1032192) (32768) (16384) (-983040) (-327680) (65536) (65536) t_117 = true := combine_splitY3 (by decide) c_115 c_116
private def t_118 : TwoVarTree := .splitY2 t_112 t_117
private theorem c_118 : checkTwoVarTree false (-163840) (1015808) (32768) (32768) (-983040) (-327680) (65536) (65536) t_118 = true := combine_splitY2 (by decide) c_112 c_117
private def t_119 : TwoVarTree := .splitX2 t_111 t_118
private theorem c_119 : checkTwoVarTree false (-196608) (1015808) (65536) (32768) (-983040) (-327680) (65536) (65536) t_119 = true := combine_splitX2 (by decide) c_111 c_118
private def t_120 : TwoVarTree := .splitY2 t_106 t_119
private theorem c_120 : checkTwoVarTree false (-196608) (983040) (65536) (65536) (-983040) (-327680) (65536) (65536) t_120 = true := combine_splitY2 (by decide) c_106 c_119
private def t_121 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 .skip (.splitY3 .skip (.leaf ⟨122,44⟩ ⟨0,-2⟩ ⟨-1,0⟩ 6))) (.splitX3 .skip (.splitY3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨148,0⟩ ⟨1,0⟩ 4)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨174,-76⟩ ⟨1,0⟩ 3))))))))
private theorem c_121 : checkTwoVarTree false (-65536) (983040) (65536) (65536) (-1015808) (-376832) (32768) (16384) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨168,0⟩ ⟨1,0⟩ 4) (.splitX3 .skip (.leaf ⟨1,2⟩ ⟨180,42⟩ ⟨1,0⟩ 3))) (.splitY2 (.leaf ⟨1,0⟩ ⟨170,-72⟩ ⟨1,0⟩ 4) (.leaf ⟨1,0⟩ ⟨186,-4⟩ ⟨1,0⟩ 3)))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨150,10⟩ ⟨1,0⟩ 4)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨182,-68⟩ ⟨1,0⟩ 3)))))))
private theorem c_122 : checkTwoVarTree false (-65536) (983040) (65536) (65536) (-1015808) (-344064) (32768) (16384) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := .splitY3 t_121 t_122
private theorem c_123 : checkTwoVarTree false (-65536) (983040) (65536) (65536) (-1015808) (-360448) (32768) (32768) t_123 = true := combine_splitY3 (by decide) c_121 c_122
private def t_124 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨144,-18⟩ ⟨0,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨144,-6⟩ ⟨0,0⟩ ⟨-1,0⟩ 5)) (.splitY3 .skip (.splitX3 .skip (.leaf ⟨184,-24⟩ ⟨0,0⟩ ⟨-1,0⟩ 2))))
private theorem c_124 : checkTwoVarTree false (-65536) (950272) (65536) (32768) (-950272) (-360448) (32768) (32768) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨144,48⟩ ⟨0,-2⟩ ⟨-1,0⟩ 4) (.leaf ⟨140,52⟩ ⟨0,-2⟩ ⟨-1,0⟩ 5)) (.splitY3 (.leaf ⟨144,6⟩ ⟨0,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨142,48⟩ ⟨0,-2⟩ ⟨-1,0⟩ 5)))
private theorem c_125 : checkTwoVarTree false (-98304) (999424) (32768) (16384) (-950272) (-360448) (32768) (32768) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨142,44⟩ ⟨0,-2⟩ ⟨-1,0⟩ 3) (.leaf ⟨1,0⟩ ⟨184,12⟩ ⟨1,0⟩ 6)) (.leaf ⟨1,2⟩ ⟨196,36⟩ ⟨1,0⟩ 4)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨142,-14⟩ ⟨1,0⟩ 6) (.leaf ⟨1,3⟩ ⟨144,16⟩ ⟨1,0⟩ 5)) (.leaf ⟨136,54⟩ ⟨0,-2⟩ ⟨-1,0⟩ 5)) (.leaf ⟨1,1⟩ ⟨160,16⟩ ⟨1,0⟩ 6)))
private theorem c_126 : checkTwoVarTree false (-98304) (1032192) (32768) (16384) (-950272) (-360448) (32768) (32768) t_126 = true := by decide +kernel
private def t_127 : TwoVarTree := .splitY2 t_125 t_126
private theorem c_127 : checkTwoVarTree false (-98304) (1015808) (32768) (32768) (-950272) (-360448) (32768) (32768) t_127 = true := combine_splitY2 (by decide) c_125 c_126
private def t_128 : TwoVarTree := (.splitY3 (.leaf ⟨144,4⟩ ⟨0,0⟩ ⟨-1,0⟩ 5) (.splitY2 (.leaf ⟨144,44⟩ ⟨0,-2⟩ ⟨-1,0⟩ 4) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨1,1⟩ ⟨152,0⟩ ⟨1,0⟩ 5))))
private theorem c_128 : checkTwoVarTree false (-49152) (999424) (16384) (16384) (-950272) (-360448) (32768) (32768) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨144,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 4) (.splitX3 .skip (.leaf ⟨176,-16⟩ ⟨0,0⟩ ⟨-1,0⟩ 2))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨158,52⟩ ⟨0,1⟩ 4) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,0⟩ 8) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 5))) (.splitX3 (.leaf ⟨132,6⟩ ⟨0,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨1,0⟩ ⟨168,-54⟩ ⟨1,0⟩ 4))))
private theorem c_129 : checkTwoVarTree false (-16384) (999424) (16384) (16384) (-950272) (-360448) (32768) (32768) t_129 = true := by decide +kernel
private def t_130 : TwoVarTree := .splitX2 t_128 t_129
private theorem c_130 : checkTwoVarTree false (-32768) (999424) (32768) (16384) (-950272) (-360448) (32768) (32768) t_130 = true := combine_splitX2 (by decide) c_128 c_129
private def t_131 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨1,1⟩ ⟨152,0⟩ ⟨1,0⟩ 5)) (.splitX3 (.leaf ⟨1,1⟩ ⟨154,-30⟩ ⟨1,0⟩ 5) (.leaf ⟨0,2⟩ ⟨190,32⟩ ⟨1,0⟩ 4))) (.splitY3 (.leaf ⟨1,1⟩ ⟨170,-20⟩ ⟨1,0⟩ 4) (.leaf ⟨1,1⟩ ⟨162,16⟩ ⟨1,0⟩ 5)))
private theorem c_131 : checkTwoVarTree false (-49152) (1032192) (16384) (16384) (-950272) (-360448) (32768) (32768) t_131 = true := by decide +kernel
private def t_132 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 4) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,0⟩ 5))) (.splitX2 (.leaf ⟨0,0⟩ ⟨132,0⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨132,-16⟩ ⟨1,0⟩ 3))) (.splitX3 (.leaf ⟨1,0⟩ ⟨148,-52⟩ ⟨1,0⟩ 6) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨1,0⟩ 3)))
private theorem c_132 : checkTwoVarTree false (-16384) (1024000) (16384) (8192) (-950272) (-360448) (32768) (32768) t_132 = true := by decide +kernel
private def t_133 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨180,-76⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨1,2⟩ ⟨144,0⟩ ⟨1,0⟩ 6))
private theorem c_133 : checkTwoVarTree false (-16384) (1040384) (16384) (8192) (-950272) (-360448) (32768) (32768) t_133 = true := by decide +kernel
private def t_134 : TwoVarTree := .splitY2 t_132 t_133
private theorem c_134 : checkTwoVarTree false (-16384) (1032192) (16384) (16384) (-950272) (-360448) (32768) (32768) t_134 = true := combine_splitY2 (by decide) c_132 c_133
private def t_135 : TwoVarTree := .splitX2 t_131 t_134
private theorem c_135 : checkTwoVarTree false (-32768) (1032192) (32768) (16384) (-950272) (-360448) (32768) (32768) t_135 = true := combine_splitX2 (by decide) c_131 c_134
private def t_136 : TwoVarTree := .splitY2 t_130 t_135
private theorem c_136 : checkTwoVarTree false (-32768) (1015808) (32768) (32768) (-950272) (-360448) (32768) (32768) t_136 = true := combine_splitY2 (by decide) c_130 c_135
private def t_137 : TwoVarTree := .splitX2 t_127 t_136
private theorem c_137 : checkTwoVarTree false (-65536) (1015808) (65536) (32768) (-950272) (-360448) (32768) (32768) t_137 = true := combine_splitX2 (by decide) c_127 c_136
private def t_138 : TwoVarTree := .splitY2 t_124 t_137
private theorem c_138 : checkTwoVarTree false (-65536) (983040) (65536) (65536) (-950272) (-360448) (32768) (32768) t_138 = true := combine_splitY2 (by decide) c_124 c_137
private def t_139 : TwoVarTree := .splitX3 t_123 t_138
private theorem c_139 : checkTwoVarTree false (-65536) (983040) (65536) (65536) (-983040) (-360448) (65536) (32768) t_139 = true := combine_splitX3 (by decide) c_123 c_138
private def t_140 : TwoVarTree := (.splitX2 (.splitX3 .skip (.leaf ⟨152,28⟩ ⟨0,0⟩ ⟨-1,0⟩ 4)) (.splitX3 .skip (.splitY3 (.leaf ⟨156,52⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨152,-6⟩ ⟨0,0⟩ ⟨-1,0⟩ 3))))
private theorem c_140 : checkTwoVarTree false (-65536) (950272) (65536) (32768) (-983040) (-294912) (65536) (32768) t_140 = true := by decide +kernel
private def t_141 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitX3 .skip (.splitX2 (.splitY3 (.leaf ⟨108,52⟩ ⟨0,-2⟩ ⟨-1,0⟩ 4) (.splitX3 .skip (.leaf ⟨116,56⟩ ⟨0,-2⟩ ⟨-1,0⟩ 2))) (.splitY3 .skip (.splitX3 .skip (.leaf ⟨116,60⟩ ⟨0,-2⟩ ⟨-1,0⟩ 2)))))) (.leaf ⟨140,56⟩ ⟨0,-2⟩ ⟨-1,0⟩ 6))
private theorem c_141 : checkTwoVarTree false (-98304) (999424) (32768) (16384) (-983040) (-294912) (65536) (32768) t_141 = true := by decide +kernel
private def t_142 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨154,-72⟩ ⟨1,-1⟩ 5) (.leaf ⟨1,0⟩ ⟨156,-72⟩ ⟨1,-1⟩ 4)) (.leaf ⟨1,0⟩ ⟨186,-64⟩ ⟨1,-1⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨152,0⟩ ⟨1,0⟩ 5) (.leaf ⟨1,0⟩ ⟨148,-80⟩ ⟨1,-1⟩ 5)) (.leaf ⟨1,0⟩ ⟨154,-48⟩ ⟨1,-1⟩ 7)))
private theorem c_142 : checkTwoVarTree false (-98304) (1032192) (32768) (16384) (-1015808) (-294912) (32768) (32768) t_142 = true := by decide +kernel
private def t_143 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨184,56⟩ ⟨1,0⟩ 4) (.leaf ⟨1,0⟩ ⟨156,-10⟩ ⟨1,-1⟩ 5)) (.leaf ⟨1,0⟩ ⟨164,-8⟩ ⟨1,-1⟩ 8)) (.splitY2 (.leaf ⟨1,2⟩ ⟨188,16⟩ ⟨1,0⟩ 5) (.leaf ⟨1,1⟩ ⟨216,50⟩ ⟨1,0⟩ 3)))
private theorem c_143 : checkTwoVarTree false (-98304) (1032192) (32768) (16384) (-950272) (-294912) (32768) (32768) t_143 = true := by decide +kernel
private def t_144 : TwoVarTree := .splitX3 t_142 t_143
private theorem c_144 : checkTwoVarTree false (-98304) (1032192) (32768) (16384) (-983040) (-294912) (65536) (32768) t_144 = true := combine_splitX3 (by decide) c_142 c_143
private def t_145 : TwoVarTree := .splitY2 t_141 t_144
private theorem c_145 : checkTwoVarTree false (-98304) (1015808) (32768) (32768) (-983040) (-294912) (65536) (32768) t_145 = true := combine_splitY2 (by decide) c_141 c_144
private def t_146 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitX3 .skip (.splitX2 (.splitY3 .skip (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 4))) .skip))) (.splitX2 (.splitY2 (.leaf ⟨142,58⟩ ⟨0,-4⟩ ⟨-1,0⟩ 4) (.leaf ⟨138,58⟩ ⟨0,-4⟩ ⟨-1,0⟩ 4)) (.splitY2 (.leaf ⟨144,56⟩ ⟨0,-4⟩ ⟨-1,0⟩ 4) (.leaf ⟨142,48⟩ ⟨0,-4⟩ ⟨-1,0⟩ 7))))
private theorem c_146 : checkTwoVarTree false (-32768) (999424) (32768) (16384) (-983040) (-294912) (65536) (32768) t_146 = true := by decide +kernel
private def t_147 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨152,-18⟩ ⟨1,0⟩ 4)) (.leaf ⟨1,1⟩ ⟨154,-10⟩ ⟨1,0⟩ 5)) (.leaf ⟨1,1⟩ ⟨182,-6⟩ ⟨1,0⟩ 4)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨140,-24⟩ ⟨1,0⟩ 6)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨158,-28⟩ ⟨1,0⟩ 5))) (.leaf ⟨1,2⟩ ⟨164,4⟩ ⟨1,0⟩ 5)))
private theorem c_147 : checkTwoVarTree false (-32768) (1032192) (32768) (16384) (-1015808) (-294912) (32768) (32768) t_147 = true := by decide +kernel
private def t_148 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨160,16⟩ ⟨1,0⟩ 7) (.leaf ⟨1,1⟩ ⟨182,30⟩ ⟨1,0⟩ 4)) (.leaf ⟨1,1⟩ ⟨178,48⟩ ⟨1,0⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨144,0⟩ ⟨1,0⟩ 7) (.leaf ⟨1,1⟩ ⟨194,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,2⟩ ⟨184,28⟩ ⟨1,0⟩ 4)))
private theorem c_148 : checkTwoVarTree false (-32768) (1032192) (32768) (16384) (-950272) (-294912) (32768) (32768) t_148 = true := by decide +kernel
private def t_149 : TwoVarTree := .splitX3 t_147 t_148
private theorem c_149 : checkTwoVarTree false (-32768) (1032192) (32768) (16384) (-983040) (-294912) (65536) (32768) t_149 = true := combine_splitX3 (by decide) c_147 c_148
private def t_150 : TwoVarTree := .splitY2 t_146 t_149
private theorem c_150 : checkTwoVarTree false (-32768) (1015808) (32768) (32768) (-983040) (-294912) (65536) (32768) t_150 = true := combine_splitY2 (by decide) c_146 c_149
private def t_151 : TwoVarTree := .splitX2 t_145 t_150
private theorem c_151 : checkTwoVarTree false (-65536) (1015808) (65536) (32768) (-983040) (-294912) (65536) (32768) t_151 = true := combine_splitX2 (by decide) c_145 c_150
private def t_152 : TwoVarTree := .splitY2 t_140 t_151
private theorem c_152 : checkTwoVarTree false (-65536) (983040) (65536) (65536) (-983040) (-294912) (65536) (32768) t_152 = true := combine_splitY2 (by decide) c_140 c_151
private def t_153 : TwoVarTree := .splitY3 t_139 t_152
private theorem c_153 : checkTwoVarTree false (-65536) (983040) (65536) (65536) (-983040) (-327680) (65536) (65536) t_153 = true := combine_splitY3 (by decide) c_139 c_152
private def t_154 : TwoVarTree := .splitX2 t_120 t_153
private theorem c_154 : checkTwoVarTree false (-131072) (983040) (131072) (65536) (-983040) (-327680) (65536) (65536) t_154 = true := combine_splitX2 (by decide) c_120 c_153
private def t_155 : TwoVarTree := .splitY2 t_105 t_154
private theorem c_155 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (-983040) (-327680) (65536) (65536) t_155 = true := combine_splitY2 (by decide) c_105 c_154
private def t_156 : TwoVarTree := (.splitX2 (.leaf ⟨162,90⟩ ⟨0,0⟩ ⟨0,-1⟩ 5) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨156,64⟩ ⟨0,-2⟩ ⟨0,-1⟩ 5)))
private theorem c_156 : checkTwoVarTree false (-131072) (851968) (131072) (65536) (-851968) (-327680) (65536) (65536) t_156 = true := by decide +kernel
private def t_157 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))))
private theorem c_157 : checkTwoVarTree false (-196608) (983040) (65536) (65536) (-851968) (-327680) (65536) (65536) t_157 = true := by decide +kernel
private def t_158 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_158 : checkTwoVarTree false (-65536) (950272) (65536) (32768) (-851968) (-327680) (65536) (65536) t_158 = true := by decide +kernel
private def t_159 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨57,7⟩ ⟨0,-2⟩ ⟨0,0⟩ 5) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨64,0⟩ ⟨1,-6⟩ ⟨0,0⟩ 3))))
private theorem c_159 : checkTwoVarTree false (-65536) (1015808) (65536) (32768) (-851968) (-327680) (65536) (65536) t_159 = true := by decide +kernel
private def t_160 : TwoVarTree := .splitY2 t_158 t_159
private theorem c_160 : checkTwoVarTree false (-65536) (983040) (65536) (65536) (-851968) (-327680) (65536) (65536) t_160 = true := combine_splitY2 (by decide) c_158 c_159
private def t_161 : TwoVarTree := .splitX2 t_157 t_160
private theorem c_161 : checkTwoVarTree false (-131072) (983040) (131072) (65536) (-851968) (-327680) (65536) (65536) t_161 = true := combine_splitX2 (by decide) c_157 c_160
private def t_162 : TwoVarTree := .splitY2 t_156 t_161
private theorem c_162 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (-851968) (-327680) (65536) (65536) t_162 = true := combine_splitY2 (by decide) c_156 c_161
private def t_163 : TwoVarTree := .splitX3 t_155 t_162
private theorem c_163 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (-917504) (-327680) (131072) (65536) t_163 = true := combine_splitX3 (by decide) c_155 c_162
private def t_164 : TwoVarTree := .splitY3 t_104 t_163
private theorem c_164 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (-917504) (-393216) (131072) (131072) t_164 = true := combine_splitY3 (by decide) c_104 c_163

def s2_tree_52 : TwoVarTree := t_164
theorem s2_cert_52 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (-917504) (-393216) (131072) (131072) s2_tree_52 = true := c_164

end DualSmale
