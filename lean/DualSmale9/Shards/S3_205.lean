import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (131072) (851968) (131072) (65536) (-983040) (458752) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-1015808) (425984) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .skip
private theorem c_2 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-950272) (425984) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨134,10⟩ ⟨2,-4⟩ 4) (.splitY3 (.leaf ⟨1,1⟩ ⟨130,0⟩ ⟨1,-1⟩ 4) .skip))) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨176,-8⟩ ⟨-1,-7⟩ 5)) (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨126,0⟩ ⟨1,-2⟩ 4)) (.leaf ⟨1,2⟩ ⟨160,16⟩ ⟨1,-4⟩ 5))))) (.splitY3 (.splitX3 .skip (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨140,4⟩ ⟨1,-5⟩ 4) .skip) (.leaf ⟨1,0⟩ ⟨160,2⟩ ⟨1,-5⟩ 4))) (.splitX3 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨142,-6⟩ ⟨0,-1⟩ 4))) .skip))))
private theorem c_3 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-950272) (425984) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨192,-40⟩ ⟨-2,-7⟩ 6) (.leaf ⟨1,0⟩ ⟨184,-30⟩ ⟨0,-7⟩ 5)) (.leaf ⟨1,2⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨168,28⟩ ⟨2,-7⟩ 3) (.leaf ⟨1,2⟩ ⟨190,22⟩ ⟨1,-2⟩ 3)) (.leaf ⟨1,0⟩ ⟨168,32⟩ ⟨3,-7⟩ 4)) (.leaf ⟨1,2⟩ ⟨178,-34⟩ ⟨0,-1⟩ 7)))
private theorem c_4 : checkTwoVarTree true (32768) (1032192) (32768) (16384) (-950272) (425984) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (32768) (1015808) (32768) (32768) (-950272) (425984) (32768) (32768) t_5 = true := combine_splitY2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitY3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨114,-2⟩ ⟨0,-1⟩ 3)) (.splitY2 .skip (.splitX3 .skip (.leaf ⟨3,7⟩ ⟨172,-48⟩ ⟨0,-1⟩ 6)))) .skip)) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨170,8⟩ ⟨-1,-7⟩ 4)) (.splitX3 .skip (.leaf ⟨1,2⟩ ⟨154,6⟩ ⟨0,-3⟩ 4))))
private theorem c_6 : checkTwoVarTree true (81920) (999424) (16384) (16384) (-950272) (425984) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitY3 (.splitX2 (.leaf ⟨1,3⟩ ⟨178,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,3⟩ ⟨186,80⟩ ⟨2,0⟩ 2)) (.splitX3 .skip (.leaf ⟨0,3⟩ ⟨166,36⟩ ⟨0,-3⟩ 6)))) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨184,32⟩ ⟨1,-12⟩ 4)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨164,-14⟩ ⟨1,-1⟩ 4))))
private theorem c_7 : checkTwoVarTree true (114688) (999424) (16384) (16384) (-950272) (425984) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-950272) (425984) (32768) (32768) t_8 = true := combine_splitX2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨148,-26⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,2⟩ ⟨214,-54⟩ ⟨0,-1⟩ 5)) (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨140,90⟩ ⟨3,-4⟩ 5) (.leaf ⟨1,0⟩ ⟨184,32⟩ ⟨1,-12⟩ 4)) (.leaf ⟨0,1⟩ ⟨160,86⟩ ⟨1,-1⟩ 3)))
private theorem c_9 : checkTwoVarTree true (98304) (1032192) (32768) (16384) (-950272) (425984) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (98304) (1015808) (32768) (32768) (-950272) (425984) (32768) (32768) t_10 = true := combine_splitY2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitX2 t_5 t_10
private theorem c_11 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-950272) (425984) (32768) (32768) t_11 = true := combine_splitX2 (by decide) c_5 c_10
private def t_12 : TwoVarTree := .splitY2 t_2 t_11
private theorem c_12 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-950272) (425984) (32768) (32768) t_12 = true := combine_splitY2 (by decide) c_2 c_11
private def t_13 : TwoVarTree := .splitX3 t_1 t_12
private theorem c_13 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-983040) (425984) (65536) (32768) t_13 = true := combine_splitX3 (by decide) c_1 c_12
private def t_14 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨184,-32⟩ ⟨1,-7⟩ 4)) .skip) (.leaf ⟨1,0⟩ ⟨214,-52⟩ ⟨1,-4⟩ 4)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨166,40⟩ ⟨4,-7⟩ 3)) .skip) (.leaf ⟨1,2⟩ ⟨170,-22⟩ ⟨0,-1⟩ 5))))) (.splitY2 .skip (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨176,-4⟩ ⟨1,-7⟩ 4) .skip) (.leaf ⟨1,2⟩ ⟨214,-42⟩ ⟨0,-1⟩ 5)) (.splitY2 (.leaf ⟨1,1⟩ ⟨158,-36⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,1⟩ ⟨132,44⟩ ⟨1,-2⟩ 4)))))))
private theorem c_14 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-983040) (491520) (65536) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitY3 t_13 t_14
private theorem c_15 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-983040) (458752) (65536) (65536) t_15 = true := combine_splitY3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .skip
private theorem c_16 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-1015808) (425984) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨174,-8⟩ ⟨-1,-5⟩ 4) (.splitY2 .skip (.leaf ⟨5,10⟩ ⟨158,-88⟩ ⟨0,-1⟩ 4))))) .skip)))) .skip)
private theorem c_17 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-950272) (425984) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .skip
private theorem c_18 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-966656) (409600) (16384) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .skip
private theorem c_19 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-933888) (409600) (16384) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-8⟩ 3)) (.splitY2 (.leaf ⟨0,1⟩ ⟨152,24⟩ ⟨1,-8⟩ 4) (.leaf ⟨0,1⟩ ⟨176,42⟩ ⟨1,-8⟩ 4))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨146,16⟩ ⟨1,-8⟩ 3) (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨158,36⟩ ⟨1,-8⟩ 4))))))
private theorem c_20 : checkTwoVarTree true (212992) (966656) (16384) (16384) (-933888) (409600) (16384) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 .skip (.leaf ⟨-1,6⟩ ⟨140,30⟩ ⟨1,0⟩ 3)) (.leaf ⟨-2,5⟩ ⟨162,34⟩ ⟨1,-2⟩ 6)) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨-1,11⟩ ⟨160,0⟩ ⟨1,0⟩ 2) (.leaf ⟨1,8⟩ ⟨122,-22⟩ ⟨0,-1⟩ 3)))))
private theorem c_21 : checkTwoVarTree true (245760) (966656) (16384) (16384) (-933888) (409600) (16384) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-933888) (409600) (16384) (16384) t_22 = true := combine_splitX2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitY2 t_19 t_22
private theorem c_23 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-933888) (409600) (16384) (16384) t_23 = true := combine_splitY2 (by decide) c_19 c_22
private def t_24 : TwoVarTree := .splitX3 t_18 t_23
private theorem c_24 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-950272) (409600) (32768) (16384) t_24 = true := combine_splitX3 (by decide) c_18 c_23
private def t_25 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨-1,11⟩ ⟨164,8⟩ ⟨1,0⟩ 3))) .skip))))
private theorem c_25 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-950272) (442368) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-950272) (425984) (32768) (32768) t_26 = true := combine_splitY3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitX2 t_17 t_26
private theorem c_27 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-950272) (425984) (32768) (32768) t_27 = true := combine_splitX2 (by decide) c_17 c_26
private def t_28 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,8⟩ ⟨202,-4⟩ ⟨1,-1⟩ 5) .skip) (.leaf ⟨0,5⟩ ⟨210,26⟩ ⟨0,-4⟩ 3)) (.leaf ⟨1,8⟩ ⟨128,0⟩ ⟨1,0⟩ 7))) (.splitX3 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨104,40⟩ ⟨2,-4⟩ 5)) .skip)))
private theorem c_28 : checkTwoVarTree true (147456) (991232) (16384) (8192) (-950272) (425984) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨1,4⟩ ⟨122,-26⟩ ⟨0,-1⟩ 5)) (.splitX2 (.leaf ⟨0,3⟩ ⟨172,6⟩ ⟨1,-1⟩ 4) (.splitY2 (.leaf ⟨1,8⟩ ⟨152,-16⟩ ⟨0,-1⟩ 5) (.leaf ⟨1,8⟩ ⟨176,-28⟩ ⟨0,-1⟩ 4)))) (.splitX3 .skip (.splitX2 (.leaf ⟨0,5⟩ ⟨210,20⟩ ⟨2,-1⟩ 4) (.leaf ⟨0,4⟩ ⟨208,6⟩ ⟨1,-1⟩ 4))))
private theorem c_29 : checkTwoVarTree true (147456) (1007616) (16384) (8192) (-950272) (425984) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (147456) (999424) (16384) (16384) (-950272) (425984) (32768) (32768) t_30 = true := combine_splitY2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨112,24⟩ ⟨1,-4⟩ 3)) (.splitX3 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨178,4⟩ ⟨-1,-11⟩ 2)) .skip) (.leaf ⟨1,2⟩ ⟨100,-34⟩ ⟨0,-1⟩ 3))))
private theorem c_31 : checkTwoVarTree true (180224) (991232) (16384) (8192) (-950272) (425984) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,3⟩ ⟨196,-48⟩ ⟨-2,-5⟩ 3) (.leaf ⟨1,4⟩ ⟨138,-50⟩ ⟨0,-1⟩ 5)) (.splitX2 (.splitY2 (.leaf ⟨2,0⟩ ⟨218,-20⟩ ⟨-2,-7⟩ 3) (.leaf ⟨1,0⟩ ⟨202,0⟩ ⟨-2,-9⟩ 3)) (.leaf ⟨1,0⟩ ⟨190,32⟩ ⟨2,-9⟩ 2))) (.leaf ⟨1,0⟩ ⟨184,-18⟩ ⟨-2,-11⟩ 7))
private theorem c_32 : checkTwoVarTree true (180224) (1007616) (16384) (8192) (-950272) (425984) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (180224) (999424) (16384) (16384) (-950272) (425984) (32768) (32768) t_33 = true := combine_splitY2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitX2 t_30 t_33
private theorem c_34 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-950272) (425984) (32768) (32768) t_34 = true := combine_splitX2 (by decide) c_30 c_33
private def t_35 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,3⟩ ⟨178,6⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,5⟩ ⟨162,-8⟩ ⟨0,-1⟩ 3)) (.leaf ⟨1,8⟩ ⟨190,-32⟩ ⟨0,-1⟩ 5)) (.leaf ⟨0,4⟩ ⟨186,-20⟩ ⟨0,-1⟩ 7)) (.leaf ⟨0,1⟩ ⟨154,76⟩ ⟨2,-6⟩ 4)) (.leaf ⟨0,1⟩ ⟨188,56⟩ ⟨0,-5⟩ 3)) (.leaf ⟨1,1⟩ ⟨192,-72⟩ ⟨0,-1⟩ 4))
private theorem c_35 : checkTwoVarTree true (163840) (1032192) (32768) (16384) (-950272) (425984) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitY2 t_34 t_35
private theorem c_36 : checkTwoVarTree true (163840) (1015808) (32768) (32768) (-950272) (425984) (32768) (32768) t_36 = true := combine_splitY2 (by decide) c_34 c_35
private def t_37 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨150,16⟩ ⟨1,-8⟩ 3) (.leaf ⟨1,13⟩ ⟨166,-16⟩ ⟨1,0⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨2,13⟩ ⟨156,-28⟩ ⟨1,0⟩ 3) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨180,60⟩ ⟨1,-8⟩ 6))) (.leaf ⟨-2,7⟩ ⟨202,34⟩ ⟨1,-2⟩ 2)))) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨138,16⟩ ⟨1,-8⟩ 5)))
private theorem c_37 : checkTwoVarTree true (212992) (991232) (16384) (8192) (-950272) (425984) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨-1,6⟩ ⟨168,20⟩ ⟨1,0⟩ 3) (.leaf ⟨0,1⟩ ⟨160,82⟩ ⟨1,-1⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨-1,6⟩ ⟨154,0⟩ ⟨1,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨2,9⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨2,3⟩ ⟨164,-88⟩ ⟨0,-1⟩ 2)) (.leaf ⟨0,1⟩ ⟨156,44⟩ ⟨0,-4⟩ 4))))
private theorem c_38 : checkTwoVarTree true (212992) (1007616) (16384) (8192) (-950272) (425984) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY2 t_37 t_38
private theorem c_39 : checkTwoVarTree true (212992) (999424) (16384) (16384) (-950272) (425984) (32768) (32768) t_39 = true := combine_splitY2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := (.splitX3 (.leaf ⟨-1,11⟩ ⟨180,2⟩ ⟨1,0⟩ 4) (.splitX2 (.leaf ⟨-1,11⟩ ⟨164,-12⟩ ⟨1,0⟩ 5) (.splitY2 (.splitY3 (.leaf ⟨-1,8⟩ ⟨124,-16⟩ ⟨0,-1⟩ 4) (.splitX3 (.leaf ⟨-1,8⟩ ⟨128,-16⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,3⟩ ⟨202,28⟩ ⟨0,-4⟩ 3))) (.leaf ⟨0,1⟩ ⟨196,14⟩ ⟨0,-8⟩ 5))))
private theorem c_40 : checkTwoVarTree true (245760) (991232) (16384) (8192) (-950272) (409600) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨-1,11⟩ ⟨154,0⟩ ⟨1,0⟩ 3) (.splitY3 (.leaf ⟨-1,11⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,1⟩ ⟨152,22⟩ ⟨0,-8⟩ 6))) (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,-5⟩ 3) (.splitY3 (.leaf ⟨0,1⟩ ⟨148,22⟩ ⟨0,-5⟩ 4) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨186,12⟩ ⟨-1,-9⟩ 4))))))
private theorem c_41 : checkTwoVarTree true (245760) (991232) (16384) (8192) (-950272) (442368) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY3 t_40 t_41
private theorem c_42 : checkTwoVarTree true (245760) (991232) (16384) (8192) (-950272) (425984) (32768) (32768) t_42 = true := combine_splitY3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,6⟩ ⟨122,-8⟩ ⟨0,-1⟩ 4) (.leaf ⟨-1,8⟩ ⟨152,-26⟩ ⟨0,-1⟩ 4)) (.leaf ⟨0,1⟩ ⟨200,44⟩ ⟨0,-4⟩ 6)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨-2,5⟩ ⟨218,58⟩ ⟨2,-2⟩ 2)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-9⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-9⟩ 4) (.leaf ⟨1,4⟩ ⟨160,-30⟩ ⟨0,-1⟩ 2))))
private theorem c_43 : checkTwoVarTree true (245760) (1007616) (16384) (8192) (-950272) (425984) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitY2 t_42 t_43
private theorem c_44 : checkTwoVarTree true (245760) (999424) (16384) (16384) (-950272) (425984) (32768) (32768) t_44 = true := combine_splitY2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .splitX2 t_39 t_44
private theorem c_45 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-950272) (425984) (32768) (32768) t_45 = true := combine_splitX2 (by decide) c_39 c_44
private def t_46 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,3⟩ ⟨196,-56⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,1⟩ ⟨188,68⟩ ⟨0,-3⟩ 4)) .skip) (.leaf ⟨1,13⟩ ⟨128,0⟩ ⟨0,0⟩ 6))
private theorem c_46 : checkTwoVarTree true (229376) (1032192) (32768) (16384) (-950272) (425984) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitY2 t_45 t_46
private theorem c_47 : checkTwoVarTree true (229376) (1015808) (32768) (32768) (-950272) (425984) (32768) (32768) t_47 = true := combine_splitY2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .splitX2 t_36 t_47
private theorem c_48 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (-950272) (425984) (32768) (32768) t_48 = true := combine_splitX2 (by decide) c_36 c_47
private def t_49 : TwoVarTree := .splitY2 t_27 t_48
private theorem c_49 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-950272) (425984) (32768) (32768) t_49 = true := combine_splitY2 (by decide) c_27 c_48
private def t_50 : TwoVarTree := .splitX3 t_16 t_49
private theorem c_50 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-983040) (425984) (65536) (32768) t_50 = true := combine_splitX3 (by decide) c_16 c_49
private def t_51 : TwoVarTree := .skip
private theorem c_51 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-1015808) (491520) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .skip
private theorem c_52 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-950272) (491520) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,5⟩ ⟨200,40⟩ ⟨2,0⟩ 3) (.leaf ⟨0,5⟩ ⟨214,12⟩ ⟨0,-2⟩ 4))) .skip)) (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,8⟩ ⟨176,-30⟩ ⟨0,-1⟩ 4)) (.splitY2 (.leaf ⟨0,5⟩ ⟨186,-20⟩ ⟨-3,-6⟩ 4) (.leaf ⟨1,4⟩ ⟨158,-52⟩ ⟨0,-1⟩ 2)))) .skip)))
private theorem c_53 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-950272) (491520) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨126,72⟩ ⟨1,0⟩ 6) (.leaf ⟨0,1⟩ ⟨176,72⟩ ⟨1,-4⟩ 4)) (.splitY2 (.leaf ⟨1,2⟩ ⟨170,-72⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨192,56⟩ ⟨-1,-5⟩ 3)))
private theorem c_54 : checkTwoVarTree true (163840) (1032192) (32768) (16384) (-950272) (491520) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY2 t_53 t_54
private theorem c_55 : checkTwoVarTree true (163840) (1015808) (32768) (32768) (-950272) (491520) (32768) (32768) t_55 = true := combine_splitY2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨2,3⟩ ⟨158,-78⟩ ⟨0,-1⟩ 3)) (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨-1,6⟩ ⟨128,0⟩ ⟨1,0⟩ 3)) (.splitY2 .skip (.leaf ⟨-1,8⟩ ⟨150,-20⟩ ⟨0,-1⟩ 4)))) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨-1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 7)) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨156,62⟩ ⟨0,-4⟩ 7))))) (.splitX2 (.leaf ⟨0,1⟩ ⟨192,76⟩ ⟨1,-1⟩ 7) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨-1,5⟩ ⟨64,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨0,1⟩ ⟨192,76⟩ ⟨0,-4⟩ 3)) .skip)))
private theorem c_56 : checkTwoVarTree true (229376) (1015808) (32768) (32768) (-950272) (491520) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitX2 t_55 t_56
private theorem c_57 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (-950272) (491520) (32768) (32768) t_57 = true := combine_splitX2 (by decide) c_55 c_56
private def t_58 : TwoVarTree := .splitY2 t_52 t_57
private theorem c_58 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-950272) (491520) (32768) (32768) t_58 = true := combine_splitY2 (by decide) c_52 c_57
private def t_59 : TwoVarTree := .splitX3 t_51 t_58
private theorem c_59 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-983040) (491520) (65536) (32768) t_59 = true := combine_splitX3 (by decide) c_51 c_58
private def t_60 : TwoVarTree := .splitY3 t_50 t_59
private theorem c_60 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-983040) (458752) (65536) (65536) t_60 = true := combine_splitY3 (by decide) c_50 c_59
private def t_61 : TwoVarTree := .splitX2 t_15 t_60
private theorem c_61 : checkTwoVarTree true (131072) (983040) (131072) (65536) (-983040) (458752) (65536) (65536) t_61 = true := combine_splitX2 (by decide) c_15 c_60
private def t_62 : TwoVarTree := .splitY2 t_0 t_61
private theorem c_62 : checkTwoVarTree true (131072) (917504) (131072) (131072) (-983040) (458752) (65536) (65536) t_62 = true := combine_splitY2 (by decide) c_0 c_61

def s3_tree_205 : TwoVarTree := t_62
theorem s3_cert_205 : checkTwoVarTree true (131072) (917504) (131072) (131072) (-983040) (458752) (65536) (65536) s3_tree_205 = true := c_62

end DualSmale
