import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨146,0⟩ ⟨1,-1⟩ 4))) .skip)))) .skip))
private theorem c_0 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-1015808) (163840) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨180,86⟩ ⟨2,-1⟩ 6) (.leaf ⟨1,1⟩ ⟨154,12⟩ ⟨1,0⟩ 3)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨90,-36⟩ ⟨0,-1⟩ 4)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨216,42⟩ ⟨2,-3⟩ 3))) (.leaf ⟨1,1⟩ ⟨148,32⟩ ⟨1,-1⟩ 3))))
private theorem c_1 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-1015808) (147456) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨210,74⟩ ⟨2,-3⟩ 3)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨172,26⟩ ⟨1,-2⟩ 4))) (.leaf ⟨1,2⟩ ⟨192,44⟩ ⟨1,-1⟩ 4)) (.splitY3 (.splitY2 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨94,56⟩ ⟨1,-1⟩ 4)) (.leaf ⟨0,1⟩ ⟨92,56⟩ ⟨1,-1⟩ 4)) (.splitX3 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨166,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨1,1⟩ ⟨218,66⟩ ⟨3,-3⟩ 5)))))
private theorem c_2 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-1015808) (180224) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-1015808) (163840) (32768) (32768) t_3 = true := combine_splitY3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨70,2⟩ ⟨1,-1⟩ 4) (.splitY3 (.leaf ⟨1,2⟩ ⟨134,-4⟩ ⟨0,-3⟩ 4) (.splitX3 (.leaf ⟨1,2⟩ ⟨202,66⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,1⟩ ⟨194,-48⟩ ⟨0,-2⟩ 3)))) (.splitY2 (.leaf ⟨1,2⟩ ⟨200,30⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨128,90⟩ ⟨1,-1⟩ 4)))
private theorem c_4 : checkTwoVarTree true (32768) (1032192) (32768) (16384) (-1015808) (163840) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (32768) (1015808) (32768) (32768) (-1015808) (163840) (32768) (32768) t_5 = true := combine_splitY2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨156,0⟩ ⟨1,-1⟩ 4))) .skip)) (.splitX2 (.leaf ⟨1,1⟩ ⟨158,14⟩ ⟨1,0⟩ 8) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨164,20⟩ ⟨2,-3⟩ 4) (.leaf ⟨1,1⟩ ⟨172,-24⟩ ⟨1,-2⟩ 3)) (.leaf ⟨1,0⟩ ⟨180,16⟩ ⟨1,-1⟩ 3))))
private theorem c_6 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-1015808) (147456) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨136,10⟩ ⟨1,0⟩ 3) (.splitX3 .skip (.leaf ⟨1,2⟩ ⟨200,6⟩ ⟨1,-1⟩ 3))) (.leaf ⟨1,2⟩ ⟨214,2⟩ ⟨1,-1⟩ 4)) (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨1,0⟩ ⟨150,26⟩ ⟨2,-3⟩ 3) (.leaf ⟨1,0⟩ ⟨134,0⟩ ⟨1,-2⟩ 4)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨202,8⟩ ⟨1,-2⟩ 4))) (.leaf ⟨1,0⟩ ⟨176,10⟩ ⟨1,-2⟩ 4))))
private theorem c_7 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-1015808) (180224) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY3 t_6 t_7
private theorem c_8 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-1015808) (163840) (32768) (32768) t_8 = true := combine_splitY3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨162,10⟩ ⟨1,-1⟩ 5) (.splitY2 (.leaf ⟨1,0⟩ ⟨168,24⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,2⟩ ⟨132,-66⟩ ⟨0,-1⟩ 5)))
private theorem c_9 : checkTwoVarTree true (98304) (1032192) (32768) (16384) (-1015808) (163840) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (98304) (1015808) (32768) (32768) (-1015808) (163840) (32768) (32768) t_10 = true := combine_splitY2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitX2 t_5 t_10
private theorem c_11 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-1015808) (163840) (32768) (32768) t_11 = true := combine_splitX2 (by decide) c_5 c_10
private def t_12 : TwoVarTree := .splitY2 t_0 t_11
private theorem c_12 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-1015808) (163840) (32768) (32768) t_12 = true := combine_splitY2 (by decide) c_0 c_11
private def t_13 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX2 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨218,74⟩ ⟨4,-5⟩ 3)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨218,66⟩ ⟨4,-5⟩ 2))) (.splitX3 .skip (.leaf ⟨124,-48⟩ ⟨-6,-6⟩ ⟨1,1⟩ 2))) (.leaf ⟨1,1⟩ ⟨218,74⟩ ⟨4,-5⟩ 4)) (.splitY2 (.splitY3 (.splitX2 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨86,-32⟩ ⟨0,-1⟩ 3)) (.leaf ⟨2,1⟩ ⟨136,-16⟩ ⟨1,0⟩ 3)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨182,16⟩ ⟨1,-2⟩ 4))) (.leaf ⟨1,1⟩ ⟨66,0⟩ ⟨1,-1⟩ 2))))
private theorem c_13 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-966656) (147456) (16384) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_14 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-933888) (147456) (16384) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX3 t_13 t_14
private theorem c_15 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-950272) (147456) (32768) (16384) t_15 = true := combine_splitX3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨212,80⟩ ⟨4,-5⟩ 4)) (.splitX3 .skip (.leaf ⟨1,3⟩ ⟨216,90⟩ ⟨3,-4⟩ 4))) (.leaf ⟨1,1⟩ ⟨154,66⟩ ⟨2,-1⟩ 3)) (.splitY3 (.splitY2 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,1⟩ 3)) (.leaf ⟨1,1⟩ ⟨206,46⟩ ⟨2,-3⟩ 4)) (.splitX3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨170,16⟩ ⟨1,-1⟩ 2) (.leaf ⟨1,1⟩ ⟨196,50⟩ ⟨2,-3⟩ 3))) (.leaf ⟨1,1⟩ ⟨63,2⟩ ⟨1,-1⟩ 3)))))
private theorem c_16 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-966656) (180224) (16384) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨1,1⟩ ⟨218,90⟩ ⟨3,-4⟩ 4) (.leaf ⟨1,1⟩ ⟨216,52⟩ ⟨1,-1⟩ 5)))
private theorem c_17 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-933888) (180224) (16384) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX3 t_16 t_17
private theorem c_18 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-950272) (180224) (32768) (16384) t_18 = true := combine_splitX3 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitY3 t_15 t_18
private theorem c_19 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-950272) (163840) (32768) (32768) t_19 = true := combine_splitY3 (by decide) c_15 c_18
private def t_20 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨132,-10⟩ ⟨0,-4⟩ ⟨1,1⟩ 2))) .skip))
private theorem c_20 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-966656) (147456) (16384) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨150,-14⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,1⟩ ⟨140,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨1,1⟩ ⟨194,-4⟩ ⟨1,-2⟩ 4))
private theorem c_21 : checkTwoVarTree true (81920) (966656) (16384) (16384) (-966656) (147456) (16384) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨136,-16⟩ ⟨1,-2⟩ 4) (.splitY3 (.leaf ⟨1,1⟩ ⟨152,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,1⟩ ⟨172,32⟩ ⟨2,-3⟩ 3))) (.splitY2 (.leaf ⟨1,1⟩ ⟨132,-16⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,1⟩ ⟨122,0⟩ ⟨1,-2⟩ 4))) (.leaf ⟨1,1⟩ ⟨176,0⟩ ⟨1,-2⟩ 6))
private theorem c_22 : checkTwoVarTree true (114688) (966656) (16384) (16384) (-966656) (147456) (16384) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (98304) (966656) (32768) (16384) (-966656) (147456) (16384) (16384) t_23 = true := combine_splitX2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitY2 t_20 t_23
private theorem c_24 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-966656) (147456) (16384) (16384) t_24 = true := combine_splitY2 (by decide) c_20 c_23
private def t_25 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨0,3⟩ ⟨138,20⟩ ⟨1,-2⟩ 5) (.leaf ⟨1,1⟩ ⟨202,46⟩ ⟨1,-1⟩ 5)))
private theorem c_25 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-933888) (147456) (16384) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-950272) (147456) (32768) (16384) t_26 = true := combine_splitX3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .skip
private theorem c_27 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-966656) (180224) (16384) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitY3 (.splitX2 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨182,2⟩ ⟨1,-3⟩ 3)) (.leaf ⟨1,1⟩ ⟨184,32⟩ ⟨2,-3⟩ 4)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,2⟩ ⟨142,6⟩ ⟨1,-1⟩ 2) (.splitY2 .skip (.splitX2 (.leaf ⟨4,7⟩ ⟨218,-42⟩ ⟨1,-1⟩ 2) (.leaf ⟨0,1⟩ ⟨96,38⟩ ⟨2,-3⟩ 3))))))
private theorem c_28 : checkTwoVarTree true (81920) (958464) (16384) (8192) (-966656) (180224) (16384) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitX2 (.leaf ⟨1,3⟩ ⟨186,4⟩ ⟨1,-1⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨156,32⟩ ⟨2,-3⟩ 3) (.splitY3 (.leaf ⟨1,1⟩ ⟨216,2⟩ ⟨1,-2⟩ 2) (.leaf ⟨1,2⟩ ⟨76,-22⟩ ⟨0,-1⟩ 3))))
private theorem c_29 : checkTwoVarTree true (81920) (974848) (16384) (8192) (-966656) (180224) (16384) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (81920) (966656) (16384) (16384) (-966656) (180224) (16384) (16384) t_30 = true := combine_splitY2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨1,1⟩ ⟨160,-14⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,1⟩ ⟨122,0⟩ ⟨1,-2⟩ 6)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨186,0⟩ ⟨1,-2⟩ 4))) (.leaf ⟨1,1⟩ ⟨212,-6⟩ ⟨1,-2⟩ 5))
private theorem c_31 : checkTwoVarTree true (114688) (966656) (16384) (16384) (-966656) (180224) (16384) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (98304) (966656) (32768) (16384) (-966656) (180224) (16384) (16384) t_32 = true := combine_splitX2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .splitY2 t_27 t_32
private theorem c_33 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-966656) (180224) (16384) (16384) t_33 = true := combine_splitY2 (by decide) c_27 c_32
private def t_34 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨-5,-11⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨3,5⟩ ⟨218,-58⟩ ⟨1,-1⟩ 4) (.splitY2 (.leaf ⟨1,1⟩ ⟨216,24⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,1⟩ ⟨190,38⟩ ⟨1,-3⟩ 4))))
private theorem c_34 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-933888) (180224) (16384) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX3 t_33 t_34
private theorem c_35 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-950272) (180224) (32768) (16384) t_35 = true := combine_splitX3 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitY3 t_26 t_35
private theorem c_36 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-950272) (163840) (32768) (32768) t_36 = true := combine_splitY3 (by decide) c_26 c_35
private def t_37 : TwoVarTree := .splitX2 t_19 t_36
private theorem c_37 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-950272) (163840) (32768) (32768) t_37 = true := combine_splitX2 (by decide) c_19 c_36
private def t_38 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨218,-36⟩ ⟨0,-3⟩ 4) (.leaf ⟨1,1⟩ ⟨154,-26⟩ ⟨0,-2⟩ 4)) (.leaf ⟨1,1⟩ ⟨154,-68⟩ ⟨0,-1⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨132,-64⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,1⟩ ⟨218,40⟩ ⟨1,-1⟩ 3)) (.leaf ⟨1,2⟩ ⟨154,-50⟩ ⟨0,-1⟩ 4)))
private theorem c_38 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-950272) (163840) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨47,10⟩ ⟨0,-1⟩ 4) (.splitX3 (.leaf ⟨1,1⟩ ⟨160,-80⟩ ⟨-2,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 2))) (.leaf ⟨0,1⟩ ⟨68,1⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,1⟩ ⟨162,16⟩ ⟨0,-1⟩ 3))
private theorem c_39 : checkTwoVarTree true (32768) (1032192) (32768) (16384) (-950272) (163840) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitY2 t_38 t_39
private theorem c_40 : checkTwoVarTree true (32768) (1015808) (32768) (32768) (-950272) (163840) (32768) (32768) t_40 = true := combine_splitY2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨194,34⟩ ⟨1,0⟩ 3) (.splitY3 (.leaf ⟨0,3⟩ ⟨206,-2⟩ ⟨0,-3⟩ 4) (.leaf ⟨0,1⟩ ⟨190,42⟩ ⟨1,-3⟩ 3))) (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨184,56⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,1⟩ ⟨218,30⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,1⟩ ⟨214,48⟩ ⟨1,-1⟩ 3))) (.splitX2 (.leaf ⟨4,13⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨5,12⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_41 : checkTwoVarTree true (98304) (1015808) (32768) (32768) (-950272) (163840) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX2 t_40 t_41
private theorem c_42 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-950272) (163840) (32768) (32768) t_42 = true := combine_splitX2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitY2 t_37 t_42
private theorem c_43 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-950272) (163840) (32768) (32768) t_43 = true := combine_splitY2 (by decide) c_37 c_42
private def t_44 : TwoVarTree := .splitX3 t_12 t_43
private theorem c_44 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-983040) (163840) (65536) (32768) t_44 = true := combine_splitX3 (by decide) c_12 c_43
private def t_45 : TwoVarTree := .skip
private theorem c_45 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-1015808) (229376) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨166,26⟩ ⟨1,-2⟩ 4)) (.splitY3 (.splitX3 .skip (.leaf ⟨1,2⟩ ⟨184,38⟩ ⟨1,-1⟩ 5)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨160,0⟩ ⟨1,0⟩ 4)))))) (.splitX3 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨186,24⟩ ⟨1,-2⟩ 3))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨154,14⟩ ⟨1,-1⟩ 2) (.leaf ⟨1,1⟩ ⟨134,2⟩ ⟨0,-2⟩ 2))))) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨156,10⟩ ⟨1,0⟩ 4))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨152,16⟩ ⟨1,0⟩ 4)))))))
private theorem c_46 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-1015808) (229376) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨146,8⟩ ⟨1,0⟩ 5) (.leaf ⟨1,2⟩ ⟨206,14⟩ ⟨1,-1⟩ 4)) (.splitY2 (.leaf ⟨1,1⟩ ⟨144,2⟩ ⟨1,0⟩ 4) (.leaf ⟨1,0⟩ ⟨200,60⟩ ⟨2,-5⟩ 3)))
private theorem c_47 : checkTwoVarTree true (32768) (1032192) (32768) (16384) (-1015808) (229376) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitY2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (32768) (1015808) (32768) (32768) (-1015808) (229376) (32768) (32768) t_48 = true := combine_splitY2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY3 (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨1,3⟩ ⟨208,12⟩ ⟨1,-3⟩ 3) (.leaf ⟨1,0⟩ ⟨158,10⟩ ⟨1,-3⟩ 3))) (.leaf ⟨1,1⟩ ⟨200,20⟩ ⟨1,-1⟩ 3)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨194,-6⟩ ⟨1,-2⟩ 3)))) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨2,3⟩ ⟨156,-14⟩ ⟨1,0⟩ 3)) (.splitX3 .skip (.leaf ⟨2,3⟩ ⟨144,-20⟩ ⟨1,0⟩ 3))) (.leaf ⟨2,3⟩ ⟨168,2⟩ ⟨1,0⟩ 3))))
private theorem c_49 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-1015808) (212992) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨216,0⟩ ⟨0,-4⟩ 5))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨160,10⟩ ⟨1,0⟩ 3)))) (.splitY3 (.splitX3 .skip (.leaf ⟨2,3⟩ ⟨164,4⟩ ⟨1,0⟩ 4)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨146,-4⟩ ⟨1,-1⟩ 5)))))
private theorem c_50 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-1015808) (245760) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY3 t_49 t_50
private theorem c_51 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-1015808) (229376) (32768) (32768) t_51 = true := combine_splitY3 (by decide) c_49 c_50
private def t_52 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨154,4⟩ ⟨1,0⟩ 3) (.splitY3 (.leaf ⟨0,3⟩ ⟨162,16⟩ ⟨1,-2⟩ 7) (.leaf ⟨0,3⟩ ⟨202,90⟩ ⟨2,-2⟩ 3))) (.splitY2 (.leaf ⟨1,0⟩ ⟨176,-2⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,2⟩ ⟨124,-18⟩ ⟨0,-1⟩ 4)))
private theorem c_52 : checkTwoVarTree true (98304) (1032192) (32768) (16384) (-1015808) (229376) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitY2 t_51 t_52
private theorem c_53 : checkTwoVarTree true (98304) (1015808) (32768) (32768) (-1015808) (229376) (32768) (32768) t_53 = true := combine_splitY2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitX2 t_48 t_53
private theorem c_54 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-1015808) (229376) (32768) (32768) t_54 = true := combine_splitX2 (by decide) c_48 c_53
private def t_55 : TwoVarTree := .splitY2 t_45 t_54
private theorem c_55 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-1015808) (229376) (32768) (32768) t_55 = true := combine_splitY2 (by decide) c_45 c_54
private def t_56 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,2⟩ ⟨206,56⟩ ⟨1,-1⟩ 2) (.leaf ⟨1,0⟩ ⟨190,68⟩ ⟨3,-9⟩ 4)))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨186,36⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,2⟩ ⟨202,72⟩ ⟨3,-7⟩ 2))))) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨154,44⟩ ⟨1,0⟩ 3))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨94,52⟩ ⟨1,-2⟩ 8))))))
private theorem c_56 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-966656) (212992) (16384) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨128,0⟩ ⟨-1,-13⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,-13⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,-13⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,-13⟩ ⟨0,0⟩ 2))))) (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨32,0⟩ ⟨0,-3⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,-13⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨32,0⟩ ⟨0,-3⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨1,3⟩ ⟨214,24⟩ ⟨1,-2⟩ 3))))))
private theorem c_57 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-933888) (212992) (16384) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨176,16⟩ ⟨0,-4⟩ 3) (.leaf ⟨1,1⟩ ⟨204,68⟩ ⟨1,-3⟩ 3)) (.splitX2 (.leaf ⟨1,3⟩ ⟨218,6⟩ ⟨-1,-5⟩ 3) (.leaf ⟨1,1⟩ ⟨218,28⟩ ⟨0,-4⟩ 3))) (.splitY2 (.leaf ⟨1,1⟩ ⟨204,42⟩ ⟨1,-3⟩ 5) (.leaf ⟨1,1⟩ ⟨178,64⟩ ⟨1,0⟩ 2)))
private theorem c_58 : checkTwoVarTree true (32768) (966656) (32768) (16384) (-933888) (212992) (16384) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitY2 t_57 t_58
private theorem c_59 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-933888) (212992) (16384) (16384) t_59 = true := combine_splitY2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := .splitX3 t_56 t_59
private theorem c_60 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-950272) (212992) (32768) (16384) t_60 = true := combine_splitX3 (by decide) c_56 c_59
private def t_61 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨182,24⟩ ⟨0,-3⟩ 7))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨182,36⟩ ⟨1,-1⟩ 8)))) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨176,60⟩ ⟨2,-1⟩ 3))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨162,4⟩ ⟨1,-2⟩ 3))))))
private theorem c_61 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-966656) (245760) (16384) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,-13⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,-13⟩ ⟨0,0⟩ 4))) (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,-13⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨32,0⟩ ⟨0,-3⟩ ⟨0,0⟩ 5))))) (.splitX2 (.splitY2 (.leaf ⟨2,3⟩ ⟨174,-6⟩ ⟨1,-2⟩ 7) (.leaf ⟨1,1⟩ ⟨214,4⟩ ⟨0,-4⟩ 4)) (.splitY2 (.leaf ⟨1,3⟩ ⟨212,90⟩ ⟨2,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨106,70⟩ ⟨1,-2⟩ 5))))
private theorem c_62 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-933888) (245760) (16384) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitX3 t_61 t_62
private theorem c_63 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-950272) (245760) (32768) (16384) t_63 = true := combine_splitX3 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitY3 t_60 t_63
private theorem c_64 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-950272) (229376) (32768) (32768) t_64 = true := combine_splitY3 (by decide) c_60 c_63
private def t_65 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 (.splitX3 .skip (.leaf ⟨1,2⟩ ⟨154,14⟩ ⟨1,-1⟩ 3)) (.leaf ⟨3,6⟩ ⟨162,2⟩ ⟨1,0⟩ 3)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨216,-14⟩ ⟨0,-5⟩ 5)))) (.splitY3 (.splitY2 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨154,10⟩ ⟨1,-1⟩ 3)) (.leaf ⟨2,3⟩ ⟨204,-42⟩ ⟨1,-1⟩ 3)) (.splitX3 (.splitY2 .skip (.leaf ⟨2,3⟩ ⟨190,-26⟩ ⟨1,-1⟩ 3)) (.leaf ⟨2,3⟩ ⟨210,-42⟩ ⟨1,-1⟩ 6)))))
private theorem c_65 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-966656) (212992) (16384) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨146,10⟩ ⟨1,-1⟩ 3) (.splitX3 .skip (.leaf ⟨3,4⟩ ⟨202,-64⟩ ⟨0,-3⟩ 3))) (.leaf ⟨2,5⟩ ⟨146,-16⟩ ⟨0,-4⟩ 5)) (.leaf ⟨1,1⟩ ⟨208,70⟩ ⟨3,-4⟩ 3)))
private theorem c_66 : checkTwoVarTree true (81920) (933888) (16384) (16384) (-933888) (212992) (16384) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨-5,-12⟩ ⟨0,0⟩ 2)) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨8,-49⟩ ⟨0,0⟩ 6)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))) (.splitX2 (.leaf ⟨1,1⟩ ⟨180,4⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,1⟩ ⟨154,10⟩ ⟨1,-1⟩ 3)))
private theorem c_67 : checkTwoVarTree true (114688) (933888) (16384) (16384) (-933888) (212992) (16384) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitX2 t_66 t_67
private theorem c_68 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-933888) (212992) (16384) (16384) t_68 = true := combine_splitX2 (by decide) c_66 c_67
private def t_69 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨3,10⟩ ⟨174,-2⟩ ⟨1,0⟩ 4) (.leaf ⟨3,4⟩ ⟨186,-90⟩ ⟨0,-3⟩ 3)) (.splitX2 (.leaf ⟨3,7⟩ ⟨144,-18⟩ ⟨0,-1⟩ 2) (.leaf ⟨1,3⟩ ⟨198,6⟩ ⟨0,-3⟩ 3))) (.splitY2 (.leaf ⟨1,1⟩ ⟨204,32⟩ ⟨1,-2⟩ 5) (.leaf ⟨2,6⟩ ⟨140,-4⟩ ⟨0,-3⟩ 6)))
private theorem c_69 : checkTwoVarTree true (98304) (966656) (32768) (16384) (-933888) (212992) (16384) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitY2 t_68 t_69
private theorem c_70 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-933888) (212992) (16384) (16384) t_70 = true := combine_splitY2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := .splitX3 t_65 t_70
private theorem c_71 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-950272) (212992) (32768) (16384) t_71 = true := combine_splitX3 (by decide) c_65 c_70
private def t_72 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨210,-8⟩ ⟨0,-5⟩ 6))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨53,-2⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,2⟩ ⟨180,0⟩ ⟨0,-5⟩ 4))))) (.splitY3 (.splitX3 .skip (.leaf ⟨2,3⟩ ⟨202,-42⟩ ⟨1,-1⟩ 8)) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨172,48⟩ ⟨3,-7⟩ 2) (.leaf ⟨1,1⟩ ⟨218,54⟩ ⟨2,-3⟩ 2)))))))
private theorem c_72 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-966656) (245760) (16384) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨202,8⟩ ⟨0,-8⟩ 4)) (.leaf ⟨1,1⟩ ⟨210,86⟩ ⟨3,-3⟩ 3))))) (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨-5,-12⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨214,50⟩ ⟨2,-3⟩ 3)))))
private theorem c_73 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-933888) (245760) (16384) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨3,6⟩ ⟨148,0⟩ ⟨1,0⟩ 3) (.splitX2 (.leaf ⟨1,1⟩ ⟨218,20⟩ ⟨0,-4⟩ 3) (.leaf ⟨1,1⟩ ⟨200,16⟩ ⟨0,-5⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨216,28⟩ ⟨1,-3⟩ 3) (.leaf ⟨1,1⟩ ⟨154,36⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,2⟩ ⟨118,38⟩ ⟨3,-4⟩ 2)))
private theorem c_74 : checkTwoVarTree true (98304) (966656) (32768) (16384) (-933888) (245760) (16384) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitY2 t_73 t_74
private theorem c_75 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-933888) (245760) (16384) (16384) t_75 = true := combine_splitY2 (by decide) c_73 c_74
private def t_76 : TwoVarTree := .splitX3 t_72 t_75
private theorem c_76 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-950272) (245760) (32768) (16384) t_76 = true := combine_splitX3 (by decide) c_72 c_75
private def t_77 : TwoVarTree := .splitY3 t_71 t_76
private theorem c_77 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-950272) (229376) (32768) (32768) t_77 = true := combine_splitY3 (by decide) c_71 c_76
private def t_78 : TwoVarTree := .splitX2 t_64 t_77
private theorem c_78 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-950272) (229376) (32768) (32768) t_78 = true := combine_splitX2 (by decide) c_64 c_77
private def t_79 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨202,38⟩ ⟨1,-2⟩ 3) (.leaf ⟨3,8⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨176,0⟩ ⟨0,-4⟩ 5)) (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨218,8⟩ ⟨-1,-5⟩ 6) (.leaf ⟨0,0⟩ ⟨50,-12⟩ ⟨-1,-3⟩ 2)) (.leaf ⟨1,0⟩ ⟨202,46⟩ ⟨0,-4⟩ 5)))
private theorem c_79 : checkTwoVarTree true (16384) (999424) (16384) (16384) (-950272) (229376) (32768) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitY2 (.leaf ⟨1,2⟩ ⟨194,66⟩ ⟨2,-1⟩ 4) (.splitY3 (.leaf ⟨1,0⟩ ⟨192,52⟩ ⟨1,0⟩ 3) (.leaf ⟨0,1⟩ ⟨126,90⟩ ⟨1,-2⟩ 5)))
private theorem c_80 : checkTwoVarTree true (49152) (999424) (16384) (16384) (-950272) (229376) (32768) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitX2 t_79 t_80
private theorem c_81 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-950272) (229376) (32768) (32768) t_81 = true := combine_splitX2 (by decide) c_79 c_80
private def t_82 : TwoVarTree := (.splitX2 (.leaf ⟨1,1⟩ ⟨218,-26⟩ ⟨0,-1⟩ 3) (.splitY2 (.leaf ⟨1,3⟩ ⟨210,-42⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨218,84⟩ ⟨0,-2⟩ 3)))
private theorem c_82 : checkTwoVarTree true (32768) (1032192) (32768) (16384) (-950272) (229376) (32768) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitY2 t_81 t_82
private theorem c_83 : checkTwoVarTree true (32768) (1015808) (32768) (32768) (-950272) (229376) (32768) (32768) t_83 = true := combine_splitY2 (by decide) c_81 c_82
private def t_84 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨2,2⟩ ⟨218,-68⟩ ⟨0,-3⟩ 3) (.leaf ⟨0,1⟩ ⟨196,30⟩ ⟨0,-4⟩ 4)) (.splitX3 (.leaf ⟨3,3⟩ ⟨218,-42⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,3⟩ ⟨160,34⟩ ⟨0,-3⟩ 4))) (.leaf ⟨4,7⟩ ⟨192,-58⟩ ⟨0,-1⟩ 4))
private theorem c_84 : checkTwoVarTree true (81920) (999424) (16384) (16384) (-950272) (229376) (32768) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitY2 (.leaf ⟨1,1⟩ ⟨154,42⟩ ⟨1,-1⟩ 4) (.splitY3 (.splitX3 (.leaf ⟨5,11⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-3⟩ 2)) (.leaf ⟨0,1⟩ ⟨70,2⟩ ⟨0,-1⟩ 5)))
private theorem c_85 : checkTwoVarTree true (114688) (999424) (16384) (16384) (-950272) (229376) (32768) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitX2 t_84 t_85
private theorem c_86 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-950272) (229376) (32768) (32768) t_86 = true := combine_splitX2 (by decide) c_84 c_85
private def t_87 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,3⟩ ⟨32,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨218,74⟩ ⟨0,-3⟩ 4)) (.leaf ⟨0,1⟩ ⟨138,8⟩ ⟨0,-1⟩ 5))
private theorem c_87 : checkTwoVarTree true (98304) (1032192) (32768) (16384) (-950272) (229376) (32768) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitY2 t_86 t_87
private theorem c_88 : checkTwoVarTree true (98304) (1015808) (32768) (32768) (-950272) (229376) (32768) (32768) t_88 = true := combine_splitY2 (by decide) c_86 c_87
private def t_89 : TwoVarTree := .splitX2 t_83 t_88
private theorem c_89 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-950272) (229376) (32768) (32768) t_89 = true := combine_splitX2 (by decide) c_83 c_88
private def t_90 : TwoVarTree := .splitY2 t_78 t_89
private theorem c_90 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-950272) (229376) (32768) (32768) t_90 = true := combine_splitY2 (by decide) c_78 c_89
private def t_91 : TwoVarTree := .splitX3 t_55 t_90
private theorem c_91 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-983040) (229376) (65536) (32768) t_91 = true := combine_splitX3 (by decide) c_55 c_90
private def t_92 : TwoVarTree := .splitY3 t_44 t_91
private theorem c_92 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-983040) (196608) (65536) (65536) t_92 = true := combine_splitY3 (by decide) c_44 c_91

def s3_tree_189 : TwoVarTree := t_92
theorem s3_cert_189 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-983040) (196608) (65536) (65536) s3_tree_189 = true := c_92

end DualSmale
