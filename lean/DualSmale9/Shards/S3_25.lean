import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨2,-2⟩ ⟨182,28⟩ 6) (.leaf ⟨1,1⟩ ⟨-1,-4⟩ ⟨134,-6⟩ 5)) (.splitY3 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨170,-6⟩ 6) (.splitY2 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨192,-4⟩ 4) (.leaf ⟨2,3⟩ ⟨0,-1⟩ ⟨152,-18⟩ 3)))) (.splitX3 (.leafQ3 6) (.leafQ3 4)))
private theorem c_0 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (32768) (999424) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨0,-3⟩ ⟨158,10⟩ 4) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨140,-4⟩ 6)) (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨170,10⟩ 5)) (.splitY3 (.leaf ⟨2,3⟩ ⟨0,-1⟩ ⟨146,-18⟩ 5) (.splitY2 (.leaf ⟨2,3⟩ ⟨0,-1⟩ ⟨154,-18⟩ 3) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨148,-20⟩ 5))))
private theorem c_1 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (32768) (999424) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨130,-6⟩ 4) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨158,-6⟩ 4)) (.splitY3 (.leafQ3 6) (.leaf ⟨1,1⟩ ⟨-1,-3⟩ ⟨194,-18⟩ 4)))
private theorem c_2 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (32768) (999424) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (32768) (999424) (32768) (16384) t_3 = true := combine_splitX2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitY2 t_0 t_3
private theorem c_4 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (32768) (999424) (32768) (16384) t_4 = true := combine_splitY2 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨134,-6⟩ 3) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨162,-6⟩ 3)) (.splitY3 (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨134,-6⟩ 4) (.leaf ⟨1,2⟩ ⟨-1,-4⟩ ⟨218,-18⟩ 5))) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_5 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (32768) (1032192) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨160,-16⟩ 6) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨156,-32⟩ 6)) (.splitY3 (.leaf ⟨2,3⟩ ⟨0,-2⟩ ⟨138,-6⟩ 3) (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨196,-14⟩ 6))) (.splitX3 (.leafQ3 5) (.leafQ3 4)))
private theorem c_6 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (32768) (1032192) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (32768) (1032192) (32768) (16384) t_7 = true := combine_splitY2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitY3 t_4 t_7
private theorem c_8 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (32768) (1015808) (32768) (32768) t_8 = true := combine_splitY3 (by decide) c_4 c_7
private def t_9 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨2,-3⟩ ⟨218,84⟩ 4) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨124,-26⟩ 4)) (.leafQ3 5)) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_9 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (98304) (999424) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,3⟩ ⟨1,-1⟩ ⟨196,0⟩ 5)) (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨-1,-5⟩ ⟨174,-14⟩ 3))) (.leaf ⟨1,0⟩ ⟨4,-7⟩ ⟨136,52⟩ 4)) (.splitY3 (.splitY2 (.leafQ3 4) (.leaf ⟨1,1⟩ ⟨0,-3⟩ ⟨180,-12⟩ 4)) (.leafQ3 7))) (.splitX3 (.leafQ3 5) (.leafQ3 3)))
private theorem c_10 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (98304) (999424) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (98304) (999424) (32768) (16384) t_11 = true := combine_splitY2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 4))
private theorem c_12 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (98304) (1032192) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leaf ⟨1,1⟩ ⟨-3,-7⟩ ⟨184,-40⟩ 4)) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨162,-38⟩ 3)) (.splitY3 (.leafQ3 4) (.leafQ3 3))) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_13 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (98304) (1032192) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (98304) (1032192) (32768) (16384) t_14 = true := combine_splitY2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitY3 t_11 t_14
private theorem c_15 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (98304) (1015808) (32768) (32768) t_15 = true := combine_splitY3 (by decide) c_11 c_14
private def t_16 : TwoVarTree := .splitX3 t_8 t_15
private theorem c_16 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (65536) (1015808) (65536) (32768) t_16 = true := combine_splitX3 (by decide) c_8 c_15
private def t_17 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) .skip)) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 6) .skip)) .skip))
private theorem c_17 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (65536) (1015808) (65536) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX2 t_16 t_17
private theorem c_18 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (65536) (1015808) (65536) (32768) t_18 = true := combine_splitX2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨154,-16⟩ 5) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨152,-16⟩ 6)) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨174,-16⟩ 6)) (.splitY3 (.leaf ⟨2,3⟩ ⟨0,-1⟩ ⟨196,-18⟩ 4) (.leaf ⟨2,3⟩ ⟨0,-1⟩ ⟨218,-26⟩ 4))))
private theorem c_19 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (32768) (999424) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨1,-8⟩ ⟨176,-32⟩ 4) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨3,-8⟩ ⟨176,-28⟩ 3))) (.splitY2 (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨64,0⟩ 4) (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨128,0⟩ 8))) (.splitY3 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨146,-6⟩ 5) (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨4,-7⟩ ⟨180,32⟩ 3)) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨172,-16⟩ 5)))))
private theorem c_20 : checkTwoVarTree true (-983040) (491520) (65536) (32768) (32768) (999424) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitY2 t_19 t_20
private theorem c_21 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (32768) (999424) (32768) (16384) t_21 = true := combine_splitY2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨172,-32⟩ 6) (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitY3 (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨208,-6⟩ 5) (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨178,-34⟩ 7)))) (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,0⟩ ⟨1,-4⟩ ⟨208,-60⟩ 4)) (.splitY3 (.leaf ⟨1,0⟩ ⟨4,-7⟩ ⟨188,12⟩ 4) (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨170,-22⟩ 5)))))
private theorem c_22 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (32768) (1032192) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitY3 t_21 t_22
private theorem c_23 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (32768) (1015808) (32768) (32768) t_23 = true := combine_splitY3 (by decide) c_21 c_22
private def t_24 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨-3,-7⟩ ⟨176,-62⟩ 6) (.leaf ⟨1,0⟩ ⟨-1,-8⟩ ⟨204,-44⟩ 5)) (.splitY3 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨102,68⟩ 5) (.leafQ3 4))))
private theorem c_24 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (98304) (999424) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 4)) (.leaf ⟨2,3⟩ ⟨0,-3⟩ ⟨218,-34⟩ 4)) (.leaf ⟨2,3⟩ ⟨0,-1⟩ ⟨202,-42⟩ 4)) (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨0,4⟩ ⟨-1,-4⟩ ⟨196,26⟩ 8)) (.splitX2 .skip (.leafQ3 4))) (.leaf ⟨0,3⟩ ⟨0,-2⟩ ⟨202,54⟩ 7))))
private theorem c_25 : checkTwoVarTree true (-983040) (491520) (65536) (32768) (98304) (999424) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY2 t_24 t_25
private theorem c_26 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (98304) (999424) (32768) (16384) t_26 = true := combine_splitY2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 7) (.leafQ3 4))) (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨1,4⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨214,-42⟩ 5)) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 5)) (.leaf ⟨0,1⟩ ⟨1,-2⟩ ⟨132,44⟩ 4)))))
private theorem c_27 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (98304) (1032192) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitY3 t_26 t_27
private theorem c_28 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (98304) (1015808) (32768) (32768) t_28 = true := combine_splitY3 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitX3 t_23 t_28
private theorem c_29 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (65536) (1015808) (65536) (32768) t_29 = true := combine_splitX3 (by decide) c_23 c_28
private def t_30 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 5) (.leafQ3 4)) .skip)
private theorem c_30 : checkTwoVarTree true (-851968) (425984) (65536) (32768) (32768) (999424) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨150,-22⟩ 4)) (.splitY3 (.leaf ⟨1,1⟩ ⟨0,-2⟩ ⟨216,-16⟩ 8) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨188,-20⟩ 4))) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_31 : checkTwoVarTree true (-851968) (491520) (65536) (32768) (32768) (999424) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitY2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (32768) (999424) (32768) (16384) t_32 = true := combine_splitY2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) .skip) (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 4)) .skip))
private theorem c_33 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (32768) (1032192) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY3 t_32 t_33
private theorem c_34 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (32768) (1015808) (32768) (32768) t_34 = true := combine_splitY3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨154,-22⟩ 5) (.leaf ⟨2,3⟩ ⟨0,-1⟩ ⟨200,-56⟩ 4)) (.leafQ3 5)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_35 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (98304) (999424) (32768) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 5) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) .skip))
private theorem c_36 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (98304) (1032192) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitY3 t_35 t_36
private theorem c_37 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (98304) (1015808) (32768) (32768) t_37 = true := combine_splitY3 (by decide) c_35 c_36
private def t_38 : TwoVarTree := .splitX3 t_34 t_37
private theorem c_38 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (65536) (1015808) (65536) (32768) t_38 = true := combine_splitX3 (by decide) c_34 c_37
private def t_39 : TwoVarTree := .splitX2 t_29 t_38
private theorem c_39 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (65536) (1015808) (65536) (32768) t_39 = true := combine_splitX2 (by decide) c_29 c_38
private def t_40 : TwoVarTree := .splitY2 t_18 t_39
private theorem c_40 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (65536) (1015808) (65536) (32768) t_40 = true := combine_splitY2 (by decide) c_18 c_39

def s3_tree_25 : TwoVarTree := t_40
theorem s3_cert_25 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (65536) (1015808) (65536) (32768) s3_tree_25 = true := c_40

end DualSmale
