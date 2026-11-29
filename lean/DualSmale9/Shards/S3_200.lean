import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-1015808) (294912) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨102,0⟩ ⟨1,0⟩ 7)) .skip))) .skip)
private theorem c_1 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-1015808) (294912) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨186,26⟩ ⟨1,-3⟩ 5) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨170,10⟩ ⟨0,-3⟩ 4))) (.leaf ⟨1,1⟩ ⟨162,-6⟩ ⟨0,-1⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨200,14⟩ ⟨1,-2⟩ 7) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨182,-12⟩ ⟨-1,-7⟩ 2) (.splitY2 .skip (.leaf ⟨1,4⟩ ⟨140,0⟩ ⟨0,-1⟩ 4))))) (.splitY3 (.leaf ⟨1,2⟩ ⟨218,-18⟩ ⟨-1,-4⟩ 4) (.leaf ⟨2,3⟩ ⟨210,-26⟩ ⟨0,-1⟩ 3))))
private theorem c_2 : checkTwoVarTree true (32768) (1032192) (32768) (16384) (-1015808) (294912) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (32768) (1015808) (32768) (32768) (-1015808) (294912) (32768) (32768) t_3 = true := combine_splitY2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨144,0⟩ ⟨1,0⟩ 4))) .skip) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨156,-16⟩ ⟨1,-1⟩ 3))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨192,50⟩ ⟨3,-7⟩ 3)))))) .skip) (.splitX2 (.splitY2 (.leaf ⟨1,3⟩ ⟨168,16⟩ ⟨1,0⟩ 4) (.leaf ⟨0,1⟩ ⟨136,90⟩ ⟨2,-2⟩ 4)) (.splitY2 (.leaf ⟨0,3⟩ ⟨218,86⟩ ⟨2,-2⟩ 4) (.leaf ⟨0,3⟩ ⟨218,16⟩ ⟨1,-1⟩ 5))))
private theorem c_4 : checkTwoVarTree true (98304) (1015808) (32768) (32768) (-1015808) (294912) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-1015808) (294912) (32768) (32768) t_5 = true := combine_splitX2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitY2 t_0 t_5
private theorem c_6 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-1015808) (294912) (32768) (32768) t_6 = true := combine_splitY2 (by decide) c_0 c_5
private def t_7 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨122,0⟩ ⟨0,-3⟩ 4) (.leaf ⟨1,1⟩ ⟨156,38⟩ ⟨2,-3⟩ 3)) (.leaf ⟨1,2⟩ ⟨172,12⟩ ⟨0,-2⟩ 6)) (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨1,1⟩ ⟨162,16⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,0⟩ ⟨126,56⟩ ⟨2,-5⟩ 4)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨184,18⟩ ⟨1,-2⟩ 2) (.leaf ⟨2,5⟩ ⟨214,-22⟩ ⟨1,-1⟩ 4)))) (.leaf ⟨1,1⟩ ⟨174,0⟩ ⟨1,-1⟩ 4)))))
private theorem c_7 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-950272) (278528) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨138,10⟩ ⟨0,-3⟩ 3)) .skip) (.leaf ⟨1,1⟩ ⟨174,34⟩ ⟨0,-5⟩ 5)) (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,3⟩ ⟨206,38⟩ ⟨0,-4⟩ 3) (.leaf ⟨3,7⟩ ⟨130,0⟩ ⟨1,0⟩ 2))) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨208,30⟩ ⟨-1,-11⟩ 3)))))) (.leaf ⟨1,1⟩ ⟨178,18⟩ ⟨1,-2⟩ 5)))))
private theorem c_8 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-950272) (311296) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY3 t_7 t_8
private theorem c_9 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-950272) (294912) (32768) (32768) t_9 = true := combine_splitY3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,2⟩ ⟨84,-16⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,2⟩ ⟨178,-8⟩ ⟨0,-3⟩ 3)))) .skip) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨214,58⟩ ⟨2,-3⟩ 3))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨2,3⟩ ⟨130,0⟩ ⟨1,0⟩ 3))))))
private theorem c_10 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-966656) (278528) (16384) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨144,-16⟩ ⟨0,-3⟩ 5))) .skip) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨200,48⟩ ⟨2,-3⟩ 3))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨154,8⟩ ⟨1,-1⟩ 2)))))))
private theorem c_11 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-933888) (278528) (16384) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨210,0⟩ ⟨-1,-8⟩ 4)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨194,2⟩ ⟨-1,-8⟩ 4))) (.leaf ⟨3,4⟩ ⟨218,-42⟩ ⟨1,-2⟩ 2)) (.leaf ⟨1,2⟩ ⟨76,-16⟩ ⟨0,-1⟩ 6)) (.leaf ⟨2,4⟩ ⟨218,-54⟩ ⟨-1,-4⟩ 7)) (.splitY2 (.leaf ⟨1,1⟩ ⟨154,4⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨116,42⟩ ⟨1,-2⟩ 4)))
private theorem c_12 : checkTwoVarTree true (98304) (966656) (32768) (16384) (-933888) (278528) (16384) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitY2 t_11 t_12
private theorem c_13 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-933888) (278528) (16384) (16384) t_13 = true := combine_splitY2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitX3 t_10 t_13
private theorem c_14 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-950272) (278528) (32768) (16384) t_14 = true := combine_splitX3 (by decide) c_10 c_13
private def t_15 : TwoVarTree := .skip
private theorem c_15 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-966656) (311296) (16384) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .skip
private theorem c_16 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-933888) (311296) (16384) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨3,5⟩ ⟨218,-40⟩ ⟨-1,-4⟩ 2))) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨218,90⟩ ⟨3,-2⟩ 3))) (.splitX2 (.leaf ⟨1,2⟩ ⟨112,-18⟩ ⟨0,-1⟩ 3) (.splitY2 (.leaf ⟨2,4⟩ ⟨218,-46⟩ ⟨-1,-5⟩ 3) (.leaf ⟨1,0⟩ ⟨182,56⟩ ⟨3,-8⟩ 2))))
private theorem c_17 : checkTwoVarTree true (81920) (966656) (16384) (16384) (-933888) (303104) (16384) (8192) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY2 (.splitX3 .skip (.leaf ⟨4,7⟩ ⟨128,-8⟩ ⟨1,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨3,6⟩ ⟨132,0⟩ ⟨1,0⟩ 2) (.leaf ⟨3,7⟩ ⟨144,-22⟩ ⟨0,-1⟩ 4)) (.splitY2 (.leaf ⟨1,2⟩ ⟨180,0⟩ ⟨1,-1⟩ 2) (.leaf ⟨1,1⟩ ⟨212,8⟩ ⟨-1,-6⟩ 3))))
private theorem c_18 : checkTwoVarTree true (81920) (966656) (16384) (16384) (-933888) (319488) (16384) (8192) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY3 t_17 t_18
private theorem c_19 : checkTwoVarTree true (81920) (966656) (16384) (16384) (-933888) (311296) (16384) (16384) t_19 = true := combine_splitY3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨152,24⟩ ⟨2,-7⟩ 5) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨204,54⟩ ⟨1,-4⟩ 5))) (.leaf ⟨0,1⟩ ⟨90,38⟩ ⟨1,-2⟩ 5))
private theorem c_20 : checkTwoVarTree true (114688) (966656) (16384) (16384) (-933888) (311296) (16384) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX2 t_19 t_20
private theorem c_21 : checkTwoVarTree true (98304) (966656) (32768) (16384) (-933888) (311296) (16384) (16384) t_21 = true := combine_splitX2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .splitY2 t_16 t_21
private theorem c_22 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-933888) (311296) (16384) (16384) t_22 = true := combine_splitY2 (by decide) c_16 c_21
private def t_23 : TwoVarTree := .splitX3 t_15 t_22
private theorem c_23 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-950272) (311296) (32768) (16384) t_23 = true := combine_splitX3 (by decide) c_15 c_22
private def t_24 : TwoVarTree := .splitY3 t_14 t_23
private theorem c_24 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-950272) (294912) (32768) (32768) t_24 = true := combine_splitY3 (by decide) c_14 c_23
private def t_25 : TwoVarTree := .splitX2 t_9 t_24
private theorem c_25 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-950272) (294912) (32768) (32768) t_25 = true := combine_splitX2 (by decide) c_9 c_24
private def t_26 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨156,30⟩ ⟨1,-1⟩ 5) (.leaf ⟨1,3⟩ ⟨172,-2⟩ ⟨0,-1⟩ 4)) (.splitX3 (.splitX2 (.splitY3 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨1,-1⟩ 4) .skip) (.splitY3 (.leaf ⟨1,3⟩ ⟨162,36⟩ ⟨2,0⟩ 4) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨158,10⟩ ⟨0,-3⟩ 3)))) (.leaf ⟨1,1⟩ ⟨130,-6⟩ ⟨0,-1⟩ 3))) (.leaf ⟨1,1⟩ ⟨120,-6⟩ ⟨0,-1⟩ 8))
private theorem c_26 : checkTwoVarTree true (16384) (999424) (16384) (16384) (-950272) (294912) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨106,4⟩ ⟨1,0⟩ 3) (.leaf ⟨0,1⟩ ⟨82,24⟩ ⟨0,-1⟩ 4)) (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨126,8⟩ ⟨1,-2⟩ 4) (.splitX3 .skip (.leaf ⟨1,2⟩ ⟨160,6⟩ ⟨0,-2⟩ 4))) (.splitX2 (.leaf ⟨1,0⟩ ⟨184,36⟩ ⟨0,-4⟩ 2) (.leaf ⟨1,0⟩ ⟨206,36⟩ ⟨-1,-8⟩ 5))))
private theorem c_27 : checkTwoVarTree true (49152) (991232) (16384) (8192) (-950272) (294912) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨218,28⟩ ⟨-1,-6⟩ 7) (.leaf ⟨1,2⟩ ⟨192,60⟩ ⟨2,-1⟩ 2)) (.leaf ⟨3,6⟩ ⟨218,-66⟩ ⟨0,-1⟩ 3)) (.leaf ⟨1,2⟩ ⟨118,-6⟩ ⟨0,-1⟩ 8))
private theorem c_28 : checkTwoVarTree true (49152) (1007616) (16384) (8192) (-950272) (294912) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitY2 t_27 t_28
private theorem c_29 : checkTwoVarTree true (49152) (999424) (16384) (16384) (-950272) (294912) (32768) (32768) t_29 = true := combine_splitY2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitX2 t_26 t_29
private theorem c_30 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-950272) (294912) (32768) (32768) t_30 = true := combine_splitX2 (by decide) c_26 c_29
private def t_31 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨214,-10⟩ ⟨0,-3⟩ 4) (.leaf ⟨1,1⟩ ⟨218,-26⟩ ⟨0,-1⟩ 3)) (.leaf ⟨1,1⟩ ⟨194,-26⟩ ⟨0,-1⟩ 5))
private theorem c_31 : checkTwoVarTree true (32768) (1032192) (32768) (16384) (-950272) (294912) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitY2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (32768) (1015808) (32768) (32768) (-950272) (294912) (32768) (32768) t_32 = true := combine_splitY2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,3⟩ ⟨134,10⟩ ⟨1,0⟩ 4) (.leaf ⟨4,7⟩ ⟨200,-58⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitY3 (.splitX2 (.splitX3 .skip (.leaf ⟨3,7⟩ ⟨150,-24⟩ ⟨0,-1⟩ 7)) (.leaf ⟨1,2⟩ ⟨86,-18⟩ ⟨0,-1⟩ 5)) (.splitX3 .skip (.leaf ⟨1,3⟩ ⟨192,4⟩ ⟨1,-1⟩ 5))) (.splitX2 (.leaf ⟨1,1⟩ ⟨154,6⟩ ⟨-1,-4⟩ 4) (.leaf ⟨0,1⟩ ⟨142,90⟩ ⟨2,-5⟩ 3)))) (.leaf ⟨1,2⟩ ⟨182,60⟩ ⟨2,-1⟩ 3))
private theorem c_33 : checkTwoVarTree true (81920) (999424) (16384) (16384) (-950272) (294912) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,3⟩ ⟨182,44⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,0⟩ ⟨172,32⟩ ⟨2,-7⟩ 6)) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,-4⟩ 5)) (.splitX3 (.splitY3 (.leaf ⟨1,2⟩ ⟨176,52⟩ ⟨3,-6⟩ 3) (.splitX3 .skip (.leaf ⟨1,2⟩ ⟨170,-14⟩ ⟨0,-2⟩ 3))) (.splitX2 (.leaf ⟨0,1⟩ ⟨174,90⟩ ⟨2,-7⟩ 6) (.leaf ⟨0,3⟩ ⟨194,86⟩ ⟨2,-1⟩ 2)))) (.leaf ⟨1,0⟩ ⟨138,-22⟩ ⟨0,-2⟩ 4))
private theorem c_34 : checkTwoVarTree true (114688) (999424) (16384) (16384) (-950272) (294912) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-950272) (294912) (32768) (32768) t_35 = true := combine_splitX2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,3⟩ ⟨32,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,3⟩ ⟨174,-34⟩ ⟨0,-1⟩ 6)) (.leaf ⟨0,4⟩ ⟨214,0⟩ ⟨0,-1⟩ 5)) (.splitY2 (.leaf ⟨0,1⟩ ⟨53,7⟩ ⟨0,-1⟩ 8) (.leaf ⟨0,1⟩ ⟨218,86⟩ ⟨1,0⟩ 3)))
private theorem c_36 : checkTwoVarTree true (98304) (1032192) (32768) (16384) (-950272) (294912) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitY2 t_35 t_36
private theorem c_37 : checkTwoVarTree true (98304) (1015808) (32768) (32768) (-950272) (294912) (32768) (32768) t_37 = true := combine_splitY2 (by decide) c_35 c_36
private def t_38 : TwoVarTree := .splitX2 t_32 t_37
private theorem c_38 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-950272) (294912) (32768) (32768) t_38 = true := combine_splitX2 (by decide) c_32 c_37
private def t_39 : TwoVarTree := .splitY2 t_25 t_38
private theorem c_39 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-950272) (294912) (32768) (32768) t_39 = true := combine_splitY2 (by decide) c_25 c_38
private def t_40 : TwoVarTree := .splitX3 t_6 t_39
private theorem c_40 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-983040) (294912) (65536) (32768) t_40 = true := combine_splitX3 (by decide) c_6 c_39
private def t_41 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨156,-32⟩ ⟨0,-1⟩ 6)) (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨196,-14⟩ ⟨0,-1⟩ 6)))) (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨1,3⟩ ⟨140,-20⟩ ⟨0,-1⟩ 4))) .skip) (.leaf ⟨1,1⟩ ⟨162,-38⟩ ⟨0,-1⟩ 3)) (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,3⟩ ⟨164,24⟩ ⟨1,-5⟩ 3) (.leaf ⟨0,3⟩ ⟨178,20⟩ ⟨1,-1⟩ 3))) .skip) (.splitY3 (.leaf ⟨0,3⟩ ⟨214,8⟩ ⟨1,-1⟩ 6) (.leaf ⟨0,1⟩ ⟨116,38⟩ ⟨0,-3⟩ 4)))))))
private theorem c_41 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-1015808) (360448) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨126,-4⟩ ⟨0,-2⟩ 3))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨142,0⟩ ⟨1,-1⟩ 4)))) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨178,-6⟩ ⟨1,-1⟩ 3))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨2,3⟩ ⟨202,-10⟩ ⟨-1,-3⟩ 4))))))) .skip)
private theorem c_42 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-950272) (360448) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨124,-24⟩ ⟨0,-1⟩ 4))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨184,0⟩ ⟨1,-1⟩ 5)))) (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨172,14⟩ ⟨1,-1⟩ 2))) (.leaf ⟨1,0⟩ ⟨136,-6⟩ ⟨1,-1⟩ 2))) (.splitY2 (.leaf ⟨2,3⟩ ⟨170,-40⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,1⟩ ⟨218,28⟩ ⟨1,-1⟩ 3))) (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨186,90⟩ ⟨2,-1⟩ 4))))))
private theorem c_43 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-950272) (344064) (32768) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨164,-16⟩ ⟨-2,-7⟩ 3) (.leaf ⟨1,3⟩ ⟨186,4⟩ ⟨1,-1⟩ 3)))) .skip) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨186,90⟩ ⟨2,-2⟩ 3))) .skip))))
private theorem c_44 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-950272) (376832) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitY3 t_43 t_44
private theorem c_45 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-950272) (360448) (32768) (32768) t_45 = true := combine_splitY3 (by decide) c_43 c_44
private def t_46 : TwoVarTree := .splitX2 t_42 t_45
private theorem c_46 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-950272) (360448) (32768) (32768) t_46 = true := combine_splitX2 (by decide) c_42 c_45
private def t_47 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨142,10⟩ ⟨2,-3⟩ 3) (.leaf ⟨2,3⟩ ⟨152,-24⟩ ⟨0,-1⟩ 5)) (.leaf ⟨1,1⟩ ⟨138,0⟩ ⟨1,-1⟩ 3))) (.splitY3 (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨174,12⟩ ⟨1,-1⟩ 6)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨2,3⟩ ⟨152,-18⟩ ⟨0,-1⟩ 3))))) (.splitX2 (.leaf ⟨1,1⟩ ⟨138,-6⟩ ⟨0,-1⟩ 6) (.leaf ⟨1,2⟩ ⟨186,22⟩ ⟨0,-2⟩ 5)))
private theorem c_47 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-950272) (344064) (32768) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨122,-6⟩ ⟨2,-4⟩ 3)) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨164,22⟩ ⟨1,-7⟩ 3))) .skip))
private theorem c_48 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-966656) (376832) (16384) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨2,3⟩ ⟨132,-12⟩ ⟨0,-1⟩ 4) (.leaf ⟨2,3⟩ ⟨146,-24⟩ ⟨0,-1⟩ 5)) (.leaf ⟨1,1⟩ ⟨138,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨1,1⟩ ⟨152,-22⟩ ⟨0,-1⟩ 4)) (.splitY2 (.leaf ⟨1,0⟩ ⟨148,14⟩ ⟨1,-5⟩ 4) (.splitX2 (.leaf ⟨2,3⟩ ⟨218,-18⟩ ⟨-1,-3⟩ 2) (.splitY2 (.leaf ⟨2,7⟩ ⟨174,-4⟩ ⟨0,-1⟩ 5) (.leaf ⟨1,2⟩ ⟨190,22⟩ ⟨0,-2⟩ 2)))))
private theorem c_49 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-933888) (376832) (16384) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitX3 t_48 t_49
private theorem c_50 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-950272) (376832) (32768) (16384) t_50 = true := combine_splitX3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitY3 t_47 t_50
private theorem c_51 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-950272) (360448) (32768) (32768) t_51 = true := combine_splitY3 (by decide) c_47 c_50
private def t_52 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨160,-22⟩ ⟨0,-1⟩ 5) (.splitX3 (.leaf ⟨1,0⟩ ⟨192,-40⟩ ⟨-3,-7⟩ 4) (.leaf ⟨1,1⟩ ⟨174,-48⟩ ⟨0,-1⟩ 3))) (.leaf ⟨1,2⟩ ⟨216,-18⟩ ⟨0,-1⟩ 6)) (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨186,22⟩ ⟨0,-2⟩ 3) (.splitX3 (.leaf ⟨1,0⟩ ⟨176,34⟩ ⟨1,-8⟩ 3) (.leaf ⟨1,0⟩ ⟨218,28⟩ ⟨1,-2⟩ 3))) (.leaf ⟨1,2⟩ ⟨218,-34⟩ ⟨0,-1⟩ 5)))
private theorem c_52 : checkTwoVarTree true (32768) (1032192) (32768) (16384) (-950272) (360448) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitY2 t_51 t_52
private theorem c_53 : checkTwoVarTree true (32768) (1015808) (32768) (32768) (-950272) (360448) (32768) (32768) t_53 = true := combine_splitY2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨188,2⟩ ⟨1,-1⟩ 8)) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨198,20⟩ ⟨-1,-11⟩ 2) (.leaf ⟨1,1⟩ ⟨154,0⟩ ⟨-1,-4⟩ 2))))) (.splitY3 (.splitY2 (.splitX3 .skip (.leaf ⟨0,3⟩ ⟨158,34⟩ ⟨1,-1⟩ 7)) (.leaf ⟨1,0⟩ ⟨160,-8⟩ ⟨0,-4⟩ 3)) (.splitY2 .skip (.splitX2 (.splitY2 (.leaf ⟨1,2⟩ ⟨98,-22⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,3⟩ ⟨164,32⟩ ⟨1,-5⟩ 3)) (.leaf ⟨0,3⟩ ⟨186,44⟩ ⟨1,-2⟩ 3)))))
private theorem c_54 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-966656) (344064) (16384) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨138,-38⟩ ⟨-1,-2⟩ 4) (.leaf ⟨3,7⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨0,3⟩ ⟨154,48⟩ ⟨1,0⟩ 3))
private theorem c_55 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-933888) (344064) (16384) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitX3 t_54 t_55
private theorem c_56 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-950272) (344064) (32768) (16384) t_56 = true := combine_splitX3 (by decide) c_54 c_55
private def t_57 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨180,-34⟩ ⟨-3,-7⟩ 3))) .skip) (.splitY3 (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨90,62⟩ ⟨1,-2⟩ 6)) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨180,-2⟩ ⟨-2,-11⟩ 3) (.leaf ⟨0,3⟩ ⟨186,74⟩ ⟨2,0⟩ 2))))))
private theorem c_57 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-966656) (376832) (16384) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨164,2⟩ ⟨1,-1⟩ 5) (.leaf ⟨1,0⟩ ⟨174,20⟩ ⟨1,-4⟩ 3)) (.splitY2 (.leaf ⟨0,3⟩ ⟨186,90⟩ ⟨2,0⟩ 3) (.splitX2 (.leaf ⟨0,1⟩ ⟨128,90⟩ ⟨1,-2⟩ 2) (.leaf ⟨0,3⟩ ⟨206,14⟩ ⟨0,-3⟩ 3))))
private theorem c_58 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-933888) (376832) (16384) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX3 t_57 t_58
private theorem c_59 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-950272) (376832) (32768) (16384) t_59 = true := combine_splitX3 (by decide) c_57 c_58
private def t_60 : TwoVarTree := .splitY3 t_56 t_59
private theorem c_60 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-950272) (360448) (32768) (32768) t_60 = true := combine_splitY3 (by decide) c_56 c_59
private def t_61 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨182,10⟩ ⟨1,-4⟩ 4) (.leaf ⟨0,1⟩ ⟨154,90⟩ ⟨1,-1⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨0,3⟩ ⟨218,36⟩ ⟨1,-1⟩ 5) (.splitX3 (.leaf ⟨0,3⟩ ⟨186,28⟩ ⟨1,-1⟩ 5) (.leaf ⟨0,3⟩ ⟨154,-6⟩ ⟨0,-1⟩ 4))) (.splitY3 (.leaf ⟨0,3⟩ ⟨206,-14⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,3⟩ ⟨208,-8⟩ ⟨0,-1⟩ 5))))
private theorem c_61 : checkTwoVarTree true (98304) (1032192) (32768) (16384) (-950272) (360448) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitY2 t_60 t_61
private theorem c_62 : checkTwoVarTree true (98304) (1015808) (32768) (32768) (-950272) (360448) (32768) (32768) t_62 = true := combine_splitY2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := .splitX2 t_53 t_62
private theorem c_63 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-950272) (360448) (32768) (32768) t_63 = true := combine_splitX2 (by decide) c_53 c_62
private def t_64 : TwoVarTree := .splitY2 t_46 t_63
private theorem c_64 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-950272) (360448) (32768) (32768) t_64 = true := combine_splitY2 (by decide) c_46 c_63
private def t_65 : TwoVarTree := .splitX3 t_41 t_64
private theorem c_65 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-983040) (360448) (65536) (32768) t_65 = true := combine_splitX3 (by decide) c_41 c_64
private def t_66 : TwoVarTree := .splitY3 t_40 t_65
private theorem c_66 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-983040) (327680) (65536) (65536) t_66 = true := combine_splitY3 (by decide) c_40 c_65

def s3_tree_200 : TwoVarTree := t_66
theorem s3_cert_200 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-983040) (327680) (65536) (65536) s3_tree_200 = true := c_66

end DualSmale
