import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (131072) (917504) (131072) (131072) (-983040) (589824) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨92,60⟩ ⟨1,-1⟩ 5))) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨142,60⟩ ⟨1,-10⟩ 4)) (.splitY2 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨116,42⟩ ⟨0,-5⟩ 4)) (.leaf ⟨2,39⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))) .skip)))) .skip)))) .skip))
private theorem c_1 : checkTwoVarTree true (131072) (851968) (131072) (65536) (-851968) (589824) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .skip
private theorem c_2 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-884736) (557056) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨154,-16⟩ ⟨2,-7⟩ 3)) .skip)) (.splitY2 (.splitY3 (.splitX3 .skip (.splitY3 (.splitX2 (.leaf ⟨1,2⟩ ⟨130,0⟩ ⟨1,-2⟩ 6) (.leaf ⟨1,2⟩ ⟨188,16⟩ ⟨3,-5⟩ 4)) .skip)) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨162,-16⟩ ⟨1,-2⟩ 7)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨168,-28⟩ ⟨1,-6⟩ 6)))))
private theorem c_3 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-884736) (557056) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨206,2⟩ ⟨4,-7⟩ 5) (.leaf ⟨1,0⟩ ⟨200,-20⟩ ⟨3,-8⟩ 5)) (.leaf ⟨1,2⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨192,-50⟩ ⟨1,-7⟩ 3) (.leaf ⟨1,1⟩ ⟨172,-32⟩ ⟨1,-2⟩ 3)) (.leaf ⟨1,1⟩ ⟨154,-16⟩ ⟨1,-1⟩ 3)) (.leaf ⟨1,0⟩ ⟨192,-54⟩ ⟨2,-7⟩ 5)) (.leaf ⟨1,0⟩ ⟨218,36⟩ ⟨4,-6⟩ 4)))
private theorem c_4 : checkTwoVarTree true (32768) (1032192) (32768) (16384) (-884736) (557056) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (32768) (1015808) (32768) (32768) (-884736) (557056) (32768) (32768) t_5 = true := combine_splitY2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨144,-16⟩ ⟨1,-5⟩ 4) .skip)) .skip) (.splitY3 (.leaf ⟨1,1⟩ ⟨154,14⟩ ⟨2,-3⟩ 4) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨208,72⟩ ⟨5,-6⟩ 5))))
private theorem c_6 : checkTwoVarTree true (81920) (999424) (16384) (16384) (-884736) (557056) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨118,-14⟩ ⟨0,-1⟩ 5)) (.splitY3 (.leaf ⟨1,3⟩ ⟨134,-20⟩ ⟨1,-1⟩ 4) .skip))) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨204,52⟩ ⟨2,-3⟩ 2) (.leaf ⟨2,7⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,3⟩ ⟨140,-34⟩ ⟨0,-1⟩ 5))) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨204,30⟩ ⟨2,-3⟩ 4))))
private theorem c_7 : checkTwoVarTree true (114688) (999424) (16384) (16384) (-884736) (557056) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-884736) (557056) (32768) (32768) t_8 = true := combine_splitX2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨146,-14⟩ ⟨0,-2⟩ 3) (.leaf ⟨1,1⟩ ⟨154,-38⟩ ⟨1,-2⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨204,16⟩ ⟨0,-12⟩ 4) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨182,-2⟩ ⟨1,-4⟩ 3))) (.leaf ⟨0,1⟩ ⟨168,68⟩ ⟨1,-2⟩ 4)))
private theorem c_9 : checkTwoVarTree true (98304) (1032192) (32768) (16384) (-884736) (557056) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (98304) (1015808) (32768) (32768) (-884736) (557056) (32768) (32768) t_10 = true := combine_splitY2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitX2 t_5 t_10
private theorem c_11 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-884736) (557056) (32768) (32768) t_11 = true := combine_splitX2 (by decide) c_5 c_10
private def t_12 : TwoVarTree := .splitY2 t_2 t_11
private theorem c_12 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-884736) (557056) (32768) (32768) t_12 = true := combine_splitY2 (by decide) c_2 c_11
private def t_13 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨194,68⟩ ⟨5,-6⟩ 3) .skip) (.leaf ⟨1,1⟩ ⟨202,64⟩ ⟨5,-6⟩ 3)) (.splitY2 (.leaf ⟨1,2⟩ ⟨120,0⟩ ⟨2,-4⟩ 5) (.leaf ⟨1,1⟩ ⟨154,6⟩ ⟨2,-3⟩ 2)))) (.splitY3 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨150,-16⟩ ⟨1,-2⟩ 5)) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨164,-16⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,1⟩ ⟨204,16⟩ ⟨3,-4⟩ 3)))))))
private theorem c_13 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-835584) (540672) (16384) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨180,30⟩ ⟨2,-3⟩ 3)) (.leaf ⟨1,1⟩ ⟨152,8⟩ ⟨2,-3⟩ 4))) .skip) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨202,14⟩ ⟨1,-2⟩ 5))) .skip)) (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨190,18⟩ ⟨3,-4⟩ 8) (.leaf ⟨1,1⟩ ⟨218,22⟩ ⟨3,-4⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨154,-16⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,1⟩ ⟨192,8⟩ ⟨2,-4⟩ 3)) (.leaf ⟨1,1⟩ ⟨218,74⟩ ⟨2,-2⟩ 3))))
private theorem c_14 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-802816) (540672) (16384) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX3 t_13 t_14
private theorem c_15 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-819200) (540672) (32768) (16384) t_15 = true := combine_splitX3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨1,1⟩ ⟨202,80⟩ ⟨3,-2⟩ 3) .skip)) (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨128,0⟩ ⟨2,-5⟩ 5))) (.leaf ⟨1,1⟩ ⟨178,-2⟩ ⟨3,-4⟩ 7)) (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨1,1⟩ ⟨178,32⟩ ⟨3,-6⟩ 3) (.leaf ⟨1,1⟩ ⟨154,0⟩ ⟨1,-2⟩ 3)) .skip) (.leaf ⟨1,1⟩ ⟨158,2⟩ ⟨2,-2⟩ 4)))))
private theorem c_16 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-819200) (573440) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY3 t_15 t_16
private theorem c_17 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-819200) (557056) (32768) (32768) t_17 = true := combine_splitY3 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨154,22⟩ ⟨2,-3⟩ 4)) (.splitY3 (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨192,44⟩ ⟨1,-3⟩ 3) (.leaf ⟨0,3⟩ ⟨142,26⟩ ⟨1,-1⟩ 3))) (.leaf ⟨1,1⟩ ⟨212,18⟩ ⟨0,-4⟩ 4)) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨192,44⟩ ⟨1,-3⟩ 4)))))
private theorem c_18 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-835584) (540672) (16384) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨182,-20⟩ ⟨0,-3⟩ 4))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,4⟩ ⟨110,-10⟩ ⟨0,-1⟩ 4)))))) (.splitY3 (.splitY2 .skip (.leaf ⟨2,5⟩ ⟨120,-16⟩ ⟨1,-1⟩ 5)) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨3,8⟩ ⟨144,-24⟩ ⟨0,-1⟩ 2)) (.leaf ⟨0,2⟩ ⟨97,14⟩ ⟨1,-2⟩ 3)))))) (.splitX2 (.leaf ⟨1,1⟩ ⟨154,-6⟩ ⟨1,-2⟩ 5) (.splitY2 (.leaf ⟨1,1⟩ ⟨216,26⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,1⟩ ⟨170,46⟩ ⟨1,-8⟩ 4))))
private theorem c_19 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-802816) (540672) (16384) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX3 t_18 t_19
private theorem c_20 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-819200) (540672) (32768) (16384) t_20 = true := combine_splitX3 (by decide) c_18 c_19
private def t_21 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨204,60⟩ ⟨2,-3⟩ 3))) .skip))) (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨200,76⟩ ⟨5,-6⟩ 6) .skip) (.leaf ⟨1,1⟩ ⟨146,-12⟩ ⟨2,-2⟩ 4)) (.splitY2 (.splitX2 (.leaf ⟨2,7⟩ ⟨134,-2⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,1⟩ ⟨178,16⟩ ⟨1,-6⟩ 3)) (.leaf ⟨1,1⟩ ⟨214,10⟩ ⟨1,-2⟩ 4)))))
private theorem c_21 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-819200) (573440) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY3 t_20 t_21
private theorem c_22 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-819200) (557056) (32768) (32768) t_22 = true := combine_splitY3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitX2 t_17 t_22
private theorem c_23 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-819200) (557056) (32768) (32768) t_23 = true := combine_splitX2 (by decide) c_17 c_22
private def t_24 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨186,-6⟩ ⟨2,-3⟩ 3) (.leaf ⟨3,6⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,2⟩ ⟨212,-60⟩ ⟨1,-2⟩ 4)) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨116,0⟩ ⟨1,-1⟩ 3) .skip) (.leaf ⟨1,2⟩ ⟨156,0⟩ ⟨2,-3⟩ 4)) (.splitY2 (.leaf ⟨1,2⟩ ⟨132,0⟩ ⟨2,-3⟩ 5) (.leaf ⟨1,1⟩ ⟨204,44⟩ ⟨5,-6⟩ 3))) (.leaf ⟨1,1⟩ ⟨194,-22⟩ ⟨1,-2⟩ 3)))
private theorem c_24 : checkTwoVarTree true (16384) (991232) (16384) (8192) (-819200) (557056) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.leaf ⟨1,1⟩ ⟨218,22⟩ ⟨3,-3⟩ 7)
private theorem c_25 : checkTwoVarTree true (16384) (1007616) (16384) (8192) (-819200) (557056) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY2 t_24 t_25
private theorem c_26 : checkTwoVarTree true (16384) (999424) (16384) (16384) (-819200) (557056) (32768) (32768) t_26 = true := combine_splitY2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨218,64⟩ ⟨4,-3⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨152,0⟩ ⟨1,-2⟩ 6) (.leaf ⟨1,1⟩ ⟨172,0⟩ ⟨1,-6⟩ 4)) (.leaf ⟨1,1⟩ ⟨218,30⟩ ⟨2,-3⟩ 3))) (.leaf ⟨1,1⟩ ⟨218,52⟩ ⟨4,-3⟩ 5))
private theorem c_27 : checkTwoVarTree true (49152) (999424) (16384) (16384) (-819200) (557056) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-819200) (557056) (32768) (32768) t_28 = true := combine_splitX2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨218,-38⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,1⟩ ⟨170,-90⟩ ⟨0,-2⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨0,3⟩ ⟨218,-12⟩ ⟨1,-2⟩ 6) (.splitX3 (.leaf ⟨1,2⟩ ⟨192,-64⟩ ⟨1,-2⟩ 5) (.leaf ⟨0,1⟩ ⟨154,0⟩ ⟨0,-1⟩ 3))) (.splitY3 (.leaf ⟨1,3⟩ ⟨160,-72⟩ ⟨0,0⟩ 3) (.leaf ⟨0,3⟩ ⟨218,-12⟩ ⟨1,-2⟩ 6))))
private theorem c_29 : checkTwoVarTree true (32768) (1032192) (32768) (16384) (-819200) (557056) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (32768) (1015808) (32768) (32768) (-819200) (557056) (32768) (32768) t_30 = true := combine_splitY2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨154,18⟩ ⟨1,-2⟩ 3) (.splitX3 (.leaf ⟨1,1⟩ ⟨204,80⟩ ⟨5,-6⟩ 7) (.leaf ⟨1,1⟩ ⟨218,24⟩ ⟨1,-2⟩ 3))) (.leaf ⟨1,1⟩ ⟨218,44⟩ ⟨3,-2⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨218,22⟩ ⟨1,-2⟩ 3) (.splitX3 (.leaf ⟨1,1⟩ ⟨200,50⟩ ⟨2,-3⟩ 5) (.leaf ⟨0,1⟩ ⟨148,68⟩ ⟨1,-2⟩ 3))) (.leaf ⟨1,1⟩ ⟨218,22⟩ ⟨1,-2⟩ 4)))
private theorem c_31 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-819200) (557056) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,5⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,3⟩ ⟨200,-24⟩ ⟨1,-1⟩ 6)) (.leaf ⟨1,4⟩ ⟨212,-40⟩ ⟨1,-1⟩ 4))
private theorem c_32 : checkTwoVarTree true (98304) (1032192) (32768) (16384) (-819200) (557056) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (98304) (1015808) (32768) (32768) (-819200) (557056) (32768) (32768) t_33 = true := combine_splitY2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitX2 t_30 t_33
private theorem c_34 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-819200) (557056) (32768) (32768) t_34 = true := combine_splitX2 (by decide) c_30 c_33
private def t_35 : TwoVarTree := .splitY2 t_23 t_34
private theorem c_35 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-819200) (557056) (32768) (32768) t_35 = true := combine_splitY2 (by decide) c_23 c_34
private def t_36 : TwoVarTree := .splitX3 t_12 t_35
private theorem c_36 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-851968) (557056) (65536) (32768) t_36 = true := combine_splitX3 (by decide) c_12 c_35
private def t_37 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨212,-60⟩ ⟨2,-5⟩ 6)))) (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨154,-6⟩ ⟨3,-5⟩ 4) .skip) (.leaf ⟨1,1⟩ ⟨218,-80⟩ ⟨2,-6⟩ 6)) (.splitY2 (.leaf ⟨1,0⟩ ⟨180,-24⟩ ⟨3,-7⟩ 7) (.splitY3 (.leaf ⟨0,1⟩ ⟨74,0⟩ ⟨0,-1⟩ 8) .skip))))))
private theorem c_37 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-884736) (622592) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨210,32⟩ ⟨4,-5⟩ 3)) (.leaf ⟨3,4⟩ ⟨214,-34⟩ ⟨3,-7⟩ 3))) .skip) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨104,86⟩ ⟨4,-3⟩ 4))) .skip)))) .skip) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨204,38⟩ ⟨3,-6⟩ 3) (.leaf ⟨1,3⟩ ⟨200,-6⟩ ⟨1,-3⟩ 5))) .skip) (.splitY3 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨198,58⟩ ⟨3,-3⟩ 4)) .skip)))) .skip))
private theorem c_38 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-819200) (622592) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨218,72⟩ ⟨7,-6⟩ 4)) .skip) (.splitY3 (.leaf ⟨1,1⟩ ⟨142,-6⟩ ⟨1,-2⟩ 6) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨218,76⟩ ⟨8,-5⟩ 4)))) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨218,30⟩ ⟨4,-5⟩ 5)) .skip) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨176,-30⟩ ⟨3,-6⟩ 5) (.leaf ⟨1,2⟩ ⟨184,-44⟩ ⟨1,-2⟩ 6)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨218,14⟩ ⟨5,-6⟩ 5)))))
private theorem c_39 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-819200) (622592) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,2⟩ ⟨218,-16⟩ ⟨1,-2⟩ 6) (.leaf ⟨1,2⟩ ⟨218,-66⟩ ⟨1,-2⟩ 4)) (.splitX3 (.leaf ⟨1,1⟩ ⟨154,-22⟩ ⟨4,-7⟩ 3) (.leaf ⟨1,1⟩ ⟨218,16⟩ ⟨4,-5⟩ 3))) (.leaf ⟨1,1⟩ ⟨188,-90⟩ ⟨0,-2⟩ 5)) (.leaf ⟨1,1⟩ ⟨218,24⟩ ⟨5,-5⟩ 6))
private theorem c_40 : checkTwoVarTree true (32768) (1032192) (32768) (16384) (-819200) (622592) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY2 t_39 t_40
private theorem c_41 : checkTwoVarTree true (32768) (1015808) (32768) (32768) (-819200) (622592) (32768) (32768) t_41 = true := combine_splitY2 (by decide) c_39 c_40
private def t_42 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨218,2⟩ ⟨2,-3⟩ 6)) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨2,3⟩ ⟨218,-72⟩ ⟨1,-5⟩ 5))))) (.splitY3 (.leaf ⟨1,1⟩ ⟨170,-12⟩ ⟨2,-4⟩ 6) (.leaf ⟨1,1⟩ ⟨154,6⟩ ⟨2,-3⟩ 4)))
private theorem c_42 : checkTwoVarTree true (81920) (999424) (16384) (16384) (-819200) (622592) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨148,-84⟩ ⟨0,-3⟩ 4)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨138,-10⟩ ⟨1,-3⟩ 3) (.leaf ⟨2,3⟩ ⟨150,-20⟩ ⟨1,-3⟩ 2)))) (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨218,34⟩ ⟨3,-3⟩ 4) (.leaf ⟨1,1⟩ ⟨154,-6⟩ ⟨1,-2⟩ 2)) (.leaf ⟨1,1⟩ ⟨218,60⟩ ⟨5,-4⟩ 8)))
private theorem c_43 : checkTwoVarTree true (114688) (999424) (16384) (16384) (-819200) (622592) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitX2 t_42 t_43
private theorem c_44 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-819200) (622592) (32768) (32768) t_44 = true := combine_splitX2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := (.splitX2 (.leaf ⟨1,1⟩ ⟨218,22⟩ ⟨4,-4⟩ 5) (.leaf ⟨1,1⟩ ⟨154,-22⟩ ⟨1,-2⟩ 3))
private theorem c_45 : checkTwoVarTree true (98304) (1032192) (32768) (16384) (-819200) (622592) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY2 t_44 t_45
private theorem c_46 : checkTwoVarTree true (98304) (1015808) (32768) (32768) (-819200) (622592) (32768) (32768) t_46 = true := combine_splitY2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitX2 t_41 t_46
private theorem c_47 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-819200) (622592) (32768) (32768) t_47 = true := combine_splitX2 (by decide) c_41 c_46
private def t_48 : TwoVarTree := .splitY2 t_38 t_47
private theorem c_48 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-819200) (622592) (32768) (32768) t_48 = true := combine_splitY2 (by decide) c_38 c_47
private def t_49 : TwoVarTree := .splitX3 t_37 t_48
private theorem c_49 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-851968) (622592) (65536) (32768) t_49 = true := combine_splitX3 (by decide) c_37 c_48
private def t_50 : TwoVarTree := .splitY3 t_36 t_49
private theorem c_50 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-851968) (589824) (65536) (65536) t_50 = true := combine_splitY3 (by decide) c_36 c_49
private def t_51 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,4⟩ ⟨128,-28⟩ ⟨0,-1⟩ 3)))) .skip)))) .skip)
private theorem c_51 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-884736) (557056) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .skip
private theorem c_52 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-901120) (540672) (16384) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .skip
private theorem c_53 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-868352) (540672) (16384) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨168,80⟩ ⟨3,-8⟩ 4))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨184,58⟩ ⟨2,-3⟩ 3))))
private theorem c_54 : checkTwoVarTree true (212992) (966656) (16384) (16384) (-868352) (540672) (16384) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 .skip (.splitY2 .skip (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨128,72⟩ ⟨1,-5⟩ 2)))) .skip) (.splitX2 (.splitY3 (.leaf ⟨0,1⟩ ⟨128,56⟩ ⟨1,-5⟩ 3) (.splitY2 .skip (.leaf ⟨3,9⟩ ⟨142,-58⟩ ⟨0,-1⟩ 2))) (.splitY2 (.splitY3 (.leaf ⟨0,5⟩ ⟨122,-30⟩ ⟨0,-1⟩ 4) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨152,76⟩ ⟨1,-10⟩ 4))) (.splitY3 (.leaf ⟨0,1⟩ ⟨140,76⟩ ⟨1,-5⟩ 2) (.leaf ⟨-2,9⟩ ⟨218,-8⟩ ⟨0,-3⟩ 5)))))
private theorem c_55 : checkTwoVarTree true (245760) (966656) (16384) (16384) (-868352) (540672) (16384) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitX2 t_54 t_55
private theorem c_56 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-868352) (540672) (16384) (16384) t_56 = true := combine_splitX2 (by decide) c_54 c_55
private def t_57 : TwoVarTree := .splitY2 t_53 t_56
private theorem c_57 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-868352) (540672) (16384) (16384) t_57 = true := combine_splitY2 (by decide) c_53 c_56
private def t_58 : TwoVarTree := .splitX3 t_52 t_57
private theorem c_58 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-884736) (540672) (32768) (16384) t_58 = true := combine_splitX3 (by decide) c_52 c_57
private def t_59 : TwoVarTree := .skip
private theorem c_59 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-884736) (573440) (32768) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitY3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-884736) (557056) (32768) (32768) t_60 = true := combine_splitY3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitX2 t_51 t_60
private theorem c_61 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-884736) (557056) (32768) (32768) t_61 = true := combine_splitX2 (by decide) c_51 c_60
private def t_62 : TwoVarTree := .skip
private theorem c_62 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-835584) (540672) (16384) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,5⟩ ⟨178,20⟩ ⟨0,-2⟩ 3)) (.splitY2 .skip (.splitX3 .skip (.leaf ⟨0,5⟩ ⟨218,-4⟩ ⟨1,-2⟩ 3)))) .skip) (.splitX2 (.leaf ⟨0,3⟩ ⟨214,50⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,5⟩ ⟨216,6⟩ ⟨1,-2⟩ 4)))
private theorem c_63 : checkTwoVarTree true (147456) (966656) (16384) (16384) (-835584) (540672) (16384) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitY2 (.leaf ⟨0,5⟩ ⟨212,6⟩ ⟨-1,-5⟩ 4) (.leaf ⟨0,1⟩ ⟨136,64⟩ ⟨1,-11⟩ 3)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,9⟩ ⟨146,-20⟩ ⟨0,-1⟩ 5)))) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,11⟩ ⟨156,-10⟩ ⟨0,-1⟩ 5)) .skip) (.splitY3 (.leaf ⟨0,1⟩ ⟨120,74⟩ ⟨2,-4⟩ 2) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨122,72⟩ ⟨0,-4⟩ 2))))) (.splitX2 (.leaf ⟨0,1⟩ ⟨118,68⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,1⟩ ⟨126,76⟩ ⟨2,-2⟩ 2)))
private theorem c_64 : checkTwoVarTree true (180224) (966656) (16384) (16384) (-835584) (540672) (16384) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX2 t_63 t_64
private theorem c_65 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-835584) (540672) (16384) (16384) t_65 = true := combine_splitX2 (by decide) c_63 c_64
private def t_66 : TwoVarTree := .splitY2 t_62 t_65
private theorem c_66 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-835584) (540672) (16384) (16384) t_66 = true := combine_splitY2 (by decide) c_62 c_65
private def t_67 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨0,3⟩ ⟨154,44⟩ ⟨0,-3⟩ 2) (.leaf ⟨1,1⟩ ⟨214,-46⟩ ⟨-5,-14⟩ 3))) (.splitX2 (.leaf ⟨0,3⟩ ⟨154,60⟩ ⟨2,-1⟩ 2) (.leaf ⟨0,5⟩ ⟨210,0⟩ ⟨-1,-4⟩ 5))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,5⟩ ⟨218,14⟩ ⟨1,-3⟩ 6))))
private theorem c_67 : checkTwoVarTree true (147456) (933888) (16384) (16384) (-802816) (540672) (16384) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨0,4⟩ ⟨142,18⟩ ⟨-1,-5⟩ 4) (.leaf ⟨1,1⟩ ⟨152,-20⟩ ⟨-1,-3⟩ 3)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨210,-16⟩ ⟨-3,-11⟩ 3)))) (.splitX2 (.leaf ⟨-2,5⟩ ⟨138,58⟩ ⟨1,-1⟩ 5) (.leaf ⟨0,3⟩ ⟨138,60⟩ ⟨1,-3⟩ 2)))
private theorem c_68 : checkTwoVarTree true (180224) (933888) (16384) (16384) (-802816) (540672) (16384) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitX2 t_67 t_68
private theorem c_69 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-802816) (540672) (16384) (16384) t_69 = true := combine_splitX2 (by decide) c_67 c_68
private def t_70 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨126,72⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,3⟩ ⟨204,0⟩ ⟨-2,-6⟩ 3)) (.splitY2 (.leaf ⟨0,3⟩ ⟨182,84⟩ ⟨1,-5⟩ 2) (.leaf ⟨0,1⟩ ⟨154,84⟩ ⟨1,-1⟩ 2)))
private theorem c_70 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-802816) (540672) (16384) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitY2 t_69 t_70
private theorem c_71 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-802816) (540672) (16384) (16384) t_71 = true := combine_splitY2 (by decide) c_69 c_70
private def t_72 : TwoVarTree := .splitX3 t_66 t_71
private theorem c_72 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-819200) (540672) (32768) (16384) t_72 = true := combine_splitX3 (by decide) c_66 c_71
private def t_73 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨0,5⟩ ⟨192,8⟩ ⟨1,-3⟩ 4) (.leaf ⟨0,5⟩ ⟨208,0⟩ ⟨1,-3⟩ 3)))) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨100,60⟩ ⟨2,-3⟩ 3) (.leaf ⟨0,1⟩ ⟨112,20⟩ ⟨-1,-7⟩ 3)) (.splitY2 (.leaf ⟨1,8⟩ ⟨140,-20⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,1⟩ ⟨116,64⟩ ⟨0,-4⟩ 2)))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,9⟩ ⟨164,-32⟩ ⟨0,-1⟩ 3))))))))
private theorem c_73 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-835584) (573440) (16384) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨0,5⟩ ⟨210,14⟩ ⟨1,-3⟩ 3)))) .skip) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨154,-46⟩ ⟨-1,-3⟩ 3) (.leaf ⟨0,1⟩ ⟨114,68⟩ ⟨0,-4⟩ 2)))) .skip))
private theorem c_74 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-802816) (573440) (16384) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨0,5⟩ ⟨214,32⟩ ⟨3,-2⟩ 7) (.leaf ⟨0,5⟩ ⟨182,12⟩ ⟨0,-2⟩ 7)) (.leaf ⟨0,3⟩ ⟨202,58⟩ ⟨1,-2⟩ 3)) (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,3⟩ ⟨126,-8⟩ ⟨-1,-3⟩ 4) (.leaf ⟨0,6⟩ ⟨134,0⟩ ⟨1,-1⟩ 7)) (.leaf ⟨0,5⟩ ⟨210,-8⟩ ⟨1,-2⟩ 4)) (.leaf ⟨1,9⟩ ⟨144,-16⟩ ⟨0,-1⟩ 4)) (.leaf ⟨0,1⟩ ⟨150,80⟩ ⟨1,-2⟩ 4)))
private theorem c_75 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-802816) (573440) (16384) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitY2 t_74 t_75
private theorem c_76 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-802816) (573440) (16384) (16384) t_76 = true := combine_splitY2 (by decide) c_74 c_75
private def t_77 : TwoVarTree := .splitX3 t_73 t_76
private theorem c_77 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-819200) (573440) (32768) (16384) t_77 = true := combine_splitX3 (by decide) c_73 c_76
private def t_78 : TwoVarTree := .splitY3 t_72 t_77
private theorem c_78 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-819200) (557056) (32768) (32768) t_78 = true := combine_splitY3 (by decide) c_72 c_77
private def t_79 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨142,86⟩ ⟨3,-10⟩ 3) (.leaf ⟨0,1⟩ ⟨128,56⟩ ⟨1,-5⟩ 3)))) .skip) (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨0,1⟩ ⟨136,48⟩ ⟨1,-10⟩ 4) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨104,52⟩ ⟨1,-2⟩ 3))) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,5⟩ ⟨120,-32⟩ ⟨0,-1⟩ 3)) .skip) (.leaf ⟨0,7⟩ ⟨114,-22⟩ ⟨0,-1⟩ 7)))))
private theorem c_79 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-835584) (540672) (16384) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨0,1⟩ ⟨94,72⟩ ⟨1,-1⟩ 3) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨150,84⟩ ⟨2,-11⟩ 3))) (.leaf ⟨1,1⟩ ⟨160,40⟩ ⟨1,-2⟩ 3)) (.splitX2 (.leaf ⟨0,1⟩ ⟨172,88⟩ ⟨2,-11⟩ 4) (.leaf ⟨0,1⟩ ⟨180,70⟩ ⟨1,-11⟩ 3)))
private theorem c_80 : checkTwoVarTree true (212992) (933888) (16384) (16384) (-802816) (540672) (16384) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨-1,6⟩ ⟨98,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨-2,3⟩ ⟨128,58⟩ ⟨1,-4⟩ 5)) (.leaf ⟨-1,6⟩ ⟨104,0⟩ ⟨0,-1⟩ 4)) (.leaf ⟨1,40⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,4⟩ ⟨128,-32⟩ ⟨0,-1⟩ 6))
private theorem c_81 : checkTwoVarTree true (245760) (933888) (16384) (16384) (-802816) (540672) (16384) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX2 t_80 t_81
private theorem c_82 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-802816) (540672) (16384) (16384) t_82 = true := combine_splitX2 (by decide) c_80 c_81
private def t_83 : TwoVarTree := .splitX3 t_79 t_82
private theorem c_83 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-819200) (540672) (32768) (16384) t_83 = true := combine_splitX3 (by decide) c_79 c_82
private def t_84 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨150,-4⟩ ⟨-3,-10⟩ 3) (.leaf ⟨0,1⟩ ⟨108,66⟩ ⟨1,-1⟩ 3)) (.leaf ⟨-2,3⟩ ⟨198,80⟩ ⟨1,-1⟩ 4)) (.leaf ⟨4,7⟩ ⟨174,-76⟩ ⟨0,-1⟩ 3)) (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-2,5⟩ ⟨170,52⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,4⟩ ⟨124,-32⟩ ⟨0,-1⟩ 4)) (.leaf ⟨0,1⟩ ⟨214,76⟩ ⟨0,-3⟩ 3)) (.leaf ⟨-2,3⟩ ⟨202,76⟩ ⟨0,-3⟩ 4)))
private theorem c_84 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-819200) (540672) (32768) (16384) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitY2 t_83 t_84
private theorem c_85 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-819200) (540672) (32768) (16384) t_85 = true := combine_splitY2 (by decide) c_83 c_84
private def t_86 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX2 .skip (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨146,66⟩ ⟨2,-7⟩ 3))) .skip) (.leaf ⟨1,2⟩ ⟨106,-42⟩ ⟨0,-1⟩ 4)) (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨0,1⟩ ⟨126,46⟩ ⟨1,-7⟩ 4) (.splitY2 (.leaf ⟨0,7⟩ ⟨118,-22⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,3⟩ ⟨16,0⟩ ⟨0,0⟩ 3))) (.splitX2 .skip (.splitY2 .skip (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨166,54⟩ ⟨0,-12⟩ 2))))) (.splitX2 (.leaf ⟨-2,5⟩ ⟨218,60⟩ ⟨-1,-5⟩ 3) (.leaf ⟨0,1⟩ ⟨168,64⟩ ⟨0,-11⟩ 3)))))
private theorem c_86 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-835584) (573440) (16384) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨136,76⟩ ⟨2,-11⟩ 4) (.leaf ⟨0,1⟩ ⟨156,56⟩ ⟨1,-11⟩ 4))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨102,70⟩ ⟨1,-2⟩ 2) (.leaf ⟨0,1⟩ ⟨168,52⟩ ⟨1,-12⟩ 3))))) (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨-1,6⟩ ⟨196,48⟩ ⟨2,-1⟩ 3) .skip) (.splitY2 .skip (.splitY3 (.leaf ⟨-2,3⟩ ⟨140,60⟩ ⟨0,-5⟩ 3) .skip))) (.splitX2 (.leaf ⟨0,1⟩ ⟨140,56⟩ ⟨0,-11⟩ 5) (.leaf ⟨0,7⟩ ⟨120,-24⟩ ⟨0,-1⟩ 6))))
private theorem c_87 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-802816) (573440) (16384) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,3⟩ ⟨180,84⟩ ⟨1,-2⟩ 3) (.leaf ⟨2,3⟩ ⟨158,-58⟩ ⟨0,-1⟩ 2)) (.splitY2 (.leaf ⟨-2,3⟩ ⟨158,62⟩ ⟨0,-2⟩ 5) (.leaf ⟨0,1⟩ ⟨208,76⟩ ⟨0,-2⟩ 3)))
private theorem c_88 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-802816) (573440) (16384) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitY2 t_87 t_88
private theorem c_89 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-802816) (573440) (16384) (16384) t_89 = true := combine_splitY2 (by decide) c_87 c_88
private def t_90 : TwoVarTree := .splitX3 t_86 t_89
private theorem c_90 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-819200) (573440) (32768) (16384) t_90 = true := combine_splitX3 (by decide) c_86 c_89
private def t_91 : TwoVarTree := .splitY3 t_85 t_90
private theorem c_91 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-819200) (557056) (32768) (32768) t_91 = true := combine_splitY3 (by decide) c_85 c_90
private def t_92 : TwoVarTree := .splitX2 t_78 t_91
private theorem c_92 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-819200) (557056) (32768) (32768) t_92 = true := combine_splitX2 (by decide) c_78 c_91
private def t_93 : TwoVarTree := .splitX3 t_61 t_92
private theorem c_93 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-851968) (557056) (65536) (32768) t_93 = true := combine_splitX3 (by decide) c_61 c_92
private def t_94 : TwoVarTree := .skip
private theorem c_94 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-884736) (622592) (32768) (32768) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .skip
private theorem c_95 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-835584) (606208) (16384) (16384) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .skip
private theorem c_96 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-802816) (606208) (16384) (16384) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨0,2⟩ ⟨102,10⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,5⟩ ⟨218,4⟩ ⟨1,-3⟩ 4))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨0,3⟩ ⟨174,34⟩ ⟨1,-6⟩ 3) (.leaf ⟨0,1⟩ ⟨114,50⟩ ⟨2,-3⟩ 3)))))
private theorem c_97 : checkTwoVarTree true (147456) (966656) (16384) (16384) (-802816) (606208) (16384) (16384) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨0,3⟩ ⟨134,-8⟩ ⟨0,-3⟩ 3))) (.leaf ⟨0,1⟩ ⟨94,72⟩ ⟨2,-3⟩ 3)) .skip) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,3⟩ ⟨134,-4⟩ ⟨0,-3⟩ 3) .skip) (.leaf ⟨0,3⟩ ⟨134,-4⟩ ⟨0,-3⟩ 3)) (.splitY2 (.leaf ⟨0,4⟩ ⟨162,4⟩ ⟨-1,-5⟩ 3) (.leaf ⟨0,5⟩ ⟨206,-22⟩ ⟨1,-2⟩ 4))))
private theorem c_98 : checkTwoVarTree true (180224) (966656) (16384) (16384) (-802816) (606208) (16384) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitX2 t_97 t_98
private theorem c_99 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-802816) (606208) (16384) (16384) t_99 = true := combine_splitX2 (by decide) c_97 c_98
private def t_100 : TwoVarTree := .splitY2 t_96 t_99
private theorem c_100 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-802816) (606208) (16384) (16384) t_100 = true := combine_splitY2 (by decide) c_96 c_99
private def t_101 : TwoVarTree := .splitX3 t_95 t_100
private theorem c_101 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-819200) (606208) (32768) (16384) t_101 = true := combine_splitX3 (by decide) c_95 c_100
private def t_102 : TwoVarTree := .skip
private theorem c_102 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-819200) (638976) (32768) (16384) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitY3 t_101 t_102
private theorem c_103 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-819200) (622592) (32768) (32768) t_103 = true := combine_splitY3 (by decide) c_101 c_102
private def t_104 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨0,3⟩ ⟨202,-2⟩ ⟨0,-5⟩ 3)))) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨2,5⟩ ⟨124,-52⟩ ⟨0,-1⟩ 2)) (.leaf ⟨0,1⟩ ⟨148,56⟩ ⟨1,-11⟩ 3))) .skip)))
private theorem c_104 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-835584) (606208) (16384) (16384) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨0,7⟩ ⟨120,-28⟩ ⟨0,-1⟩ 7)))) .skip)) (.splitX2 (.splitY2 (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨1,9⟩ ⟨142,-28⟩ ⟨0,-1⟩ 7)) .skip) (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨102,70⟩ ⟨1,-2⟩ 3) .skip) (.leaf ⟨-2,5⟩ ⟨154,56⟩ ⟨1,-2⟩ 2))) (.leaf ⟨0,3⟩ ⟨178,70⟩ ⟨2,-2⟩ 2)) (.splitY2 (.leaf ⟨0,3⟩ ⟨198,16⟩ ⟨-1,-4⟩ 5) (.leaf ⟨0,1⟩ ⟨136,76⟩ ⟨1,-2⟩ 3))))
private theorem c_105 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-802816) (606208) (16384) (16384) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .splitX3 t_104 t_105
private theorem c_106 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-819200) (606208) (32768) (16384) t_106 = true := combine_splitX3 (by decide) c_104 c_105
private def t_107 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨126,76⟩ ⟨1,-2⟩ 3))) .skip) (.splitY3 (.splitY2 .skip (.leaf ⟨2,5⟩ ⟨118,-66⟩ ⟨0,-1⟩ 4)) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨154,-60⟩ ⟨1,-2⟩ 2) (.leaf ⟨0,1⟩ ⟨126,60⟩ ⟨1,-2⟩ 2))))))))
private theorem c_107 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-819200) (638976) (32768) (16384) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := .splitY3 t_106 t_107
private theorem c_108 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-819200) (622592) (32768) (32768) t_108 = true := combine_splitY3 (by decide) c_106 c_107
private def t_109 : TwoVarTree := .splitX2 t_103 t_108
private theorem c_109 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-819200) (622592) (32768) (32768) t_109 = true := combine_splitX2 (by decide) c_103 c_108
private def t_110 : TwoVarTree := .splitX3 t_94 t_109
private theorem c_110 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-851968) (622592) (65536) (32768) t_110 = true := combine_splitX3 (by decide) c_94 c_109
private def t_111 : TwoVarTree := .splitY3 t_93 t_110
private theorem c_111 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-851968) (589824) (65536) (65536) t_111 = true := combine_splitY3 (by decide) c_93 c_110
private def t_112 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,5⟩ ⟨200,24⟩ ⟨1,-2⟩ 4) .skip) (.leaf ⟨0,5⟩ ⟨214,26⟩ ⟨3,-1⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨0,2⟩ ⟨73,4⟩ ⟨0,-1⟩ 4) .skip) (.leaf ⟨0,5⟩ ⟨164,2⟩ ⟨0,-2⟩ 6)))) .skip)
private theorem c_112 : checkTwoVarTree true (147456) (991232) (16384) (8192) (-884736) (557056) (32768) (32768) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨132,76⟩ ⟨3,-7⟩ 3)) (.leaf ⟨0,1⟩ ⟨130,88⟩ ⟨1,-2⟩ 4)) (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,3⟩ ⟨142,8⟩ ⟨0,-7⟩ 4) .skip) (.leaf ⟨0,3⟩ ⟨186,16⟩ ⟨1,-2⟩ 3)) (.splitY2 (.leaf ⟨0,5⟩ ⟨198,4⟩ ⟨0,-2⟩ 4) (.leaf ⟨0,5⟩ ⟨162,-12⟩ ⟨0,-1⟩ 6)))))
private theorem c_113 : checkTwoVarTree true (147456) (1007616) (16384) (8192) (-884736) (557056) (32768) (32768) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := .splitY2 t_112 t_113
private theorem c_114 : checkTwoVarTree true (147456) (999424) (16384) (16384) (-884736) (557056) (32768) (32768) t_114 = true := combine_splitY2 (by decide) c_112 c_113
private def t_115 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨102,56⟩ ⟨1,-1⟩ 3) (.splitY2 (.leaf ⟨0,1⟩ ⟨108,62⟩ ⟨2,-3⟩ 3) (.leaf ⟨1,8⟩ ⟨162,-32⟩ ⟨0,-1⟩ 6)))) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨112,56⟩ ⟨1,-7⟩ 4))))
private theorem c_115 : checkTwoVarTree true (180224) (991232) (16384) (8192) (-884736) (557056) (32768) (32768) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨120,64⟩ ⟨2,-2⟩ 4) (.leaf ⟨0,1⟩ ⟨142,76⟩ ⟨1,-2⟩ 4)) (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨0,8⟩ ⟨170,-6⟩ ⟨0,-1⟩ 6) (.leaf ⟨0,8⟩ ⟨196,-18⟩ ⟨0,-1⟩ 5)) (.leaf ⟨0,1⟩ ⟨128,72⟩ ⟨1,-2⟩ 2))))
private theorem c_116 : checkTwoVarTree true (180224) (1007616) (16384) (8192) (-884736) (557056) (32768) (32768) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := .splitY2 t_115 t_116
private theorem c_117 : checkTwoVarTree true (180224) (999424) (16384) (16384) (-884736) (557056) (32768) (32768) t_117 = true := combine_splitY2 (by decide) c_115 c_116
private def t_118 : TwoVarTree := .splitX2 t_114 t_117
private theorem c_118 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-884736) (557056) (32768) (32768) t_118 = true := combine_splitX2 (by decide) c_114 c_117
private def t_119 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨154,76⟩ ⟨1,-2⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,3⟩ ⟨162,22⟩ ⟨0,-5⟩ 4) (.splitY2 (.leaf ⟨0,6⟩ ⟨216,4⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,5⟩ ⟨144,-8⟩ ⟨0,-1⟩ 6))) (.leaf ⟨0,3⟩ ⟨154,-20⟩ ⟨0,-1⟩ 6))) (.splitY3 (.leaf ⟨0,3⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨182,90⟩ ⟨3,-4⟩ 6)))
private theorem c_119 : checkTwoVarTree true (147456) (999424) (16384) (16384) (-819200) (557056) (32768) (32768) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨152,-44⟩ ⟨0,-1⟩ 2) (.leaf ⟨0,1⟩ ⟨218,72⟩ ⟨1,-2⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨160,36⟩ ⟨-1,-14⟩ 5) (.splitY2 (.leaf ⟨0,1⟩ ⟨118,68⟩ ⟨1,-2⟩ 2) (.leaf ⟨0,1⟩ ⟨150,80⟩ ⟨3,-4⟩ 2))) (.leaf ⟨0,3⟩ ⟨154,-38⟩ ⟨0,-1⟩ 4))) (.leaf ⟨0,3⟩ ⟨186,14⟩ ⟨1,-2⟩ 3))
private theorem c_120 : checkTwoVarTree true (180224) (999424) (16384) (16384) (-819200) (557056) (32768) (32768) t_120 = true := by decide +kernel
private def t_121 : TwoVarTree := .splitX2 t_119 t_120
private theorem c_121 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-819200) (557056) (32768) (32768) t_121 = true := combine_splitX2 (by decide) c_119 c_120
private def t_122 : TwoVarTree := .splitX3 t_118 t_121
private theorem c_122 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-851968) (557056) (65536) (32768) t_122 = true := combine_splitX3 (by decide) c_118 c_121
private def t_123 : TwoVarTree := .skip
private theorem c_123 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-884736) (622592) (32768) (32768) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨3,4⟩ ⟨218,-90⟩ ⟨0,-4⟩ 6) (.leaf ⟨0,3⟩ ⟨174,78⟩ ⟨3,-1⟩ 2)) (.splitX3 .skip (.splitX2 (.leaf ⟨2,7⟩ ⟨154,-16⟩ ⟨1,-1⟩ 3) (.leaf ⟨3,3⟩ ⟨218,-90⟩ ⟨1,-4⟩ 2)))) (.splitY3 (.leaf ⟨3,4⟩ ⟨114,-46⟩ ⟨0,-2⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨80,8⟩ ⟨0,-2⟩ 4)) (.leaf ⟨0,3⟩ ⟨174,78⟩ ⟨4,-3⟩ 2))))
private theorem c_124 : checkTwoVarTree true (147456) (999424) (16384) (16384) (-819200) (622592) (32768) (32768) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨100,70⟩ ⟨2,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨108,62⟩ ⟨2,-3⟩ 3)) (.leaf ⟨0,1⟩ ⟨140,76⟩ ⟨1,-2⟩ 3)) (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,5⟩ ⟨148,0⟩ ⟨1,-1⟩ 3) .skip) (.leaf ⟨0,5⟩ ⟨150,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,2⟩ ⟨162,12⟩ ⟨0,-7⟩ 4))))
private theorem c_125 : checkTwoVarTree true (180224) (991232) (16384) (8192) (-819200) (622592) (32768) (32768) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := (.splitY3 (.leaf ⟨0,1⟩ ⟨140,76⟩ ⟨1,-2⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨0,3⟩ ⟨140,-8⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨16,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨156,76⟩ ⟨3,-4⟩ 4)))
private theorem c_126 : checkTwoVarTree true (180224) (1007616) (16384) (8192) (-819200) (622592) (32768) (32768) t_126 = true := by decide +kernel
private def t_127 : TwoVarTree := .splitY2 t_125 t_126
private theorem c_127 : checkTwoVarTree true (180224) (999424) (16384) (16384) (-819200) (622592) (32768) (32768) t_127 = true := combine_splitY2 (by decide) c_125 c_126
private def t_128 : TwoVarTree := .splitX2 t_124 t_127
private theorem c_128 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-819200) (622592) (32768) (32768) t_128 = true := combine_splitX2 (by decide) c_124 c_127
private def t_129 : TwoVarTree := .splitX3 t_123 t_128
private theorem c_129 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-851968) (622592) (65536) (32768) t_129 = true := combine_splitX3 (by decide) c_123 c_128
private def t_130 : TwoVarTree := .splitY3 t_122 t_129
private theorem c_130 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-851968) (589824) (65536) (65536) t_130 = true := combine_splitY3 (by decide) c_122 c_129
private def t_131 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨152,68⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,1⟩ ⟨142,40⟩ ⟨1,-6⟩ 6)) (.leaf ⟨0,1⟩ ⟨154,48⟩ ⟨1,-2⟩ 3)) (.splitY2 (.leaf ⟨0,1⟩ ⟨162,76⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,3⟩ ⟨64,0⟩ ⟨0,0⟩ 3)))
private theorem c_131 : checkTwoVarTree true (163840) (1032192) (32768) (16384) (-884736) (557056) (32768) (32768) t_131 = true := by decide +kernel
private def t_132 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,3⟩ ⟨62,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,1⟩ ⟨170,6⟩ ⟨0,-4⟩ 3) (.leaf ⟨0,1⟩ ⟨31,0⟩ ⟨0,0⟩ 2))) (.leaf ⟨0,1⟩ ⟨38,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨218,72⟩ ⟨1,-2⟩ 3))
private theorem c_132 : checkTwoVarTree true (163840) (1032192) (32768) (16384) (-819200) (557056) (32768) (32768) t_132 = true := by decide +kernel
private def t_133 : TwoVarTree := .splitX3 t_131 t_132
private theorem c_133 : checkTwoVarTree true (163840) (1032192) (32768) (16384) (-851968) (557056) (65536) (32768) t_133 = true := combine_splitX3 (by decide) c_131 c_132
private def t_134 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨80,0⟩ ⟨0,-1⟩ 6)) .skip) (.leaf ⟨0,1⟩ ⟨106,0⟩ ⟨0,-1⟩ 5)) (.splitY2 (.leaf ⟨0,5⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨154,24⟩ ⟨1,-2⟩ 3)))
private theorem c_134 : checkTwoVarTree true (163840) (1032192) (32768) (16384) (-884736) (622592) (32768) (32768) t_134 = true := by decide +kernel
private def t_135 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨100,0⟩ ⟨0,-1⟩ 6) (.leaf ⟨0,1⟩ ⟨180,88⟩ ⟨2,-4⟩ 4)) (.leaf ⟨0,1⟩ ⟨114,-16⟩ ⟨0,-1⟩ 5)) (.splitY2 (.leaf ⟨0,1⟩ ⟨154,40⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,4⟩ ⟨200,-64⟩ ⟨1,-1⟩ 6)))
private theorem c_135 : checkTwoVarTree true (163840) (1032192) (32768) (16384) (-819200) (622592) (32768) (32768) t_135 = true := by decide +kernel
private def t_136 : TwoVarTree := .splitX3 t_134 t_135
private theorem c_136 : checkTwoVarTree true (163840) (1032192) (32768) (16384) (-851968) (622592) (65536) (32768) t_136 = true := combine_splitX3 (by decide) c_134 c_135
private def t_137 : TwoVarTree := .splitY3 t_133 t_136
private theorem c_137 : checkTwoVarTree true (163840) (1032192) (32768) (16384) (-851968) (589824) (65536) (65536) t_137 = true := combine_splitY3 (by decide) c_133 c_136
private def t_138 : TwoVarTree := .splitY2 t_130 t_137
private theorem c_138 : checkTwoVarTree true (163840) (1015808) (32768) (32768) (-851968) (589824) (65536) (65536) t_138 = true := combine_splitY2 (by decide) c_130 c_137
private def t_139 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨118,80⟩ ⟨1,-2⟩ 4)) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨110,46⟩ ⟨2,-3⟩ 5))) (.leaf ⟨0,1⟩ ⟨140,76⟩ ⟨1,-2⟩ 5))
private theorem c_139 : checkTwoVarTree true (212992) (999424) (16384) (16384) (-884736) (557056) (32768) (32768) t_139 = true := by decide +kernel
private def t_140 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨3,9⟩ ⟨158,-74⟩ ⟨0,-1⟩ 3) (.splitY2 .skip (.splitY3 (.leaf ⟨-2,9⟩ ⟨128,0⟩ ⟨0,0⟩ 5) .skip))) (.leaf ⟨0,1⟩ ⟨130,68⟩ ⟨1,-1⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨2,9⟩ ⟨168,-56⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨174,54⟩ ⟨0,-12⟩ 3)))) (.leaf ⟨0,1⟩ ⟨168,80⟩ ⟨1,-4⟩ 4))
private theorem c_140 : checkTwoVarTree true (245760) (999424) (16384) (16384) (-884736) (557056) (32768) (32768) t_140 = true := by decide +kernel
private def t_141 : TwoVarTree := .splitX2 t_139 t_140
private theorem c_141 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-884736) (557056) (32768) (32768) t_141 = true := combine_splitX2 (by decide) c_139 c_140
private def t_142 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨4,7⟩ ⟨96,-48⟩ ⟨0,-2⟩ 3) (.leaf ⟨0,1⟩ ⟨218,76⟩ ⟨1,-2⟩ 4)) (.splitY2 (.leaf ⟨0,1⟩ ⟨190,76⟩ ⟨0,-3⟩ 5) (.leaf ⟨-1,13⟩ ⟨142,0⟩ ⟨0,0⟩ 3)))
private theorem c_142 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-819200) (557056) (32768) (32768) t_142 = true := by decide +kernel
private def t_143 : TwoVarTree := .splitX3 t_141 t_142
private theorem c_143 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-851968) (557056) (65536) (32768) t_143 = true := combine_splitX3 (by decide) c_141 c_142
private def t_144 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,2⟩ ⟨202,-64⟩ ⟨0,-3⟩ 3) (.leaf ⟨0,1⟩ ⟨142,64⟩ ⟨1,-2⟩ 2))) .skip)) (.splitY2 .skip (.leaf ⟨-1,3⟩ ⟨154,28⟩ ⟨1,-1⟩ 4)))
private theorem c_144 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-884736) (622592) (32768) (32768) t_144 = true := by decide +kernel
private def t_145 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨104,60⟩ ⟨1,-3⟩ 2) (.leaf ⟨1,8⟩ ⟨168,-40⟩ ⟨0,-1⟩ 4)) (.leaf ⟨0,1⟩ ⟨120,76⟩ ⟨2,-2⟩ 3)) (.leaf ⟨1,5⟩ ⟨48,-12⟩ ⟨0,0⟩ 7)) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨118,68⟩ ⟨1,-1⟩ 4))) (.splitY3 (.leaf ⟨0,1⟩ ⟨164,68⟩ ⟨2,-2⟩ 4) (.leaf ⟨0,1⟩ ⟨160,76⟩ ⟨1,-4⟩ 4)))
private theorem c_145 : checkTwoVarTree true (212992) (999424) (16384) (16384) (-819200) (622592) (32768) (32768) t_145 = true := by decide +kernel
private def t_146 : TwoVarTree := (.splitY2 (.leaf ⟨2,9⟩ ⟨182,-58⟩ ⟨0,-1⟩ 4) (.splitY3 (.leaf ⟨0,3⟩ ⟨210,12⟩ ⟨1,-2⟩ 2) (.leaf ⟨0,1⟩ ⟨154,72⟩ ⟨1,-2⟩ 3)))
private theorem c_146 : checkTwoVarTree true (245760) (999424) (16384) (16384) (-819200) (622592) (32768) (32768) t_146 = true := by decide +kernel
private def t_147 : TwoVarTree := .splitX2 t_145 t_146
private theorem c_147 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-819200) (622592) (32768) (32768) t_147 = true := combine_splitX2 (by decide) c_145 c_146
private def t_148 : TwoVarTree := .splitX3 t_144 t_147
private theorem c_148 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-851968) (622592) (65536) (32768) t_148 = true := combine_splitX3 (by decide) c_144 c_147
private def t_149 : TwoVarTree := .splitY3 t_143 t_148
private theorem c_149 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-851968) (589824) (65536) (65536) t_149 = true := combine_splitY3 (by decide) c_143 c_148
private def t_150 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,2⟩ ⟨204,-74⟩ ⟨0,-1⟩ 3) .skip) (.leaf ⟨1,0⟩ ⟨218,-84⟩ ⟨0,-1⟩ 3)) (.splitX2 (.leaf ⟨0,3⟩ ⟨59,-1⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨154,-28⟩ ⟨0,-1⟩ 3))) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨182,90⟩ ⟨3,-4⟩ 4) .skip) (.leaf ⟨0,3⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨0,5⟩ ⟨108,0⟩ ⟨0,0⟩ 6) (.leaf ⟨0,3⟩ ⟨218,-84⟩ ⟨0,-1⟩ 4))))
private theorem c_150 : checkTwoVarTree true (229376) (1032192) (32768) (16384) (-851968) (589824) (65536) (65536) t_150 = true := by decide +kernel
private def t_151 : TwoVarTree := .splitY2 t_149 t_150
private theorem c_151 : checkTwoVarTree true (229376) (1015808) (32768) (32768) (-851968) (589824) (65536) (65536) t_151 = true := combine_splitY2 (by decide) c_149 c_150
private def t_152 : TwoVarTree := .splitX2 t_138 t_151
private theorem c_152 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (-851968) (589824) (65536) (65536) t_152 = true := combine_splitX2 (by decide) c_138 c_151
private def t_153 : TwoVarTree := .splitY2 t_111 t_152
private theorem c_153 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-851968) (589824) (65536) (65536) t_153 = true := combine_splitY2 (by decide) c_111 c_152
private def t_154 : TwoVarTree := .splitX2 t_50 t_153
private theorem c_154 : checkTwoVarTree true (131072) (983040) (131072) (65536) (-851968) (589824) (65536) (65536) t_154 = true := combine_splitX2 (by decide) c_50 c_153
private def t_155 : TwoVarTree := .splitY2 t_1 t_154
private theorem c_155 : checkTwoVarTree true (131072) (917504) (131072) (131072) (-851968) (589824) (65536) (65536) t_155 = true := combine_splitY2 (by decide) c_1 c_154
private def t_156 : TwoVarTree := .splitX3 t_0 t_155
private theorem c_156 : checkTwoVarTree true (131072) (917504) (131072) (131072) (-917504) (589824) (131072) (65536) t_156 = true := combine_splitX3 (by decide) c_0 c_155

def s3_tree_237 : TwoVarTree := t_156
theorem s3_cert_237 : checkTwoVarTree true (131072) (917504) (131072) (131072) (-917504) (589824) (131072) (65536) s3_tree_237 = true := c_156

end DualSmale
