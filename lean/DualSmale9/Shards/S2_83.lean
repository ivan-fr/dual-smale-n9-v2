import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 .skip (.splitY3 .skip (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,0⟩ 5) (.leaf ⟨218,-90⟩ ⟨0,0⟩ ⟨1,0⟩ 2)))) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)))))
private theorem c_0 : checkTwoVarTree false (262144) (655360) (262144) (131072) (-393216) (-917504) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitY3 .skip (.splitX2 (.splitX3 (.leaf ⟨98,16⟩ ⟨0,0⟩ ⟨1,0⟩ 4) (.leaf ⟨132,16⟩ ⟨0,0⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitY3 .skip (.splitY2 .skip (.leaf ⟨190,-64⟩ ⟨0,0⟩ ⟨1,-1⟩ 2))) (.leaf ⟨124,8⟩ ⟨0,0⟩ ⟨1,0⟩ 5))))) (.splitY2 (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,0⟩ 4)) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,0⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,0⟩ 5))))
private theorem c_1 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-393216) (-983040) (131072) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,0⟩ 2)) (.splitY3 (.splitX3 .skip (.leaf ⟨158,-32⟩ ⟨0,0⟩ ⟨1,0⟩ 2)) (.leaf ⟨208,-32⟩ ⟨0,0⟩ ⟨1,0⟩ 2)))
private theorem c_2 : checkTwoVarTree false (131072) (851968) (131072) (65536) (-458752) (-851968) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨136,50⟩ ⟨0,0⟩ ⟨1,0⟩ 3) (.leaf ⟨198,-64⟩ ⟨0,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨146,2⟩ ⟨0,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,0⟩ 4))
private theorem c_3 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-458752) (-851968) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨130,32⟩ ⟨0,0⟩ ⟨1,0⟩ 5) (.leaf ⟨164,0⟩ ⟨0,0⟩ ⟨1,0⟩ 2)) (.leaf ⟨148,-16⟩ ⟨0,0⟩ ⟨1,0⟩ 4))
private theorem c_4 : checkTwoVarTree false (196608) (950272) (65536) (32768) (-458752) (-851968) (65536) (65536) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨206,-64⟩ ⟨0,0⟩ ⟨1,-1⟩ 2) (.leaf ⟨160,20⟩ ⟨-1,-2⟩ ⟨1,0⟩ 2)) (.leaf ⟨176,16⟩ ⟨-1,-5⟩ ⟨1,0⟩ 2)) (.splitY3 (.splitX3 (.leaf ⟨198,-72⟩ ⟨0,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨160,16⟩ ⟨0,0⟩ ⟨1,0⟩ 2)) (.leaf ⟨176,16⟩ ⟨0,0⟩ ⟨1,0⟩ 2)))
private theorem c_5 : checkTwoVarTree false (196608) (1015808) (65536) (32768) (-458752) (-851968) (65536) (65536) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY2 t_4 t_5
private theorem c_6 : checkTwoVarTree false (196608) (983040) (65536) (65536) (-458752) (-851968) (65536) (65536) t_6 = true := combine_splitY2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitX2 t_3 t_6
private theorem c_7 : checkTwoVarTree false (131072) (983040) (131072) (65536) (-458752) (-851968) (65536) (65536) t_7 = true := combine_splitX2 (by decide) c_3 c_6
private def t_8 : TwoVarTree := .splitY2 t_2 t_7
private theorem c_8 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-458752) (-851968) (65536) (65536) t_8 = true := combine_splitY2 (by decide) c_2 c_7
private def t_9 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) (.splitX2 (.leaf ⟨218,-84⟩ ⟨0,0⟩ ⟨1,0⟩ 3) (.leaf ⟨212,-80⟩ ⟨0,0⟩ ⟨1,0⟩ 4)))
private theorem c_9 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-327680) (-851968) (65536) (65536) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX3 t_8 t_9
private theorem c_10 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-393216) (-851968) (131072) (65536) t_10 = true := combine_splitX3 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitY3 t_1 t_10
private theorem c_11 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-393216) (-917504) (131072) (131072) t_11 = true := combine_splitY3 (by decide) c_1 c_10
private def t_12 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 .skip (.splitX3 .skip (.leaf ⟨146,-16⟩ ⟨0,0⟩ ⟨1,0⟩ 4))) (.splitY3 .skip (.splitX3 (.leaf ⟨152,28⟩ ⟨0,0⟩ ⟨1,0⟩ 5) (.leaf ⟨164,0⟩ ⟨0,0⟩ ⟨1,0⟩ 4)))) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,0⟩ 3) (.leaf ⟨218,22⟩ ⟨0,-1⟩ ⟨1,0⟩ 6)))
private theorem c_12 : checkTwoVarTree false (393216) (851968) (131072) (65536) (-393216) (-983040) (131072) (65536) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.leaf ⟨146,32⟩ ⟨0,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨178,-32⟩ ⟨0,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨186,-40⟩ ⟨0,0⟩ ⟨1,0⟩ 4))
private theorem c_13 : checkTwoVarTree false (327680) (851968) (65536) (65536) (-458752) (-851968) (65536) (65536) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitX2 (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨1,0⟩ 5) (.leaf ⟨180,34⟩ ⟨3,-4⟩ ⟨1,0⟩ 3))
private theorem c_14 : checkTwoVarTree false (458752) (819200) (65536) (32768) (-491520) (-884736) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨144,32⟩ ⟨0,0⟩ ⟨1,0⟩ 3) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨104,20⟩ ⟨0,0⟩ ⟨1,0⟩ 2)) (.leaf ⟨130,16⟩ ⟨0,0⟩ ⟨1,0⟩ 2)) (.leaf ⟨134,16⟩ ⟨0,0⟩ ⟨1,0⟩ 2))) (.splitY2 (.leaf ⟨156,40⟩ ⟨3,-4⟩ ⟨1,0⟩ 3) (.splitX2 (.leaf ⟨142,40⟩ ⟨2,-4⟩ ⟨1,0⟩ 3) (.leaf ⟨192,64⟩ ⟨10,-24⟩ ⟨1,0⟩ 2))))
private theorem c_15 : checkTwoVarTree false (458752) (884736) (65536) (32768) (-491520) (-884736) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY2 t_14 t_15
private theorem c_16 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-491520) (-884736) (32768) (32768) t_16 = true := combine_splitY2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := (.leaf ⟨214,-20⟩ ⟨0,0⟩ ⟨1,0⟩ 3)
private theorem c_17 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-425984) (-884736) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX3 t_16 t_17
private theorem c_18 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-458752) (-884736) (65536) (32768) t_18 = true := combine_splitX3 (by decide) c_16 c_17
private def t_19 : TwoVarTree := (.leaf ⟨218,-32⟩ ⟨0,0⟩ ⟨1,0⟩ 5)
private theorem c_19 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-458752) (-819200) (65536) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY3 t_18 t_19
private theorem c_20 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-458752) (-851968) (65536) (65536) t_20 = true := combine_splitY3 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitX2 t_13 t_20
private theorem c_21 : checkTwoVarTree false (393216) (851968) (131072) (65536) (-458752) (-851968) (65536) (65536) t_21 = true := combine_splitX2 (by decide) c_13 c_20
private def t_22 : TwoVarTree := (.splitX2 (.leaf ⟨218,-90⟩ ⟨0,0⟩ ⟨1,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))
private theorem c_22 : checkTwoVarTree false (393216) (851968) (131072) (65536) (-327680) (-851968) (65536) (65536) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX3 t_21 t_22
private theorem c_23 : checkTwoVarTree false (393216) (851968) (131072) (65536) (-393216) (-851968) (131072) (65536) t_23 = true := combine_splitX3 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitY3 t_12 t_23
private theorem c_24 : checkTwoVarTree false (393216) (851968) (131072) (65536) (-393216) (-917504) (131072) (131072) t_24 = true := combine_splitY3 (by decide) c_12 c_23
private def t_25 : TwoVarTree := (.splitY3 .skip (.splitX3 (.leaf ⟨198,-72⟩ ⟨0,0⟩ ⟨1,-1⟩ 5) (.splitY2 (.leaf ⟨104,0⟩ ⟨0,0⟩ ⟨1,0⟩ 5) (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,0⟩ 4) .skip) (.splitY3 (.splitX3 (.leaf ⟨70,0⟩ ⟨0,0⟩ ⟨1,0⟩ 5) (.leaf ⟨114,8⟩ ⟨0,-4⟩ ⟨1,0⟩ 3)) (.splitX3 (.leaf ⟨100,16⟩ ⟨0,0⟩ ⟨1,0⟩ 3) (.leaf ⟨128,0⟩ ⟨-1,-12⟩ ⟨1,0⟩ 3)))))))
private theorem c_25 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-458752) (-983040) (65536) (65536) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitY3 (.leaf ⟨154,0⟩ ⟨0,0⟩ ⟨1,0⟩ 6) (.splitX3 (.leaf ⟨154,0⟩ ⟨0,0⟩ ⟨1,0⟩ 5) (.leaf ⟨186,-32⟩ ⟨0,0⟩ ⟨1,0⟩ 2)))
private theorem c_26 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-327680) (-983040) (65536) (65536) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX3 t_25 t_26
private theorem c_27 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-393216) (-983040) (131072) (65536) t_27 = true := combine_splitX3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨148,40⟩ ⟨0,-3⟩ ⟨1,0⟩ 3) (.splitX2 (.leaf ⟨132,40⟩ ⟨-2,-4⟩ ⟨1,0⟩ 3) (.leaf ⟨218,-80⟩ ⟨0,0⟩ ⟨1,-1⟩ 2))) (.leaf ⟨190,16⟩ ⟨0,0⟩ ⟨1,0⟩ 2)) (.leaf ⟨190,0⟩ ⟨0,0⟩ ⟨1,0⟩ 2))
private theorem c_28 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-458752) (-851968) (65536) (65536) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨164,64⟩ ⟨0,-4⟩ ⟨1,0⟩ 3) (.leaf ⟨218,-72⟩ ⟨0,0⟩ ⟨1,-1⟩ 2)) (.leaf ⟨156,0⟩ ⟨0,0⟩ ⟨1,0⟩ 2)) (.leaf ⟨208,8⟩ ⟨0,0⟩ ⟨1,0⟩ 2))
private theorem c_29 : checkTwoVarTree false (360448) (950272) (32768) (32768) (-458752) (-851968) (65536) (65536) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX2 t_28 t_29
private theorem c_30 : checkTwoVarTree false (327680) (950272) (65536) (32768) (-458752) (-851968) (65536) (65536) t_30 = true := combine_splitX2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨218,-60⟩ ⟨0,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨180,16⟩ ⟨0,0⟩ ⟨1,0⟩ 3)) (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨210,-60⟩ ⟨0,0⟩ ⟨1,-1⟩ 3) .skip) (.leaf ⟨132,0⟩ ⟨-3,-11⟩ ⟨1,0⟩ 4)) (.splitX3 (.leaf ⟨-1,148⟩ ⟨96,0⟩ ⟨0,0⟩ 7) (.leaf ⟨64,0⟩ ⟨5,-40⟩ ⟨0,0⟩ 2))))
private theorem c_31 : checkTwoVarTree false (327680) (1015808) (65536) (32768) (-458752) (-851968) (65536) (65536) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitY2 t_30 t_31
private theorem c_32 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-458752) (-851968) (65536) (65536) t_32 = true := combine_splitY2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitY3 (.leaf ⟨218,-72⟩ ⟨0,0⟩ ⟨1,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_33 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-327680) (-851968) (65536) (65536) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX3 t_32 t_33
private theorem c_34 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-393216) (-851968) (131072) (65536) t_34 = true := combine_splitX3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitY3 t_27 t_34
private theorem c_35 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-393216) (-917504) (131072) (131072) t_35 = true := combine_splitY3 (by decide) c_27 c_34
private def t_36 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitY3 .skip (.splitY2 (.splitX2 (.splitX3 (.splitY2 (.splitY3 .skip (.splitX2 (.leaf ⟨64,0⟩ ⟨0,-21⟩ ⟨0,0⟩ 5) (.leaf ⟨84,12⟩ ⟨0,0⟩ ⟨1,0⟩ 2))) (.splitY3 .skip (.splitX2 (.leaf ⟨140,4⟩ ⟨-1,-67⟩ ⟨0,0⟩ 4) (.leaf ⟨120,10⟩ ⟨2,-65⟩ ⟨0,0⟩ 4)))) (.leaf ⟨112,24⟩ ⟨0,0⟩ ⟨1,0⟩ 3)) (.splitY2 (.leaf ⟨98,16⟩ ⟨0,0⟩ ⟨1,0⟩ 4) .skip)) .skip)) (.splitY2 (.splitX2 (.leaf ⟨160,30⟩ ⟨0,-5⟩ ⟨1,0⟩ 3) (.leaf ⟨142,16⟩ ⟨2,-12⟩ ⟨1,0⟩ 4)) .skip)))
private theorem c_36 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-458752) (-983040) (65536) (65536) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨122,0⟩ ⟨0,0⟩ ⟨1,0⟩ 6) (.leaf ⟨148,-16⟩ ⟨0,0⟩ ⟨1,0⟩ 4)) (.splitX3 (.splitY2 (.leaf ⟨150,0⟩ ⟨0,0⟩ ⟨1,0⟩ 4) .skip) (.leaf ⟨166,-32⟩ ⟨0,0⟩ ⟨1,0⟩ 4)))
private theorem c_37 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-327680) (-983040) (65536) (65536) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX3 t_36 t_37
private theorem c_38 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-393216) (-983040) (131072) (65536) t_38 = true := combine_splitX3 (by decide) c_36 c_37
private def t_39 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨218,-72⟩ ⟨0,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨142,0⟩ ⟨0,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨156,0⟩ ⟨0,0⟩ ⟨1,0⟩ 4)) (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨142,54⟩ ⟨5,-7⟩ ⟨1,0⟩ 4) .skip) (.leaf ⟨176,24⟩ ⟨0,0⟩ ⟨1,0⟩ 2)) (.splitX3 (.leaf ⟨182,28⟩ ⟨3,-8⟩ ⟨1,0⟩ 2) (.leaf ⟨128,0⟩ ⟨15,-46⟩ ⟨0,0⟩ 2)))) .skip)
private theorem c_39 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-458752) (-851968) (65536) (65536) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨218,-88⟩ ⟨0,0⟩ ⟨1,0⟩ 3) (.leaf ⟨32,0⟩ ⟨2,-7⟩ ⟨0,0⟩ 2)) .skip)
private theorem c_40 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-327680) (-851968) (65536) (65536) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitX3 t_39 t_40
private theorem c_41 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-393216) (-851968) (131072) (65536) t_41 = true := combine_splitX3 (by decide) c_39 c_40
private def t_42 : TwoVarTree := .splitY3 t_38 t_41
private theorem c_42 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-393216) (-917504) (131072) (131072) t_42 = true := combine_splitY3 (by decide) c_38 c_41
private def t_43 : TwoVarTree := .splitX2 t_35 t_42
private theorem c_43 : checkTwoVarTree false (393216) (983040) (131072) (65536) (-393216) (-917504) (131072) (131072) t_43 = true := combine_splitX2 (by decide) c_35 c_42
private def t_44 : TwoVarTree := .splitY2 t_24 t_43
private theorem c_44 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-393216) (-917504) (131072) (131072) t_44 = true := combine_splitY2 (by decide) c_24 c_43
private def t_45 : TwoVarTree := .splitX2 t_11 t_44
private theorem c_45 : checkTwoVarTree false (262144) (917504) (262144) (131072) (-393216) (-917504) (131072) (131072) t_45 = true := combine_splitX2 (by decide) c_11 c_44
private def t_46 : TwoVarTree := .splitY2 t_0 t_45
private theorem c_46 : checkTwoVarTree false (262144) (786432) (262144) (262144) (-393216) (-917504) (131072) (131072) t_46 = true := combine_splitY2 (by decide) c_0 c_45
private def t_47 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX2 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,1⟩ 6) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))
private theorem c_47 : checkTwoVarTree false (262144) (655360) (262144) (131072) (-131072) (-917504) (131072) (131072) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨206,4⟩ ⟨0,-1⟩ ⟨1,1⟩ 5)) (.splitY2 .skip (.splitY3 .skip (.leaf ⟨184,-40⟩ ⟨0,0⟩ ⟨1,1⟩ 2)))) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨164,4⟩ ⟨1,-1⟩ ⟨1,1⟩ 5) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,1⟩ 2)) (.splitY3 (.splitX2 (.leaf ⟨152,20⟩ ⟨1,-1⟩ ⟨1,1⟩ 3) (.leaf ⟨148,16⟩ ⟨1,-1⟩ ⟨1,1⟩ 4)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,1⟩ 3))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,0⟩ 4)))
private theorem c_48 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-196608) (-983040) (65536) (65536) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨218,-90⟩ ⟨0,-1⟩ ⟨1,1⟩ 3) (.leaf ⟨128,0⟩ ⟨0,-3⟩ ⟨0,0⟩ 3))) (.leaf ⟨218,-62⟩ ⟨0,-1⟩ ⟨1,0⟩ 2)) (.splitX2 (.leaf ⟨218,-20⟩ ⟨1,0⟩ ⟨1,0⟩ 2) (.splitY3 (.splitX3 (.leaf ⟨180,16⟩ ⟨0,-1⟩ ⟨1,2⟩ 5) (.leaf ⟨180,-4⟩ ⟨0,-1⟩ ⟨1,1⟩ 2)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 3))))
private theorem c_49 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-65536) (-983040) (65536) (65536) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitX3 t_48 t_49
private theorem c_50 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-131072) (-983040) (131072) (65536) t_50 = true := combine_splitX3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_51 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-131072) (-851968) (131072) (65536) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitY3 t_50 t_51
private theorem c_52 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-131072) (-917504) (131072) (131072) t_52 = true := combine_splitY3 (by decide) c_50 c_51
private def t_53 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,1⟩ 5) (.splitX2 (.leaf ⟨184,8⟩ ⟨1,0⟩ ⟨1,1⟩ 4) (.leaf ⟨214,2⟩ ⟨0,-2⟩ ⟨1,1⟩ 7))) (.splitY3 (.splitX3 (.splitY2 .skip (.leaf ⟨206,-64⟩ ⟨0,0⟩ ⟨1,0⟩ 2)) (.leaf ⟨204,-22⟩ ⟨0,-2⟩ ⟨1,1⟩ 6)) (.leaf ⟨218,-54⟩ ⟨0,0⟩ ⟨1,1⟩ 5)))
private theorem c_53 : checkTwoVarTree false (393216) (851968) (131072) (65536) (-196608) (-983040) (65536) (65536) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨188,-46⟩ ⟨0,-2⟩ ⟨1,0⟩ 6) (.leaf ⟨212,-6⟩ ⟨0,0⟩ ⟨1,1⟩ 6)) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,0⟩ 3) (.splitX3 (.splitY2 (.leaf ⟨140,0⟩ ⟨0,0⟩ ⟨1,1⟩ 4) .skip) (.leaf ⟨218,-34⟩ ⟨0,0⟩ ⟨1,1⟩ 2))))
private theorem c_54 : checkTwoVarTree false (393216) (983040) (131072) (65536) (-196608) (-983040) (65536) (65536) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY2 t_53 t_54
private theorem c_55 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-196608) (-983040) (65536) (65536) t_55 = true := combine_splitY2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitX2 .skip (.leaf ⟨218,-40⟩ ⟨1,-1⟩ ⟨1,1⟩ 2)) (.leaf ⟨214,-78⟩ ⟨1,-1⟩ ⟨1,1⟩ 6)) (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,1⟩ 5) (.splitY3 (.leaf ⟨190,-68⟩ ⟨0,-2⟩ ⟨1,1⟩ 6) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 3)))) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,1⟩ 5) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,1⟩ 4) (.leaf ⟨218,-90⟩ ⟨0,0⟩ ⟨1,1⟩ 2))))
private theorem c_56 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-65536) (-983040) (65536) (65536) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitX3 t_55 t_56
private theorem c_57 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-131072) (-983040) (131072) (65536) t_57 = true := combine_splitX3 (by decide) c_55 c_56
private def t_58 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_58 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-131072) (-851968) (131072) (65536) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitY3 t_57 t_58
private theorem c_59 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-131072) (-917504) (131072) (131072) t_59 = true := combine_splitY3 (by decide) c_57 c_58
private def t_60 : TwoVarTree := .splitX2 t_52 t_59
private theorem c_60 : checkTwoVarTree false (262144) (917504) (262144) (131072) (-131072) (-917504) (131072) (131072) t_60 = true := combine_splitX2 (by decide) c_52 c_59
private def t_61 : TwoVarTree := .splitY2 t_47 t_60
private theorem c_61 : checkTwoVarTree false (262144) (786432) (262144) (262144) (-131072) (-917504) (131072) (131072) t_61 = true := combine_splitY2 (by decide) c_47 c_60
private def t_62 : TwoVarTree := .splitX3 t_46 t_61
private theorem c_62 : checkTwoVarTree false (262144) (786432) (262144) (262144) (-262144) (-917504) (262144) (131072) t_62 = true := combine_splitX3 (by decide) c_46 c_61
private def t_63 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) .skip)) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) .skip) (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip))) .skip)
private theorem c_63 : checkTwoVarTree false (262144) (786432) (262144) (262144) (-262144) (-655360) (262144) (131072) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitY3 t_62 t_63
private theorem c_64 : checkTwoVarTree false (262144) (786432) (262144) (262144) (-262144) (-786432) (262144) (262144) t_64 = true := combine_splitY3 (by decide) c_62 c_63
private def t_65 : TwoVarTree := (.splitY2 (.splitX2 .skip (.leaf ⟨218,-90⟩ ⟨0,0⟩ ⟨1,0⟩ 3)) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,0⟩ 5) (.splitY2 (.leaf ⟨212,-56⟩ ⟨0,0⟩ ⟨1,0⟩ 7) (.splitX2 (.leaf ⟨174,-16⟩ ⟨0,0⟩ ⟨1,0⟩ 7) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,0⟩ 6)))))
private theorem c_65 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-458752) (-983040) (65536) (65536) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7))
private theorem c_66 : checkTwoVarTree false (655360) (589824) (131072) (65536) (-327680) (-983040) (65536) (65536) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨218,0⟩ ⟨0,0⟩ ⟨1,1⟩ 3)) (.splitX3 (.leaf ⟨218,-90⟩ ⟨0,0⟩ ⟨1,0⟩ 3) (.leaf ⟨218,-18⟩ ⟨0,0⟩ ⟨1,1⟩ 4))) (.splitY2 (.splitY3 (.leaf ⟨214,0⟩ ⟨0,0⟩ ⟨1,1⟩ 7) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitX2 (.leaf ⟨218,-90⟩ ⟨4,-11⟩ ⟨1,0⟩ 4) (.leaf ⟨218,-24⟩ ⟨19,-25⟩ ⟨1,0⟩ 5))))
private theorem c_67 : checkTwoVarTree false (655360) (720896) (131072) (65536) (-327680) (-983040) (65536) (65536) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY2 t_66 t_67
private theorem c_68 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-327680) (-983040) (65536) (65536) t_68 = true := combine_splitY2 (by decide) c_66 c_67
private def t_69 : TwoVarTree := .splitX3 t_65 t_68
private theorem c_69 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-393216) (-983040) (131072) (65536) t_69 = true := combine_splitX3 (by decide) c_65 c_68
private def t_70 : TwoVarTree := (.splitX2 (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.leaf ⟨192,-64⟩ ⟨3,-6⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨68,-24⟩ ⟨1,-5⟩ ⟨0,0⟩ 5) (.leaf ⟨122,0⟩ ⟨9,-10⟩ ⟨0,0⟩ 5))))
private theorem c_70 : checkTwoVarTree false (655360) (589824) (131072) (65536) (-458752) (-851968) (65536) (65536) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_71 : checkTwoVarTree false (589824) (720896) (65536) (65536) (-458752) (-851968) (65536) (65536) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨128,0⟩ ⟨7,-11⟩ ⟨0,0⟩ 4) (.leaf ⟨63,0⟩ ⟨4,-6⟩ ⟨0,0⟩ 2)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7) (.leaf ⟨76,0⟩ ⟨8,-11⟩ ⟨0,0⟩ 2)))
private theorem c_72 : checkTwoVarTree false (720896) (688128) (65536) (32768) (-458752) (-851968) (65536) (65536) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨188,0⟩ ⟨13,-14⟩ ⟨1,0⟩ 5) (.leaf ⟨122,4⟩ ⟨13,-23⟩ ⟨0,0⟩ 4)) (.leaf ⟨64,0⟩ ⟨7,-12⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨204,-16⟩ ⟨21,-28⟩ ⟨1,0⟩ 2) (.leaf ⟨198,0⟩ ⟨28,-32⟩ ⟨1,0⟩ 3)) (.leaf ⟨140,10⟩ ⟨26,-37⟩ ⟨0,0⟩ 3)) (.leaf ⟨144,4⟩ ⟨27,-39⟩ ⟨0,0⟩ 2)))
private theorem c_73 : checkTwoVarTree false (720896) (753664) (65536) (32768) (-458752) (-851968) (65536) (65536) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitY2 t_72 t_73
private theorem c_74 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-458752) (-851968) (65536) (65536) t_74 = true := combine_splitY2 (by decide) c_72 c_73
private def t_75 : TwoVarTree := .splitX2 t_71 t_74
private theorem c_75 : checkTwoVarTree false (655360) (720896) (131072) (65536) (-458752) (-851968) (65536) (65536) t_75 = true := combine_splitX2 (by decide) c_71 c_74
private def t_76 : TwoVarTree := .splitY2 t_70 t_75
private theorem c_76 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-458752) (-851968) (65536) (65536) t_76 = true := combine_splitY2 (by decide) c_70 c_75
private def t_77 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)))
private theorem c_77 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-327680) (-851968) (65536) (65536) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX3 t_76 t_77
private theorem c_78 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-393216) (-851968) (131072) (65536) t_78 = true := combine_splitX3 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitY3 t_69 t_78
private theorem c_79 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-393216) (-917504) (131072) (131072) t_79 = true := combine_splitY3 (by decide) c_69 c_78
private def t_80 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨212,-90⟩ ⟨-2,-1⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,1⟩ 3) (.leaf ⟨218,-90⟩ ⟨0,0⟩ ⟨1,1⟩ 3)) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,1⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))
private theorem c_80 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-196608) (-983040) (65536) (65536) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨212,-4⟩ ⟨-1,-2⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨204,-80⟩ ⟨0,0⟩ ⟨1,1⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,1⟩ 2) (.leaf ⟨212,-4⟩ ⟨0,0⟩ ⟨0,1⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_81 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-65536) (-983040) (65536) (65536) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX3 t_80 t_81
private theorem c_82 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-131072) (-983040) (131072) (65536) t_82 = true := combine_splitX3 (by decide) c_80 c_81
private def t_83 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_83 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-131072) (-851968) (131072) (65536) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitY3 t_82 t_83
private theorem c_84 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-131072) (-917504) (131072) (131072) t_84 = true := combine_splitY3 (by decide) c_82 c_83
private def t_85 : TwoVarTree := .splitX3 t_79 t_84
private theorem c_85 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-262144) (-917504) (262144) (131072) t_85 = true := combine_splitX3 (by decide) c_79 c_84
private def t_86 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) .skip) .skip)
private theorem c_86 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-262144) (-655360) (262144) (131072) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitY3 t_85 t_86
private theorem c_87 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-262144) (-786432) (262144) (262144) t_87 = true := combine_splitY3 (by decide) c_85 c_86
private def t_88 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨9,-9⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨9,-9⟩ ⟨0,0⟩ 4))) (.splitX3 (.splitY2 (.leaf ⟨176,-16⟩ ⟨11,-9⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨76,0⟩ ⟨9,-9⟩ ⟨0,0⟩ 3) (.leaf ⟨96,0⟩ ⟨17,-19⟩ ⟨0,0⟩ 2))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) .skip)
private theorem c_88 : checkTwoVarTree false (917504) (589824) (131072) (65536) (-393216) (-917504) (131072) (131072) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨218,-46⟩ ⟨21,-28⟩ ⟨1,0⟩ 3) .skip) .skip) (.splitY2 (.splitX2 (.leaf ⟨124,12⟩ ⟨17,-19⟩ ⟨0,0⟩ 3) .skip) .skip)) (.splitX3 (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨160,-12⟩ ⟨26,-41⟩ ⟨0,0⟩ 5) (.leaf ⟨48,4⟩ ⟨9,-10⟩ ⟨0,0⟩ 2)) .skip) .skip) (.splitY2 (.leaf ⟨92,-12⟩ ⟨18,-19⟩ ⟨0,0⟩ 4) .skip))) .skip)
private theorem c_89 : checkTwoVarTree false (917504) (720896) (131072) (65536) (-393216) (-917504) (131072) (131072) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitY2 t_88 t_89
private theorem c_90 : checkTwoVarTree false (917504) (655360) (131072) (131072) (-393216) (-917504) (131072) (131072) t_90 = true := combine_splitY2 (by decide) c_88 c_89
private def t_91 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip) (.splitX2 (.splitY3 (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨78,4⟩ ⟨8,-9⟩ ⟨0,0⟩ 3) .skip) .skip) (.splitY2 (.leaf ⟨128,0⟩ ⟨9,-9⟩ ⟨0,0⟩ 4) .skip)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) .skip))
private theorem c_91 : checkTwoVarTree false (917504) (655360) (131072) (131072) (-131072) (-917504) (131072) (131072) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitX3 t_90 t_91
private theorem c_92 : checkTwoVarTree false (917504) (655360) (131072) (131072) (-262144) (-917504) (262144) (131072) t_92 = true := combine_splitX3 (by decide) c_90 c_91
private def t_93 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) .skip) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) .skip) .skip))
private theorem c_93 : checkTwoVarTree false (917504) (655360) (131072) (131072) (-262144) (-655360) (262144) (131072) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitY3 t_92 t_93
private theorem c_94 : checkTwoVarTree false (917504) (655360) (131072) (131072) (-262144) (-786432) (262144) (262144) t_94 = true := combine_splitY3 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .splitX2 t_87 t_94
private theorem c_95 : checkTwoVarTree false (786432) (655360) (262144) (131072) (-262144) (-786432) (262144) (262144) t_95 = true := combine_splitX2 (by decide) c_87 c_94
private def t_96 : TwoVarTree := .skip
private theorem c_96 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-458752) (-1015808) (65536) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨132,8⟩ ⟨0,0⟩ ⟨1,0⟩ 3) (.leaf ⟨158,16⟩ ⟨9,-12⟩ ⟨1,0⟩ 3)) (.splitX2 (.splitY3 .skip (.splitY2 (.leaf ⟨114,8⟩ ⟨2,-4⟩ ⟨1,0⟩ 3) (.splitX3 (.leaf ⟨96,8⟩ ⟨3,-4⟩ ⟨1,0⟩ 5) (.leaf ⟨164,36⟩ ⟨9,-20⟩ ⟨1,0⟩ 2)))) (.splitY3 .skip (.leaf ⟨152,32⟩ ⟨12,-22⟩ ⟨1,0⟩ 4))))
private theorem c_97 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-491520) (-950272) (32768) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitY2 (.leaf ⟨140,-16⟩ ⟨0,0⟩ ⟨1,0⟩ 4) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,0⟩ 4) (.splitY3 (.leaf ⟨140,2⟩ ⟨5,-11⟩ ⟨1,0⟩ 3) (.leaf ⟨144,0⟩ ⟨8,-13⟩ ⟨1,0⟩ 6))))
private theorem c_98 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-425984) (-950272) (32768) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitX3 t_97 t_98
private theorem c_99 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-458752) (-950272) (65536) (32768) t_99 = true := combine_splitX3 (by decide) c_97 c_98
private def t_100 : TwoVarTree := .splitY3 t_96 t_99
private theorem c_100 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-458752) (-983040) (65536) (65536) t_100 = true := combine_splitY3 (by decide) c_96 c_99
private def t_101 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨216,-42⟩ ⟨2,-2⟩ ⟨1,0⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,0⟩ 6)) (.splitX2 (.leaf ⟨188,-16⟩ ⟨0,0⟩ ⟨1,0⟩ 5) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,0⟩ 5)))
private theorem c_101 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-327680) (-983040) (65536) (65536) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitX3 t_100 t_101
private theorem c_102 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-393216) (-983040) (131072) (65536) t_102 = true := combine_splitX3 (by decide) c_100 c_101
private def t_103 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨132,8⟩ ⟨0,0⟩ ⟨1,0⟩ 3) (.leaf ⟨158,2⟩ ⟨0,0⟩ ⟨1,0⟩ 2)) (.splitY2 (.leaf ⟨162,16⟩ ⟨6,-7⟩ ⟨1,0⟩ 3) (.splitX2 (.leaf ⟨128,6⟩ ⟨15,-40⟩ ⟨0,0⟩ 6) (.leaf ⟨108,4⟩ ⟨17,-38⟩ ⟨0,0⟩ 4))))
private theorem c_103 : checkTwoVarTree false (589824) (819200) (65536) (32768) (-491520) (-884736) (32768) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨122,14⟩ ⟨2,-3⟩ ⟨1,0⟩ 6) (.leaf ⟨32,0⟩ ⟨3,-10⟩ ⟨0,0⟩ 4)) (.leaf ⟨172,80⟩ ⟨16,-14⟩ ⟨1,0⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨48,0⟩ ⟨7,-19⟩ ⟨0,0⟩ 4) .skip) .skip))
private theorem c_104 : checkTwoVarTree false (589824) (884736) (65536) (32768) (-491520) (-884736) (32768) (32768) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitY2 t_103 t_104
private theorem c_105 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-491520) (-884736) (32768) (32768) t_105 = true := combine_splitY2 (by decide) c_103 c_104
private def t_106 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,0⟩ 4)
private theorem c_106 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-425984) (-884736) (32768) (32768) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitX3 t_105 t_106
private theorem c_107 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-458752) (-884736) (65536) (32768) t_107 = true := combine_splitX3 (by decide) c_105 c_106
private def t_108 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_108 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-458752) (-819200) (65536) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitY3 t_107 t_108
private theorem c_109 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-458752) (-851968) (65536) (65536) t_109 = true := combine_splitY3 (by decide) c_107 c_108
private def t_110 : TwoVarTree := (.splitY2 (.leaf ⟨128,0⟩ ⟨5,-13⟩ ⟨0,0⟩ 6) (.splitX2 (.leaf ⟨90,12⟩ ⟨7,-25⟩ ⟨0,0⟩ 4) (.leaf ⟨120,2⟩ ⟨16,-43⟩ ⟨0,0⟩ 3)))
private theorem c_110 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-327680) (-851968) (65536) (65536) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := .splitX3 t_109 t_110
private theorem c_111 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-393216) (-851968) (131072) (65536) t_111 = true := combine_splitX3 (by decide) c_109 c_110
private def t_112 : TwoVarTree := .splitY3 t_102 t_111
private theorem c_112 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-393216) (-917504) (131072) (131072) t_112 = true := combine_splitY3 (by decide) c_102 c_111
private def t_113 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.splitX2 (.splitY3 .skip (.splitX3 (.splitY2 (.leaf ⟨144,0⟩ ⟨9,-12⟩ ⟨1,0⟩ 3) .skip) (.leaf ⟨184,0⟩ ⟨11,-15⟩ ⟨1,0⟩ 3))) .skip) .skip) (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨210,-40⟩ ⟨9,-19⟩ ⟨1,0⟩ 3) (.leaf ⟨218,-22⟩ ⟨17,-23⟩ ⟨1,0⟩ 3)) .skip) .skip)) (.splitX3 (.splitY2 (.splitX2 (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨162,8⟩ ⟨13,-14⟩ ⟨1,0⟩ 5) .skip) (.leaf ⟨204,-36⟩ ⟨10,-24⟩ ⟨1,0⟩ 2)) (.leaf ⟨109,169⟩ ⟨80,-12⟩ ⟨0,0⟩ 3)) .skip) .skip) (.splitY2 (.splitX2 (.leaf ⟨156,0⟩ ⟨22,-41⟩ ⟨0,0⟩ 3) .skip) .skip)))
private theorem c_113 : checkTwoVarTree false (720896) (851968) (65536) (65536) (-393216) (-917504) (131072) (131072) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := .splitX2 t_112 t_113
private theorem c_114 : checkTwoVarTree false (655360) (851968) (131072) (65536) (-393216) (-917504) (131072) (131072) t_114 = true := combine_splitX2 (by decide) c_112 c_113
private def t_115 : TwoVarTree := .skip
private theorem c_115 : checkTwoVarTree false (655360) (983040) (131072) (65536) (-393216) (-917504) (131072) (131072) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := .splitY2 t_114 t_115
private theorem c_116 : checkTwoVarTree false (655360) (917504) (131072) (131072) (-393216) (-917504) (131072) (131072) t_116 = true := combine_splitY2 (by decide) c_114 c_115
private def t_117 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨218,-50⟩ ⟨4,-8⟩ ⟨1,0⟩ 2) (.splitX2 (.leaf ⟨128,8⟩ ⟨0,0⟩ ⟨1,1⟩ 4) (.leaf ⟨204,-60⟩ ⟨3,-12⟩ ⟨1,0⟩ 2))) (.leaf ⟨172,-16⟩ ⟨0,0⟩ ⟨1,1⟩ 7)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,1⟩ 5)) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,1⟩ 3) (.leaf ⟨204,-16⟩ ⟨0,0⟩ ⟨0,1⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_117 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-131072) (-917504) (131072) (131072) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨218,-52⟩ ⟨11,-22⟩ ⟨1,0⟩ 3) .skip) .skip) (.splitY2 (.splitX2 (.leaf ⟨218,-66⟩ ⟨7,-17⟩ ⟨1,1⟩ 3) .skip) .skip)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))
private theorem c_118 : checkTwoVarTree false (720896) (851968) (65536) (65536) (-131072) (-917504) (131072) (131072) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := .splitX2 t_117 t_118
private theorem c_119 : checkTwoVarTree false (655360) (851968) (131072) (65536) (-131072) (-917504) (131072) (131072) t_119 = true := combine_splitX2 (by decide) c_117 c_118
private def t_120 : TwoVarTree := .skip
private theorem c_120 : checkTwoVarTree false (655360) (983040) (131072) (65536) (-131072) (-917504) (131072) (131072) t_120 = true := by decide +kernel
private def t_121 : TwoVarTree := .splitY2 t_119 t_120
private theorem c_121 : checkTwoVarTree false (655360) (917504) (131072) (131072) (-131072) (-917504) (131072) (131072) t_121 = true := combine_splitY2 (by decide) c_119 c_120
private def t_122 : TwoVarTree := .splitX3 t_116 t_121
private theorem c_122 : checkTwoVarTree false (655360) (917504) (131072) (131072) (-262144) (-917504) (262144) (131072) t_122 = true := combine_splitX3 (by decide) c_116 c_121
private def t_123 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) .skip)) .skip) .skip)
private theorem c_123 : checkTwoVarTree false (655360) (917504) (131072) (131072) (-262144) (-655360) (262144) (131072) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := .splitY3 t_122 t_123
private theorem c_124 : checkTwoVarTree false (655360) (917504) (131072) (131072) (-262144) (-786432) (262144) (262144) t_124 = true := combine_splitY3 (by decide) c_122 c_123
private def t_125 : TwoVarTree := .skip
private theorem c_125 : checkTwoVarTree false (917504) (917504) (131072) (131072) (-262144) (-786432) (262144) (262144) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := .splitX2 t_124 t_125
private theorem c_126 : checkTwoVarTree false (786432) (917504) (262144) (131072) (-262144) (-786432) (262144) (262144) t_126 = true := combine_splitX2 (by decide) c_124 c_125
private def t_127 : TwoVarTree := .splitY2 t_95 t_126
private theorem c_127 : checkTwoVarTree false (786432) (786432) (262144) (262144) (-262144) (-786432) (262144) (262144) t_127 = true := combine_splitY2 (by decide) c_95 c_126
private def t_128 : TwoVarTree := .splitX2 t_64 t_127
private theorem c_128 : checkTwoVarTree false (524288) (786432) (524288) (262144) (-262144) (-786432) (262144) (262144) t_128 = true := combine_splitX2 (by decide) c_64 c_127

def s2_tree_83 : TwoVarTree := t_128
theorem s2_cert_83 : checkTwoVarTree false (524288) (786432) (524288) (262144) (-262144) (-786432) (262144) (262144) s2_tree_83 = true := c_128

end DualSmale
