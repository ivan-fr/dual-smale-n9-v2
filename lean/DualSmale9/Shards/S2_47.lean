import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree false (-786432) (786432) (262144) (262144) (-917504) (-917504) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitY3 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨112,-16⟩ ⟨0,1⟩ ⟨0,0⟩ 7) (.splitY2 (.leaf ⟨122,-26⟩ ⟨0,1⟩ ⟨0,0⟩ 3) (.leaf ⟨114,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3))))) (.splitX2 .skip (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 4))))
private theorem c_1 : checkTwoVarTree false (-917504) (655360) (131072) (131072) (-655360) (-917504) (131072) (131072) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 .skip (.splitY2 (.splitX3 (.splitY3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) .skip)) (.splitY3 (.splitX2 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨182,0⟩ ⟨0,1⟩ ⟨0,0⟩ 2))) .skip) (.splitX2 (.leaf ⟨188,-4⟩ ⟨0,1⟩ ⟨0,0⟩ 4) .skip))) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7) (.leaf ⟨212,-26⟩ ⟨1,1⟩ ⟨0,0⟩ 5)))))
private theorem c_2 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (-655360) (-917504) (131072) (131072) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX2 t_1 t_2
private theorem c_3 : checkTwoVarTree false (-786432) (655360) (262144) (131072) (-655360) (-917504) (131072) (131072) t_3 = true := combine_splitX2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 5) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)))) .skip))
private theorem c_4 : checkTwoVarTree false (-786432) (917504) (262144) (131072) (-655360) (-917504) (131072) (131072) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY2 t_3 t_4
private theorem c_5 : checkTwoVarTree false (-786432) (786432) (262144) (262144) (-655360) (-917504) (131072) (131072) t_5 = true := combine_splitY2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitX3 t_0 t_5
private theorem c_6 : checkTwoVarTree false (-786432) (786432) (262144) (262144) (-786432) (-917504) (262144) (131072) t_6 = true := combine_splitX3 (by decide) c_0 c_5
private def t_7 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 3))) (.splitX3 .skip (.splitY2 (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 3) (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 3)))))
private theorem c_7 : checkTwoVarTree false (-917504) (655360) (131072) (131072) (-917504) (-655360) (131072) (131072) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 3))) (.splitX3 .skip (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 3) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 3)))))
private theorem c_8 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (-917504) (-655360) (131072) (131072) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX2 t_7 t_8
private theorem c_9 : checkTwoVarTree false (-786432) (655360) (262144) (131072) (-917504) (-655360) (131072) (131072) t_9 = true := combine_splitX2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 4)) (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨116,18⟩ ⟨0,0⟩ ⟨0,-1⟩ 3) .skip) (.splitY3 (.leaf ⟨114,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨122,26⟩ ⟨0,0⟩ ⟨0,-1⟩ 3))))) .skip))
private theorem c_10 : checkTwoVarTree false (-786432) (917504) (262144) (131072) (-917504) (-655360) (131072) (131072) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY2 t_9 t_10
private theorem c_11 : checkTwoVarTree false (-786432) (786432) (262144) (262144) (-917504) (-655360) (131072) (131072) t_11 = true := combine_splitY2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) (.splitX2 .skip (.splitY3 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))
private theorem c_12 : checkTwoVarTree false (-917504) (655360) (131072) (131072) (-655360) (-655360) (131072) (131072) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨176,-2⟩ ⟨0,1⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨130,38⟩ ⟨0,0⟩ ⟨0,-1⟩ 4)) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_13 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (-655360) (-655360) (131072) (131072) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX2 t_12 t_13
private theorem c_14 : checkTwoVarTree false (-786432) (655360) (262144) (131072) (-655360) (-655360) (131072) (131072) t_14 = true := combine_splitX2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.splitX3 (.leaf ⟨160,26⟩ ⟨0,0⟩ ⟨0,-1⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)))) .skip))
private theorem c_15 : checkTwoVarTree false (-786432) (917504) (262144) (131072) (-655360) (-655360) (131072) (131072) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY2 t_14 t_15
private theorem c_16 : checkTwoVarTree false (-786432) (786432) (262144) (262144) (-655360) (-655360) (131072) (131072) t_16 = true := combine_splitY2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitX3 t_11 t_16
private theorem c_17 : checkTwoVarTree false (-786432) (786432) (262144) (262144) (-786432) (-655360) (262144) (131072) t_17 = true := combine_splitX3 (by decide) c_11 c_16
private def t_18 : TwoVarTree := .splitY3 t_6 t_17
private theorem c_18 : checkTwoVarTree false (-786432) (786432) (262144) (262144) (-786432) (-786432) (262144) (262144) t_18 = true := combine_splitY3 (by decide) c_6 c_17
private def t_19 : TwoVarTree := .skip
private theorem c_19 : checkTwoVarTree false (-262144) (786432) (262144) (262144) (-917504) (-917504) (131072) (131072) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .skip
private theorem c_20 : checkTwoVarTree false (-262144) (786432) (262144) (262144) (-655360) (-983040) (131072) (65536) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX2 (.splitX3 .skip (.splitY3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip)))) .skip)
private theorem c_21 : checkTwoVarTree false (-262144) (655360) (262144) (131072) (-655360) (-851968) (131072) (65536) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitX3 (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 3)) (.splitY3 (.splitY2 (.leaf ⟨200,84⟩ ⟨0,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨212,42⟩ ⟨0,0⟩ ⟨1,-1⟩ 4)))
private theorem c_22 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (-655360) (-851968) (131072) (65536) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 6))) (.splitY3 (.leaf ⟨218,20⟩ ⟨0,0⟩ ⟨1,-1⟩ 5) (.splitY2 (.splitX2 (.leaf ⟨218,-12⟩ ⟨0,0⟩ ⟨1,-1⟩ 2) .skip) (.splitX2 (.splitX3 (.leaf ⟨140,-16⟩ ⟨0,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨188,-46⟩ ⟨0,0⟩ ⟨1,-1⟩ 2)) (.splitX3 (.leaf ⟨178,2⟩ ⟨0,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨190,-48⟩ ⟨0,0⟩ ⟨1,-1⟩ 3))))))
private theorem c_23 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (-655360) (-851968) (131072) (65536) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX2 t_22 t_23
private theorem c_24 : checkTwoVarTree false (-262144) (917504) (262144) (131072) (-655360) (-851968) (131072) (65536) t_24 = true := combine_splitX2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitY2 t_21 t_24
private theorem c_25 : checkTwoVarTree false (-262144) (786432) (262144) (262144) (-655360) (-851968) (131072) (65536) t_25 = true := combine_splitY2 (by decide) c_21 c_24
private def t_26 : TwoVarTree := .splitY3 t_20 t_25
private theorem c_26 : checkTwoVarTree false (-262144) (786432) (262144) (262144) (-655360) (-917504) (131072) (131072) t_26 = true := combine_splitY3 (by decide) c_20 c_25
private def t_27 : TwoVarTree := .splitX3 t_19 t_26
private theorem c_27 : checkTwoVarTree false (-262144) (786432) (262144) (262144) (-786432) (-917504) (262144) (131072) t_27 = true := combine_splitX3 (by decide) c_19 c_26
private def t_28 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 .skip (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 5) (.splitY3 .skip (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 4) (.splitX3 .skip (.leaf ⟨148,26⟩ ⟨0,0⟩ ⟨0,-1⟩ 3)))))) (.splitX3 .skip (.splitY3 .skip (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 4)) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 7))))))))
private theorem c_28 : checkTwoVarTree false (-262144) (786432) (262144) (262144) (-917504) (-720896) (131072) (65536) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitX2 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 3) .skip))) .skip)
private theorem c_29 : checkTwoVarTree false (-262144) (655360) (262144) (131072) (-917504) (-589824) (131072) (65536) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .skip
private theorem c_30 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (-983040) (-589824) (65536) (65536) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨142,88⟩ ⟨0,0⟩ ⟨0,-1⟩ 3)) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨148,52⟩ ⟨0,0⟩ ⟨0,-1⟩ 4)))
private theorem c_31 : checkTwoVarTree false (-393216) (851968) (131072) (65536) (-851968) (-589824) (65536) (65536) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,28⟩ ⟨0,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨128,54⟩ ⟨0,0⟩ ⟨0,-1⟩ 3)) .skip)
private theorem c_32 : checkTwoVarTree false (-458752) (983040) (65536) (65536) (-851968) (-589824) (65536) (65536) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY3 (.leaf ⟨134,38⟩ ⟨0,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨134,82⟩ ⟨0,0⟩ ⟨0,-1⟩ 4))
private theorem c_33 : checkTwoVarTree false (-327680) (950272) (65536) (32768) (-851968) (-589824) (65536) (65536) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 2)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 3))) .skip) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨138,42⟩ ⟨0,0⟩ ⟨0,-1⟩ 2)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 3))) .skip))
private theorem c_34 : checkTwoVarTree false (-327680) (1015808) (65536) (32768) (-851968) (-589824) (65536) (65536) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitY2 t_33 t_34
private theorem c_35 : checkTwoVarTree false (-327680) (983040) (65536) (65536) (-851968) (-589824) (65536) (65536) t_35 = true := combine_splitY2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitX2 t_32 t_35
private theorem c_36 : checkTwoVarTree false (-393216) (983040) (131072) (65536) (-851968) (-589824) (65536) (65536) t_36 = true := combine_splitX2 (by decide) c_32 c_35
private def t_37 : TwoVarTree := .splitY2 t_31 t_36
private theorem c_37 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (-851968) (-589824) (65536) (65536) t_37 = true := combine_splitY2 (by decide) c_31 c_36
private def t_38 : TwoVarTree := .splitX3 t_30 t_37
private theorem c_38 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (-917504) (-589824) (131072) (65536) t_38 = true := combine_splitX3 (by decide) c_30 c_37
private def t_39 : TwoVarTree := .skip
private theorem c_39 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (-983040) (-589824) (65536) (65536) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .skip
private theorem c_40 : checkTwoVarTree false (-131072) (851968) (131072) (65536) (-851968) (-622592) (65536) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 6))) (.leaf ⟨134,30⟩ ⟨0,0⟩ ⟨0,-1⟩ 4))
private theorem c_41 : checkTwoVarTree false (-196608) (983040) (65536) (65536) (-851968) (-622592) (65536) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY3 .skip (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leafQ3 7)) (.splitX3 .skip (.leafQ3 3)))))
private theorem c_42 : checkTwoVarTree false (-65536) (983040) (65536) (65536) (-884736) (-622592) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_43 : checkTwoVarTree false (-65536) (983040) (65536) (65536) (-819200) (-638976) (32768) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 6) (.splitX2 (.splitX3 (.leafQ3 5) (.leaf ⟨146,26⟩ ⟨0,-2⟩ ⟨0,-1⟩ 2)) (.splitX3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_44 : checkTwoVarTree false (-65536) (983040) (65536) (65536) (-819200) (-606208) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitY3 t_43 t_44
private theorem c_45 : checkTwoVarTree false (-65536) (983040) (65536) (65536) (-819200) (-622592) (32768) (32768) t_45 = true := combine_splitY3 (by decide) c_43 c_44
private def t_46 : TwoVarTree := .splitX3 t_42 t_45
private theorem c_46 : checkTwoVarTree false (-65536) (983040) (65536) (65536) (-851968) (-622592) (65536) (32768) t_46 = true := combine_splitX3 (by decide) c_42 c_45
private def t_47 : TwoVarTree := .splitX2 t_41 t_46
private theorem c_47 : checkTwoVarTree false (-131072) (983040) (131072) (65536) (-851968) (-622592) (65536) (32768) t_47 = true := combine_splitX2 (by decide) c_41 c_46
private def t_48 : TwoVarTree := .splitY2 t_40 t_47
private theorem c_48 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (-851968) (-622592) (65536) (32768) t_48 = true := combine_splitY2 (by decide) c_40 c_47
private def t_49 : TwoVarTree := (.splitX2 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 3)) .skip)
private theorem c_49 : checkTwoVarTree false (-131072) (851968) (131072) (65536) (-851968) (-557056) (65536) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitX3 (.leaf ⟨168,-60⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨136,32⟩ ⟨0,0⟩ ⟨0,-1⟩ 4))
private theorem c_50 : checkTwoVarTree false (-196608) (983040) (65536) (65536) (-851968) (-557056) (65536) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitX3 (.leaf ⟨176,-54⟩ ⟨0,0⟩ ⟨-1,0⟩ 5) (.splitY2 (.splitX2 (.leaf ⟨142,38⟩ ⟨0,-2⟩ ⟨0,-1⟩ 5) (.leaf ⟨146,40⟩ ⟨0,-2⟩ ⟨0,-1⟩ 3)) (.splitX2 (.leaf ⟨132,44⟩ ⟨0,-2⟩ ⟨0,-1⟩ 3) (.splitY3 (.splitX3 (.leafQ3 5) (.leaf ⟨128,0⟩ ⟨-1,-2⟩ ⟨0,-1⟩ 2)) (.leaf ⟨148,46⟩ ⟨0,-4⟩ ⟨0,-1⟩ 4)))))
private theorem c_51 : checkTwoVarTree false (-65536) (983040) (65536) (65536) (-851968) (-557056) (65536) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitX2 t_50 t_51
private theorem c_52 : checkTwoVarTree false (-131072) (983040) (131072) (65536) (-851968) (-557056) (65536) (32768) t_52 = true := combine_splitX2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := .splitY2 t_49 t_52
private theorem c_53 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (-851968) (-557056) (65536) (32768) t_53 = true := combine_splitY2 (by decide) c_49 c_52
private def t_54 : TwoVarTree := .splitY3 t_48 t_53
private theorem c_54 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (-851968) (-589824) (65536) (65536) t_54 = true := combine_splitY3 (by decide) c_48 c_53
private def t_55 : TwoVarTree := .splitX3 t_39 t_54
private theorem c_55 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (-917504) (-589824) (131072) (65536) t_55 = true := combine_splitX3 (by decide) c_39 c_54
private def t_56 : TwoVarTree := .splitX2 t_38 t_55
private theorem c_56 : checkTwoVarTree false (-262144) (917504) (262144) (131072) (-917504) (-589824) (131072) (65536) t_56 = true := combine_splitX2 (by decide) c_38 c_55
private def t_57 : TwoVarTree := .splitY2 t_29 t_56
private theorem c_57 : checkTwoVarTree false (-262144) (786432) (262144) (262144) (-917504) (-589824) (131072) (65536) t_57 = true := combine_splitY2 (by decide) c_29 c_56
private def t_58 : TwoVarTree := .splitY3 t_28 t_57
private theorem c_58 : checkTwoVarTree false (-262144) (786432) (262144) (262144) (-917504) (-655360) (131072) (131072) t_58 = true := combine_splitY3 (by decide) c_28 c_57
private def t_59 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 .skip (.leaf ⟨200,74⟩ ⟨0,0⟩ ⟨1,-1⟩ 4)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))) .skip)
private theorem c_59 : checkTwoVarTree false (-262144) (655360) (262144) (131072) (-655360) (-720896) (131072) (65536) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨184,2⟩ ⟨0,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨178,-48⟩ ⟨0,0⟩ ⟨0,-1⟩ 4)) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 4) (.splitY3 (.leaf ⟨162,-32⟩ ⟨0,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨194,12⟩ ⟨0,0⟩ ⟨0,-1⟩ 4))))
private theorem c_60 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (-720896) (-720896) (65536) (65536) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨218,-56⟩ ⟨0,0⟩ ⟨1,-1⟩ 5)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨218,-26⟩ ⟨0,0⟩ ⟨1,-1⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_61 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (-589824) (-720896) (65536) (65536) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitX3 t_60 t_61
private theorem c_62 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (-655360) (-720896) (131072) (65536) t_62 = true := combine_splitX3 (by decide) c_60 c_61
private def t_63 : TwoVarTree := (.splitY2 .skip (.splitX2 (.leaf ⟨182,-8⟩ ⟨0,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨168,-16⟩ ⟨0,0⟩ ⟨0,-1⟩ 5)))
private theorem c_63 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (-720896) (-753664) (65536) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨168,-48⟩ ⟨0,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨172,-48⟩ ⟨0,0⟩ ⟨0,-1⟩ 5)) (.splitX2 (.splitX3 (.leaf ⟨180,34⟩ ⟨0,0⟩ ⟨0,-1⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨162,10⟩ ⟨0,0⟩ ⟨0,-1⟩ 4) (.splitY3 (.leaf ⟨156,12⟩ ⟨0,-2⟩ ⟨1,-1⟩ 4) (.leaf ⟨146,2⟩ ⟨-1,-1⟩ ⟨1,-1⟩ 2)))))
private theorem c_64 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (-720896) (-688128) (65536) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitY3 t_63 t_64
private theorem c_65 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (-720896) (-720896) (65536) (65536) t_65 = true := combine_splitY3 (by decide) c_63 c_64
private def t_66 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨218,-70⟩ ⟨0,0⟩ ⟨1,-1⟩ 4) (.splitX2 (.splitX3 (.leaf ⟨154,-16⟩ ⟨0,-1⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_66 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (-589824) (-720896) (65536) (65536) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitX3 t_65 t_66
private theorem c_67 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (-655360) (-720896) (131072) (65536) t_67 = true := combine_splitX3 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .splitX2 t_62 t_67
private theorem c_68 : checkTwoVarTree false (-262144) (917504) (262144) (131072) (-655360) (-720896) (131072) (65536) t_68 = true := combine_splitX2 (by decide) c_62 c_67
private def t_69 : TwoVarTree := .splitY2 t_59 t_68
private theorem c_69 : checkTwoVarTree false (-262144) (786432) (262144) (262144) (-655360) (-720896) (131072) (65536) t_69 = true := combine_splitY2 (by decide) c_59 c_68
private def t_70 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨216,-88⟩ ⟨0,0⟩ ⟨0,-1⟩ 2))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) .skip)
private theorem c_70 : checkTwoVarTree false (-262144) (655360) (262144) (131072) (-655360) (-589824) (131072) (65536) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨188,-48⟩ ⟨0,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨200,-56⟩ ⟨0,0⟩ ⟨0,-1⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) .skip) (.splitY2 (.splitY3 (.leaf ⟨194,-12⟩ ⟨0,-1⟩ ⟨0,-1⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_71 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (-655360) (-589824) (131072) (65536) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨218,-60⟩ ⟨0,0⟩ ⟨0,-1⟩ 2) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) (.splitX2 (.leaf ⟨186,-24⟩ ⟨0,0⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨190,10⟩ ⟨0,-2⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_72 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (-655360) (-589824) (131072) (65536) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitX2 t_71 t_72
private theorem c_73 : checkTwoVarTree false (-262144) (917504) (262144) (131072) (-655360) (-589824) (131072) (65536) t_73 = true := combine_splitX2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitY2 t_70 t_73
private theorem c_74 : checkTwoVarTree false (-262144) (786432) (262144) (262144) (-655360) (-589824) (131072) (65536) t_74 = true := combine_splitY2 (by decide) c_70 c_73
private def t_75 : TwoVarTree := .splitY3 t_69 t_74
private theorem c_75 : checkTwoVarTree false (-262144) (786432) (262144) (262144) (-655360) (-655360) (131072) (131072) t_75 = true := combine_splitY3 (by decide) c_69 c_74
private def t_76 : TwoVarTree := .splitX3 t_58 t_75
private theorem c_76 : checkTwoVarTree false (-262144) (786432) (262144) (262144) (-786432) (-655360) (262144) (131072) t_76 = true := combine_splitX3 (by decide) c_58 c_75
private def t_77 : TwoVarTree := .splitY3 t_27 t_76
private theorem c_77 : checkTwoVarTree false (-262144) (786432) (262144) (262144) (-786432) (-786432) (262144) (262144) t_77 = true := combine_splitY3 (by decide) c_27 c_76
private def t_78 : TwoVarTree := .splitX2 t_18 t_77
private theorem c_78 : checkTwoVarTree false (-524288) (786432) (524288) (262144) (-786432) (-786432) (262144) (262144) t_78 = true := combine_splitX2 (by decide) c_18 c_77

def s2_tree_47 : TwoVarTree := t_78
theorem s2_cert_47 : checkTwoVarTree false (-524288) (786432) (524288) (262144) (-786432) (-786432) (262144) (262144) s2_tree_47 = true := c_78

end DualSmale
