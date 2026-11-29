import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (-917504) (-917504) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (-655360) (-983040) (131072) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 .skip (.splitY2 (.splitX2 (.splitX3 .skip (.splitY2 (.splitX2 (.splitY3 .skip (.leaf ⟨102,-8⟩ ⟨-1,-1⟩ ⟨0,0⟩ 4)) .skip) (.splitX2 (.leaf ⟨116,-8⟩ ⟨-1,-1⟩ ⟨0,0⟩ 3) .skip))) .skip) (.splitX2 (.splitY2 (.splitX3 .skip (.leaf ⟨104,-32⟩ ⟨-1,-1⟩ ⟨-1,2⟩ 3)) (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 5)) .skip)))
private theorem c_2 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (-720896) (-851968) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 .skip (.splitY2 (.splitX2 (.splitX3 .skip (.splitY2 (.splitY3 .skip (.splitX2 (.leaf ⟨60,16⟩ ⟨0,-1⟩ ⟨-1,0⟩ 3) .skip)) (.leaf ⟨110,-8⟩ ⟨-1,-1⟩ ⟨0,0⟩ 4))) .skip) (.splitX2 (.leaf ⟨120,-4⟩ ⟨-1,-1⟩ ⟨0,0⟩ 4) .skip)))
private theorem c_3 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (-622592) (-884736) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 .skip (.splitY2 (.splitX2 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨0,2⟩ ⟨218,80⟩ 3)) .skip) (.splitX2 (.splitX3 .skip (.leaf ⟨108,-8⟩ ⟨-1,-1⟩ ⟨0,0⟩ 4)) .skip))) (.splitY3 (.splitY2 (.splitX2 (.splitX3 .skip (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨4,9⟩ ⟨124,-20⟩ 4))) .skip) (.splitX2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨1,2⟩ ⟨122,-32⟩ 4)) .skip)) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,1⟩ ⟨-1,5⟩ ⟨218,74⟩ 4) (.splitY3 (.leaf ⟨1,1⟩ ⟨-1,5⟩ ⟨208,64⟩ 3) (.leaf ⟨106,-4⟩ ⟨-1,-1⟩ ⟨0,0⟩ 3))) .skip) (.splitX2 (.leaf ⟨108,6⟩ ⟨-1,-1⟩ ⟨0,0⟩ 4) .skip)))) .skip)
private theorem c_4 : checkTwoVarTree false (-983040) (32768) (65536) (32768) (-557056) (-901120) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨100,-4⟩ ⟨-1,-1⟩ ⟨0,0⟩ 6) .skip) (.leaf ⟨112,-8⟩ ⟨-1,-1⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitX2 (.leaf ⟨102,-8⟩ ⟨-1,-1⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨112,-16⟩ ⟨-1,-1⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨104,-2⟩ ⟨-1,-1⟩ ⟨0,0⟩ 4) (.leaf ⟨112,-24⟩ ⟨-1,-1⟩ ⟨0,0⟩ 4)) (.leaf ⟨116,2⟩ ⟨-1,-1⟩ ⟨0,0⟩ 3))) .skip)
private theorem c_5 : checkTwoVarTree false (-983040) (32768) (65536) (32768) (-557056) (-868352) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY3 t_4 t_5
private theorem c_6 : checkTwoVarTree false (-983040) (32768) (65536) (32768) (-557056) (-884736) (32768) (32768) t_6 = true := combine_splitY3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨112,16⟩ ⟨-1,-1⟩ ⟨0,0⟩ 4) (.leaf ⟨126,-8⟩ ⟨-1,-1⟩ ⟨0,0⟩ 4)) (.leaf ⟨126,-6⟩ ⟨-1,-1⟩ ⟨0,0⟩ 3)) .skip)
private theorem c_7 : checkTwoVarTree false (-983040) (98304) (65536) (32768) (-557056) (-884736) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY2 t_6 t_7
private theorem c_8 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (-557056) (-884736) (32768) (32768) t_8 = true := combine_splitY2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .splitX3 t_3 t_8
private theorem c_9 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (-589824) (-884736) (65536) (32768) t_9 = true := combine_splitX3 (by decide) c_3 c_8
private def t_10 : TwoVarTree := .skip
private theorem c_10 : checkTwoVarTree false (-851968) (65536) (65536) (65536) (-589824) (-884736) (65536) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX2 t_9 t_10
private theorem c_11 : checkTwoVarTree false (-917504) (65536) (131072) (65536) (-589824) (-884736) (65536) (32768) t_11 = true := combine_splitX2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨96,20⟩ ⟨-1,-1⟩ ⟨0,0⟩ 7) (.leaf ⟨108,-12⟩ ⟨-1,-1⟩ ⟨0,0⟩ 4)) (.leaf ⟨110,-14⟩ ⟨-1,-1⟩ ⟨0,0⟩ 3)) (.leaf ⟨120,-8⟩ ⟨-1,-1⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitY3 .skip (.splitY2 (.splitX3 .skip (.leaf ⟨92,-24⟩ ⟨-1,-1⟩ ⟨-1,2⟩ 2)) (.leaf ⟨108,-10⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 3))) (.leaf ⟨102,-26⟩ ⟨-1,-1⟩ ⟨-1,2⟩ 5)))
private theorem c_12 : checkTwoVarTree false (-983040) (32768) (65536) (32768) (-589824) (-819200) (65536) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitX2 (.leaf ⟨124,0⟩ ⟨-1,-1⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨92,26⟩ ⟨0,-1⟩ ⟨-2,0⟩ 4) (.leaf ⟨104,44⟩ ⟨0,-1⟩ ⟨0,0⟩ 3)))
private theorem c_13 : checkTwoVarTree false (-983040) (98304) (65536) (32768) (-589824) (-819200) (65536) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY2 t_12 t_13
private theorem c_14 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (-589824) (-819200) (65536) (32768) t_14 = true := combine_splitY2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .skip
private theorem c_15 : checkTwoVarTree false (-851968) (65536) (65536) (65536) (-589824) (-819200) (65536) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX2 t_14 t_15
private theorem c_16 : checkTwoVarTree false (-917504) (65536) (131072) (65536) (-589824) (-819200) (65536) (32768) t_16 = true := combine_splitX2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitY3 t_11 t_16
private theorem c_17 : checkTwoVarTree false (-917504) (65536) (131072) (65536) (-589824) (-851968) (65536) (65536) t_17 = true := combine_splitY3 (by decide) c_11 c_16
private def t_18 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨108,0⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 3) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨104,-54⟩ ⟨-1,0⟩ ⟨0,0⟩ 3)))) (.splitX2 (.leaf ⟨128,0⟩ ⟨-1,-1⟩ ⟨0,0⟩ 4) (.leaf ⟨104,-44⟩ ⟨-1,0⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨96,-2⟩ ⟨-1,0⟩ ⟨0,0⟩ 5) (.splitY3 (.leaf ⟨112,-2⟩ ⟨-1,0⟩ ⟨0,0⟩ 6) (.leaf ⟨114,6⟩ ⟨-1,0⟩ ⟨0,0⟩ 3)))) (.splitY3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨112,-20⟩ ⟨-1,0⟩ ⟨0,1⟩ 3) .skip))))
private theorem c_18 : checkTwoVarTree false (-917504) (196608) (131072) (65536) (-589824) (-851968) (65536) (65536) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY2 t_17 t_18
private theorem c_19 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (-589824) (-851968) (65536) (65536) t_19 = true := combine_splitY2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitX3 t_2 t_19
private theorem c_20 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (-655360) (-851968) (131072) (65536) t_20 = true := combine_splitX3 (by decide) c_2 c_19
private def t_21 : TwoVarTree := .skip
private theorem c_21 : checkTwoVarTree false (-655360) (131072) (131072) (131072) (-655360) (-851968) (131072) (65536) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX2 t_20 t_21
private theorem c_22 : checkTwoVarTree false (-786432) (131072) (262144) (131072) (-655360) (-851968) (131072) (65536) t_22 = true := combine_splitX2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 .skip (.leaf ⟨112,8⟩ ⟨-1,0⟩ ⟨0,0⟩ 3)) .skip) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨108,-20⟩ ⟨-1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨128,-36⟩ ⟨-1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨126,-16⟩ ⟨-1,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨128,-22⟩ ⟨-1,0⟩ ⟨0,1⟩ 3) .skip) (.splitX2 (.leaf ⟨144,-4⟩ ⟨-1,0⟩ ⟨0,1⟩ 3) .skip))))
private theorem c_23 : checkTwoVarTree false (-917504) (327680) (131072) (65536) (-655360) (-851968) (131072) (65536) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX2 (.leaf ⟨128,18⟩ ⟨-1,0⟩ ⟨0,0⟩ 6) (.splitX3 (.splitY3 .skip (.leaf ⟨162,-54⟩ ⟨-1,0⟩ ⟨-1,1⟩ 2)) (.splitY2 (.leaf ⟨176,34⟩ ⟨-1,0⟩ ⟨0,1⟩ 3) (.splitX2 (.leaf ⟨176,26⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨132,-44⟩ ⟨0,1⟩ ⟨0,0⟩ 3)))))
private theorem c_24 : checkTwoVarTree false (-917504) (458752) (131072) (65536) (-655360) (-851968) (131072) (65536) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY2 t_23 t_24
private theorem c_25 : checkTwoVarTree false (-917504) (393216) (131072) (131072) (-655360) (-851968) (131072) (65536) t_25 = true := combine_splitY2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.splitX3 .skip (.splitY3 .skip (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) .skip))))
private theorem c_26 : checkTwoVarTree false (-655360) (393216) (131072) (131072) (-655360) (-851968) (131072) (65536) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX2 t_25 t_26
private theorem c_27 : checkTwoVarTree false (-786432) (393216) (262144) (131072) (-655360) (-851968) (131072) (65536) t_27 = true := combine_splitX2 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitY2 t_22 t_27
private theorem c_28 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (-655360) (-851968) (131072) (65536) t_28 = true := combine_splitY2 (by decide) c_22 c_27
private def t_29 : TwoVarTree := .splitY3 t_1 t_28
private theorem c_29 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (-655360) (-917504) (131072) (131072) t_29 = true := combine_splitY3 (by decide) c_1 c_28
private def t_30 : TwoVarTree := .splitX3 t_0 t_29
private theorem c_30 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (-786432) (-917504) (262144) (131072) t_30 = true := combine_splitX3 (by decide) c_0 c_29
private def t_31 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 .skip (.splitY3 .skip (.splitY2 (.splitX2 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨-1,-1⟩ ⟨0,0⟩ 7)) .skip) (.splitX2 (.leaf ⟨112,-22⟩ ⟨-1,-1⟩ ⟨-1,2⟩ 3) .skip)))) .skip) (.splitX2 (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨112,6⟩ ⟨-1,0⟩ ⟨0,0⟩ 3) .skip)) (.splitX2 (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨184,50⟩ ⟨-1,0⟩ ⟨0,0⟩ 2)))) .skip))
private theorem c_31 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (-917504) (-720896) (131072) (65536) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨-1,-1⟩ ⟨0,0⟩ 4) (.leaf ⟨120,14⟩ ⟨-1,-1⟩ ⟨0,0⟩ 3)) .skip)) (.splitX2 (.splitX3 .skip (.leaf ⟨96,-38⟩ ⟨-1,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨120,-28⟩ ⟨-1,0⟩ ⟨0,1⟩ 3))))) .skip)
private theorem c_32 : checkTwoVarTree false (-786432) (131072) (262144) (131072) (-917504) (-589824) (131072) (65536) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨164,28⟩ ⟨-1,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨184,38⟩ ⟨-1,0⟩ ⟨0,0⟩ 2))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip))))
private theorem c_33 : checkTwoVarTree false (-786432) (393216) (262144) (131072) (-917504) (-589824) (131072) (65536) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY2 t_32 t_33
private theorem c_34 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (-917504) (-589824) (131072) (65536) t_34 = true := combine_splitY2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitY3 t_31 t_34
private theorem c_35 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (-917504) (-655360) (131072) (131072) t_35 = true := combine_splitY3 (by decide) c_31 c_34
private def t_36 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨104,-8⟩ ⟨-1,-1⟩ ⟨0,0⟩ 6) (.splitY3 (.splitX3 .skip (.leaf ⟨122,-10⟩ ⟨-1,-1⟩ ⟨0,0⟩ 4)) (.leaf ⟨120,-24⟩ ⟨-1,-1⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨118,0⟩ ⟨-1,-1⟩ ⟨0,0⟩ 3) (.leaf ⟨138,-20⟩ ⟨-1,-1⟩ ⟨0,0⟩ 3))) (.leaf ⟨96,48⟩ ⟨0,-1⟩ ⟨0,0⟩ 4))
private theorem c_36 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (-655360) (-720896) (131072) (65536) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨112,-10⟩ ⟨0,-1⟩ ⟨0,0⟩ 3) .skip))) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨144,-80⟩ ⟨-1,0⟩ ⟨0,0⟩ 3)))
private theorem c_37 : checkTwoVarTree false (-851968) (65536) (65536) (65536) (-655360) (-720896) (131072) (65536) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX2 t_36 t_37
private theorem c_38 : checkTwoVarTree false (-917504) (65536) (131072) (65536) (-655360) (-720896) (131072) (65536) t_38 = true := combine_splitX2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨144,4⟩ ⟨-1,-1⟩ ⟨0,0⟩ 4) (.leaf ⟨104,-42⟩ ⟨-1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨124,44⟩ ⟨0,-1⟩ ⟨-2,0⟩ 3) .skip) (.splitX2 (.leaf ⟨100,-22⟩ ⟨-1,0⟩ ⟨0,1⟩ 3) .skip)) (.splitY2 (.leaf ⟨166,4⟩ ⟨-1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨130,6⟩ ⟨-1,0⟩ ⟨0,1⟩ 4))))
private theorem c_39 : checkTwoVarTree false (-917504) (196608) (131072) (65536) (-655360) (-720896) (131072) (65536) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitY2 t_38 t_39
private theorem c_40 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (-655360) (-720896) (131072) (65536) t_40 = true := combine_splitY2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .skip
private theorem c_41 : checkTwoVarTree false (-655360) (131072) (131072) (131072) (-655360) (-720896) (131072) (65536) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX2 t_40 t_41
private theorem c_42 : checkTwoVarTree false (-786432) (131072) (262144) (131072) (-655360) (-720896) (131072) (65536) t_42 = true := combine_splitX2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨104,-40⟩ ⟨-1,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨144,52⟩ ⟨0,-1⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) (.splitX2 (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨134,30⟩ ⟨0,-1⟩ ⟨-1,1⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))) .skip)
private theorem c_43 : checkTwoVarTree false (-786432) (131072) (262144) (131072) (-655360) (-589824) (131072) (65536) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitY3 t_42 t_43
private theorem c_44 : checkTwoVarTree false (-786432) (131072) (262144) (131072) (-655360) (-655360) (131072) (131072) t_44 = true := combine_splitY3 (by decide) c_42 c_43
private def t_45 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨124,-24⟩ ⟨-1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitX3 (.leaf ⟨134,-72⟩ ⟨-1,0⟩ ⟨0,1⟩ 5) (.leaf ⟨184,56⟩ ⟨-1,0⟩ ⟨0,1⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7)))
private theorem c_45 : checkTwoVarTree false (-917504) (327680) (131072) (65536) (-655360) (-655360) (131072) (131072) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨192,64⟩ ⟨-1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3)))
private theorem c_46 : checkTwoVarTree false (-917504) (458752) (131072) (65536) (-655360) (-655360) (131072) (131072) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitY2 t_45 t_46
private theorem c_47 : checkTwoVarTree false (-917504) (393216) (131072) (131072) (-655360) (-655360) (131072) (131072) t_47 = true := combine_splitY2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) .skip))) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip))) (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_48 : checkTwoVarTree false (-655360) (393216) (131072) (131072) (-655360) (-655360) (131072) (131072) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX2 t_47 t_48
private theorem c_49 : checkTwoVarTree false (-786432) (393216) (262144) (131072) (-655360) (-655360) (131072) (131072) t_49 = true := combine_splitX2 (by decide) c_47 c_48
private def t_50 : TwoVarTree := .splitY2 t_44 t_49
private theorem c_50 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (-655360) (-655360) (131072) (131072) t_50 = true := combine_splitY2 (by decide) c_44 c_49
private def t_51 : TwoVarTree := .splitX3 t_35 t_50
private theorem c_51 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (-786432) (-655360) (262144) (131072) t_51 = true := combine_splitX3 (by decide) c_35 c_50
private def t_52 : TwoVarTree := .splitY3 t_30 t_51
private theorem c_52 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (-786432) (-786432) (262144) (262144) t_52 = true := combine_splitY3 (by decide) c_30 c_51
private def t_53 : TwoVarTree := .skip
private theorem c_53 : checkTwoVarTree false (-262144) (262144) (262144) (262144) (-786432) (-786432) (262144) (262144) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitX2 t_52 t_53
private theorem c_54 : checkTwoVarTree false (-524288) (262144) (524288) (262144) (-786432) (-786432) (262144) (262144) t_54 = true := combine_splitX2 (by decide) c_52 c_53

def s2_tree_0 : TwoVarTree := t_54
theorem s2_cert_0 : checkTwoVarTree false (-524288) (262144) (524288) (262144) (-786432) (-786432) (262144) (262144) s2_tree_0 = true := c_54

end DualSmale
