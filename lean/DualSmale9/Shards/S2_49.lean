import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨184,-38⟩ ⟨0,0⟩ ⟨-1,0⟩ 2)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitX2 .skip (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨184,-50⟩ ⟨0,0⟩ ⟨-1,0⟩ 2)) (.splitX3 (.leaf ⟨112,-6⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))))
private theorem c_0 : checkTwoVarTree false (-917504) (655360) (131072) (131072) (-917504) (-393216) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨124,28⟩ ⟨0,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨136,24⟩ ⟨0,0⟩ ⟨0,-1⟩ 4)) (.leaf ⟨204,60⟩ ⟨0,0⟩ ⟨-1,0⟩ 3)))
private theorem c_1 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (-917504) (-458752) (131072) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.splitX2 (.leaf ⟨124,24⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨128,-12⟩ ⟨0,0⟩ ⟨-1,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))
private theorem c_2 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (-917504) (-327680) (131072) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY3 t_1 t_2
private theorem c_3 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (-917504) (-393216) (131072) (131072) t_3 = true := combine_splitY3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitX2 t_0 t_3
private theorem c_4 : checkTwoVarTree false (-786432) (655360) (262144) (131072) (-917504) (-393216) (131072) (131072) t_4 = true := combine_splitX2 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))
private theorem c_5 : checkTwoVarTree false (-786432) (655360) (262144) (131072) (-655360) (-393216) (131072) (131072) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX3 t_4 t_5
private theorem c_6 : checkTwoVarTree false (-786432) (655360) (262144) (131072) (-786432) (-393216) (262144) (131072) t_6 = true := combine_splitX3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 (.leaf ⟨96,38⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitY3 (.leaf ⟨120,14⟩ ⟨0,0⟩ ⟨-1,1⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,1⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))))
private theorem c_7 : checkTwoVarTree false (-917504) (589824) (131072) (65536) (-917504) (-131072) (131072) (131072) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨112,22⟩ ⟨-1,-2⟩ ⟨-1,1⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,1⟩ 7)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) .skip))
private theorem c_8 : checkTwoVarTree false (-917504) (720896) (131072) (65536) (-917504) (-131072) (131072) (131072) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY2 t_7 t_8
private theorem c_9 : checkTwoVarTree false (-917504) (655360) (131072) (131072) (-917504) (-131072) (131072) (131072) t_9 = true := combine_splitY2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨108,32⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨120,34⟩ ⟨0,0⟩ ⟨-1,0⟩ 4)) (.splitX2 (.splitY3 (.leaf ⟨104,42⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.splitX3 (.leaf ⟨104,-8⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2))) (.splitY3 (.leaf ⟨114,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 4) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,1⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2)))))
private theorem c_10 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (-983040) (-196608) (65536) (65536) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_11 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (-851968) (-196608) (65536) (65536) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX3 t_10 t_11
private theorem c_12 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (-917504) (-196608) (131072) (65536) t_12 = true := combine_splitX3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,1⟩ 7) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,1⟩ 4)) (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨118,0⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,1⟩ 3)) .skip)))
private theorem c_13 : checkTwoVarTree false (-655360) (589824) (131072) (65536) (-983040) (-65536) (65536) (65536) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨64,-2⟩ ⟨-1,-1⟩ ⟨0,1⟩ 4) (.leaf ⟨92,2⟩ ⟨0,-1⟩ ⟨-1,1⟩ 6)) (.splitX3 (.leaf ⟨116,8⟩ ⟨0,0⟩ ⟨-1,1⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2))) (.splitX3 (.leaf ⟨104,8⟩ ⟨0,0⟩ ⟨-1,1⟩ 6) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_14 : checkTwoVarTree false (-720896) (720896) (65536) (65536) (-983040) (-65536) (65536) (65536) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨102,2⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,1⟩ 5)) (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 1)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))))
private theorem c_15 : checkTwoVarTree false (-589824) (688128) (65536) (32768) (-983040) (-65536) (65536) (65536) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨124,6⟩ ⟨0,0⟩ ⟨-1,1⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 1)) (.splitX3 (.leaf ⟨110,8⟩ ⟨0,0⟩ ⟨-1,1⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 1)) (.splitX3 (.leaf ⟨116,0⟩ ⟨0,0⟩ ⟨-1,1⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2))))
private theorem c_16 : checkTwoVarTree false (-589824) (753664) (65536) (32768) (-983040) (-65536) (65536) (65536) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY2 t_15 t_16
private theorem c_17 : checkTwoVarTree false (-589824) (720896) (65536) (65536) (-983040) (-65536) (65536) (65536) t_17 = true := combine_splitY2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .splitX2 t_14 t_17
private theorem c_18 : checkTwoVarTree false (-655360) (720896) (131072) (65536) (-983040) (-65536) (65536) (65536) t_18 = true := combine_splitX2 (by decide) c_14 c_17
private def t_19 : TwoVarTree := .splitY2 t_13 t_18
private theorem c_19 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (-983040) (-65536) (65536) (65536) t_19 = true := combine_splitY2 (by decide) c_13 c_18
private def t_20 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_20 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (-851968) (-65536) (65536) (65536) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX3 t_19 t_20
private theorem c_21 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (-917504) (-65536) (131072) (65536) t_21 = true := combine_splitX3 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .splitY3 t_12 t_21
private theorem c_22 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (-917504) (-131072) (131072) (131072) t_22 = true := combine_splitY3 (by decide) c_12 c_21
private def t_23 : TwoVarTree := .splitX2 t_9 t_22
private theorem c_23 : checkTwoVarTree false (-786432) (655360) (262144) (131072) (-917504) (-131072) (131072) (131072) t_23 = true := combine_splitX2 (by decide) c_9 c_22
private def t_24 : TwoVarTree := .skip
private theorem c_24 : checkTwoVarTree false (-786432) (655360) (262144) (131072) (-655360) (-131072) (131072) (131072) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX3 t_23 t_24
private theorem c_25 : checkTwoVarTree false (-786432) (655360) (262144) (131072) (-786432) (-131072) (262144) (131072) t_25 = true := combine_splitX3 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitY3 t_6 t_25
private theorem c_26 : checkTwoVarTree false (-786432) (655360) (262144) (131072) (-786432) (-262144) (262144) (262144) t_26 = true := combine_splitY3 (by decide) c_6 c_25
private def t_27 : TwoVarTree := .skip
private theorem c_27 : checkTwoVarTree false (-917504) (917504) (131072) (131072) (-786432) (-262144) (262144) (262144) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX3 (.leaf ⟨128,-18⟩ ⟨0,0⟩ ⟨-1,0⟩ 6) (.splitX2 (.splitY2 (.leaf ⟨162,54⟩ ⟨-1,-1⟩ ⟨-1,0⟩ 2) .skip) (.splitY3 (.splitX3 (.leaf ⟨176,-26⟩ ⟨0,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨174,-56⟩ ⟨0,-1⟩ ⟨-1,0⟩ 2))))
private theorem c_28 : checkTwoVarTree false (-655360) (851968) (131072) (65536) (-917504) (-458752) (131072) (65536) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨112,-8⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitY3 (.leaf ⟨126,16⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.splitX3 (.leaf ⟨108,20⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨104,12⟩ ⟨0,-1⟩ ⟨-1,0⟩ 2))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_29 : checkTwoVarTree false (-655360) (851968) (131072) (65536) (-917504) (-327680) (131072) (65536) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY3 t_28 t_29
private theorem c_30 : checkTwoVarTree false (-655360) (851968) (131072) (65536) (-917504) (-393216) (131072) (131072) t_30 = true := combine_splitY3 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_31 : checkTwoVarTree false (-655360) (851968) (131072) (65536) (-655360) (-393216) (131072) (131072) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX3 t_30 t_31
private theorem c_32 : checkTwoVarTree false (-655360) (851968) (131072) (65536) (-786432) (-393216) (262144) (131072) t_32 = true := combine_splitX3 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.splitY3 (.leaf ⟨102,32⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨104,32⟩ ⟨-1,-2⟩ ⟨-1,1⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitX2 .skip (.splitY3 (.splitX3 (.leaf ⟨116,8⟩ ⟨0,0⟩ ⟨-1,1⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 1)) (.splitX3 (.splitY2 (.leaf ⟨102,8⟩ ⟨0,0⟩ ⟨-1,1⟩ 4) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) .skip)
private theorem c_33 : checkTwoVarTree false (-720896) (851968) (65536) (65536) (-917504) (-131072) (131072) (131072) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 (.leaf ⟨96,38⟩ ⟨0,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨108,32⟩ ⟨0,-1⟩ ⟨-1,0⟩ 2)) (.splitY2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,1⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2)) (.splitX3 (.leaf ⟨108,0⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_34 : checkTwoVarTree false (-589824) (851968) (65536) (65536) (-917504) (-196608) (131072) (65536) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitX3 (.leaf ⟨124,0⟩ ⟨0,0⟩ ⟨-1,1⟩ 5) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2))
private theorem c_35 : checkTwoVarTree false (-589824) (819200) (65536) (32768) (-983040) (-98304) (65536) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.leaf ⟨110,14⟩ ⟨0,0⟩ ⟨-1,1⟩ 3) (.splitX3 (.leaf ⟨96,26⟩ ⟨0,0⟩ ⟨-1,1⟩ 3) (.leaf ⟨128,12⟩ ⟨0,0⟩ ⟨-1,1⟩ 2))) (.splitY3 (.leaf ⟨116,0⟩ ⟨0,0⟩ ⟨-1,1⟩ 4) (.splitX3 (.leaf ⟨104,0⟩ ⟨0,0⟩ ⟨-1,1⟩ 5) (.leaf ⟨104,8⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 2)))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 2))
private theorem c_36 : checkTwoVarTree false (-589824) (819200) (65536) (32768) (-983040) (-32768) (65536) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitY3 t_35 t_36
private theorem c_37 : checkTwoVarTree false (-589824) (819200) (65536) (32768) (-983040) (-65536) (65536) (65536) t_37 = true := combine_splitY3 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_38 : checkTwoVarTree false (-589824) (819200) (65536) (32768) (-851968) (-65536) (65536) (65536) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitX3 t_37 t_38
private theorem c_39 : checkTwoVarTree false (-589824) (819200) (65536) (32768) (-917504) (-65536) (131072) (65536) t_39 = true := combine_splitX3 (by decide) c_37 c_38
private def t_40 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨120,4⟩ ⟨0,0⟩ ⟨-1,1⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 1)) (.splitX3 (.splitX2 .skip (.splitY3 (.leaf ⟨110,8⟩ ⟨0,0⟩ ⟨-1,1⟩ 4) (.splitX3 (.splitY2 (.leaf ⟨60,-16⟩ ⟨-1,0⟩ ⟨0,1⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨124,0⟩ ⟨9,-26⟩ 5)))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 1))) .skip)
private theorem c_40 : checkTwoVarTree false (-622592) (884736) (32768) (32768) (-983040) (-65536) (65536) (65536) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨126,6⟩ ⟨0,0⟩ ⟨-1,1⟩ 3) (.splitX3 (.leaf ⟨112,20⟩ ⟨0,0⟩ ⟨-1,1⟩ 4) (.leaf ⟨112,-10⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 2))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2))
private theorem c_41 : checkTwoVarTree false (-557056) (884736) (32768) (32768) (-983040) (-98304) (65536) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨112,16⟩ ⟨0,0⟩ ⟨-1,1⟩ 3) (.splitX3 (.leaf ⟨102,8⟩ ⟨0,0⟩ ⟨-1,1⟩ 4) (.leaf ⟨128,8⟩ ⟨0,0⟩ ⟨-1,1⟩ 2))) (.splitY3 (.leaf ⟨112,8⟩ ⟨0,0⟩ ⟨-1,1⟩ 4) (.splitX3 (.leaf ⟨100,4⟩ ⟨0,0⟩ ⟨-1,1⟩ 6) (.leaf ⟨128,12⟩ ⟨0,0⟩ ⟨-1,1⟩ 2))))
private theorem c_42 : checkTwoVarTree false (-573440) (868352) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY3 (.leaf ⟨112,24⟩ ⟨0,0⟩ ⟨-1,1⟩ 5) (.splitX3 (.splitY2 (.leaf ⟨104,8⟩ ⟨0,0⟩ ⟨-1,1⟩ 5) (.splitY3 (.leaf ⟨104,0⟩ ⟨0,0⟩ ⟨-1,1⟩ 4) (.splitX3 (.leaf ⟨56,-20⟩ ⟨-1,0⟩ ⟨0,1⟩ 3) (.leaf ⟨112,8⟩ ⟨0,0⟩ ⟨-1,1⟩ 2)))) (.leaf ⟨104,4⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 2)))
private theorem c_43 : checkTwoVarTree false (-540672) (868352) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitX2 t_42 t_43
private theorem c_44 : checkTwoVarTree false (-557056) (868352) (32768) (16384) (-1015808) (-32768) (32768) (32768) t_44 = true := combine_splitX2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 1)
private theorem c_45 : checkTwoVarTree false (-557056) (868352) (32768) (16384) (-950272) (-32768) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitX3 t_44 t_45
private theorem c_46 : checkTwoVarTree false (-557056) (868352) (32768) (16384) (-983040) (-32768) (65536) (32768) t_46 = true := combine_splitX3 (by decide) c_44 c_45
private def t_47 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨108,8⟩ ⟨0,0⟩ ⟨-1,1⟩ 4)) (.leaf ⟨1,0⟩ ⟨162,16⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨1,-1⟩ ⟨218,-80⟩ ⟨0,-2⟩ 3)) (.leaf ⟨1,0⟩ ⟨178,16⟩ ⟨0,0⟩ 3))) .skip)
private theorem c_47 : checkTwoVarTree false (-573440) (901120) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨108,-6⟩ ⟨0,0⟩ ⟨-1,1⟩ 4) (.leaf ⟨1,0⟩ ⟨134,24⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,-1⟩ ⟨218,-74⟩ ⟨-1,-5⟩ 4) (.splitY2 (.splitY3 (.leaf ⟨104,0⟩ ⟨0,0⟩ ⟨-1,1⟩ 4) (.leaf ⟨1,-1⟩ ⟨202,-56⟩ ⟨1,-7⟩ 4)) (.leaf ⟨1,-1⟩ ⟨208,-64⟩ ⟨-1,-5⟩ 3))) (.leaf ⟨1,0⟩ ⟨138,18⟩ ⟨0,0⟩ 3)))
private theorem c_48 : checkTwoVarTree false (-540672) (892928) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨124,26⟩ ⟨3,-6⟩ 5)) (.leaf ⟨1,0⟩ ⟨126,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨1,0⟩ ⟨124,20⟩ ⟨4,-9⟩ 4) .skip)) (.leaf ⟨1,0⟩ ⟨140,0⟩ ⟨0,0⟩ 3)))
private theorem c_49 : checkTwoVarTree false (-540672) (909312) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY2 t_48 t_49
private theorem c_50 : checkTwoVarTree false (-540672) (901120) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_50 = true := combine_splitY2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitX2 t_47 t_50
private theorem c_51 : checkTwoVarTree false (-557056) (901120) (32768) (16384) (-1015808) (-32768) (32768) (32768) t_51 = true := combine_splitX2 (by decide) c_47 c_50
private def t_52 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)
private theorem c_52 : checkTwoVarTree false (-557056) (901120) (32768) (16384) (-950272) (-32768) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX3 t_51 t_52
private theorem c_53 : checkTwoVarTree false (-557056) (901120) (32768) (16384) (-983040) (-32768) (65536) (32768) t_53 = true := combine_splitX3 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitY2 t_46 t_53
private theorem c_54 : checkTwoVarTree false (-557056) (884736) (32768) (32768) (-983040) (-32768) (65536) (32768) t_54 = true := combine_splitY2 (by decide) c_46 c_53
private def t_55 : TwoVarTree := .splitY3 t_41 t_54
private theorem c_55 : checkTwoVarTree false (-557056) (884736) (32768) (32768) (-983040) (-65536) (65536) (65536) t_55 = true := combine_splitY3 (by decide) c_41 c_54
private def t_56 : TwoVarTree := .splitX2 t_40 t_55
private theorem c_56 : checkTwoVarTree false (-589824) (884736) (65536) (32768) (-983040) (-65536) (65536) (65536) t_56 = true := combine_splitX2 (by decide) c_40 c_55
private def t_57 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_57 : checkTwoVarTree false (-589824) (884736) (65536) (32768) (-851968) (-65536) (65536) (65536) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX3 t_56 t_57
private theorem c_58 : checkTwoVarTree false (-589824) (884736) (65536) (32768) (-917504) (-65536) (131072) (65536) t_58 = true := combine_splitX3 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitY2 t_39 t_58
private theorem c_59 : checkTwoVarTree false (-589824) (851968) (65536) (65536) (-917504) (-65536) (131072) (65536) t_59 = true := combine_splitY2 (by decide) c_39 c_58
private def t_60 : TwoVarTree := .splitY3 t_34 t_59
private theorem c_60 : checkTwoVarTree false (-589824) (851968) (65536) (65536) (-917504) (-131072) (131072) (131072) t_60 = true := combine_splitY3 (by decide) c_34 c_59
private def t_61 : TwoVarTree := .splitX2 t_33 t_60
private theorem c_61 : checkTwoVarTree false (-655360) (851968) (131072) (65536) (-917504) (-131072) (131072) (131072) t_61 = true := combine_splitX2 (by decide) c_33 c_60
private def t_62 : TwoVarTree := .skip
private theorem c_62 : checkTwoVarTree false (-655360) (851968) (131072) (65536) (-655360) (-131072) (131072) (131072) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitX3 t_61 t_62
private theorem c_63 : checkTwoVarTree false (-655360) (851968) (131072) (65536) (-786432) (-131072) (262144) (131072) t_63 = true := combine_splitX3 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitY3 t_32 t_63
private theorem c_64 : checkTwoVarTree false (-655360) (851968) (131072) (65536) (-786432) (-262144) (262144) (262144) t_64 = true := combine_splitY3 (by decide) c_32 c_63
private def t_65 : TwoVarTree := .skip
private theorem c_65 : checkTwoVarTree false (-655360) (983040) (131072) (65536) (-786432) (-262144) (262144) (262144) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitY2 t_64 t_65
private theorem c_66 : checkTwoVarTree false (-655360) (917504) (131072) (131072) (-786432) (-262144) (262144) (262144) t_66 = true := combine_splitY2 (by decide) c_64 c_65
private def t_67 : TwoVarTree := .splitX2 t_27 t_66
private theorem c_67 : checkTwoVarTree false (-786432) (917504) (262144) (131072) (-786432) (-262144) (262144) (262144) t_67 = true := combine_splitX2 (by decide) c_27 c_66
private def t_68 : TwoVarTree := .splitY2 t_26 t_67
private theorem c_68 : checkTwoVarTree false (-786432) (786432) (262144) (262144) (-786432) (-262144) (262144) (262144) t_68 = true := combine_splitY2 (by decide) c_26 c_67

def s2_tree_49 : TwoVarTree := t_68
theorem s2_cert_49 : checkTwoVarTree false (-786432) (786432) (262144) (262144) (-786432) (-262144) (262144) (262144) s2_tree_49 = true := c_68

end DualSmale
