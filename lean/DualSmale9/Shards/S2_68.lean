import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip)) (.splitY2 .skip (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)))) .skip))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) .skip)
private theorem c_0 : checkTwoVarTree false (-262144) (655360) (262144) (131072) (131072) (-917504) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY3 .skip (.splitX3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))) (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 .skip (.leaf ⟨218,-10⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) .skip)) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))))) .skip)
private theorem c_1 : checkTwoVarTree false (-262144) (655360) (262144) (131072) (393216) (-917504) (131072) (131072) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitX3 t_0 t_1
private theorem c_2 : checkTwoVarTree false (-262144) (655360) (262144) (131072) (262144) (-917504) (262144) (131072) t_2 = true := combine_splitX3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨198,72⟩ ⟨1,1⟩ ⟨0,0⟩ 6) (.leaf ⟨128,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨1,0⟩ ⟨0,0⟩ 1))) (.splitX2 (.splitY3 (.leaf ⟨198,64⟩ ⟨1,1⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨1,0⟩ ⟨0,0⟩ 1)) (.splitY3 (.leaf ⟨128,-16⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨1,0⟩ ⟨0,0⟩ 1))))
private theorem c_3 : checkTwoVarTree false (-458752) (851968) (65536) (65536) (65536) (-983040) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨218,70⟩ ⟨1,1⟩ ⟨0,0⟩ 5) .skip) (.splitX2 (.leaf ⟨206,64⟩ ⟨1,1⟩ ⟨0,0⟩ 2) (.leaf ⟨148,-34⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) (.splitY2 .skip (.splitX2 (.leaf ⟨198,72⟩ ⟨1,1⟩ ⟨0,0⟩ 3) (.leaf ⟨188,-56⟩ ⟨1,0⟩ ⟨3,12⟩ 3)))) (.splitY2 (.leaf ⟨176,-16⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨162,-8⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))
private theorem c_4 : checkTwoVarTree false (-458752) (851968) (65536) (65536) (196608) (-983040) (65536) (65536) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX3 t_3 t_4
private theorem c_5 : checkTwoVarTree false (-458752) (851968) (65536) (65536) (131072) (-983040) (131072) (65536) t_5 = true := combine_splitX3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_6 : checkTwoVarTree false (-458752) (851968) (65536) (65536) (131072) (-851968) (131072) (65536) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY3 t_5 t_6
private theorem c_7 : checkTwoVarTree false (-458752) (851968) (65536) (65536) (131072) (-917504) (131072) (131072) t_7 = true := combine_splitY3 (by decide) c_5 c_6
private def t_8 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.splitX2 (.splitY3 .skip (.leaf ⟨218,80⟩ ⟨1,0⟩ ⟨0,0⟩ 1)) .skip) (.leaf ⟨128,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)) (.splitY2 (.splitX2 (.splitY3 .skip (.leaf ⟨190,48⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) .skip) (.splitX2 (.leaf ⟨172,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨190,32⟩ ⟨1,0⟩ ⟨0,0⟩ 4)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_8 : checkTwoVarTree false (-327680) (851968) (65536) (65536) (131072) (-917504) (131072) (131072) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX2 t_7 t_8
private theorem c_9 : checkTwoVarTree false (-393216) (851968) (131072) (65536) (131072) (-917504) (131072) (131072) t_9 = true := combine_splitX2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨98,-16⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨132,-16⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨190,64⟩ ⟨1,1⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) .skip) (.leaf ⟨124,-8⟩ ⟨1,0⟩ ⟨0,0⟩ 5))) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_10 : checkTwoVarTree false (-458752) (983040) (65536) (65536) (131072) (-917504) (131072) (131072) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_11 : checkTwoVarTree false (-327680) (983040) (65536) (65536) (131072) (-917504) (131072) (131072) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX2 t_10 t_11
private theorem c_12 : checkTwoVarTree false (-393216) (983040) (131072) (65536) (131072) (-917504) (131072) (131072) t_12 = true := combine_splitX2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitY2 t_9 t_12
private theorem c_13 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (131072) (-917504) (131072) (131072) t_13 = true := combine_splitY2 (by decide) c_9 c_12
private def t_14 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.leaf ⟨218,60⟩ ⟨1,1⟩ ⟨0,0⟩ 3) (.splitY3 .skip (.leaf ⟨156,-40⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))) (.splitY2 .skip (.splitX2 (.splitY3 .skip (.leaf ⟨210,60⟩ ⟨1,1⟩ ⟨0,0⟩ 3)) .skip)))
private theorem c_14 : checkTwoVarTree false (-458752) (851968) (65536) (65536) (327680) (-1015808) (65536) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨160,-48⟩ ⟨1,0⟩ ⟨-1,4⟩ 4) (.leaf ⟨160,-16⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨164,-30⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitX2 (.splitY3 .skip (.leaf ⟨184,-52⟩ ⟨1,0⟩ ⟨1,4⟩ 2)) .skip) (.splitX2 (.splitY3 (.leaf ⟨218,72⟩ ⟨1,1⟩ ⟨0,0⟩ 2) (.leaf ⟨164,-28⟩ ⟨1,0⟩ ⟨1,3⟩ 2)) (.leaf ⟨140,-20⟩ ⟨1,0⟩ ⟨0,0⟩ 4))))
private theorem c_15 : checkTwoVarTree false (-458752) (851968) (65536) (65536) (327680) (-950272) (65536) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY3 t_14 t_15
private theorem c_16 : checkTwoVarTree false (-458752) (851968) (65536) (65536) (327680) (-983040) (65536) (65536) t_16 = true := combine_splitY3 (by decide) c_14 c_15
private def t_17 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 .skip (.leaf ⟨182,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))
private theorem c_17 : checkTwoVarTree false (-327680) (851968) (65536) (65536) (327680) (-983040) (65536) (65536) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX2 t_16 t_17
private theorem c_18 : checkTwoVarTree false (-393216) (851968) (131072) (65536) (327680) (-983040) (65536) (65536) t_18 = true := combine_splitX2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨198,72⟩ ⟨1,1⟩ ⟨0,0⟩ 5) (.splitY3 (.splitX3 (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitX2 (.leaf ⟨100,-16⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨112,-8⟩ ⟨1,0⟩ ⟨-1,4⟩ 3)) (.splitX2 (.leaf ⟨70,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨114,-8⟩ ⟨1,0⟩ ⟨0,4⟩ 3)))) (.leaf ⟨104,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5))) .skip)
private theorem c_19 : checkTwoVarTree false (-458752) (983040) (65536) (65536) (327680) (-983040) (65536) (65536) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨154,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨164,32⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨154,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6))
private theorem c_20 : checkTwoVarTree false (-327680) (983040) (65536) (65536) (327680) (-983040) (65536) (65536) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX2 t_19 t_20
private theorem c_21 : checkTwoVarTree false (-393216) (983040) (131072) (65536) (327680) (-983040) (65536) (65536) t_21 = true := combine_splitX2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .splitY2 t_18 t_21
private theorem c_22 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (327680) (-983040) (65536) (65536) t_22 = true := combine_splitY2 (by decide) c_18 c_21
private def t_23 : TwoVarTree := (.splitX2 (.splitY3 .skip (.splitX3 (.splitY2 (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨154,-50⟩ ⟨1,0⟩ ⟨2,7⟩ 3) .skip)) .skip) (.splitX2 (.leaf ⟨218,72⟩ ⟨1,1⟩ ⟨0,0⟩ 3) (.splitY3 .skip (.splitY2 .skip (.leaf ⟨110,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))))) (.splitY2 .skip (.splitX2 (.splitY3 .skip (.leaf ⟨142,-54⟩ ⟨1,0⟩ ⟨5,7⟩ 4)) (.splitY3 .skip (.splitX3 (.leaf ⟨132,-4⟩ ⟨1,0⟩ ⟨1,8⟩ 5) .skip)))))) (.splitY3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨128,0⟩ ⟨1,0⟩ ⟨0,0⟩ 7) .skip))))
private theorem c_23 : checkTwoVarTree false (-393216) (851968) (131072) (65536) (458752) (-983040) (65536) (65536) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 (.splitY3 (.splitY2 (.splitX3 (.leaf ⟨140,-4⟩ ⟨0,0⟩ ⟨-1,67⟩ 4) (.leaf ⟨120,-10⟩ ⟨0,0⟩ ⟨2,65⟩ 4)) .skip) (.splitY2 (.splitX3 (.leaf ⟨124,0⟩ ⟨0,0⟩ ⟨0,43⟩ 4) (.leaf ⟨84,-12⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) .skip)) (.leaf ⟨112,-24⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitY3 .skip (.leaf ⟨98,-16⟩ ⟨1,0⟩ ⟨0,0⟩ 4)))) .skip) (.splitY3 .skip (.splitX3 (.leaf ⟨160,-30⟩ ⟨1,0⟩ ⟨0,5⟩ 3) (.leaf ⟨142,-16⟩ ⟨1,0⟩ ⟨2,12⟩ 4)))) .skip)
private theorem c_24 : checkTwoVarTree false (-458752) (983040) (65536) (65536) (458752) (-983040) (65536) (65536) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 .skip (.leaf ⟨150,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨164,16⟩ ⟨1,0⟩ ⟨0,0⟩ 7)) (.splitX2 (.leaf ⟨122,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6) (.leaf ⟨148,16⟩ ⟨1,0⟩ ⟨0,0⟩ 4)))
private theorem c_25 : checkTwoVarTree false (-327680) (983040) (65536) (65536) (458752) (-983040) (65536) (65536) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX2 t_24 t_25
private theorem c_26 : checkTwoVarTree false (-393216) (983040) (131072) (65536) (458752) (-983040) (65536) (65536) t_26 = true := combine_splitX2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitY2 t_23 t_26
private theorem c_27 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (458752) (-983040) (65536) (65536) t_27 = true := combine_splitY2 (by decide) c_23 c_26
private def t_28 : TwoVarTree := .splitX3 t_22 t_27
private theorem c_28 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (393216) (-983040) (131072) (65536) t_28 = true := combine_splitX3 (by decide) c_22 c_27
private def t_29 : TwoVarTree := (.leaf ⟨208,40⟩ ⟨1,0⟩ ⟨0,0⟩ 3)
private theorem c_29 : checkTwoVarTree false (-458752) (851968) (65536) (65536) (327680) (-851968) (65536) (65536) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨140,-16⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨5,25⟩ 3)) (.splitY3 (.leaf ⟨176,-60⟩ ⟨1,0⟩ ⟨7,17⟩ 4) (.leaf ⟨114,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)))) (.leaf ⟨214,32⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitX3 (.leaf ⟨138,16⟩ ⟨1,0⟩ ⟨0,0⟩ 6) (.splitY2 .skip (.splitX2 (.leaf ⟨144,-12⟩ ⟨1,0⟩ ⟨0,0⟩ 4) .skip))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_30 : checkTwoVarTree false (-458752) (819200) (65536) (32768) (458752) (-851968) (65536) (65536) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨148,-12⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.splitY3 (.splitX3 (.leaf ⟨142,-30⟩ ⟨1,0⟩ ⟨2,4⟩ 3) (.leaf ⟨192,-64⟩ ⟨1,0⟩ ⟨10,24⟩ 2)) (.leaf ⟨154,-16⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) (.leaf ⟨190,40⟩ ⟨1,0⟩ ⟨0,0⟩ 2))
private theorem c_31 : checkTwoVarTree false (-491520) (884736) (32768) (32768) (458752) (-851968) (65536) (65536) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨204,8⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨168,-20⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨134,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨218,80⟩ ⟨1,0⟩ ⟨0,0⟩ 2))
private theorem c_32 : checkTwoVarTree false (-425984) (884736) (32768) (32768) (458752) (-851968) (65536) (65536) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX2 t_31 t_32
private theorem c_33 : checkTwoVarTree false (-458752) (884736) (65536) (32768) (458752) (-851968) (65536) (65536) t_33 = true := combine_splitX2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitY2 t_30 t_33
private theorem c_34 : checkTwoVarTree false (-458752) (851968) (65536) (65536) (458752) (-851968) (65536) (65536) t_34 = true := combine_splitY2 (by decide) c_30 c_33
private def t_35 : TwoVarTree := .splitX3 t_29 t_34
private theorem c_35 : checkTwoVarTree false (-458752) (851968) (65536) (65536) (393216) (-851968) (131072) (65536) t_35 = true := combine_splitX3 (by decide) c_29 c_34
private def t_36 : TwoVarTree := (.splitX3 (.leaf ⟨218,90⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨218,44⟩ ⟨1,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitX2 (.leaf ⟨128,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨218,72⟩ ⟨1,0⟩ ⟨0,0⟩ 5))))
private theorem c_36 : checkTwoVarTree false (-327680) (851968) (65536) (65536) (393216) (-851968) (131072) (65536) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX2 t_35 t_36
private theorem c_37 : checkTwoVarTree false (-393216) (851968) (131072) (65536) (393216) (-851968) (131072) (65536) t_37 = true := combine_splitX2 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.leaf ⟨152,-28⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨164,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) .skip)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨218,-22⟩ ⟨1,0⟩ ⟨0,1⟩ 6)))
private theorem c_38 : checkTwoVarTree false (-393216) (983040) (131072) (65536) (393216) (-851968) (131072) (65536) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY2 t_37 t_38
private theorem c_39 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (393216) (-851968) (131072) (65536) t_39 = true := combine_splitY2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitY3 t_28 t_39
private theorem c_40 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (393216) (-917504) (131072) (131072) t_40 = true := combine_splitY3 (by decide) c_28 c_39
private def t_41 : TwoVarTree := .splitX3 t_13 t_40
private theorem c_41 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (262144) (-917504) (262144) (131072) t_41 = true := combine_splitX3 (by decide) c_13 c_40
private def t_42 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.splitY2 .skip (.leaf ⟨200,84⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitY2 .skip (.splitX2 (.leaf ⟨200,72⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.splitY3 .skip (.leaf ⟨214,56⟩ ⟨1,-1⟩ ⟨0,0⟩ 2))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitX3 (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨1,-1⟩ ⟨0,0⟩ 6)) (.splitY2 .skip (.splitX2 (.leaf ⟨218,46⟩ ⟨1,-1⟩ ⟨0,0⟩ 4) .skip))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_42 : checkTwoVarTree false (-131072) (851968) (131072) (65536) (131072) (-917504) (131072) (131072) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨206,72⟩ ⟨1,0⟩ ⟨0,2⟩ 3) (.splitX3 (.leaf ⟨212,50⟩ ⟨1,0⟩ ⟨0,2⟩ 2) (.leaf ⟨148,-16⟩ ⟨1,-1⟩ ⟨1,1⟩ 4))) (.leaf ⟨128,0⟩ ⟨1,-1⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_43 : checkTwoVarTree false (-196608) (983040) (65536) (65536) (131072) (-917504) (131072) (131072) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨218,20⟩ ⟨1,0⟩ ⟨1,0⟩ 2) (.splitY2 (.leaf ⟨128,0⟩ ⟨1,-1⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨180,-16⟩ ⟨1,-2⟩ ⟨0,1⟩ 5) (.leaf ⟨180,4⟩ ⟨1,-1⟩ ⟨0,1⟩ 2)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_44 : checkTwoVarTree false (-65536) (983040) (65536) (65536) (131072) (-917504) (131072) (131072) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitX2 t_43 t_44
private theorem c_45 : checkTwoVarTree false (-131072) (983040) (131072) (65536) (131072) (-917504) (131072) (131072) t_45 = true := combine_splitX2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := .splitY2 t_42 t_45
private theorem c_46 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (131072) (-917504) (131072) (131072) t_46 = true := combine_splitY2 (by decide) c_42 c_45
private def t_47 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨214,72⟩ ⟨1,0⟩ ⟨0,0⟩ 4) .skip)) .skip) .skip) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 (.splitX2 (.splitY3 .skip (.leaf ⟨192,56⟩ ⟨0,0⟩ ⟨-2,15⟩ 4)) .skip) (.splitX2 (.leaf ⟨218,58⟩ ⟨1,0⟩ ⟨2,3⟩ 3) (.leaf ⟨128,0⟩ ⟨1,-1⟩ ⟨0,0⟩ 5))) (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))))
private theorem c_47 : checkTwoVarTree false (-131072) (851968) (131072) (65536) (393216) (-917504) (131072) (131072) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨200,64⟩ ⟨1,0⟩ ⟨0,0⟩ 6) (.leaf ⟨188,46⟩ ⟨1,0⟩ ⟨0,2⟩ 6)) (.splitY2 (.splitY3 .skip (.splitX2 (.leaf ⟨210,56⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨160,0⟩ ⟨1,-1⟩ ⟨0,0⟩ 5))) (.leaf ⟨128,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))
private theorem c_48 : checkTwoVarTree false (-196608) (983040) (65536) (65536) (393216) (-983040) (131072) (65536) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨1,-1⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.leaf ⟨218,2⟩ ⟨1,0⟩ ⟨2,3⟩ 2) (.leaf ⟨216,24⟩ ⟨1,-1⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY3 (.leaf ⟨206,64⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨192,70⟩ ⟨1,-1⟩ ⟨0,0⟩ 2)) (.leaf ⟨204,22⟩ ⟨1,-1⟩ ⟨0,2⟩ 6))))
private theorem c_49 : checkTwoVarTree false (-196608) (983040) (65536) (65536) (393216) (-851968) (131072) (65536) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY3 t_48 t_49
private theorem c_50 : checkTwoVarTree false (-196608) (983040) (65536) (65536) (393216) (-917504) (131072) (131072) t_50 = true := combine_splitY3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨1,-1⟩ ⟨0,0⟩ 5) (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨1,-1⟩ ⟨0,0⟩ 4))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,-1⟩ ⟨0,0⟩ 3) (.splitY3 (.splitY2 (.leaf ⟨218,80⟩ ⟨1,-1⟩ ⟨0,0⟩ 5) (.leaf ⟨190,68⟩ ⟨1,-1⟩ ⟨0,2⟩ 6)) (.leaf ⟨128,0⟩ ⟨0,-1⟩ ⟨0,0⟩ 3))))
private theorem c_51 : checkTwoVarTree false (-65536) (983040) (65536) (65536) (393216) (-917504) (131072) (131072) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitX2 t_50 t_51
private theorem c_52 : checkTwoVarTree false (-131072) (983040) (131072) (65536) (393216) (-917504) (131072) (131072) t_52 = true := combine_splitX2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := .splitY2 t_47 t_52
private theorem c_53 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (393216) (-917504) (131072) (131072) t_53 = true := combine_splitY2 (by decide) c_47 c_52
private def t_54 : TwoVarTree := .splitX3 t_46 t_53
private theorem c_54 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (262144) (-917504) (262144) (131072) t_54 = true := combine_splitX3 (by decide) c_46 c_53
private def t_55 : TwoVarTree := .splitX2 t_41 t_54
private theorem c_55 : checkTwoVarTree false (-262144) (917504) (262144) (131072) (262144) (-917504) (262144) (131072) t_55 = true := combine_splitX2 (by decide) c_41 c_54
private def t_56 : TwoVarTree := .splitY2 t_2 t_55
private theorem c_56 : checkTwoVarTree false (-262144) (786432) (262144) (262144) (262144) (-917504) (262144) (131072) t_56 = true := combine_splitY2 (by decide) c_2 c_55
private def t_57 : TwoVarTree := (.splitX3 .skip (.splitY2 (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip) .skip) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip))))
private theorem c_57 : checkTwoVarTree false (-262144) (786432) (262144) (262144) (262144) (-655360) (262144) (131072) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitY3 t_56 t_57
private theorem c_58 : checkTwoVarTree false (-262144) (786432) (262144) (262144) (262144) (-786432) (262144) (262144) t_58 = true := combine_splitY3 (by decide) c_56 c_57

def s2_tree_68 : TwoVarTree := t_58
theorem s2_cert_68 : checkTwoVarTree false (-262144) (786432) (262144) (262144) (262144) (-786432) (262144) (262144) s2_tree_68 = true := c_58

end DualSmale
