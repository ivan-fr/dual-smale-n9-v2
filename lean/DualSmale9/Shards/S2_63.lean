import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.splitY3 .skip (.leaf ⟨132,16⟩ ⟨0,1⟩ ⟨-2,2⟩ 3)) .skip) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY3 (.splitX3 (.splitY2 (.splitY3 .skip (.leaf ⟨196,-14⟩ ⟨0,1⟩ ⟨0,2⟩ 1)) (.leaf ⟨150,-6⟩ ⟨0,1⟩ ⟨0,2⟩ 5)) (.splitY2 (.splitX2 (.leaf ⟨158,-36⟩ ⟨0,1⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨158,-14⟩ ⟨0,1⟩ ⟨0,0⟩ 6))) (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 4)) (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_0 : checkTwoVarTree false (-720896) (589824) (65536) (65536) (65536) (-983040) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_1 : checkTwoVarTree false (-589824) (589824) (65536) (65536) (65536) (-983040) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitX2 t_0 t_1
private theorem c_2 : checkTwoVarTree false (-655360) (589824) (131072) (65536) (65536) (-983040) (65536) (65536) t_2 = true := combine_splitX2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 5) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨160,32⟩ ⟨0,1⟩ ⟨0,0⟩ 4) (.leaf ⟨188,6⟩ ⟨0,1⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3) (.leaf ⟨186,20⟩ ⟨0,1⟩ ⟨0,0⟩ 3)))
private theorem c_3 : checkTwoVarTree false (-720896) (720896) (65536) (65536) (65536) (-983040) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨194,64⟩ ⟨0,1⟩ ⟨0,0⟩ 4) (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.leaf ⟨182,24⟩ ⟨1,1⟩ ⟨0,0⟩ 3) .skip)) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_4 : checkTwoVarTree false (-589824) (720896) (65536) (65536) (65536) (-983040) (65536) (65536) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX2 t_3 t_4
private theorem c_5 : checkTwoVarTree false (-655360) (720896) (131072) (65536) (65536) (-983040) (65536) (65536) t_5 = true := combine_splitX2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitY2 t_2 t_5
private theorem c_6 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (65536) (-983040) (65536) (65536) t_6 = true := combine_splitY2 (by decide) c_2 c_5
private def t_7 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.splitY3 .skip (.leaf ⟨142,16⟩ ⟨0,1⟩ ⟨0,0⟩ 4)) .skip) (.splitX2 (.splitY3 .skip (.leaf ⟨146,16⟩ ⟨0,1⟩ ⟨0,0⟩ 3)) (.splitY3 .skip (.leaf ⟨190,-12⟩ ⟨0,1⟩ ⟨0,0⟩ 2)))) .skip)) (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 .skip (.splitX2 (.splitX3 (.leaf ⟨172,-30⟩ ⟨0,1⟩ ⟨0,0⟩ 3) .skip) .skip)) (.splitX2 (.splitY3 .skip (.leaf ⟨160,-12⟩ ⟨0,1⟩ ⟨0,0⟩ 8)) .skip)) .skip)))
private theorem c_7 : checkTwoVarTree false (-720896) (589824) (65536) (65536) (196608) (-1015808) (65536) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitY2 (.splitX2 (.leaf ⟨178,26⟩ ⟨0,1⟩ ⟨0,0⟩ 6) .skip) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨10,45⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨12,43⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,29⟩ 2)) (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨11,45⟩ 4) .skip) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,29⟩ 2)))))
private theorem c_8 : checkTwoVarTree false (-720896) (589824) (65536) (65536) (196608) (-950272) (65536) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY3 t_7 t_8
private theorem c_9 : checkTwoVarTree false (-720896) (589824) (65536) (65536) (196608) (-983040) (65536) (65536) t_9 = true := combine_splitY3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitY3 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) .skip))
private theorem c_10 : checkTwoVarTree false (-589824) (589824) (65536) (65536) (196608) (-983040) (65536) (65536) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX2 t_9 t_10
private theorem c_11 : checkTwoVarTree false (-655360) (589824) (131072) (65536) (196608) (-983040) (65536) (65536) t_11 = true := combine_splitX2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 7) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 5) (.splitY2 (.splitY3 .skip (.leaf ⟨160,16⟩ ⟨0,1⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 4)))) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 2)))
private theorem c_12 : checkTwoVarTree false (-753664) (688128) (32768) (32768) (196608) (-983040) (65536) (65536) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨184,16⟩ ⟨0,1⟩ ⟨0,0⟩ 6) (.leaf ⟨168,32⟩ ⟨0,1⟩ ⟨0,0⟩ 4)) (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨170,28⟩ ⟨0,1⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 7)) .skip))) (.splitY2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,13⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,13⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))))
private theorem c_13 : checkTwoVarTree false (-688128) (688128) (32768) (32768) (196608) (-983040) (65536) (65536) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX2 t_12 t_13
private theorem c_14 : checkTwoVarTree false (-720896) (688128) (65536) (32768) (196608) (-983040) (65536) (65536) t_14 = true := combine_splitX2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 4) (.splitY2 (.splitY3 (.leaf ⟨184,14⟩ ⟨0,1⟩ ⟨0,0⟩ 4) (.leaf ⟨168,16⟩ ⟨1,1⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 7)) (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 2))))
private theorem c_15 : checkTwoVarTree false (-720896) (753664) (65536) (32768) (196608) (-983040) (65536) (65536) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY2 t_14 t_15
private theorem c_16 : checkTwoVarTree false (-720896) (720896) (65536) (65536) (196608) (-983040) (65536) (65536) t_16 = true := combine_splitY2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.splitY3 .skip (.leaf ⟨206,-14⟩ ⟨1,1⟩ ⟨0,0⟩ 2)) .skip) (.leaf ⟨206,-24⟩ ⟨1,1⟩ ⟨0,0⟩ 6)) .skip)) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨196,-36⟩ ⟨1,1⟩ ⟨0,0⟩ 4) (.leaf ⟨188,-12⟩ ⟨1,1⟩ ⟨0,0⟩ 4))) .skip))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6))))
private theorem c_17 : checkTwoVarTree false (-589824) (720896) (65536) (65536) (196608) (-983040) (65536) (65536) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX2 t_16 t_17
private theorem c_18 : checkTwoVarTree false (-655360) (720896) (131072) (65536) (196608) (-983040) (65536) (65536) t_18 = true := combine_splitX2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitY2 t_11 t_18
private theorem c_19 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (196608) (-983040) (65536) (65536) t_19 = true := combine_splitY2 (by decide) c_11 c_18
private def t_20 : TwoVarTree := .splitX3 t_6 t_19
private theorem c_20 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (131072) (-983040) (131072) (65536) t_20 = true := combine_splitX3 (by decide) c_6 c_19
private def t_21 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_21 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (131072) (-851968) (131072) (65536) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY3 t_20 t_21
private theorem c_22 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (131072) (-917504) (131072) (131072) t_22 = true := combine_splitY3 (by decide) c_20 c_21

def s2_tree_63 : TwoVarTree := t_22
theorem s2_cert_63 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (131072) (-917504) (131072) (131072) s2_tree_63 = true := c_22

end DualSmale
