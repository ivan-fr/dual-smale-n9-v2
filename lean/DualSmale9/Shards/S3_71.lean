import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨174,0⟩ ⟨24,-24⟩ 5)) .skip))) .skip) .skip))) .skip) .skip)
private theorem c_0 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (-983040) (458752) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree true (-491520) (884736) (32768) (32768) (-1015808) (425984) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨194,-16⟩ ⟨22,-34⟩ 4) (.splitY2 (.leaf ⟨1,0⟩ ⟨154,0⟩ ⟨22,-27⟩ 6) (.leaf ⟨1,0⟩ ⟨176,0⟩ ⟨23,-23⟩ 4)))) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨188,-14⟩ ⟨29,-35⟩ 3) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨218,-28⟩ ⟨22,-25⟩ 3) (.leaf ⟨1,0⟩ ⟨202,-16⟩ ⟨21,-23⟩ 3))))
private theorem c_2 : checkTwoVarTree true (-507904) (868352) (16384) (16384) (-950272) (409600) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX3 .skip (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨39,4⟩ ⟨8,-9⟩ 3) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨110,0⟩ ⟨18,-19⟩ 3) (.leaf ⟨1,0⟩ ⟨208,-24⟩ ⟨24,-30⟩ 4))))
private theorem c_3 : checkTwoVarTree true (-507904) (868352) (16384) (16384) (-950272) (442368) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY3 t_2 t_3
private theorem c_4 : checkTwoVarTree true (-507904) (868352) (16384) (16384) (-950272) (425984) (32768) (32768) t_4 = true := combine_splitY3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨174,0⟩ ⟨21,-27⟩ 3) (.leaf ⟨1,0⟩ ⟨208,0⟩ ⟨21,-19⟩ 3)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨180,0⟩ ⟨20,-26⟩ 4))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨27,-39⟩ 8) .skip))))
private theorem c_5 : checkTwoVarTree true (-475136) (868352) (16384) (16384) (-950272) (425984) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (-491520) (868352) (32768) (16384) (-950272) (425984) (32768) (32768) t_6 = true := combine_splitX2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨136,2⟩ ⟨27,-33⟩ 4) (.leaf ⟨0,0⟩ ⟨35,-6⟩ ⟨4,-8⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨16,-21⟩ 5)) (.splitX3 (.leaf ⟨0,0⟩ ⟨144,24⟩ ⟨29,-33⟩ 5) (.splitY2 (.leaf ⟨0,0⟩ ⟨120,0⟩ ⟨17,-19⟩ 3) (.leaf ⟨0,0⟩ ⟨40,-2⟩ ⟨4,-5⟩ 2))))
private theorem c_7 : checkTwoVarTree true (-507904) (901120) (16384) (16384) (-950272) (425984) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨218,-14⟩ ⟨21,-22⟩ 3) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨11,-18⟩ 6))) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨218,-38⟩ ⟨21,-27⟩ 4) (.leaf ⟨0,0⟩ ⟨124,12⟩ ⟨24,-33⟩ 5)))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨208,-36⟩ ⟨21,-28⟩ 3) (.leaf ⟨1,0⟩ ⟨194,-16⟩ ⟨22,-28⟩ 4)) (.leaf ⟨1,0⟩ ⟨208,-56⟩ ⟨12,-26⟩ 5)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_8 : checkTwoVarTree true (-475136) (901120) (16384) (16384) (-950272) (425984) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (-491520) (901120) (32768) (16384) (-950272) (425984) (32768) (32768) t_9 = true := combine_splitX2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitY2 t_6 t_9
private theorem c_10 : checkTwoVarTree true (-491520) (884736) (32768) (32768) (-950272) (425984) (32768) (32768) t_10 = true := combine_splitY2 (by decide) c_6 c_9
private def t_11 : TwoVarTree := .splitX3 t_1 t_10
private theorem c_11 : checkTwoVarTree true (-491520) (884736) (32768) (32768) (-983040) (425984) (65536) (32768) t_11 = true := combine_splitX3 (by decide) c_1 c_10
private def t_12 : TwoVarTree := (.splitX3 .skip (.splitY2 (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨31,-5⟩ ⟨4,-8⟩ 4))) .skip) .skip) (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨22,2⟩ ⟨3,-3⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨21,1⟩ ⟨4,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨130,-4⟩ ⟨19,-17⟩ 3))) (.splitY3 (.splitX3 .skip (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨218,-66⟩ ⟨22,-38⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨31,-3⟩ ⟨4,-6⟩ 4))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨52,0⟩ ⟨8,-9⟩ 3)))))))
private theorem c_12 : checkTwoVarTree true (-491520) (884736) (32768) (32768) (-983040) (491520) (65536) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitY3 t_11 t_12
private theorem c_13 : checkTwoVarTree true (-491520) (884736) (32768) (32768) (-983040) (458752) (65536) (65536) t_13 = true := combine_splitY3 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .skip
private theorem c_14 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (-1015808) (425984) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .skip
private theorem c_15 : checkTwoVarTree true (-425984) (868352) (32768) (16384) (-950272) (425984) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨168,0⟩ ⟨18,-22⟩ 5) (.leaf ⟨1,0⟩ ⟨156,-16⟩ ⟨14,-18⟩ 4)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨152,0⟩ ⟨16,-20⟩ 4)))) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨194,-20⟩ ⟨16,-20⟩ 3) (.leaf ⟨1,0⟩ ⟨162,-14⟩ ⟨14,-20⟩ 4))) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨214,-18⟩ ⟨21,-24⟩ 3) (.leaf ⟨1,0⟩ ⟨196,0⟩ ⟨22,-22⟩ 5)))))
private theorem c_16 : checkTwoVarTree true (-442368) (901120) (16384) (16384) (-950272) (425984) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨202,32⟩ ⟨22,-19⟩ 5) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨190,24⟩ ⟨19,-20⟩ 3))))) (.splitY2 .skip (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨204,18⟩ ⟨24,-24⟩ 3)) .skip))))
private theorem c_17 : checkTwoVarTree true (-409600) (901120) (16384) (16384) (-950272) (425984) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX2 t_16 t_17
private theorem c_18 : checkTwoVarTree true (-425984) (901120) (32768) (16384) (-950272) (425984) (32768) (32768) t_18 = true := combine_splitX2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitY2 t_15 t_18
private theorem c_19 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (-950272) (425984) (32768) (32768) t_19 = true := combine_splitY2 (by decide) c_15 c_18
private def t_20 : TwoVarTree := .splitX3 t_14 t_19
private theorem c_20 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (-983040) (425984) (65536) (32768) t_20 = true := combine_splitX3 (by decide) c_14 c_19
private def t_21 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨208,-44⟩ ⟨21,-31⟩ 3) .skip))) .skip) .skip)))
private theorem c_21 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (-983040) (491520) (65536) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY3 t_20 t_21
private theorem c_22 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (-983040) (458752) (65536) (65536) t_22 = true := combine_splitY3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitX2 t_13 t_22
private theorem c_23 : checkTwoVarTree true (-458752) (884736) (65536) (32768) (-983040) (458752) (65536) (65536) t_23 = true := combine_splitX2 (by decide) c_13 c_22
private def t_24 : TwoVarTree := .splitY2 t_0 t_23
private theorem c_24 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-983040) (458752) (65536) (65536) t_24 = true := combine_splitY2 (by decide) c_0 c_23
private def t_25 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨170,10⟩ ⟨15,-19⟩ 4)) .skip)) .skip) .skip))) .skip) .skip))) .skip)
private theorem c_25 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-983040) (458752) (65536) (65536) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX2 t_24 t_25
private theorem c_26 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-983040) (458752) (65536) (65536) t_26 = true := combine_splitX2 (by decide) c_24 c_25

def s3_tree_71 : TwoVarTree := t_26
theorem s3_cert_71 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-983040) (458752) (65536) (65536) s3_tree_71 = true := c_26

end DualSmale
