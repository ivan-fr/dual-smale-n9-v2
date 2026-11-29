import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨118,2⟩ ⟨6,-11⟩ 4)) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨146,0⟩ ⟨5,-9⟩ 5) (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨4,-9⟩ 4) (.leaf ⟨1,0⟩ ⟨156,-2⟩ ⟨4,-9⟩ 3)))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨136,-2⟩ ⟨2,-4⟩ 4)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨4,-9⟩ 4))))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨166,28⟩ ⟨10,-17⟩ 3)) .skip)) .skip)))) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨62,2⟩ ⟨0,0⟩ ⟨0,1⟩ 7) .skip) .skip))) .skip)))
private theorem c_0 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-884736) (425984) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨0,1⟩ 4) .skip)
private theorem c_1 : checkTwoVarTree true (-196608) (819200) (65536) (32768) (-819200) (425984) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨63,0⟩ ⟨0,0⟩ ⟨0,1⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7)))))
private theorem c_2 : checkTwoVarTree true (-229376) (884736) (32768) (32768) (-819200) (425984) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨96,42⟩ ⟨-1,-4⟩ ⟨0,2⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6)))
private theorem c_3 : checkTwoVarTree true (-163840) (868352) (32768) (16384) (-819200) (425984) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨192,84⟩ ⟨-3,-12⟩ ⟨0,4⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)) (.splitY3 (.leaf ⟨64,2⟩ ⟨0,0⟩ ⟨0,1⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨148,0⟩ ⟨5,-7⟩ 4) (.leaf ⟨1,0⟩ ⟨142,0⟩ ⟨4,-7⟩ 5)) (.leaf ⟨1,1⟩ ⟨124,4⟩ ⟨2,-4⟩ 5))))
private theorem c_4 : checkTwoVarTree true (-180224) (901120) (16384) (16384) (-819200) (425984) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨92,36⟩ ⟨-1,-6⟩ ⟨0,2⟩ 2))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨130,0⟩ ⟨4,-7⟩ 4) (.leaf ⟨1,0⟩ ⟨146,-6⟩ ⟨4,-7⟩ 3)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨132,-8⟩ ⟨3,-7⟩ 3))) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨0,1⟩ 2))))
private theorem c_5 : checkTwoVarTree true (-147456) (901120) (16384) (16384) (-819200) (425984) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (-163840) (901120) (32768) (16384) (-819200) (425984) (32768) (32768) t_6 = true := combine_splitX2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitY2 t_3 t_6
private theorem c_7 : checkTwoVarTree true (-163840) (884736) (32768) (32768) (-819200) (425984) (32768) (32768) t_7 = true := combine_splitY2 (by decide) c_3 c_6
private def t_8 : TwoVarTree := .splitX2 t_2 t_7
private theorem c_8 : checkTwoVarTree true (-196608) (884736) (65536) (32768) (-819200) (425984) (32768) (32768) t_8 = true := combine_splitX2 (by decide) c_2 c_7
private def t_9 : TwoVarTree := .splitY2 t_1 t_8
private theorem c_9 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-819200) (425984) (32768) (32768) t_9 = true := combine_splitY2 (by decide) c_1 c_8
private def t_10 : TwoVarTree := .splitX3 t_0 t_9
private theorem c_10 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-851968) (425984) (65536) (32768) t_10 = true := combine_splitX3 (by decide) c_0 c_9
private def t_11 : TwoVarTree := .skip
private theorem c_11 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-884736) (491520) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .skip
private theorem c_12 : checkTwoVarTree true (-196608) (819200) (65536) (32768) (-819200) (491520) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitX3 .skip (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨0,1⟩ 2))
private theorem c_13 : checkTwoVarTree true (-229376) (868352) (32768) (16384) (-819200) (475136) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 .skip (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨0,1⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨170,-16⟩ ⟨5,-13⟩ 4) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,0⟩ ⟨206,-88⟩ ⟨0,-2⟩ 4))) (.splitY2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨156,-18⟩ ⟨4,-8⟩ 4)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨150,0⟩ ⟨6,-8⟩ 3))) (.leaf ⟨1,0⟩ ⟨186,-56⟩ ⟨2,-10⟩ 4))))
private theorem c_14 : checkTwoVarTree true (-229376) (901120) (32768) (16384) (-819200) (475136) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitY2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (-229376) (884736) (32768) (32768) (-819200) (475136) (32768) (16384) t_15 = true := combine_splitY2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨168,-16⟩ ⟨2,-4⟩ 6) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨176,-16⟩ ⟨5,-10⟩ 3))) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 7)) (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨156,-16⟩ ⟨1,-4⟩ 4)) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨182,-36⟩ ⟨1,-4⟩ 4) (.leaf ⟨1,0⟩ ⟨206,24⟩ ⟨9,-12⟩ 4))))))
private theorem c_16 : checkTwoVarTree true (-229376) (884736) (32768) (32768) (-819200) (507904) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY3 t_15 t_16
private theorem c_17 : checkTwoVarTree true (-229376) (884736) (32768) (32768) (-819200) (491520) (32768) (32768) t_17 = true := combine_splitY3 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨162,-16⟩ ⟨5,-10⟩ 4) (.leaf ⟨1,0⟩ ⟨164,0⟩ ⟨5,-10⟩ 6))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨160,-16⟩ ⟨4,-10⟩ 3)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨144,-16⟩ ⟨2,-5⟩ 4))))))))
private theorem c_18 : checkTwoVarTree true (-163840) (884736) (32768) (32768) (-819200) (491520) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (-196608) (884736) (65536) (32768) (-819200) (491520) (32768) (32768) t_19 = true := combine_splitX2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitY2 t_12 t_19
private theorem c_20 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-819200) (491520) (32768) (32768) t_20 = true := combine_splitY2 (by decide) c_12 c_19
private def t_21 : TwoVarTree := .splitX3 t_11 t_20
private theorem c_21 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-851968) (491520) (65536) (32768) t_21 = true := combine_splitX3 (by decide) c_11 c_20
private def t_22 : TwoVarTree := .splitY3 t_10 t_21
private theorem c_22 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-851968) (458752) (65536) (65536) t_22 = true := combine_splitY3 (by decide) c_10 c_21
private def t_23 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨0,1⟩ 2) .skip) .skip)) (.leaf ⟨168,46⟩ ⟨-2,-7⟩ ⟨0,2⟩ 2))) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.splitY3 (.leaf ⟨102,34⟩ ⟨-1,-8⟩ ⟨0,2⟩ 3) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))))))
private theorem c_23 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-851968) (425984) (65536) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) .skip) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY2 .skip (.splitX2 (.leaf ⟨128,0⟩ ⟨0,-13⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,-13⟩ ⟨0,0⟩ 4)))))) .skip))))
private theorem c_24 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-851968) (491520) (65536) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY3 t_23 t_24
private theorem c_25 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-851968) (458752) (65536) (65536) t_25 = true := combine_splitY3 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitX2 t_22 t_25
private theorem c_26 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (-851968) (458752) (65536) (65536) t_26 = true := combine_splitX2 (by decide) c_22 c_25

def s3_tree_79 : TwoVarTree := t_26
theorem s3_cert_79 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (-851968) (458752) (65536) (65536) s3_tree_79 = true := c_26

end DualSmale
