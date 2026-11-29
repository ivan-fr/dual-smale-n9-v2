import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨6,7⟩ ⟨200,-12⟩ ⟨0,0⟩ 3) (.leaf ⟨4,5⟩ ⟨204,-4⟩ ⟨0,0⟩ 1)) (.leaf ⟨5,6⟩ ⟨208,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨8,11⟩ ⟨176,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨8,11⟩ ⟨192,0⟩ ⟨0,0⟩ 1) (.leaf ⟨8,11⟩ ⟨176,0⟩ ⟨0,0⟩ 2))) (.leaf ⟨6,9⟩ ⟨200,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 8)))
private theorem c_0 : checkTwoVarTree true (589824) (884736) (65536) (32768) (131072) (851968) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨7,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,4⟩ ⟨6,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨204,4⟩ ⟨2,-1⟩ 2)))
private theorem c_1 : checkTwoVarTree true (557056) (868352) (32768) (16384) (65536) (950272) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨6,-5⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨4,6⟩ ⟨214,-18⟩ ⟨6,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨204,4⟩ ⟨2,-1⟩ 2)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-32⟩ ⟨6,-5⟩ 5)))
private theorem c_2 : checkTwoVarTree true (540672) (868352) (16384) (16384) (32768) (1015808) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨192,-40⟩ ⟨5,-5⟩ 3))) (.leaf ⟨0,0⟩ ⟨40,-8⟩ ⟨1,-1⟩ 3))
private theorem c_3 : checkTwoVarTree true (573440) (868352) (16384) (16384) (32768) (1015808) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (557056) (868352) (32768) (16384) (32768) (1015808) (32768) (32768) t_4 = true := combine_splitX2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨160,0⟩ ⟨14,-7⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨214,14⟩ ⟨8,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨184,-24⟩ ⟨8,-5⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨88,-10⟩ ⟨4,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨184,12⟩ ⟨14,-7⟩ 3))))
private theorem c_5 : checkTwoVarTree true (540672) (860160) (16384) (8192) (98304) (1015808) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨14,-7⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨176,8⟩ ⟨14,-7⟩ 5) (.leaf ⟨0,0⟩ ⟨68,0⟩ ⟨7,-3⟩ 5)))
private theorem c_6 : checkTwoVarTree true (540672) (876544) (16384) (8192) (98304) (1015808) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (540672) (868352) (16384) (16384) (98304) (1015808) (32768) (32768) t_7 = true := combine_splitY2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨168,-72⟩ ⟨8,-11⟩ 4) (.leaf ⟨0,0⟩ ⟨144,12⟩ ⟨14,-7⟩ 4))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨14,-7⟩ 5)))
private theorem c_8 : checkTwoVarTree true (573440) (868352) (16384) (16384) (98304) (1015808) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (557056) (868352) (32768) (16384) (98304) (1015808) (32768) (32768) t_9 = true := combine_splitX2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitX3 t_4 t_9
private theorem c_10 : checkTwoVarTree true (557056) (868352) (32768) (16384) (65536) (1015808) (65536) (32768) t_10 = true := combine_splitX3 (by decide) c_4 c_9
private def t_11 : TwoVarTree := .splitY3 t_1 t_10
private theorem c_11 : checkTwoVarTree true (557056) (868352) (32768) (16384) (65536) (983040) (65536) (65536) t_11 = true := combine_splitY3 (by decide) c_1 c_10
private def t_12 : TwoVarTree := (.splitX3 (.leaf ⟨0,0⟩ ⟨208,0⟩ ⟨3,-2⟩ 2) (.leaf ⟨0,0⟩ ⟨208,4⟩ ⟨2,-1⟩ 2))
private theorem c_12 : checkTwoVarTree true (557056) (901120) (32768) (16384) (65536) (950272) (65536) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨200,-32⟩ ⟨6,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨200,8⟩ ⟨13,-7⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) .skip)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-7⟩ 6)) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨14,-7⟩ 3)) (.leaf ⟨0,0⟩ ⟨200,4⟩ ⟨6,-3⟩ 2)))
private theorem c_13 : checkTwoVarTree true (557056) (901120) (32768) (16384) (65536) (1015808) (65536) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY3 t_12 t_13
private theorem c_14 : checkTwoVarTree true (557056) (901120) (32768) (16384) (65536) (983040) (65536) (65536) t_14 = true := combine_splitY3 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitY2 t_11 t_14
private theorem c_15 : checkTwoVarTree true (557056) (884736) (32768) (32768) (65536) (983040) (65536) (65536) t_15 = true := combine_splitY2 (by decide) c_11 c_14
private def t_16 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨208,16⟩ ⟨3,-2⟩ 2) (.leaf ⟨0,0⟩ ⟨208,0⟩ ⟨3,-2⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨192,-40⟩ ⟨3,-2⟩ 3) .skip) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) .skip) .skip))) .skip)
private theorem c_16 : checkTwoVarTree true (622592) (884736) (32768) (32768) (65536) (983040) (65536) (65536) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (589824) (884736) (65536) (32768) (65536) (983040) (65536) (65536) t_17 = true := combine_splitX2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨3,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨5,-3⟩ 2)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨7,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨7,-3⟩ 2)) (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨6,-3⟩ 2)))
private theorem c_18 : checkTwoVarTree true (557056) (868352) (32768) (16384) (196608) (950272) (65536) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨7,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 4)) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 3)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨40,0⟩ ⟨7,-3⟩ 4)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨29,-12⟩ 5))))
private theorem c_19 : checkTwoVarTree true (540672) (868352) (16384) (16384) (163840) (1015808) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨16,0⟩ ⟨2,-1⟩ 6) (.leaf ⟨0,0⟩ ⟨36,0⟩ ⟨7,-3⟩ 7))) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 3))
private theorem c_20 : checkTwoVarTree true (573440) (868352) (16384) (16384) (163840) (1015808) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX2 t_19 t_20
private theorem c_21 : checkTwoVarTree true (557056) (868352) (32768) (16384) (163840) (1015808) (32768) (32768) t_21 = true := combine_splitX2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨14,-5⟩ 6) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨30,-11⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 2)) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-5⟩ 3) (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨16,0⟩ ⟨9,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨56,0⟩ ⟨27,-9⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨54,-17⟩ 5))))
private theorem c_22 : checkTwoVarTree true (540672) (868352) (16384) (16384) (229376) (999424) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨118,0⟩ ⟨53,-19⟩ 4) (.leaf ⟨0,0⟩ ⟨120,0⟩ ⟨53,-20⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨53,-18⟩ 5) (.leaf ⟨2,15⟩ ⟨127,46⟩ ⟨144,0⟩ 3)) .skip))
private theorem c_23 : checkTwoVarTree true (540672) (868352) (16384) (16384) (229376) (1032192) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY3 t_22 t_23
private theorem c_24 : checkTwoVarTree true (540672) (868352) (16384) (16384) (229376) (1015808) (32768) (32768) t_24 = true := combine_splitY3 (by decide) c_22 c_23
private def t_25 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨12,-5⟩ 2)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨29,-12⟩ 5) (.splitY2 (.leaf ⟨0,0⟩ ⟨98,0⟩ ⟨53,-19⟩ 8) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨89,-32⟩ 4))))
private theorem c_25 : checkTwoVarTree true (573440) (868352) (16384) (16384) (229376) (1015808) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX2 t_24 t_25
private theorem c_26 : checkTwoVarTree true (557056) (868352) (32768) (16384) (229376) (1015808) (32768) (32768) t_26 = true := combine_splitX2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitX3 t_21 t_26
private theorem c_27 : checkTwoVarTree true (557056) (868352) (32768) (16384) (196608) (1015808) (65536) (32768) t_27 = true := combine_splitX3 (by decide) c_21 c_26
private def t_28 : TwoVarTree := .splitY3 t_18 t_27
private theorem c_28 : checkTwoVarTree true (557056) (868352) (32768) (16384) (196608) (983040) (65536) (65536) t_28 = true := combine_splitY3 (by decide) c_18 c_27
private def t_29 : TwoVarTree := (.splitX3 (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨1,-1⟩ 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨1,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))
private theorem c_29 : checkTwoVarTree true (557056) (901120) (32768) (16384) (196608) (950272) (65536) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨7,-3⟩ 2)) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨7,-3⟩ 2)) (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨13,-5⟩ 3) (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨68,0⟩ ⟨45,-16⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨122,-39⟩ 4))) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨12,-5⟩ 2)))
private theorem c_30 : checkTwoVarTree true (557056) (901120) (32768) (16384) (196608) (1015808) (65536) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitY3 t_29 t_30
private theorem c_31 : checkTwoVarTree true (557056) (901120) (32768) (16384) (196608) (983040) (65536) (65536) t_31 = true := combine_splitY3 (by decide) c_29 c_30
private def t_32 : TwoVarTree := .splitY2 t_28 t_31
private theorem c_32 : checkTwoVarTree true (557056) (884736) (32768) (32768) (196608) (983040) (65536) (65536) t_32 = true := combine_splitY2 (by decide) c_28 c_31
private def t_33 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨208,4⟩ ⟨2,-1⟩ 2) (.splitX2 (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨1,-1⟩ 2) .skip)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨14,-7⟩ 3) .skip) .skip) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 2) .skip) .skip))) .skip)
private theorem c_33 : checkTwoVarTree true (622592) (884736) (32768) (32768) (196608) (983040) (65536) (65536) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX2 t_32 t_33
private theorem c_34 : checkTwoVarTree true (589824) (884736) (65536) (32768) (196608) (983040) (65536) (65536) t_34 = true := combine_splitX2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitX3 t_17 t_34
private theorem c_35 : checkTwoVarTree true (589824) (884736) (65536) (32768) (131072) (983040) (131072) (65536) t_35 = true := combine_splitX3 (by decide) c_17 c_34
private def t_36 : TwoVarTree := .splitY3 t_0 t_35
private theorem c_36 : checkTwoVarTree true (589824) (884736) (65536) (32768) (131072) (917504) (131072) (131072) t_36 = true := combine_splitY3 (by decide) c_0 c_35

def s3_tree_367 : TwoVarTree := t_36
theorem s3_cert_367 : checkTwoVarTree true (589824) (884736) (65536) (32768) (131072) (917504) (131072) (131072) s3_tree_367 = true := c_36

end DualSmale
