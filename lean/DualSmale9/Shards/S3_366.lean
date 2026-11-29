import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨2,3⟩ ⟨24,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.leaf ⟨2,3⟩ ⟨44,0⟩ ⟨0,0⟩ 2) (.leaf ⟨9,12⟩ ⟨176,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨2,3⟩ ⟨40,0⟩ ⟨0,0⟩ 2) (.leaf ⟨3,4⟩ ⟨48,0⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨2,3⟩ ⟨32,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨9,13⟩ ⟨200,0⟩ ⟨0,0⟩ 2) (.leaf ⟨2,3⟩ ⟨46,0⟩ ⟨0,0⟩ 2))))
private theorem c_0 : checkTwoVarTree true (557056) (819200) (32768) (32768) (65536) (851968) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 1) (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨3,4⟩ ⟨64,0⟩ ⟨0,0⟩ 2))
private theorem c_1 : checkTwoVarTree true (622592) (819200) (32768) (32768) (65536) (851968) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitX2 t_0 t_1
private theorem c_2 : checkTwoVarTree true (589824) (819200) (65536) (32768) (65536) (851968) (65536) (65536) t_2 = true := combine_splitX2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY3 (.leaf ⟨2,3⟩ ⟨21,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨2,3⟩ ⟨36,0⟩ ⟨0,0⟩ 2) (.leaf ⟨9,12⟩ ⟨136,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨2,3⟩ ⟨33,0⟩ ⟨0,0⟩ 3) (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 2))))
private theorem c_3 : checkTwoVarTree true (557056) (802816) (32768) (16384) (196608) (851968) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY3 (.leaf ⟨2,3⟩ ⟨28,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨2,3⟩ ⟨40,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨2,3⟩ ⟨36,0⟩ ⟨0,0⟩ 2) (.leaf ⟨3,4⟩ ⟨48,0⟩ ⟨0,0⟩ 1))))
private theorem c_4 : checkTwoVarTree true (557056) (835584) (32768) (16384) (196608) (851968) (65536) (65536) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (557056) (819200) (32768) (32768) (196608) (851968) (65536) (65536) t_5 = true := combine_splitY2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨9,12⟩ ⟨80,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨9,12⟩ ⟨112,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨9,12⟩ ⟨160,0⟩ ⟨0,0⟩ 1) (.leaf ⟨9,12⟩ ⟨160,0⟩ ⟨0,0⟩ 2)))
private theorem c_6 : checkTwoVarTree true (622592) (819200) (32768) (32768) (196608) (851968) (65536) (65536) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (589824) (819200) (65536) (32768) (196608) (851968) (65536) (65536) t_7 = true := combine_splitX2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitX3 t_2 t_7
private theorem c_8 : checkTwoVarTree true (589824) (819200) (65536) (32768) (131072) (851968) (131072) (65536) t_8 = true := combine_splitX3 (by decide) c_2 c_7
private def t_9 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨3,4⟩ ⟨100,-6⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨8,7⟩ ⟨200,-44⟩ ⟨0,0⟩ 5) (.leaf ⟨1,7⟩ ⟨112,56⟩ ⟨0,0⟩ 4))) (.leaf ⟨5,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 4)) (.leaf ⟨10,7⟩ ⟨192,-48⟩ ⟨0,0⟩ 5))
private theorem c_9 : checkTwoVarTree true (557056) (802816) (32768) (16384) (32768) (950272) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY3 (.leaf ⟨2,3⟩ ⟨48,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨1,8⟩ ⟨152,64⟩ ⟨2,0⟩ 4) (.leaf ⟨10,7⟩ ⟨200,-48⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨1,10⟩ ⟨148,72⟩ ⟨4,0⟩ 5) (.leaf ⟨1,7⟩ ⟨104,56⟩ ⟨4,0⟩ 3))))
private theorem c_10 : checkTwoVarTree true (540672) (794624) (16384) (8192) (98304) (950272) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY3 (.leaf ⟨9,10⟩ ⟨200,-16⟩ ⟨9,-6⟩ 2) (.splitX3 (.leaf ⟨5,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨3,13⟩ ⟨200,64⟩ ⟨14,-4⟩ 3) (.leaf ⟨4,9⟩ ⟨200,36⟩ ⟨14,-5⟩ 3))))
private theorem c_11 : checkTwoVarTree true (540672) (811008) (16384) (8192) (98304) (950272) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY2 t_10 t_11
private theorem c_12 : checkTwoVarTree true (540672) (802816) (16384) (16384) (98304) (950272) (32768) (32768) t_12 = true := combine_splitY2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := (.splitY2 (.leaf ⟨1,7⟩ ⟨88,48⟩ ⟨0,0⟩ 3) (.leaf ⟨10,7⟩ ⟨176,-48⟩ ⟨0,0⟩ 2))
private theorem c_13 : checkTwoVarTree true (573440) (802816) (16384) (16384) (98304) (950272) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (557056) (802816) (32768) (16384) (98304) (950272) (32768) (32768) t_14 = true := combine_splitX2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitX3 t_9 t_14
private theorem c_15 : checkTwoVarTree true (557056) (802816) (32768) (16384) (65536) (950272) (65536) (32768) t_15 = true := combine_splitX3 (by decide) c_9 c_14
private def t_16 : TwoVarTree := (.splitY2 .skip (.splitX3 (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨64,1⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.leaf ⟨5,4⟩ ⟨176,-32⟩ ⟨0,0⟩ 4))))
private theorem c_16 : checkTwoVarTree true (540672) (802816) (16384) (16384) (32768) (999424) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨2,2⟩ ⟨57,-5⟩ ⟨0,0⟩ 5) (.leaf ⟨6,3⟩ ⟨192,-68⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨6,3⟩ ⟨138,-68⟩ ⟨0,0⟩ 5) (.leaf ⟨6,3⟩ ⟨192,-68⟩ ⟨0,0⟩ 3))) (.splitX3 (.leaf ⟨6,3⟩ ⟨192,-68⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨4,8⟩ ⟨212,48⟩ ⟨7,-5⟩ 3) (.leaf ⟨2,4⟩ ⟨200,32⟩ ⟨7,-4⟩ 3))))
private theorem c_17 : checkTwoVarTree true (573440) (802816) (16384) (16384) (32768) (999424) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX2 t_16 t_17
private theorem c_18 : checkTwoVarTree true (557056) (802816) (32768) (16384) (32768) (999424) (32768) (16384) t_18 = true := combine_splitX2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .skip
private theorem c_19 : checkTwoVarTree true (557056) (802816) (32768) (16384) (32768) (1032192) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY3 t_18 t_19
private theorem c_20 : checkTwoVarTree true (557056) (802816) (32768) (16384) (32768) (1015808) (32768) (32768) t_20 = true := combine_splitY3 (by decide) c_18 c_19
private def t_21 : TwoVarTree := (.splitY2 .skip (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨4,8⟩ ⟨204,40⟩ ⟨4,-1⟩ 3))) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)))))
private theorem c_21 : checkTwoVarTree true (540672) (802816) (16384) (16384) (98304) (999424) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨6,3⟩ ⟨152,-56⟩ ⟨0,0⟩ 8) (.leaf ⟨4,10⟩ ⟨184,36⟩ ⟨7,-5⟩ 4)) (.splitX2 .skip (.splitY2 (.leaf ⟨1,7⟩ ⟨104,58⟩ ⟨2,0⟩ 3) (.leaf ⟨6,10⟩ ⟨204,4⟩ ⟨8,-5⟩ 3)))) (.splitX3 (.splitX2 (.leaf ⟨4,8⟩ ⟨200,40⟩ ⟨8,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨192,0⟩ ⟨7,-5⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨204,-36⟩ ⟨4,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨200,-32⟩ ⟨6,-5⟩ 3))))
private theorem c_22 : checkTwoVarTree true (573440) (802816) (16384) (16384) (98304) (999424) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (557056) (802816) (32768) (16384) (98304) (999424) (32768) (16384) t_23 = true := combine_splitX2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .skip
private theorem c_24 : checkTwoVarTree true (557056) (802816) (32768) (16384) (98304) (1032192) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY3 t_23 t_24
private theorem c_25 : checkTwoVarTree true (557056) (802816) (32768) (16384) (98304) (1015808) (32768) (32768) t_25 = true := combine_splitY3 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitX3 t_20 t_25
private theorem c_26 : checkTwoVarTree true (557056) (802816) (32768) (16384) (65536) (1015808) (65536) (32768) t_26 = true := combine_splitX3 (by decide) c_20 c_25
private def t_27 : TwoVarTree := .splitY3 t_15 t_26
private theorem c_27 : checkTwoVarTree true (557056) (802816) (32768) (16384) (65536) (983040) (65536) (65536) t_27 = true := combine_splitY3 (by decide) c_15 c_26
private def t_28 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨5,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 3) (.leaf ⟨4,3⟩ ⟨200,-68⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 (.leaf ⟨3,9⟩ ⟨208,64⟩ ⟨6,-1⟩ 4) (.leaf ⟨1,15⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨200,4⟩ ⟨5,-3⟩ 3)))
private theorem c_28 : checkTwoVarTree true (557056) (835584) (32768) (16384) (65536) (950272) (65536) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨2,10⟩ ⟨194,68⟩ ⟨7,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨4,8⟩ ⟨204,46⟩ ⟨2,-1⟩ 3) (.leaf ⟨4,8⟩ ⟨200,24⟩ ⟨7,-5⟩ 3))) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨204,36⟩ ⟨7,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨216,14⟩ ⟨8,-5⟩ 4)) (.splitX3 (.splitX2 .skip (.leaf ⟨2,8⟩ ⟨188,66⟩ ⟨7,-5⟩ 4)) (.splitX2 .skip (.leaf ⟨2,8⟩ ⟨212,46⟩ ⟨7,-5⟩ 4)))))
private theorem c_29 : checkTwoVarTree true (540672) (835584) (16384) (16384) (32768) (1015808) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨200,24⟩ ⟨7,-6⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨7,-6⟩ 4)) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitX2 .skip (.leaf ⟨4,8⟩ ⟨200,32⟩ ⟨7,-5⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨184,-40⟩ ⟨7,-6⟩ 4) (.splitX3 (.leaf ⟨4,6⟩ ⟨200,32⟩ ⟨7,-5⟩ 6) (.splitX2 (.leaf ⟨2,4⟩ ⟨208,24⟩ ⟨7,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨7,-5⟩ 3)))))
private theorem c_30 : checkTwoVarTree true (573440) (835584) (16384) (16384) (32768) (1015808) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitX2 t_29 t_30
private theorem c_31 : checkTwoVarTree true (557056) (835584) (32768) (16384) (32768) (1015808) (32768) (32768) t_31 = true := combine_splitX2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨4,8⟩ ⟨204,28⟩ ⟨4,-1⟩ 3) (.leaf ⟨4,8⟩ ⟨200,28⟩ ⟨8,-3⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨104,-18⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨50,-13⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨204,-44⟩ ⟨6,-5⟩ 3))) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨192,-16⟩ ⟨8,-5⟩ 6) (.leaf ⟨0,0⟩ ⟨200,-32⟩ ⟨7,-5⟩ 4)) (.splitX3 (.splitX2 .skip (.leaf ⟨4,8⟩ ⟨208,28⟩ ⟨8,-5⟩ 4)) .skip)))
private theorem c_32 : checkTwoVarTree true (540672) (835584) (16384) (16384) (98304) (1015808) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨184,-16⟩ ⟨8,-5⟩ 5) (.leaf ⟨0,0⟩ ⟨192,-32⟩ ⟨6,-5⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨204,8⟩ ⟨7,-5⟩ 4)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨184,-16⟩ ⟨8,-5⟩ 5))))
private theorem c_33 : checkTwoVarTree true (573440) (827392) (16384) (8192) (98304) (1015808) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨164,-76⟩ ⟨6,-9⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨204,8⟩ ⟨8,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨184,-16⟩ ⟨8,-5⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨192,-36⟩ ⟨8,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨176,12⟩ ⟨13,-7⟩ 3))))
private theorem c_34 : checkTwoVarTree true (573440) (843776) (16384) (8192) (98304) (1015808) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitY2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (573440) (835584) (16384) (16384) (98304) (1015808) (32768) (32768) t_35 = true := combine_splitY2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitX2 t_32 t_35
private theorem c_36 : checkTwoVarTree true (557056) (835584) (32768) (16384) (98304) (1015808) (32768) (32768) t_36 = true := combine_splitX2 (by decide) c_32 c_35
private def t_37 : TwoVarTree := .splitX3 t_31 t_36
private theorem c_37 : checkTwoVarTree true (557056) (835584) (32768) (16384) (65536) (1015808) (65536) (32768) t_37 = true := combine_splitX3 (by decide) c_31 c_36
private def t_38 : TwoVarTree := .splitY3 t_28 t_37
private theorem c_38 : checkTwoVarTree true (557056) (835584) (32768) (16384) (65536) (983040) (65536) (65536) t_38 = true := combine_splitY3 (by decide) c_28 c_37
private def t_39 : TwoVarTree := .splitY2 t_27 t_38
private theorem c_39 : checkTwoVarTree true (557056) (819200) (32768) (32768) (65536) (983040) (65536) (65536) t_39 = true := combine_splitY2 (by decide) c_27 c_38
private def t_40 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨6,3⟩ ⟨192,-68⟩ ⟨0,0⟩ 2) (.leaf ⟨11,7⟩ ⟨184,-48⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨6,3⟩ ⟨192,-68⟩ ⟨0,0⟩ 2) (.leaf ⟨11,7⟩ ⟨184,-48⟩ ⟨0,0⟩ 2)))
private theorem c_40 : checkTwoVarTree true (622592) (802816) (32768) (16384) (65536) (950272) (65536) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨7,7⟩ ⟨200,-24⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨146,-4⟩ ⟨3,-5⟩ 5)) .skip)) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨152,-4⟩ ⟨3,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨144,-16⟩ ⟨3,-3⟩ 3)) (.splitX2 (.leaf ⟨4,8⟩ ⟨200,32⟩ ⟨7,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨200,12⟩ ⟨7,-6⟩ 3)))))
private theorem c_41 : checkTwoVarTree true (606208) (802816) (16384) (16384) (32768) (1015808) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨7,7⟩ ⟨200,-24⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨124,-20⟩ ⟨3,-3⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,-28⟩ ⟨3,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨128,-52⟩ ⟨3,-5⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨112,-20⟩ ⟨3,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨96,-16⟩ ⟨3,-3⟩ 3))))
private theorem c_42 : checkTwoVarTree true (638976) (802816) (16384) (16384) (32768) (1015808) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX2 t_41 t_42
private theorem c_43 : checkTwoVarTree true (622592) (802816) (32768) (16384) (32768) (1015808) (32768) (32768) t_43 = true := combine_splitX2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨184,-16⟩ ⟨7,-6⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨214,12⟩ ⟨8,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨192,-40⟩ ⟨5,-5⟩ 3))) .skip)
private theorem c_44 : checkTwoVarTree true (606208) (794624) (16384) (8192) (98304) (1015808) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨184,-24⟩ ⟨7,-6⟩ 3) (.leaf ⟨0,0⟩ ⟨192,-28⟩ ⟨6,-5⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨204,28⟩ ⟨7,-5⟩ 6) (.leaf ⟨0,0⟩ ⟨192,-8⟩ ⟨7,-5⟩ 3)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨184,-36⟩ ⟨7,-7⟩ 3))))
private theorem c_45 : checkTwoVarTree true (606208) (811008) (16384) (8192) (98304) (1015808) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY2 t_44 t_45
private theorem c_46 : checkTwoVarTree true (606208) (802816) (16384) (16384) (98304) (1015808) (32768) (32768) t_46 = true := combine_splitY2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨184,-32⟩ ⟨7,-6⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,8⟩ ⟨7,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨184,-24⟩ ⟨7,-6⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨188,-48⟩ ⟨7,-9⟩ 4) (.leaf ⟨0,0⟩ ⟨144,-8⟩ ⟨7,-5⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨176,-32⟩ ⟨7,-6⟩ 4) (.leaf ⟨0,0⟩ ⟨152,-64⟩ ⟨7,-9⟩ 4))))
private theorem c_47 : checkTwoVarTree true (638976) (802816) (16384) (16384) (98304) (1015808) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitX2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (622592) (802816) (32768) (16384) (98304) (1015808) (32768) (32768) t_48 = true := combine_splitX2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitX3 t_43 t_48
private theorem c_49 : checkTwoVarTree true (622592) (802816) (32768) (16384) (65536) (1015808) (65536) (32768) t_49 = true := combine_splitX3 (by decide) c_43 c_48
private def t_50 : TwoVarTree := .splitY3 t_40 t_49
private theorem c_50 : checkTwoVarTree true (622592) (802816) (32768) (16384) (65536) (983040) (65536) (65536) t_50 = true := combine_splitY3 (by decide) c_40 c_49
private def t_51 : TwoVarTree := (.splitX3 (.leaf ⟨4,3⟩ ⟨192,-68⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨204,0⟩ ⟨7,-4⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)))
private theorem c_51 : checkTwoVarTree true (622592) (835584) (32768) (16384) (65536) (950272) (65536) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨116,-16⟩ ⟨3,-3⟩ 5) (.leaf ⟨0,0⟩ ⟨192,-8⟩ ⟨7,-6⟩ 6))) (.leaf ⟨0,0⟩ ⟨192,0⟩ ⟨5,-4⟩ 7)) (.splitY2 (.leaf ⟨0,0⟩ ⟨120,-32⟩ ⟨3,-3⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)))
private theorem c_52 : checkTwoVarTree true (622592) (835584) (32768) (16384) (32768) (1015808) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨168,-76⟩ ⟨8,-11⟩ 6) (.splitX3 (.leaf ⟨0,0⟩ ⟨184,-24⟩ ⟨7,-5⟩ 5) (.splitX2 (.leaf ⟨0,0⟩ ⟨184,-72⟩ ⟨8,-9⟩ 3) (.leaf ⟨0,0⟩ ⟨160,-72⟩ ⟨8,-11⟩ 3)))) (.leaf ⟨0,0⟩ ⟨192,-44⟩ ⟨6,-5⟩ 5)) (.splitY2 (.leaf ⟨0,0⟩ ⟨184,-40⟩ ⟨7,-6⟩ 6) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))))
private theorem c_53 : checkTwoVarTree true (622592) (835584) (32768) (16384) (98304) (1015808) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitX3 t_52 t_53
private theorem c_54 : checkTwoVarTree true (622592) (835584) (32768) (16384) (65536) (1015808) (65536) (32768) t_54 = true := combine_splitX3 (by decide) c_52 c_53
private def t_55 : TwoVarTree := .splitY3 t_51 t_54
private theorem c_55 : checkTwoVarTree true (622592) (835584) (32768) (16384) (65536) (983040) (65536) (65536) t_55 = true := combine_splitY3 (by decide) c_51 c_54
private def t_56 : TwoVarTree := .splitY2 t_50 t_55
private theorem c_56 : checkTwoVarTree true (622592) (819200) (32768) (32768) (65536) (983040) (65536) (65536) t_56 = true := combine_splitY2 (by decide) c_50 c_55
private def t_57 : TwoVarTree := .splitX2 t_39 t_56
private theorem c_57 : checkTwoVarTree true (589824) (819200) (65536) (32768) (65536) (983040) (65536) (65536) t_57 = true := combine_splitX2 (by decide) c_39 c_56
private def t_58 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨8,12⟩ ⟨160,0⟩ ⟨14,-7⟩ 3) (.leaf ⟨4,6⟩ ⟨80,0⟩ ⟨7,-3⟩ 3)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨5,11⟩ ⟨184,32⟩ ⟨0,0⟩ 3) (.leaf ⟨5,14⟩ ⟨214,60⟩ ⟨10,-2⟩ 3)) (.leaf ⟨3,14⟩ ⟨182,64⟩ ⟨14,-2⟩ 6)) (.splitX2 (.splitY2 .skip (.leaf ⟨3,6⟩ ⟨100,8⟩ ⟨7,-3⟩ 7)) (.splitY2 (.leaf ⟨5,14⟩ ⟨184,52⟩ ⟨14,-2⟩ 4) (.leaf ⟨3,6⟩ ⟨88,8⟩ ⟨7,-3⟩ 3)))))
private theorem c_58 : checkTwoVarTree true (540672) (794624) (16384) (8192) (163840) (950272) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨120,0⟩ ⟨7,-3⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨3,6⟩ ⟨104,8⟩ ⟨7,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨3,6⟩ ⟨96,8⟩ ⟨9,-3⟩ 5) (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨7,-3⟩ 5))))
private theorem c_59 : checkTwoVarTree true (540672) (811008) (16384) (8192) (163840) (950272) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitY2 t_58 t_59
private theorem c_60 : checkTwoVarTree true (540672) (802816) (16384) (16384) (163840) (950272) (32768) (32768) t_60 = true := combine_splitY2 (by decide) c_58 c_59
private def t_61 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨184,0⟩ ⟨14,-7⟩ 6) (.splitX3 (.splitX2 (.leaf ⟨1,3⟩ ⟨112,20⟩ ⟨7,-3⟩ 3) (.leaf ⟨5,9⟩ ⟨140,20⟩ ⟨11,-4⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨7,13⟩ ⟨176,16⟩ ⟨18,-7⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨14,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨7,-3⟩ 3))))
private theorem c_61 : checkTwoVarTree true (573440) (802816) (16384) (16384) (163840) (950272) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitX2 t_60 t_61
private theorem c_62 : checkTwoVarTree true (557056) (802816) (32768) (16384) (163840) (950272) (32768) (32768) t_62 = true := combine_splitX2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨2,3⟩ ⟨32,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨2,3⟩ ⟨32,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 3))) (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨3,6⟩ ⟨72,8⟩ ⟨11,-3⟩ 3) .skip) (.leaf ⟨3,6⟩ ⟨82,8⟩ ⟨9,-3⟩ 4))) .skip))
private theorem c_63 : checkTwoVarTree true (540672) (794624) (16384) (8192) (229376) (950272) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitX3 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨12,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨15,-5⟩ 3))
private theorem c_64 : checkTwoVarTree true (540672) (811008) (16384) (8192) (229376) (933888) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨104,0⟩ ⟨14,-5⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨14,-5⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 7) (.leaf ⟨0,0⟩ ⟨56,0⟩ ⟨7,-3⟩ 3))) (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨12,0⟩ ⟨3,-1⟩ 3) .skip)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨30,-11⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 3))))
private theorem c_65 : checkTwoVarTree true (540672) (811008) (16384) (8192) (229376) (966656) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitY3 t_64 t_65
private theorem c_66 : checkTwoVarTree true (540672) (811008) (16384) (8192) (229376) (950272) (32768) (32768) t_66 = true := combine_splitY3 (by decide) c_64 c_65
private def t_67 : TwoVarTree := .splitY2 t_63 t_66
private theorem c_67 : checkTwoVarTree true (540672) (802816) (16384) (16384) (229376) (950272) (32768) (32768) t_67 = true := combine_splitY2 (by decide) c_63 c_66
private def t_68 : TwoVarTree := (.splitY3 (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨3,6⟩ ⟨78,8⟩ ⟨9,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨72,0⟩ ⟨7,-3⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨88,0⟩ ⟨14,-5⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 6)) (.splitY2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 5) (.leaf ⟨0,0⟩ ⟨44,0⟩ ⟨7,-3⟩ 5)))))
private theorem c_68 : checkTwoVarTree true (573440) (794624) (16384) (8192) (229376) (950272) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨7,-3⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))
private theorem c_69 : checkTwoVarTree true (573440) (811008) (16384) (8192) (229376) (950272) (32768) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitY2 t_68 t_69
private theorem c_70 : checkTwoVarTree true (573440) (802816) (16384) (16384) (229376) (950272) (32768) (32768) t_70 = true := combine_splitY2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := .splitX2 t_67 t_70
private theorem c_71 : checkTwoVarTree true (557056) (802816) (32768) (16384) (229376) (950272) (32768) (32768) t_71 = true := combine_splitX2 (by decide) c_67 c_70
private def t_72 : TwoVarTree := .splitX3 t_62 t_71
private theorem c_72 : checkTwoVarTree true (557056) (802816) (32768) (16384) (196608) (950272) (65536) (32768) t_72 = true := combine_splitX3 (by decide) c_62 c_71
private def t_73 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨8,10⟩ ⟨200,-4⟩ ⟨8,-5⟩ 3))) .skip) .skip) (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨52,-11⟩ ⟨1,-1⟩ 4) (.leaf ⟨4,12⟩ ⟨200,48⟩ ⟨14,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨200,24⟩ ⟨13,-7⟩ 7)) (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨112,8⟩ ⟨7,-3⟩ 6)) (.splitY2 (.leaf ⟨0,0⟩ ⟨176,-48⟩ ⟨9,-8⟩ 4) (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨7,-3⟩ 3)))) .skip)))
private theorem c_73 : checkTwoVarTree true (557056) (802816) (32768) (16384) (163840) (1015808) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨56,0⟩ ⟨7,-3⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨72,0⟩ ⟨7,-3⟩ 5))) (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨34,0⟩ ⟨7,-3⟩ 3) .skip)))) .skip)))
private theorem c_74 : checkTwoVarTree true (557056) (802816) (32768) (16384) (229376) (1015808) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitX3 t_73 t_74
private theorem c_75 : checkTwoVarTree true (557056) (802816) (32768) (16384) (196608) (1015808) (65536) (32768) t_75 = true := combine_splitX3 (by decide) c_73 c_74
private def t_76 : TwoVarTree := .splitY3 t_72 t_75
private theorem c_76 : checkTwoVarTree true (557056) (802816) (32768) (16384) (196608) (983040) (65536) (65536) t_76 = true := combine_splitY3 (by decide) c_72 c_75
private def t_77 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨5,-3⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)))) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨7,-3⟩ 5)) (.splitY2 (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨5,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨5,-3⟩ 2)))
private theorem c_77 : checkTwoVarTree true (557056) (835584) (32768) (16384) (163840) (950272) (32768) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨12,-5⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨56,0⟩ ⟨15,-5⟩ 5)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨30,-11⟩ 7))))
private theorem c_78 : checkTwoVarTree true (540672) (827392) (16384) (8192) (229376) (950272) (32768) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨7,-3⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨160,0⟩ ⟨14,-5⟩ 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-5⟩ 3)))
private theorem c_79 : checkTwoVarTree true (540672) (843776) (16384) (8192) (229376) (950272) (32768) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitY2 t_78 t_79
private theorem c_80 : checkTwoVarTree true (540672) (835584) (16384) (16384) (229376) (950272) (32768) (32768) t_80 = true := combine_splitY2 (by decide) c_78 c_79
private def t_81 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨6,-3⟩ 2))
private theorem c_81 : checkTwoVarTree true (573440) (835584) (16384) (16384) (229376) (950272) (32768) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX2 t_80 t_81
private theorem c_82 : checkTwoVarTree true (557056) (835584) (32768) (16384) (229376) (950272) (32768) (32768) t_82 = true := combine_splitX2 (by decide) c_80 c_81
private def t_83 : TwoVarTree := .splitX3 t_77 t_82
private theorem c_83 : checkTwoVarTree true (557056) (835584) (32768) (16384) (196608) (950272) (65536) (32768) t_83 = true := combine_splitX3 (by decide) c_77 c_82
private def t_84 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨2,6⟩ ⟨136,52⟩ ⟨7,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨200,-36⟩ ⟨5,-4⟩ 3)) (.splitX2 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨7,-3⟩ 3)))) .skip)
private theorem c_84 : checkTwoVarTree true (540672) (827392) (16384) (8192) (163840) (1015808) (32768) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨7,-3⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨7,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨72,0⟩ ⟨7,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 4))) .skip)
private theorem c_85 : checkTwoVarTree true (540672) (843776) (16384) (8192) (163840) (1015808) (32768) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitY2 t_84 t_85
private theorem c_86 : checkTwoVarTree true (540672) (835584) (16384) (16384) (163840) (1015808) (32768) (32768) t_86 = true := combine_splitY2 (by decide) c_84 c_85
private def t_87 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,8⟩ ⟨14,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 4))) .skip)
private theorem c_87 : checkTwoVarTree true (573440) (827392) (16384) (8192) (163840) (1015808) (32768) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨14,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨144,14⟩ ⟨13,-6⟩ 4) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨14,-7⟩ 3)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨48,0⟩ ⟨7,-3⟩ 3))))
private theorem c_88 : checkTwoVarTree true (573440) (843776) (16384) (8192) (163840) (1015808) (32768) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitY2 t_87 t_88
private theorem c_89 : checkTwoVarTree true (573440) (835584) (16384) (16384) (163840) (1015808) (32768) (32768) t_89 = true := combine_splitY2 (by decide) c_87 c_88
private def t_90 : TwoVarTree := .splitX2 t_86 t_89
private theorem c_90 : checkTwoVarTree true (557056) (835584) (32768) (16384) (163840) (1015808) (32768) (32768) t_90 = true := combine_splitX2 (by decide) c_86 c_89
private def t_91 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))) .skip) .skip) (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨104,0⟩ ⟨14,-5⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 4)) (.splitX2 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨15,-5⟩ 4)))) .skip))
private theorem c_91 : checkTwoVarTree true (540672) (835584) (16384) (16384) (229376) (1015808) (32768) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨52,0⟩ ⟨7,-3⟩ 4)) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 4)) (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 4))) .skip)
private theorem c_92 : checkTwoVarTree true (573440) (827392) (16384) (8192) (229376) (1015808) (32768) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨30,-11⟩ 5))) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨29,-12⟩ 4)) .skip))
private theorem c_93 : checkTwoVarTree true (573440) (843776) (16384) (8192) (229376) (1015808) (32768) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitY2 t_92 t_93
private theorem c_94 : checkTwoVarTree true (573440) (835584) (16384) (16384) (229376) (1015808) (32768) (32768) t_94 = true := combine_splitY2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .splitX2 t_91 t_94
private theorem c_95 : checkTwoVarTree true (557056) (835584) (32768) (16384) (229376) (1015808) (32768) (32768) t_95 = true := combine_splitX2 (by decide) c_91 c_94
private def t_96 : TwoVarTree := .splitX3 t_90 t_95
private theorem c_96 : checkTwoVarTree true (557056) (835584) (32768) (16384) (196608) (1015808) (65536) (32768) t_96 = true := combine_splitX3 (by decide) c_90 c_95
private def t_97 : TwoVarTree := .splitY3 t_83 t_96
private theorem c_97 : checkTwoVarTree true (557056) (835584) (32768) (16384) (196608) (983040) (65536) (65536) t_97 = true := combine_splitY3 (by decide) c_83 c_96
private def t_98 : TwoVarTree := .splitY2 t_76 t_97
private theorem c_98 : checkTwoVarTree true (557056) (819200) (32768) (32768) (196608) (983040) (65536) (65536) t_98 = true := combine_splitY2 (by decide) c_76 c_97
private def t_99 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨9,10⟩ ⟨144,-16⟩ ⟨0,0⟩ 1) (.leaf ⟨7,12⟩ ⟨160,16⟩ ⟨12,-5⟩ 4)) (.leaf ⟨0,0⟩ ⟨200,4⟩ ⟨6,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨200,4⟩ ⟨5,-3⟩ 3))
private theorem c_99 : checkTwoVarTree true (622592) (802816) (32768) (16384) (163840) (950272) (32768) (32768) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨9,12⟩ ⟨144,0⟩ ⟨10,-5⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨7,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 6))) (.splitY3 (.leaf ⟨11,14⟩ ⟨176,-4⟩ ⟨8,-4⟩ 2) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 3))) (.splitY2 (.leaf ⟨3,15⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨5,-3⟩ 2)))
private theorem c_100 : checkTwoVarTree true (622592) (802816) (32768) (16384) (229376) (950272) (32768) (32768) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitX3 t_99 t_100
private theorem c_101 : checkTwoVarTree true (622592) (802816) (32768) (16384) (196608) (950272) (65536) (32768) t_101 = true := combine_splitX3 (by decide) c_99 c_100
private def t_102 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨192,-8⟩ ⟨8,-5⟩ 7) (.leaf ⟨0,0⟩ ⟨160,-16⟩ ⟨8,-5⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨192,-24⟩ ⟨8,-5⟩ 5) (.leaf ⟨0,0⟩ ⟨192,20⟩ ⟨13,-7⟩ 4)) (.leaf ⟨0,0⟩ ⟨176,8⟩ ⟨13,-7⟩ 6))) .skip)
private theorem c_102 : checkTwoVarTree true (606208) (794624) (16384) (8192) (163840) (1015808) (32768) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨160,-80⟩ ⟨8,-11⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨0,0⟩ ⟨144,16⟩ ⟨14,-7⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨160,16⟩ ⟨13,-7⟩ 4)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨13,-7⟩ 5))))
private theorem c_103 : checkTwoVarTree true (606208) (811008) (16384) (8192) (163840) (1015808) (32768) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitY2 t_102 t_103
private theorem c_104 : checkTwoVarTree true (606208) (802816) (16384) (16384) (163840) (1015808) (32768) (32768) t_104 = true := combine_splitY2 (by decide) c_102 c_103
private def t_105 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨152,-60⟩ ⟨8,-9⟩ 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨160,8⟩ ⟨14,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨152,-24⟩ ⟨7,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨160,14⟩ ⟨13,-8⟩ 3)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨13,-7⟩ 3))))
private theorem c_105 : checkTwoVarTree true (638976) (794624) (16384) (8192) (163840) (1015808) (32768) (32768) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨13,-7⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨144,8⟩ ⟨13,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨13,-8⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨13,-7⟩ 4)))
private theorem c_106 : checkTwoVarTree true (638976) (811008) (16384) (8192) (163840) (1015808) (32768) (32768) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitY2 t_105 t_106
private theorem c_107 : checkTwoVarTree true (638976) (802816) (16384) (16384) (163840) (1015808) (32768) (32768) t_107 = true := combine_splitY2 (by decide) c_105 c_106
private def t_108 : TwoVarTree := .splitX2 t_104 t_107
private theorem c_108 : checkTwoVarTree true (622592) (802816) (32768) (16384) (163840) (1015808) (32768) (32768) t_108 = true := combine_splitX2 (by decide) c_104 c_107
private def t_109 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨7,-3⟩ 8)) (.splitY2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨14,-7⟩ 5) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨14,-7⟩ 4))) (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨48,0⟩ ⟨7,-3⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 5)))) .skip)
private theorem c_109 : checkTwoVarTree true (606208) (794624) (16384) (8192) (229376) (1015808) (32768) (32768) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 6) (.leaf ⟨0,0⟩ ⟨44,0⟩ ⟨7,-3⟩ 7)) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 3))) .skip)
private theorem c_110 : checkTwoVarTree true (606208) (811008) (16384) (8192) (229376) (1015808) (32768) (32768) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := .splitY2 t_109 t_110
private theorem c_111 : checkTwoVarTree true (606208) (802816) (16384) (16384) (229376) (1015808) (32768) (32768) t_111 = true := combine_splitY2 (by decide) c_109 c_110
private def t_112 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨14,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-7⟩ 3))) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨92,0⟩ ⟨13,-7⟩ 4)) .skip))
private theorem c_112 : checkTwoVarTree true (638976) (794624) (16384) (8192) (229376) (1015808) (32768) (32768) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨14,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨13,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨28,-13⟩ 6)))
private theorem c_113 : checkTwoVarTree true (638976) (811008) (16384) (8192) (229376) (1015808) (32768) (32768) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := .splitY2 t_112 t_113
private theorem c_114 : checkTwoVarTree true (638976) (802816) (16384) (16384) (229376) (1015808) (32768) (32768) t_114 = true := combine_splitY2 (by decide) c_112 c_113
private def t_115 : TwoVarTree := .splitX2 t_111 t_114
private theorem c_115 : checkTwoVarTree true (622592) (802816) (32768) (16384) (229376) (1015808) (32768) (32768) t_115 = true := combine_splitX2 (by decide) c_111 c_114
private def t_116 : TwoVarTree := .splitX3 t_108 t_115
private theorem c_116 : checkTwoVarTree true (622592) (802816) (32768) (16384) (196608) (1015808) (65536) (32768) t_116 = true := combine_splitX3 (by decide) c_108 c_115
private def t_117 : TwoVarTree := .splitY3 t_101 t_116
private theorem c_117 : checkTwoVarTree true (622592) (802816) (32768) (16384) (196608) (983040) (65536) (65536) t_117 = true := combine_splitY3 (by decide) c_101 c_116
private def t_118 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,4⟩ ⟨6,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨5,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨3,-1⟩ 2)) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨5,-3⟩ 2)))
private theorem c_118 : checkTwoVarTree true (622592) (835584) (32768) (16384) (196608) (950272) (65536) (32768) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-7⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨152,0⟩ ⟨13,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨13,-7⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨13,-7⟩ 6))) (.splitY3 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨14,-7⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨88,0⟩ ⟨14,-7⟩ 4))))
private theorem c_119 : checkTwoVarTree true (606208) (835584) (16384) (16384) (163840) (1015808) (32768) (32768) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨13,-7⟩ 5)) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨12,-7⟩ 3))
private theorem c_120 : checkTwoVarTree true (638976) (835584) (16384) (16384) (163840) (1015808) (32768) (32768) t_120 = true := by decide +kernel
private def t_121 : TwoVarTree := .splitX2 t_119 t_120
private theorem c_121 : checkTwoVarTree true (622592) (835584) (32768) (16384) (163840) (1015808) (32768) (32768) t_121 = true := combine_splitX2 (by decide) c_119 c_120
private def t_122 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 2)) (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨120,0⟩ ⟨29,-13⟩ 5)) (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨29,-12⟩ 6) (.leaf ⟨0,0⟩ ⟨128,2⟩ ⟨52,-21⟩ 6))))
private theorem c_122 : checkTwoVarTree true (606208) (835584) (16384) (16384) (229376) (1015808) (32768) (32768) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨29,-14⟩ 4) (.leaf ⟨0,0⟩ ⟨88,0⟩ ⟨29,-13⟩ 5))) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 2))
private theorem c_123 : checkTwoVarTree true (638976) (835584) (16384) (16384) (229376) (1015808) (32768) (32768) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := .splitX2 t_122 t_123
private theorem c_124 : checkTwoVarTree true (622592) (835584) (32768) (16384) (229376) (1015808) (32768) (32768) t_124 = true := combine_splitX2 (by decide) c_122 c_123
private def t_125 : TwoVarTree := .splitX3 t_121 t_124
private theorem c_125 : checkTwoVarTree true (622592) (835584) (32768) (16384) (196608) (1015808) (65536) (32768) t_125 = true := combine_splitX3 (by decide) c_121 c_124
private def t_126 : TwoVarTree := .splitY3 t_118 t_125
private theorem c_126 : checkTwoVarTree true (622592) (835584) (32768) (16384) (196608) (983040) (65536) (65536) t_126 = true := combine_splitY3 (by decide) c_118 c_125
private def t_127 : TwoVarTree := .splitY2 t_117 t_126
private theorem c_127 : checkTwoVarTree true (622592) (819200) (32768) (32768) (196608) (983040) (65536) (65536) t_127 = true := combine_splitY2 (by decide) c_117 c_126
private def t_128 : TwoVarTree := .splitX2 t_98 t_127
private theorem c_128 : checkTwoVarTree true (589824) (819200) (65536) (32768) (196608) (983040) (65536) (65536) t_128 = true := combine_splitX2 (by decide) c_98 c_127
private def t_129 : TwoVarTree := .splitX3 t_57 t_128
private theorem c_129 : checkTwoVarTree true (589824) (819200) (65536) (32768) (131072) (983040) (131072) (65536) t_129 = true := combine_splitX3 (by decide) c_57 c_128
private def t_130 : TwoVarTree := .splitY3 t_8 t_129
private theorem c_130 : checkTwoVarTree true (589824) (819200) (65536) (32768) (131072) (917504) (131072) (131072) t_130 = true := combine_splitY3 (by decide) c_8 c_129

def s3_tree_366 : TwoVarTree := t_130
theorem s3_cert_366 : checkTwoVarTree true (589824) (819200) (65536) (32768) (131072) (917504) (131072) (131072) s3_tree_366 = true := c_130

end DualSmale
