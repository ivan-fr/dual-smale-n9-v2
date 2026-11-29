import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.leaf ⟨176,0⟩ ⟨11,-8⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨176,0⟩ ⟨12,-9⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 2) .skip) .skip)))
private theorem c_0 : checkTwoVarTree true (851968) (589824) (65536) (65536) (819200) (540672) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨13,-9⟩ 8) (.leaf ⟨128,0⟩ ⟨13,-8⟩ ⟨0,0⟩ 3))
private theorem c_1 : checkTwoVarTree true (851968) (557056) (65536) (32768) (819200) (573440) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨176,-16⟩ ⟨9,-9⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨5,-4⟩ 5) (.splitY2 (.splitX2 (.leaf ⟨64,-4⟩ ⟨0,0⟩ ⟨5,-4⟩ 5) (.leaf ⟨112,0⟩ ⟨5,-4⟩ ⟨0,0⟩ 4)) (.leaf ⟨101,79⟩ ⟨44,0⟩ ⟨0,0⟩ 2)))) (.splitX3 (.splitY2 (.leaf ⟨13,9⟩ ⟨176,0⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 2) .skip) .skip) (.splitY2 (.splitX2 (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 2) .skip) .skip))))
private theorem c_2 : checkTwoVarTree true (851968) (622592) (65536) (32768) (819200) (573440) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (851968) (589824) (65536) (65536) (819200) (573440) (32768) (16384) t_3 = true := combine_splitY2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitY3 t_0 t_3
private theorem c_4 : checkTwoVarTree true (851968) (589824) (65536) (65536) (819200) (557056) (32768) (32768) t_4 = true := combine_splitY3 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitX2 (.leaf ⟨160,0⟩ ⟨0,0⟩ ⟨13,-8⟩ 6) (.splitX3 (.leaf ⟨128,0⟩ ⟨13,-8⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨13,-8⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨56,0⟩ ⟨0,0⟩ ⟨109,-67⟩ 5) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) .skip)) (.splitX2 (.splitX3 (.leafQ3 3) .skip) (.splitX3 (.leaf ⟨13,8⟩ ⟨176,0⟩ ⟨0,0⟩ 3) .skip))))))
private theorem c_5 : checkTwoVarTree true (851968) (557056) (65536) (32768) (884736) (540672) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY3 (.leaf ⟨176,0⟩ ⟨12,-9⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨13,-8⟩ 2) (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) (.splitX3 (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leafQ3 6)))))
private theorem c_6 : checkTwoVarTree true (819200) (622592) (32768) (32768) (868352) (540672) (16384) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨13,-8⟩ 2) (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨109,-67⟩ 3) (.splitX2 (.leaf ⟨13,8⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.splitX3 (.leafQ3 3) .skip))))
private theorem c_7 : checkTwoVarTree true (819200) (622592) (32768) (32768) (901120) (540672) (16384) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX3 t_6 t_7
private theorem c_8 : checkTwoVarTree true (819200) (622592) (32768) (32768) (884736) (540672) (32768) (16384) t_8 = true := combine_splitX3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 3) .skip) .skip) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leafQ3 5) (.leafQ3 3))) .skip) .skip)) (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3)) .skip) .skip) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 4) .skip) .skip) .skip)))
private theorem c_9 : checkTwoVarTree true (884736) (622592) (32768) (32768) (884736) (540672) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (851968) (622592) (65536) (32768) (884736) (540672) (32768) (16384) t_10 = true := combine_splitX2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitY2 t_5 t_10
private theorem c_11 : checkTwoVarTree true (851968) (589824) (65536) (65536) (884736) (540672) (32768) (16384) t_11 = true := combine_splitY2 (by decide) c_5 c_10
private def t_12 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨13,-8⟩ 3) .skip) (.splitX3 (.leaf ⟨128,0⟩ ⟨13,-8⟩ ⟨0,0⟩ 5) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨176,0⟩ 3) (.splitX3 (.leafQ3 3) .skip)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨176,0⟩ 4) (.splitX3 (.leafQ3 4) .skip))) .skip)))
private theorem c_12 : checkTwoVarTree true (851968) (557056) (65536) (32768) (884736) (573440) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨10,-7⟩ 5) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨21,-15⟩ 5) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3))))
private theorem c_13 : checkTwoVarTree true (819200) (622592) (32768) (32768) (868352) (565248) (16384) (8192) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY2 (.leaf ⟨106,71⟩ ⟨0,0⟩ ⟨80,0⟩ 3) (.splitX2 (.leaf ⟨106,71⟩ ⟨0,0⟩ ⟨80,0⟩ 2) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_14 : checkTwoVarTree true (819200) (622592) (32768) (32768) (868352) (581632) (16384) (8192) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitY3 t_13 t_14
private theorem c_15 : checkTwoVarTree true (819200) (622592) (32768) (32768) (868352) (573440) (16384) (16384) t_15 = true := combine_splitY3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨13,8⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.splitX2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨7,-1⟩ ⟨160,0⟩ 3))) .skip)
private theorem c_16 : checkTwoVarTree true (819200) (622592) (32768) (32768) (901120) (573440) (16384) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX3 t_15 t_16
private theorem c_17 : checkTwoVarTree true (819200) (622592) (32768) (32768) (884736) (573440) (32768) (16384) t_17 = true := combine_splitX3 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 3) (.leafQ3 5)) .skip) .skip) (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3)) .skip) .skip)) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨15,-1⟩ ⟨128,0⟩ 3) .skip) .skip) .skip))
private theorem c_18 : checkTwoVarTree true (884736) (622592) (32768) (32768) (884736) (573440) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (851968) (622592) (65536) (32768) (884736) (573440) (32768) (16384) t_19 = true := combine_splitX2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitY2 t_12 t_19
private theorem c_20 : checkTwoVarTree true (851968) (589824) (65536) (65536) (884736) (573440) (32768) (16384) t_20 = true := combine_splitY2 (by decide) c_12 c_19
private def t_21 : TwoVarTree := .splitY3 t_11 t_20
private theorem c_21 : checkTwoVarTree true (851968) (589824) (65536) (65536) (884736) (557056) (32768) (32768) t_21 = true := combine_splitY3 (by decide) c_11 c_20
private def t_22 : TwoVarTree := .splitX3 t_4 t_21
private theorem c_22 : checkTwoVarTree true (851968) (589824) (65536) (65536) (851968) (557056) (65536) (32768) t_22 = true := combine_splitX3 (by decide) c_4 c_21
private def t_23 : TwoVarTree := .skip
private theorem c_23 : checkTwoVarTree true (983040) (589824) (65536) (65536) (851968) (557056) (65536) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (917504) (589824) (131072) (65536) (851968) (557056) (65536) (32768) t_24 = true := combine_splitX2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨9,-9⟩ 8)) (.splitY3 (.splitY2 (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨12,-9⟩ 2) (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨5,-4⟩ 3))) (.splitY2 .skip (.leaf ⟨103,76⟩ ⟨0,0⟩ ⟨44,0⟩ 2))))
private theorem c_25 : checkTwoVarTree true (819200) (557056) (32768) (32768) (819200) (606208) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨13,-8⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨128,0⟩ ⟨13,-8⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨48,0⟩ ⟨0,0⟩ ⟨4,-3⟩ 2) (.splitX2 (.leaf ⟨128,0⟩ ⟨10,-7⟩ ⟨0,0⟩ 5) (.leaf ⟨13,8⟩ ⟨176,0⟩ ⟨0,0⟩ 3)))))
private theorem c_26 : checkTwoVarTree true (884736) (557056) (32768) (32768) (819200) (606208) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX2 t_25 t_26
private theorem c_27 : checkTwoVarTree true (851968) (557056) (65536) (32768) (819200) (606208) (32768) (16384) t_27 = true := combine_splitX2 (by decide) c_25 c_26
private def t_28 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨128,-8⟩ ⟨9,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨120,-8⟩ ⟨19,-17⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitX2 (.leaf ⟨188,-16⟩ ⟨0,0⟩ ⟨34,-31⟩ 3) (.leaf ⟨36,-2⟩ ⟨5,-4⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨60,-4⟩ ⟨16,-15⟩ ⟨0,0⟩ 3) (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2))))
private theorem c_28 : checkTwoVarTree true (819200) (622592) (32768) (32768) (802816) (606208) (16384) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.leaf ⟨32,0⟩ ⟨5,-4⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leafQ3 3))))
private theorem c_29 : checkTwoVarTree true (819200) (622592) (32768) (32768) (835584) (598016) (16384) (8192) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨103,76⟩ ⟨0,0⟩ ⟨44,0⟩ 5) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨35,-28⟩ 2)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨57,-45⟩ 4))
private theorem c_30 : checkTwoVarTree true (819200) (622592) (32768) (32768) (835584) (614400) (16384) (8192) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitY3 t_29 t_30
private theorem c_31 : checkTwoVarTree true (819200) (622592) (32768) (32768) (835584) (606208) (16384) (16384) t_31 = true := combine_splitY3 (by decide) c_29 c_30
private def t_32 : TwoVarTree := .splitX3 t_28 t_31
private theorem c_32 : checkTwoVarTree true (819200) (622592) (32768) (32768) (819200) (606208) (32768) (16384) t_32 = true := combine_splitX3 (by decide) c_28 c_31
private def t_33 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 (.leaf ⟨13,9⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.leaf ⟨13,9⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) .skip) (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 2) (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 4)) .skip) .skip) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 2) (.leafQ3 3)) .skip) .skip)))
private theorem c_33 : checkTwoVarTree true (884736) (622592) (32768) (32768) (819200) (606208) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX2 t_32 t_33
private theorem c_34 : checkTwoVarTree true (851968) (622592) (65536) (32768) (819200) (606208) (32768) (16384) t_34 = true := combine_splitX2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitY2 t_27 t_34
private theorem c_35 : checkTwoVarTree true (851968) (589824) (65536) (65536) (819200) (606208) (32768) (16384) t_35 = true := combine_splitY2 (by decide) c_27 c_34
private def t_36 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨176,-16⟩ ⟨0,0⟩ ⟨9,-9⟩ 3)) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨33,-31⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨19,-17⟩ 4))) (.splitY2 (.leaf ⟨50,40⟩ ⟨0,0⟩ ⟨19,0⟩ 8) (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨33,-30⟩ 5)))) (.splitY3 (.splitY2 .skip (.leaf ⟨102,77⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) .skip))
private theorem c_36 : checkTwoVarTree true (819200) (557056) (32768) (32768) (819200) (638976) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY2 (.leaf ⟨160,0⟩ ⟨13,-8⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨176,-8⟩ ⟨11,-8⟩ ⟨9,-8⟩ 3) (.leaf ⟨13,8⟩ ⟨176,0⟩ ⟨0,0⟩ 2)))
private theorem c_37 : checkTwoVarTree true (884736) (557056) (32768) (32768) (802816) (630784) (16384) (8192) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leafQ3 4))) (.splitX2 (.splitX3 (.leafQ3 5) (.leafQ3 3)) (.leaf ⟨13,8⟩ ⟨176,0⟩ ⟨0,0⟩ 2)))
private theorem c_38 : checkTwoVarTree true (884736) (557056) (32768) (32768) (802816) (647168) (16384) (8192) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY3 t_37 t_38
private theorem c_39 : checkTwoVarTree true (884736) (557056) (32768) (32768) (802816) (638976) (16384) (16384) t_39 = true := combine_splitY3 (by decide) c_37 c_38
private def t_40 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨12,-9⟩ 2) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.leaf ⟨13,8⟩ ⟨176,0⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 3) .skip)) (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨7,-1⟩ 4))))
private theorem c_40 : checkTwoVarTree true (884736) (557056) (32768) (32768) (835584) (638976) (16384) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitX3 t_39 t_40
private theorem c_41 : checkTwoVarTree true (884736) (557056) (32768) (32768) (819200) (638976) (32768) (16384) t_41 = true := combine_splitX3 (by decide) c_39 c_40
private def t_42 : TwoVarTree := .splitX2 t_36 t_41
private theorem c_42 : checkTwoVarTree true (851968) (557056) (65536) (32768) (819200) (638976) (32768) (16384) t_42 = true := combine_splitX2 (by decide) c_36 c_41
private def t_43 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.leaf ⟨128,0⟩ ⟨35,-28⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨128,0⟩ ⟨53,-49⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leafQ3 4))))
private theorem c_43 : checkTwoVarTree true (819200) (622592) (32768) (32768) (802816) (630784) (16384) (8192) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨53,-49⟩ 8) (.leaf ⟨128,0⟩ ⟨57,-46⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨10,-9⟩ 3) (.splitX3 (.leafQ3 4) (.leafQ3 3))))
private theorem c_44 : checkTwoVarTree true (819200) (622592) (32768) (32768) (802816) (647168) (16384) (8192) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitY3 t_43 t_44
private theorem c_45 : checkTwoVarTree true (819200) (622592) (32768) (32768) (802816) (638976) (16384) (16384) t_45 = true := combine_splitY3 (by decide) c_43 c_44
private def t_46 : TwoVarTree := (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨28,-23⟩ 8) (.splitY2 (.splitX2 .skip (.leafQ3 4)) (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) .skip))))
private theorem c_46 : checkTwoVarTree true (819200) (622592) (32768) (32768) (835584) (638976) (16384) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX3 t_45 t_46
private theorem c_47 : checkTwoVarTree true (819200) (622592) (32768) (32768) (819200) (638976) (32768) (16384) t_47 = true := combine_splitX3 (by decide) c_45 c_46
private def t_48 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 2) .skip) .skip) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 2) (.leafQ3 3)) .skip) .skip)) (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) .skip) .skip) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) .skip) .skip) .skip)))
private theorem c_48 : checkTwoVarTree true (884736) (622592) (32768) (32768) (819200) (638976) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX2 t_47 t_48
private theorem c_49 : checkTwoVarTree true (851968) (622592) (65536) (32768) (819200) (638976) (32768) (16384) t_49 = true := combine_splitX2 (by decide) c_47 c_48
private def t_50 : TwoVarTree := .splitY2 t_42 t_49
private theorem c_50 : checkTwoVarTree true (851968) (589824) (65536) (65536) (819200) (638976) (32768) (16384) t_50 = true := combine_splitY2 (by decide) c_42 c_49
private def t_51 : TwoVarTree := .splitY3 t_35 t_50
private theorem c_51 : checkTwoVarTree true (851968) (589824) (65536) (65536) (819200) (622592) (32768) (32768) t_51 = true := combine_splitY3 (by decide) c_35 c_50
private def t_52 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨105,-73⟩ 3) .skip) .skip) (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨56,0⟩ ⟨0,0⟩ ⟨105,-73⟩ 4) (.splitX3 (.leafQ3 3) .skip)) (.splitX2 (.splitX3 (.leafQ3 3) .skip) (.splitX3 (.leaf ⟨13,8⟩ ⟨176,0⟩ ⟨0,0⟩ 2) .skip))) (.splitY2 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨15,1⟩ ⟨128,0⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨176,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-1⟩ 5)))) .skip))
private theorem c_52 : checkTwoVarTree true (851968) (557056) (65536) (32768) (884736) (606208) (32768) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨103,-76⟩ 3) (.splitX2 (.leafQ3 4) (.splitX3 (.leafQ3 2) .skip))) (.splitY2 (.leaf ⟨13,9⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.splitX2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨7,-1⟩ ⟨160,-8⟩ 3)))) .skip) (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) .skip) .skip) .skip) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨3,0⟩ ⟨128,0⟩ 5) .skip) .skip)) .skip))
private theorem c_53 : checkTwoVarTree true (851968) (622592) (65536) (32768) (884736) (606208) (32768) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitY2 t_52 t_53
private theorem c_54 : checkTwoVarTree true (851968) (589824) (65536) (65536) (884736) (606208) (32768) (16384) t_54 = true := combine_splitY2 (by decide) c_52 c_53
private def t_55 : TwoVarTree := .skip
private theorem c_55 : checkTwoVarTree true (851968) (589824) (65536) (65536) (884736) (638976) (32768) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitY3 t_54 t_55
private theorem c_56 : checkTwoVarTree true (851968) (589824) (65536) (65536) (884736) (622592) (32768) (32768) t_56 = true := combine_splitY3 (by decide) c_54 c_55
private def t_57 : TwoVarTree := .splitX3 t_51 t_56
private theorem c_57 : checkTwoVarTree true (851968) (589824) (65536) (65536) (851968) (622592) (65536) (32768) t_57 = true := combine_splitX3 (by decide) c_51 c_56
private def t_58 : TwoVarTree := .skip
private theorem c_58 : checkTwoVarTree true (983040) (589824) (65536) (65536) (851968) (622592) (65536) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX2 t_57 t_58
private theorem c_59 : checkTwoVarTree true (917504) (589824) (131072) (65536) (851968) (622592) (65536) (32768) t_59 = true := combine_splitX2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := .splitY3 t_24 t_59
private theorem c_60 : checkTwoVarTree true (917504) (589824) (131072) (65536) (851968) (589824) (65536) (65536) t_60 = true := combine_splitY3 (by decide) c_24 c_59
private def t_61 : TwoVarTree := .skip
private theorem c_61 : checkTwoVarTree true (917504) (589824) (131072) (65536) (983040) (589824) (65536) (65536) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitX3 t_60 t_61
private theorem c_62 : checkTwoVarTree true (917504) (589824) (131072) (65536) (917504) (589824) (131072) (65536) t_62 = true := combine_splitX3 (by decide) c_60 c_61
private def t_63 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.splitY3 (.splitX2 (.leaf ⟨49,41⟩ ⟨8,0⟩ ⟨0,0⟩ 1) .skip) (.splitX2 (.leaf ⟨49,41⟩ ⟨8,0⟩ ⟨0,0⟩ 2) .skip))) (.splitX2 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 2) .skip))
private theorem c_63 : checkTwoVarTree true (819200) (688128) (32768) (32768) (819200) (540672) (32768) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.leaf ⟨6,5⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨6,5⟩ ⟨136,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨49,41⟩ ⟨16,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨6,5⟩ ⟨136,0⟩ ⟨0,0⟩ 5)) (.splitY2 (.splitX2 (.leaf ⟨64,-4⟩ ⟨16,-15⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 2) .skip))))
private theorem c_64 : checkTwoVarTree true (819200) (688128) (32768) (32768) (819200) (573440) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitY3 t_63 t_64
private theorem c_65 : checkTwoVarTree true (819200) (688128) (32768) (32768) (819200) (557056) (32768) (32768) t_65 = true := combine_splitY3 (by decide) c_63 c_64
private def t_66 : TwoVarTree := .skip
private theorem c_66 : checkTwoVarTree true (884736) (688128) (32768) (32768) (819200) (557056) (32768) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitX2 t_65 t_66
private theorem c_67 : checkTwoVarTree true (851968) (688128) (65536) (32768) (819200) (557056) (32768) (32768) t_67 = true := combine_splitX2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨9,-8⟩ ⟨0,0⟩ 4) .skip) (.splitX2 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.splitX2 (.leaf ⟨49,41⟩ ⟨16,0⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 3) .skip)))
private theorem c_68 : checkTwoVarTree true (819200) (688128) (32768) (32768) (868352) (540672) (16384) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨11,-7⟩ 2) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) .skip)) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) .skip) .skip) (.splitX2 (.splitX3 (.leafQ3 2) .skip) .skip)))
private theorem c_69 : checkTwoVarTree true (819200) (688128) (32768) (32768) (901120) (540672) (16384) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitX3 t_68 t_69
private theorem c_70 : checkTwoVarTree true (819200) (688128) (32768) (32768) (884736) (540672) (32768) (16384) t_70 = true := combine_splitX3 (by decide) c_68 c_69
private def t_71 : TwoVarTree := .skip
private theorem c_71 : checkTwoVarTree true (884736) (688128) (32768) (32768) (884736) (540672) (32768) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitX2 t_70 t_71
private theorem c_72 : checkTwoVarTree true (851968) (688128) (65536) (32768) (884736) (540672) (32768) (16384) t_72 = true := combine_splitX2 (by decide) c_70 c_71
private def t_73 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨128,-8⟩ ⟨33,-30⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) .skip)) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) .skip)))
private theorem c_73 : checkTwoVarTree true (819200) (688128) (32768) (32768) (868352) (573440) (16384) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) .skip) (.splitX2 (.splitX3 (.leafQ3 2) .skip) .skip)) .skip)
private theorem c_74 : checkTwoVarTree true (819200) (688128) (32768) (32768) (901120) (573440) (16384) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitX3 t_73 t_74
private theorem c_75 : checkTwoVarTree true (819200) (688128) (32768) (32768) (884736) (573440) (32768) (16384) t_75 = true := combine_splitX3 (by decide) c_73 c_74
private def t_76 : TwoVarTree := .skip
private theorem c_76 : checkTwoVarTree true (884736) (688128) (32768) (32768) (884736) (573440) (32768) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitX2 t_75 t_76
private theorem c_77 : checkTwoVarTree true (851968) (688128) (65536) (32768) (884736) (573440) (32768) (16384) t_77 = true := combine_splitX2 (by decide) c_75 c_76
private def t_78 : TwoVarTree := .splitY3 t_72 t_77
private theorem c_78 : checkTwoVarTree true (851968) (688128) (65536) (32768) (884736) (557056) (32768) (32768) t_78 = true := combine_splitY3 (by decide) c_72 c_77
private def t_79 : TwoVarTree := .splitX3 t_67 t_78
private theorem c_79 : checkTwoVarTree true (851968) (688128) (65536) (32768) (851968) (557056) (65536) (32768) t_79 = true := combine_splitX3 (by decide) c_67 c_78
private def t_80 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨49,41⟩ ⟨24,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨6,5⟩ ⟨136,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨49,41⟩ ⟨32,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨6,5⟩ ⟨136,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨49,41⟩ ⟨32,0⟩ ⟨0,0⟩ 5) .skip) (.splitX2 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 (.splitX2 (.leaf ⟨49,41⟩ ⟨48,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 3) .skip)))) .skip)
private theorem c_80 : checkTwoVarTree true (851968) (688128) (65536) (32768) (819200) (606208) (32768) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨49,41⟩ ⟨48,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.splitX2 (.leaf ⟨49,41⟩ ⟨64,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 2) .skip))) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨49,41⟩ ⟨48,0⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 4) .skip)) (.splitY2 (.splitX2 (.leafQ3 4) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨144,8⟩ ⟨7,1⟩ 4) .skip)))) .skip)
private theorem c_81 : checkTwoVarTree true (851968) (688128) (65536) (32768) (819200) (638976) (32768) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitY3 t_80 t_81
private theorem c_82 : checkTwoVarTree true (851968) (688128) (65536) (32768) (819200) (622592) (32768) (32768) t_82 = true := combine_splitY3 (by decide) c_80 c_81
private def t_83 : TwoVarTree := (.splitY3 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) .skip) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,2⟩ 7) .skip)) (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.splitX2 (.leafQ3 4) .skip))) .skip) .skip) .skip)
private theorem c_83 : checkTwoVarTree true (851968) (688128) (65536) (32768) (884736) (622592) (32768) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitX3 t_82 t_83
private theorem c_84 : checkTwoVarTree true (851968) (688128) (65536) (32768) (851968) (622592) (65536) (32768) t_84 = true := combine_splitX3 (by decide) c_82 c_83
private def t_85 : TwoVarTree := .splitY3 t_79 t_84
private theorem c_85 : checkTwoVarTree true (851968) (688128) (65536) (32768) (851968) (589824) (65536) (65536) t_85 = true := combine_splitY3 (by decide) c_79 c_84
private def t_86 : TwoVarTree := .skip
private theorem c_86 : checkTwoVarTree true (851968) (753664) (65536) (32768) (851968) (589824) (65536) (65536) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitY2 t_85 t_86
private theorem c_87 : checkTwoVarTree true (851968) (720896) (65536) (65536) (851968) (589824) (65536) (65536) t_87 = true := combine_splitY2 (by decide) c_85 c_86
private def t_88 : TwoVarTree := .skip
private theorem c_88 : checkTwoVarTree true (851968) (720896) (65536) (65536) (983040) (589824) (65536) (65536) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitX3 t_87 t_88
private theorem c_89 : checkTwoVarTree true (851968) (720896) (65536) (65536) (917504) (589824) (131072) (65536) t_89 = true := combine_splitX3 (by decide) c_87 c_88
private def t_90 : TwoVarTree := .skip
private theorem c_90 : checkTwoVarTree true (983040) (720896) (65536) (65536) (917504) (589824) (131072) (65536) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitX2 t_89 t_90
private theorem c_91 : checkTwoVarTree true (917504) (720896) (131072) (65536) (917504) (589824) (131072) (65536) t_91 = true := combine_splitX2 (by decide) c_89 c_90
private def t_92 : TwoVarTree := .splitY2 t_62 t_91
private theorem c_92 : checkTwoVarTree true (917504) (655360) (131072) (131072) (917504) (589824) (131072) (65536) t_92 = true := combine_splitY2 (by decide) c_62 c_91

def s3_tree_390 : TwoVarTree := t_92
theorem s3_cert_390 : checkTwoVarTree true (917504) (655360) (131072) (131072) (917504) (589824) (131072) (65536) s3_tree_390 = true := c_92

end DualSmale
