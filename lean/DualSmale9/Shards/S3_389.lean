import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (589824) (589824) (65536) (65536) (851968) (557056) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.leaf ⟨200,4⟩ ⟨0,0⟩ ⟨5,-4⟩ 3) (.splitX2 (.splitX3 (.leaf ⟨200,-16⟩ ⟨0,0⟩ ⟨9,-7⟩ 2) (.leaf ⟨200,0⟩ ⟨0,0⟩ ⟨23,-16⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨200,0⟩ ⟨0,0⟩ ⟨9,-6⟩ 3))))
private theorem c_1 : checkTwoVarTree true (720896) (589824) (65536) (65536) (819200) (540672) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)) (.splitX2 (.splitX3 (.leaf ⟨84,69⟩ ⟨0,0⟩ ⟨32,0⟩ 3) .skip) (.splitX3 (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨22,-17⟩ 5) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨20,-17⟩ 4) (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨20,-17⟩ 8) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨35,-29⟩ 5))))))
private theorem c_2 : checkTwoVarTree true (720896) (589824) (65536) (65536) (819200) (573440) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (720896) (589824) (65536) (65536) (819200) (557056) (32768) (32768) t_3 = true := combine_splitY3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨13,-8⟩ 4) (.splitY2 .skip (.leaf ⟨62,38⟩ ⟨0,0⟩ ⟨19,0⟩ 3))) .skip))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨36,-27⟩ 3)) .skip) .skip))))
private theorem c_4 : checkTwoVarTree true (720896) (589824) (65536) (65536) (884736) (557056) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (720896) (589824) (65536) (65536) (851968) (557056) (65536) (32768) t_5 = true := combine_splitX3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitX2 t_0 t_5
private theorem c_6 : checkTwoVarTree true (655360) (589824) (131072) (65536) (851968) (557056) (65536) (32768) t_6 = true := combine_splitX2 (by decide) c_0 c_5
private def t_7 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨128,-4⟩ ⟨0,0⟩ ⟨39,-32⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨65,-48⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨144,-16⟩ ⟨0,0⟩ ⟨87,-82⟩ 3) (.splitY3 (.leaf ⟨128,85⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨107,70⟩ ⟨0,0⟩ ⟨128,0⟩ 7))) (.splitX3 (.leaf ⟨30,-2⟩ ⟨0,0⟩ ⟨16,-13⟩ 4) (.leaf ⟨107,70⟩ ⟨0,0⟩ ⟨128,0⟩ 5))))
private theorem c_7 : checkTwoVarTree true (589824) (720896) (65536) (65536) (819200) (540672) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨52,37⟩ ⟨0,0⟩ ⟨64,0⟩ 2) .skip)) (.splitX2 (.splitX3 (.leaf ⟨37,26⟩ ⟨0,0⟩ ⟨64,0⟩ 8) .skip) (.splitX3 (.splitY3 (.leaf ⟨121,82⟩ ⟨0,0⟩ ⟨128,-4⟩ 5) (.splitY2 (.leaf ⟨104,83⟩ ⟨0,0⟩ ⟨128,8⟩ 3) (.leaf ⟨92,69⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) (.splitY3 (.splitY2 (.leaf ⟨53,36⟩ ⟨0,0⟩ ⟨64,0⟩ 2) (.leaf ⟨19,13⟩ ⟨0,0⟩ ⟨32,0⟩ 2)) (.splitY2 .skip (.leaf ⟨76,53⟩ ⟨0,0⟩ ⟨128,0⟩ 4))))))
private theorem c_8 : checkTwoVarTree true (589824) (720896) (65536) (65536) (819200) (573440) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY3 t_7 t_8
private theorem c_9 : checkTwoVarTree true (589824) (720896) (65536) (65536) (819200) (557056) (32768) (32768) t_9 = true := combine_splitY3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨109,67⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitY2 .skip (.splitX2 .skip (.leafQ3 2)))) .skip))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨79,52⟩ ⟨0,0⟩ ⟨128,0⟩ 3) .skip) .skip))))
private theorem c_10 : checkTwoVarTree true (589824) (720896) (65536) (65536) (884736) (557056) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (589824) (720896) (65536) (65536) (851968) (557056) (65536) (32768) t_11 = true := combine_splitX3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨156,-4⟩ ⟨19,-21⟩ ⟨12,-9⟩ 3) (.splitY3 (.leaf ⟨186,-8⟩ ⟨0,0⟩ ⟨41,-29⟩ 3) (.splitY2 (.leaf ⟨183,118⟩ ⟨0,0⟩ ⟨72,0⟩ 2) (.leaf ⟨151,102⟩ ⟨0,0⟩ ⟨80,0⟩ 3)))) (.splitX3 (.leaf ⟨176,0⟩ ⟨19,-19⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨192,-24⟩ ⟨17,-20⟩ ⟨0,0⟩ 5) (.leaf ⟨128,0⟩ ⟨31,-35⟩ ⟨0,0⟩ 4))))
private theorem c_12 : checkTwoVarTree true (720896) (688128) (65536) (32768) (819200) (540672) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitX3 (.leaf ⟨16,0⟩ ⟨5,-8⟩ ⟨0,0⟩ 3) (.splitY3 (.splitY2 (.leaf ⟨103,110⟩ ⟨64,0⟩ ⟨0,0⟩ 5) (.leaf ⟨85,95⟩ ⟨68,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨124,-20⟩ ⟨0,0⟩ ⟨56,-51⟩ 2) (.leaf ⟨96,101⟩ ⟨72,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨61,-91⟩ ⟨0,0⟩ 3))))
private theorem c_13 : checkTwoVarTree true (688128) (753664) (32768) (32768) (819200) (540672) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY3 (.splitX2 (.leaf ⟨128,-16⟩ ⟨28,-35⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨160,-16⟩ ⟨45,-57⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)))) (.splitX2 (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2) .skip))
private theorem c_14 : checkTwoVarTree true (753664) (753664) (32768) (32768) (819200) (540672) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (720896) (753664) (65536) (32768) (819200) (540672) (32768) (16384) t_15 = true := combine_splitX2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitY2 t_12 t_15
private theorem c_16 : checkTwoVarTree true (720896) (720896) (65536) (65536) (819200) (540672) (32768) (16384) t_16 = true := combine_splitY2 (by decide) c_12 c_15
private def t_17 : TwoVarTree := (.splitX3 (.leaf ⟨52,37⟩ ⟨0,0⟩ ⟨64,0⟩ 4) (.splitY3 (.leaf ⟨53,36⟩ ⟨0,0⟩ ⟨64,0⟩ 2) (.leaf ⟨105,73⟩ ⟨0,0⟩ ⟨128,0⟩ 3)))
private theorem c_17 : checkTwoVarTree true (688128) (688128) (32768) (32768) (819200) (573440) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨160,-16⟩ ⟨30,-35⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨49,-57⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨35,-29⟩ 3) (.leaf ⟨128,0⟩ ⟨49,-55⟩ ⟨0,0⟩ 2)) (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨57,-48⟩ 2) (.splitX2 (.leaf ⟨93,88⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.leaf ⟨136,-8⟩ ⟨49,-52⟩ ⟨0,0⟩ 4)))))
private theorem c_18 : checkTwoVarTree true (753664) (688128) (32768) (32768) (819200) (573440) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (720896) (688128) (65536) (32768) (819200) (573440) (32768) (16384) t_19 = true := combine_splitX2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨40,-8⟩ ⟨13,-21⟩ ⟨0,0⟩ 3) (.leaf ⟨85,95⟩ ⟨92,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨104,123⟩ ⟨128,4⟩ ⟨0,0⟩ 2) (.leaf ⟨164,-16⟩ ⟨71,-91⟩ ⟨0,0⟩ 2)) (.leaf ⟨144,-16⟩ ⟨73,-106⟩ ⟨0,0⟩ 5)))
private theorem c_20 : checkTwoVarTree true (688128) (753664) (32768) (32768) (802816) (573440) (16384) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨53,36⟩ ⟨0,0⟩ ⟨64,0⟩ 2) (.splitX2 (.leaf ⟨11,13⟩ ⟨15,0⟩ ⟨0,0⟩ 4) (.leaf ⟨128,-16⟩ ⟨61,-85⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨88,93⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leafQ3 4) (.leaf ⟨43,47⟩ ⟨64,0⟩ ⟨0,0⟩ 2))))
private theorem c_21 : checkTwoVarTree true (688128) (753664) (32768) (32768) (835584) (573440) (16384) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX3 t_20 t_21
private theorem c_22 : checkTwoVarTree true (688128) (753664) (32768) (32768) (819200) (573440) (32768) (16384) t_22 = true := combine_splitX3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨91,90⟩ ⟨80,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2))
private theorem c_23 : checkTwoVarTree true (753664) (753664) (32768) (32768) (802816) (573440) (16384) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨176,-16⟩ ⟨69,-84⟩ ⟨0,0⟩ 2) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.splitX2 (.leaf ⟨144,-12⟩ ⟨68,-81⟩ ⟨0,0⟩ 3) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2) .skip)))
private theorem c_24 : checkTwoVarTree true (753664) (753664) (32768) (32768) (835584) (573440) (16384) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX3 t_23 t_24
private theorem c_25 : checkTwoVarTree true (753664) (753664) (32768) (32768) (819200) (573440) (32768) (16384) t_25 = true := combine_splitX3 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitX2 t_22 t_25
private theorem c_26 : checkTwoVarTree true (720896) (753664) (65536) (32768) (819200) (573440) (32768) (16384) t_26 = true := combine_splitX2 (by decide) c_22 c_25
private def t_27 : TwoVarTree := .splitY2 t_19 t_26
private theorem c_27 : checkTwoVarTree true (720896) (720896) (65536) (65536) (819200) (573440) (32768) (16384) t_27 = true := combine_splitY2 (by decide) c_19 c_26
private def t_28 : TwoVarTree := .splitY3 t_16 t_27
private theorem c_28 : checkTwoVarTree true (720896) (720896) (65536) (65536) (819200) (557056) (32768) (32768) t_28 = true := combine_splitY3 (by decide) c_16 c_27
private def t_29 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨109,67⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨27,17⟩ ⟨0,0⟩ ⟨32,0⟩ 4)) .skip)
private theorem c_29 : checkTwoVarTree true (688128) (688128) (32768) (32768) (884736) (540672) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨21,-15⟩ 4) (.splitX2 (.leaf ⟨64,0⟩ ⟨15,-17⟩ ⟨0,0⟩ 3) (.leaf ⟨47,43⟩ ⟨16,0⟩ ⟨0,0⟩ 4))) (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨37,-27⟩ 5) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨15,-11⟩ 3))) (.splitY3 (.splitY2 (.leaf ⟨110,65⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨19,-12⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨107,-71⟩ 3)))
private theorem c_30 : checkTwoVarTree true (753664) (688128) (32768) (32768) (884736) (540672) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitX2 t_29 t_30
private theorem c_31 : checkTwoVarTree true (720896) (688128) (65536) (32768) (884736) (540672) (32768) (16384) t_31 = true := combine_splitX2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨59,-46⟩ 5) (.splitX2 (.leafQ3 7) (.leaf ⟨176,-16⟩ ⟨65,-87⟩ ⟨0,0⟩ 3))) (.splitY2 (.leaf ⟨27,17⟩ ⟨0,0⟩ ⟨32,0⟩ 3) (.splitX2 (.leafQ3 3) (.leaf ⟨144,0⟩ ⟨77,-84⟩ ⟨0,0⟩ 6)))) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨45,-31⟩ 4))
private theorem c_32 : checkTwoVarTree true (688128) (753664) (32768) (32768) (884736) (540672) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨176,-16⟩ ⟨47,-56⟩ ⟨0,0⟩ 4) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.splitX2 (.leaf ⟨91,90⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip)))
private theorem c_33 : checkTwoVarTree true (753664) (753664) (32768) (32768) (868352) (540672) (16384) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) .skip)) (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) .skip)) (.splitX2 (.leafQ3 3) .skip)))
private theorem c_34 : checkTwoVarTree true (753664) (753664) (32768) (32768) (901120) (540672) (16384) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX3 t_33 t_34
private theorem c_35 : checkTwoVarTree true (753664) (753664) (32768) (32768) (884736) (540672) (32768) (16384) t_35 = true := combine_splitX3 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitX2 t_32 t_35
private theorem c_36 : checkTwoVarTree true (720896) (753664) (65536) (32768) (884736) (540672) (32768) (16384) t_36 = true := combine_splitX2 (by decide) c_32 c_35
private def t_37 : TwoVarTree := .splitY2 t_31 t_36
private theorem c_37 : checkTwoVarTree true (720896) (720896) (65536) (65536) (884736) (540672) (32768) (16384) t_37 = true := combine_splitY2 (by decide) c_31 c_36
private def t_38 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨107,70⟩ ⟨0,0⟩ ⟨128,0⟩ 3) .skip) .skip) (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨107,70⟩ ⟨0,0⟩ ⟨128,0⟩ 2)) (.splitX2 (.leafQ3 5) (.leaf ⟨128,0⟩ ⟨51,-51⟩ ⟨0,0⟩ 2))) (.splitY2 (.leaf ⟨106,71⟩ ⟨0,0⟩ ⟨80,0⟩ 2) (.leaf ⟨106,71⟩ ⟨0,0⟩ ⟨128,0⟩ 3))) (.splitY3 (.leaf ⟨13,8⟩ ⟨0,0⟩ ⟨128,0⟩ 5) .skip)))
private theorem c_38 : checkTwoVarTree true (720896) (688128) (65536) (32768) (884736) (573440) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨107,70⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 (.leaf ⟨106,71⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitX2 (.leafQ3 2) (.leafQ3 3)))) (.splitY3 (.leaf ⟨13,8⟩ ⟨0,0⟩ ⟨176,0⟩ 3) .skip))
private theorem c_39 : checkTwoVarTree true (688128) (753664) (32768) (32768) (884736) (573440) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨71,-80⟩ ⟨0,0⟩ 4) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) .skip))
private theorem c_40 : checkTwoVarTree true (753664) (753664) (32768) (32768) (868352) (565248) (16384) (8192) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) .skip))
private theorem c_41 : checkTwoVarTree true (753664) (753664) (32768) (32768) (868352) (581632) (16384) (8192) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY3 t_40 t_41
private theorem c_42 : checkTwoVarTree true (753664) (753664) (32768) (32768) (868352) (573440) (16384) (16384) t_42 = true := combine_splitY3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨13,8⟩ ⟨0,0⟩ ⟨176,0⟩ 3) (.splitX2 (.leafQ3 3) .skip)) .skip)
private theorem c_43 : checkTwoVarTree true (753664) (753664) (32768) (32768) (901120) (573440) (16384) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitX3 t_42 t_43
private theorem c_44 : checkTwoVarTree true (753664) (753664) (32768) (32768) (884736) (573440) (32768) (16384) t_44 = true := combine_splitX3 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .splitX2 t_39 t_44
private theorem c_45 : checkTwoVarTree true (720896) (753664) (65536) (32768) (884736) (573440) (32768) (16384) t_45 = true := combine_splitX2 (by decide) c_39 c_44
private def t_46 : TwoVarTree := .splitY2 t_38 t_45
private theorem c_46 : checkTwoVarTree true (720896) (720896) (65536) (65536) (884736) (573440) (32768) (16384) t_46 = true := combine_splitY2 (by decide) c_38 c_45
private def t_47 : TwoVarTree := .splitY3 t_37 t_46
private theorem c_47 : checkTwoVarTree true (720896) (720896) (65536) (65536) (884736) (557056) (32768) (32768) t_47 = true := combine_splitY3 (by decide) c_37 c_46
private def t_48 : TwoVarTree := .splitX3 t_28 t_47
private theorem c_48 : checkTwoVarTree true (720896) (720896) (65536) (65536) (851968) (557056) (65536) (32768) t_48 = true := combine_splitX3 (by decide) c_28 c_47
private def t_49 : TwoVarTree := .splitX2 t_11 t_48
private theorem c_49 : checkTwoVarTree true (655360) (720896) (131072) (65536) (851968) (557056) (65536) (32768) t_49 = true := combine_splitX2 (by decide) c_11 c_48
private def t_50 : TwoVarTree := .splitY2 t_6 t_49
private theorem c_50 : checkTwoVarTree true (655360) (655360) (131072) (131072) (851968) (557056) (65536) (32768) t_50 = true := combine_splitY2 (by decide) c_6 c_49
private def t_51 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨72,0⟩ ⟨0,0⟩ ⟨5,-4⟩ 3) .skip) .skip)) (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨34,-33⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨54,-53⟩ 3)) (.splitY3 (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨7,-6⟩ 4) (.splitY2 .skip (.leaf ⟨103,76⟩ ⟨0,0⟩ ⟨128,0⟩ 3)))))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨13,-13⟩ 3) (.leaf ⟨101,79⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitY2 .skip (.leaf ⟨25,20⟩ ⟨0,0⟩ ⟨32,0⟩ 5))) .skip)))) .skip))
private theorem c_51 : checkTwoVarTree true (655360) (589824) (131072) (65536) (851968) (622592) (65536) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 4)) .skip) .skip) (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨90,71⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨73,55⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY2 (.leaf ⟨73,56⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.splitX2 (.leafQ3 2) (.leafQ3 3)))) (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leafQ3 2))) (.splitY2 .skip (.leafQ3 3))))))
private theorem c_52 : checkTwoVarTree true (589824) (720896) (65536) (65536) (819200) (606208) (32768) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 .skip (.leafQ3 3))) .skip)))
private theorem c_53 : checkTwoVarTree true (589824) (720896) (65536) (65536) (819200) (638976) (32768) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitY3 t_52 t_53
private theorem c_54 : checkTwoVarTree true (589824) (720896) (65536) (65536) (819200) (622592) (32768) (32768) t_54 = true := combine_splitY3 (by decide) c_52 c_53
private def t_55 : TwoVarTree := .skip
private theorem c_55 : checkTwoVarTree true (589824) (720896) (65536) (65536) (884736) (622592) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitX3 t_54 t_55
private theorem c_56 : checkTwoVarTree true (589824) (720896) (65536) (65536) (851968) (622592) (65536) (32768) t_56 = true := combine_splitX3 (by decide) c_54 c_55
private def t_57 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨103,76⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.splitY2 (.leaf ⟨51,39⟩ ⟨0,0⟩ ⟨64,0⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨89,-92⟩ 5))) (.splitY3 (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨95,-86⟩ 6)) (.splitY2 .skip (.splitX2 .skip (.leafQ3 2)))))
private theorem c_57 : checkTwoVarTree true (688128) (688128) (32768) (32768) (819200) (606208) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨64,0⟩ ⟨25,-28⟩ ⟨0,0⟩ 4) (.leaf ⟨94,87⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨51,39⟩ ⟨0,0⟩ ⟨64,0⟩ 3) (.splitX2 (.leaf ⟨128,-16⟩ ⟨61,-82⟩ ⟨0,0⟩ 6) (.leaf ⟨47,43⟩ ⟨48,0⟩ ⟨0,0⟩ 2))))
private theorem c_58 : checkTwoVarTree true (753664) (688128) (32768) (32768) (802816) (606208) (16384) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 5) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨82,-69⟩ 5) (.leaf ⟨47,43⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) (.splitY2 (.leaf ⟨103,76⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitX2 (.leafQ3 3) (.leaf ⟨47,43⟩ ⟨64,0⟩ ⟨0,0⟩ 4))))
private theorem c_59 : checkTwoVarTree true (753664) (688128) (32768) (32768) (835584) (606208) (16384) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (753664) (688128) (32768) (32768) (819200) (606208) (32768) (16384) t_60 = true := combine_splitX3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitX2 t_57 t_60
private theorem c_61 : checkTwoVarTree true (720896) (688128) (65536) (32768) (819200) (606208) (32768) (16384) t_61 = true := combine_splitX2 (by decide) c_57 c_60
private def t_62 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨103,84⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨136,0⟩ ⟨78,-87⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨31,39⟩ ⟨56,2⟩ ⟨0,0⟩ 2) (.leaf ⟨73,80⟩ ⟨112,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.leaf ⟨73,56⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitX2 (.leaf ⟨31,37⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨73,80⟩ ⟨144,0⟩ ⟨0,0⟩ 2))))
private theorem c_62 : checkTwoVarTree true (688128) (753664) (32768) (32768) (802816) (606208) (16384) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 4)) (.splitX2 (.leafQ3 3) (.leaf ⟨32,35⟩ ⟨56,0⟩ ⟨0,0⟩ 8))) (.splitY2 (.leaf ⟨19,14⟩ ⟨0,0⟩ ⟨32,0⟩ 4) (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_63 : checkTwoVarTree true (688128) (753664) (32768) (32768) (835584) (606208) (16384) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitX3 t_62 t_63
private theorem c_64 : checkTwoVarTree true (688128) (753664) (32768) (32768) (819200) (606208) (32768) (16384) t_64 = true := combine_splitX3 (by decide) c_62 c_63
private def t_65 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨91,90⟩ ⟨104,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨91,90⟩ ⟨120,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2) .skip)))
private theorem c_65 : checkTwoVarTree true (753664) (753664) (32768) (32768) (802816) (606208) (16384) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨91,90⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip)))
private theorem c_66 : checkTwoVarTree true (753664) (753664) (32768) (32768) (835584) (606208) (16384) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitX3 t_65 t_66
private theorem c_67 : checkTwoVarTree true (753664) (753664) (32768) (32768) (819200) (606208) (32768) (16384) t_67 = true := combine_splitX3 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .splitX2 t_64 t_67
private theorem c_68 : checkTwoVarTree true (720896) (753664) (65536) (32768) (819200) (606208) (32768) (16384) t_68 = true := combine_splitX2 (by decide) c_64 c_67
private def t_69 : TwoVarTree := .splitY2 t_61 t_68
private theorem c_69 : checkTwoVarTree true (720896) (720896) (65536) (65536) (819200) (606208) (32768) (16384) t_69 = true := combine_splitY2 (by decide) c_61 c_68
private def t_70 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨73,58⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitY2 .skip (.splitX2 .skip (.leafQ3 2)))) .skip)
private theorem c_70 : checkTwoVarTree true (688128) (688128) (32768) (32768) (819200) (638976) (32768) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY2 (.leaf ⟨101,79⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leaf ⟨47,43⟩ ⟨56,0⟩ ⟨0,0⟩ 4)))
private theorem c_71 : checkTwoVarTree true (753664) (688128) (32768) (32768) (802816) (630784) (16384) (8192) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨25,20⟩ ⟨0,0⟩ ⟨32,0⟩ 7)) (.splitX2 (.leafQ3 4) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_72 : checkTwoVarTree true (753664) (688128) (32768) (32768) (802816) (647168) (16384) (8192) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitY3 t_71 t_72
private theorem c_73 : checkTwoVarTree true (753664) (688128) (32768) (32768) (802816) (638976) (16384) (16384) t_73 = true := combine_splitY3 (by decide) c_71 c_72
private def t_74 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨102,77⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.leaf ⟨87,65⟩ ⟨11,-2⟩ ⟨128,0⟩ 3)) (.splitY2 (.splitX2 .skip (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_74 : checkTwoVarTree true (753664) (688128) (32768) (32768) (835584) (638976) (16384) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitX3 t_73 t_74
private theorem c_75 : checkTwoVarTree true (753664) (688128) (32768) (32768) (819200) (638976) (32768) (16384) t_75 = true := combine_splitX3 (by decide) c_73 c_74
private def t_76 : TwoVarTree := .splitX2 t_70 t_75
private theorem c_76 : checkTwoVarTree true (720896) (688128) (65536) (32768) (819200) (638976) (32768) (16384) t_76 = true := combine_splitX2 (by decide) c_70 c_75
private def t_77 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 5)) (.splitX2 (.leafQ3 3) (.leaf ⟨43,47⟩ ⟨88,0⟩ ⟨0,0⟩ 4))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_77 : checkTwoVarTree true (688128) (753664) (32768) (32768) (802816) (638976) (16384) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨38,29⟩ ⟨0,0⟩ ⟨64,0⟩ 6) (.leaf ⟨46,35⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY2 (.leafQ3 3) (.leafQ3 4)))
private theorem c_78 : checkTwoVarTree true (688128) (753664) (32768) (32768) (835584) (638976) (16384) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitX3 t_77 t_78
private theorem c_79 : checkTwoVarTree true (688128) (753664) (32768) (32768) (819200) (638976) (32768) (16384) t_79 = true := combine_splitX3 (by decide) c_77 c_78
private def t_80 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨19,19⟩ ⟨30,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 3) .skip)))
private theorem c_80 : checkTwoVarTree true (753664) (753664) (32768) (32768) (802816) (638976) (16384) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitX2 (.leafQ3 4) .skip)) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 3) .skip)))
private theorem c_81 : checkTwoVarTree true (753664) (753664) (32768) (32768) (835584) (638976) (16384) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX3 t_80 t_81
private theorem c_82 : checkTwoVarTree true (753664) (753664) (32768) (32768) (819200) (638976) (32768) (16384) t_82 = true := combine_splitX3 (by decide) c_80 c_81
private def t_83 : TwoVarTree := .splitX2 t_79 t_82
private theorem c_83 : checkTwoVarTree true (720896) (753664) (65536) (32768) (819200) (638976) (32768) (16384) t_83 = true := combine_splitX2 (by decide) c_79 c_82
private def t_84 : TwoVarTree := .splitY2 t_76 t_83
private theorem c_84 : checkTwoVarTree true (720896) (720896) (65536) (65536) (819200) (638976) (32768) (16384) t_84 = true := combine_splitY2 (by decide) c_76 c_83
private def t_85 : TwoVarTree := .splitY3 t_69 t_84
private theorem c_85 : checkTwoVarTree true (720896) (720896) (65536) (65536) (819200) (622592) (32768) (32768) t_85 = true := combine_splitY3 (by decide) c_69 c_84
private def t_86 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨102,-77⟩ 3) (.leaf ⟨13,9⟩ ⟨0,0⟩ ⟨128,0⟩ 6)) .skip))
private theorem c_86 : checkTwoVarTree true (720896) (688128) (65536) (32768) (884736) (606208) (32768) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.leaf ⟨13,9⟩ ⟨0,0⟩ ⟨176,0⟩ 3)) .skip)
private theorem c_87 : checkTwoVarTree true (688128) (753664) (32768) (32768) (884736) (606208) (32768) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 6)) (.splitX2 (.leafQ3 3) .skip)) (.splitY2 (.leaf ⟨0,0⟩ ⟨7,-2⟩ ⟨144,-8⟩ 5) (.splitX2 (.leafQ3 2) .skip))) .skip)
private theorem c_88 : checkTwoVarTree true (753664) (753664) (32768) (32768) (884736) (606208) (32768) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitX2 t_87 t_88
private theorem c_89 : checkTwoVarTree true (720896) (753664) (65536) (32768) (884736) (606208) (32768) (16384) t_89 = true := combine_splitX2 (by decide) c_87 c_88
private def t_90 : TwoVarTree := .splitY2 t_86 t_89
private theorem c_90 : checkTwoVarTree true (720896) (720896) (65536) (65536) (884736) (606208) (32768) (16384) t_90 = true := combine_splitY2 (by decide) c_86 c_89
private def t_91 : TwoVarTree := .skip
private theorem c_91 : checkTwoVarTree true (720896) (720896) (65536) (65536) (884736) (638976) (32768) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitY3 t_90 t_91
private theorem c_92 : checkTwoVarTree true (720896) (720896) (65536) (65536) (884736) (622592) (32768) (32768) t_92 = true := combine_splitY3 (by decide) c_90 c_91
private def t_93 : TwoVarTree := .splitX3 t_85 t_92
private theorem c_93 : checkTwoVarTree true (720896) (720896) (65536) (65536) (851968) (622592) (65536) (32768) t_93 = true := combine_splitX3 (by decide) c_85 c_92
private def t_94 : TwoVarTree := .splitX2 t_56 t_93
private theorem c_94 : checkTwoVarTree true (655360) (720896) (131072) (65536) (851968) (622592) (65536) (32768) t_94 = true := combine_splitX2 (by decide) c_56 c_93
private def t_95 : TwoVarTree := .splitY2 t_51 t_94
private theorem c_95 : checkTwoVarTree true (655360) (655360) (131072) (131072) (851968) (622592) (65536) (32768) t_95 = true := combine_splitY2 (by decide) c_51 c_94
private def t_96 : TwoVarTree := .splitY3 t_50 t_95
private theorem c_96 : checkTwoVarTree true (655360) (655360) (131072) (131072) (851968) (589824) (65536) (65536) t_96 = true := combine_splitY3 (by decide) c_50 c_95
private def t_97 : TwoVarTree := .skip
private theorem c_97 : checkTwoVarTree true (655360) (655360) (131072) (131072) (983040) (589824) (65536) (65536) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := .splitX3 t_96 t_97
private theorem c_98 : checkTwoVarTree true (655360) (655360) (131072) (131072) (917504) (589824) (131072) (65536) t_98 = true := combine_splitX3 (by decide) c_96 c_97

def s3_tree_389 : TwoVarTree := t_98
theorem s3_cert_389 : checkTwoVarTree true (655360) (655360) (131072) (131072) (917504) (589824) (131072) (65536) s3_tree_389 = true := c_98

end DualSmale
