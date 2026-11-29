import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨64,2⟩ ⟨0,0⟩ ⟨37,-57⟩ 3) (.leaf ⟨128,-8⟩ ⟨97,-75⟩ ⟨0,0⟩ 1)) (.leaf ⟨75,52⟩ ⟨112,0⟩ ⟨0,0⟩ 4))
private theorem c_0 : checkTwoVarTree true (819200) (557056) (32768) (32768) (540672) (802816) (16384) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨67,110⟩ ⟨0,0⟩ ⟨128,8⟩ 2) (.leaf ⟨125,73⟩ ⟨128,-8⟩ ⟨0,0⟩ 1)) (.leaf ⟨91,68⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨28,49⟩ ⟨0,0⟩ ⟨64,0⟩ 4) (.splitX2 (.leaf ⟨53,75⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨71,75⟩ ⟨128,24⟩ ⟨0,0⟩ 2))))
private theorem c_1 : checkTwoVarTree true (819200) (557056) (32768) (32768) (573440) (802816) (16384) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitX3 t_0 t_1
private theorem c_2 : checkTwoVarTree true (819200) (557056) (32768) (32768) (557056) (802816) (32768) (16384) t_2 = true := combine_splitX3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY2 (.leaf ⟨109,67⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨95,-86⟩ ⟨0,0⟩ 2))
private theorem c_3 : checkTwoVarTree true (884736) (557056) (32768) (32768) (557056) (802816) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (851968) (557056) (65536) (32768) (557056) (802816) (32768) (16384) t_4 = true := combine_splitX2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨25,19⟩ ⟨46,0⟩ ⟨0,0⟩ 6) (.splitY3 (.leaf ⟨25,19⟩ ⟨43,0⟩ ⟨0,0⟩ 6) (.splitY2 (.splitX2 (.leafQ3 6) (.leaf ⟨51,37⟩ ⟨92,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨50,39⟩ ⟨112,0⟩ ⟨0,0⟩ 2)))) (.leaf ⟨13,9⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_5 : checkTwoVarTree true (851968) (622592) (65536) (32768) (557056) (802816) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (851968) (589824) (65536) (65536) (557056) (802816) (32768) (16384) t_6 = true := combine_splitY2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨21,44⟩ ⟨0,0⟩ ⟨64,8⟩ 7) (.leaf ⟨77,59⟩ ⟨120,8⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨46,69⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨81,60⟩ ⟨140,0⟩ ⟨0,0⟩ 1)))
private theorem c_7 : checkTwoVarTree true (819200) (557056) (32768) (32768) (540672) (827392) (16384) (8192) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨46,39⟩ ⟨20,2⟩ ⟨74,-22⟩ 6) (.leaf ⟨78,53⟩ ⟨120,0⟩ ⟨17,-8⟩ 3)) (.splitX2 (.splitX3 (.leaf ⟨41,74⟩ ⟨0,0⟩ ⟨144,8⟩ 3) (.leaf ⟨37,58⟩ ⟨0,0⟩ ⟨120,0⟩ 3)) (.leaf ⟨46,33⟩ ⟨96,0⟩ ⟨0,0⟩ 2)))
private theorem c_8 : checkTwoVarTree true (819200) (557056) (32768) (32768) (540672) (843776) (16384) (8192) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY3 t_7 t_8
private theorem c_9 : checkTwoVarTree true (819200) (557056) (32768) (32768) (540672) (835584) (16384) (16384) t_9 = true := combine_splitY3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨22,25⟩ ⟨0,0⟩ ⟨48,-4⟩ 3) (.leaf ⟨76,49⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitX2 (.splitX3 (.leaf ⟨49,66⟩ ⟨0,0⟩ ⟨128,-4⟩ 2) (.leaf ⟨43,67⟩ ⟨0,0⟩ ⟨128,8⟩ 2)) (.leaf ⟨46,33⟩ ⟨88,0⟩ ⟨0,0⟩ 2)))
private theorem c_10 : checkTwoVarTree true (819200) (557056) (32768) (32768) (573440) (827392) (16384) (8192) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨47,81⟩ ⟨0,0⟩ ⟨128,6⟩ 3) (.leaf ⟨49,75⟩ ⟨0,0⟩ ⟨128,0⟩ 2))) (.splitX2 (.splitX3 (.leaf ⟨16,22⟩ ⟨0,0⟩ ⟨48,-3⟩ 2) .skip) (.splitX3 (.leaf ⟨37,53⟩ ⟨0,0⟩ ⟨104,-4⟩ 2) (.leaf ⟨39,53⟩ ⟨0,0⟩ ⟨110,-4⟩ 2))))
private theorem c_11 : checkTwoVarTree true (819200) (557056) (32768) (32768) (573440) (843776) (16384) (8192) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY3 t_10 t_11
private theorem c_12 : checkTwoVarTree true (819200) (557056) (32768) (32768) (573440) (835584) (16384) (16384) t_12 = true := combine_splitY3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitX3 t_9 t_12
private theorem c_13 : checkTwoVarTree true (819200) (557056) (32768) (32768) (557056) (835584) (32768) (16384) t_13 = true := combine_splitX3 (by decide) c_9 c_12
private def t_14 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨81,49⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.leaf ⟨79,49⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨53,33⟩ ⟨94,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨53,35⟩ ⟨104,0⟩ ⟨0,0⟩ 4) (.leaf ⟨13,8⟩ ⟨176,0⟩ ⟨0,0⟩ 2)))
private theorem c_14 : checkTwoVarTree true (884736) (557056) (32768) (32768) (557056) (835584) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (851968) (557056) (65536) (32768) (557056) (835584) (32768) (16384) t_15 = true := combine_splitX2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨50,37⟩ ⟨106,0⟩ ⟨0,0⟩ 5) (.leaf ⟨50,39⟩ ⟨120,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨44,35⟩ ⟨120,0⟩ ⟨0,0⟩ 2) (.leaf ⟨51,37⟩ ⟨120,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨25,19⟩ ⟨72,0⟩ ⟨0,0⟩ 4)))
private theorem c_16 : checkTwoVarTree true (819200) (622592) (32768) (32768) (540672) (835584) (16384) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 8) (.leaf ⟨46,33⟩ ⟨100,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨45,35⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨24,41⟩ ⟨0,0⟩ ⟨96,2⟩ 2) (.leafQ3 2)) (.leaf ⟨46,33⟩ ⟨116,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_17 : checkTwoVarTree true (819200) (622592) (32768) (32768) (573440) (835584) (16384) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX3 t_16 t_17
private theorem c_18 : checkTwoVarTree true (819200) (622592) (32768) (32768) (557056) (835584) (32768) (16384) t_18 = true := combine_splitX3 (by decide) c_16 c_17
private def t_19 : TwoVarTree := (.splitX3 (.leaf ⟨13,9⟩ ⟨192,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨13,9⟩ ⟨192,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨13,9⟩ ⟨176,0⟩ ⟨0,0⟩ 3) .skip)))
private theorem c_19 : checkTwoVarTree true (884736) (622592) (32768) (32768) (557056) (835584) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (851968) (622592) (65536) (32768) (557056) (835584) (32768) (16384) t_20 = true := combine_splitX2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitY2 t_15 t_20
private theorem c_21 : checkTwoVarTree true (851968) (589824) (65536) (65536) (557056) (835584) (32768) (16384) t_21 = true := combine_splitY2 (by decide) c_15 c_20
private def t_22 : TwoVarTree := .splitY3 t_6 t_21
private theorem c_22 : checkTwoVarTree true (851968) (589824) (65536) (65536) (557056) (819200) (32768) (32768) t_22 = true := combine_splitY3 (by decide) c_6 c_21
private def t_23 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨128,-34⟩ ⟨0,0⟩ ⟨51,-134⟩ 2) (.leaf ⟨43,55⟩ ⟨0,0⟩ ⟨64,-4⟩ 3)) (.leaf ⟨56,73⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨128,-16⟩ ⟨0,0⟩ ⟨67,-117⟩ 2) (.leafQ3 5))) (.splitX2 (.leafQ3 3) (.leafQ3 4))))
private theorem c_23 : checkTwoVarTree true (819200) (557056) (32768) (32768) (606208) (802816) (16384) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 3)) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 (.leafQ3 5) (.splitX2 .skip (.leafQ3 2))))
private theorem c_24 : checkTwoVarTree true (819200) (557056) (32768) (32768) (638976) (802816) (16384) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX3 t_23 t_24
private theorem c_25 : checkTwoVarTree true (819200) (557056) (32768) (32768) (622592) (802816) (32768) (16384) t_25 = true := combine_splitX3 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.splitY3 (.leaf ⟨27,17⟩ ⟨32,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨128,-4⟩ ⟨109,-75⟩ ⟨0,0⟩ 3) (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨53,35⟩ ⟨80,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))
private theorem c_26 : checkTwoVarTree true (884736) (557056) (32768) (32768) (606208) (802816) (16384) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 5) (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨90,59⟩ ⟨120,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitX2 (.leafQ3 4) (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leafQ3 3) (.leaf ⟨13,8⟩ ⟨176,0⟩ ⟨0,0⟩ 2))))
private theorem c_27 : checkTwoVarTree true (884736) (557056) (32768) (32768) (638976) (802816) (16384) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX3 t_26 t_27
private theorem c_28 : checkTwoVarTree true (884736) (557056) (32768) (32768) (622592) (802816) (32768) (16384) t_28 = true := combine_splitX3 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitX2 t_25 t_28
private theorem c_29 : checkTwoVarTree true (851968) (557056) (65536) (32768) (622592) (802816) (32768) (16384) t_29 = true := combine_splitX2 (by decide) c_25 c_28
private def t_30 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨44,39⟩ ⟨88,4⟩ ⟨0,0⟩ 2) (.leaf ⟨51,37⟩ ⟨84,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨45,35⟩ ⟨92,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 5)) (.splitX2 (.leafQ3 3) (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2))))
private theorem c_30 : checkTwoVarTree true (819200) (622592) (32768) (32768) (606208) (802816) (16384) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 5)) (.splitX2 (.leafQ3 3) (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_31 : checkTwoVarTree true (819200) (622592) (32768) (32768) (638976) (802816) (16384) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX3 t_30 t_31
private theorem c_32 : checkTwoVarTree true (819200) (622592) (32768) (32768) (622592) (802816) (32768) (16384) t_32 = true := combine_splitX3 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨13,9⟩ ⟨176,0⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.splitY2 (.leaf ⟨13,9⟩ ⟨176,0⟩ ⟨0,0⟩ 3) .skip) (.splitY2 (.splitX2 (.leafQ3 4) .skip) .skip)))
private theorem c_33 : checkTwoVarTree true (884736) (622592) (32768) (32768) (622592) (802816) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX2 t_32 t_33
private theorem c_34 : checkTwoVarTree true (851968) (622592) (65536) (32768) (622592) (802816) (32768) (16384) t_34 = true := combine_splitX2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitY2 t_29 t_34
private theorem c_35 : checkTwoVarTree true (851968) (589824) (65536) (65536) (622592) (802816) (32768) (16384) t_35 = true := combine_splitY2 (by decide) c_29 c_34
private def t_36 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨39,67⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitX2 (.leafQ3 4) (.splitX3 (.leafQ3 4) (.leafQ3 2)))) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨33,46⟩ ⟨0,0⟩ ⟨104,0⟩ 8)))) (.splitY3 (.splitY2 .skip (.leafQ3 3)) .skip))
private theorem c_36 : checkTwoVarTree true (819200) (557056) (32768) (32768) (622592) (835584) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨79,49⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨53,35⟩ ⟨96,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨39,67⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨48,31⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨13,8⟩ ⟨176,0⟩ ⟨0,0⟩ 2))))
private theorem c_37 : checkTwoVarTree true (884736) (557056) (32768) (32768) (606208) (835584) (16384) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨67,86⟩ ⟨14,5⟩ ⟨128,0⟩ 5) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 (.splitX2 (.leaf ⟨9,12⟩ ⟨0,0⟩ ⟨128,0⟩ 7) (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 2) .skip) .skip)) (.splitX2 (.leafQ3 3) (.leafQ3 4))))
private theorem c_38 : checkTwoVarTree true (884736) (557056) (32768) (32768) (638976) (835584) (16384) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitX3 t_37 t_38
private theorem c_39 : checkTwoVarTree true (884736) (557056) (32768) (32768) (622592) (835584) (32768) (16384) t_39 = true := combine_splitX3 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitX2 t_36 t_39
private theorem c_40 : checkTwoVarTree true (851968) (557056) (65536) (32768) (622592) (835584) (32768) (16384) t_40 = true := combine_splitX2 (by decide) c_36 c_39
private def t_41 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 (.leafQ3 3) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_41 : checkTwoVarTree true (819200) (622592) (32768) (32768) (606208) (835584) (16384) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.leafQ3 3) (.leafQ3 3)))
private theorem c_42 : checkTwoVarTree true (819200) (622592) (32768) (32768) (638976) (835584) (16384) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX3 t_41 t_42
private theorem c_43 : checkTwoVarTree true (819200) (622592) (32768) (32768) (622592) (835584) (32768) (16384) t_43 = true := combine_splitX3 (by decide) c_41 c_42
private def t_44 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨13,9⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip) (.splitY2 (.splitX2 (.leafQ3 3) .skip) .skip)) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) .skip) .skip) (.splitY2 (.splitX2 (.leafQ3 2) .skip) .skip)))
private theorem c_44 : checkTwoVarTree true (884736) (622592) (32768) (32768) (622592) (835584) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitX2 t_43 t_44
private theorem c_45 : checkTwoVarTree true (851968) (622592) (65536) (32768) (622592) (835584) (32768) (16384) t_45 = true := combine_splitX2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := .splitY2 t_40 t_45
private theorem c_46 : checkTwoVarTree true (851968) (589824) (65536) (65536) (622592) (835584) (32768) (16384) t_46 = true := combine_splitY2 (by decide) c_40 c_45
private def t_47 : TwoVarTree := .splitY3 t_35 t_46
private theorem c_47 : checkTwoVarTree true (851968) (589824) (65536) (65536) (622592) (819200) (32768) (32768) t_47 = true := combine_splitY3 (by decide) c_35 c_46
private def t_48 : TwoVarTree := .splitX3 t_22 t_47
private theorem c_48 : checkTwoVarTree true (851968) (589824) (65536) (65536) (589824) (819200) (65536) (32768) t_48 = true := combine_splitX3 (by decide) c_22 c_47
private def t_49 : TwoVarTree := .skip
private theorem c_49 : checkTwoVarTree true (983040) (589824) (65536) (65536) (589824) (819200) (65536) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitX2 t_48 t_49
private theorem c_50 : checkTwoVarTree true (917504) (589824) (131072) (65536) (589824) (819200) (65536) (32768) t_50 = true := combine_splitX2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.splitX3 (.leaf ⟨49,90⟩ ⟨28,15⟩ ⟨128,8⟩ 4) (.leaf ⟨45,81⟩ ⟨28,14⟩ ⟨120,8⟩ 3)) (.splitX3 (.leaf ⟨89,63⟩ ⟨112,2⟩ ⟨92,-41⟩ 3) .skip))) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨33,65⟩ ⟨12,6⟩ ⟨128,8⟩ 5) (.leaf ⟨21,42⟩ ⟨14,6⟩ ⟨80,8⟩ 3)) .skip) (.splitY3 (.leaf ⟨46,33⟩ ⟨116,0⟩ ⟨0,0⟩ 6) (.splitX3 (.leaf ⟨16,47⟩ ⟨41,29⟩ ⟨56,12⟩ 2) (.leaf ⟨56,105⟩ ⟨107,54⟩ ⟨144,8⟩ 3)))))
private theorem c_51 : checkTwoVarTree true (819200) (557056) (32768) (32768) (540672) (868352) (16384) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨115,75⟩ ⟨70,0⟩ ⟨149,-68⟩ 2) .skip)) (.splitX2 .skip (.leaf ⟨30,59⟩ ⟨33,18⟩ ⟨144,16⟩ 7))) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨31,80⟩ ⟨30,21⟩ ⟨160,32⟩ 3))))
private theorem c_52 : checkTwoVarTree true (819200) (557056) (32768) (32768) (573440) (868352) (16384) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX3 t_51 t_52
private theorem c_53 : checkTwoVarTree true (819200) (557056) (32768) (32768) (557056) (868352) (32768) (16384) t_53 = true := combine_splitX3 (by decide) c_51 c_52
private def t_54 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨48,29⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨24,15⟩ ⟨64,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitX3 (.leaf ⟨25,36⟩ ⟨13,5⟩ ⟨52,-2⟩ 2) (.leaf ⟨16,41⟩ ⟨0,0⟩ ⟨64,16⟩ 4)) (.splitX3 (.leaf ⟨92,57⟩ ⟨56,0⟩ ⟨116,-55⟩ 2) (.leaf ⟨46,69⟩ ⟨0,0⟩ ⟨144,0⟩ 4)))) (.splitY2 (.leaf ⟨55,32⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_54 : checkTwoVarTree true (884736) (540672) (32768) (16384) (557056) (868352) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨48,31⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨3,2⟩ ⟨8,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨13,8⟩ ⟨176,0⟩ ⟨0,0⟩ 2))
private theorem c_55 : checkTwoVarTree true (884736) (573440) (32768) (16384) (557056) (868352) (32768) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitY2 t_54 t_55
private theorem c_56 : checkTwoVarTree true (884736) (557056) (32768) (32768) (557056) (868352) (32768) (16384) t_56 = true := combine_splitY2 (by decide) c_54 c_55
private def t_57 : TwoVarTree := .splitX2 t_53 t_56
private theorem c_57 : checkTwoVarTree true (851968) (557056) (65536) (32768) (557056) (868352) (32768) (16384) t_57 = true := combine_splitX2 (by decide) c_53 c_56
private def t_58 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨21,42⟩ ⟨0,0⟩ ⟨104,8⟩ 4) (.leaf ⟨22,45⟩ ⟨0,0⟩ ⟨112,8⟩ 3)) (.leaf ⟨46,33⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨25,21⟩ ⟨88,0⟩ ⟨0,0⟩ 2) (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_58 : checkTwoVarTree true (819200) (622592) (32768) (32768) (540672) (860160) (16384) (8192) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨19,41⟩ ⟨10,6⟩ ⟨104,12⟩ 7) (.splitY3 (.leaf ⟨21,34⟩ ⟨0,0⟩ ⟨100,0⟩ 3) .skip)) (.leaf ⟨25,18⟩ ⟨84,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitX3 (.leaf ⟨24,19⟩ ⟨92,0⟩ ⟨0,0⟩ 2) (.leaf ⟨3,8⟩ ⟨0,0⟩ ⟨24,4⟩ 3)) (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_59 : checkTwoVarTree true (819200) (622592) (32768) (32768) (540672) (876544) (16384) (8192) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitY3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (819200) (622592) (32768) (32768) (540672) (868352) (16384) (16384) t_60 = true := combine_splitY3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨12,21⟩ ⟨0,0⟩ ⟨64,0⟩ 5) (.splitX3 (.leaf ⟨46,33⟩ ⟨116,0⟩ ⟨14,-6⟩ 2) (.leaf ⟨25,38⟩ ⟨0,0⟩ ⟨104,0⟩ 2))) (.splitX2 (.leafQ3 3) (.leafQ3 5))) (.splitY2 (.splitX2 .skip (.leaf ⟨24,43⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitX2 (.leafQ3 5) (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_61 : checkTwoVarTree true (819200) (622592) (32768) (32768) (573440) (868352) (16384) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitX3 t_60 t_61
private theorem c_62 : checkTwoVarTree true (819200) (622592) (32768) (32768) (557056) (868352) (32768) (16384) t_62 = true := combine_splitX3 (by decide) c_60 c_61
private def t_63 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨13,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip) .skip)
private theorem c_63 : checkTwoVarTree true (884736) (622592) (32768) (32768) (557056) (868352) (32768) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitX2 t_62 t_63
private theorem c_64 : checkTwoVarTree true (851968) (622592) (65536) (32768) (557056) (868352) (32768) (16384) t_64 = true := combine_splitX2 (by decide) c_62 c_63
private def t_65 : TwoVarTree := .splitY2 t_57 t_64
private theorem c_65 : checkTwoVarTree true (851968) (589824) (65536) (65536) (557056) (868352) (32768) (16384) t_65 = true := combine_splitY2 (by decide) c_57 c_64
private def t_66 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 (.leaf ⟨53,36⟩ ⟨64,0⟩ ⟨85,-39⟩ 3) .skip) .skip))) .skip)
private theorem c_66 : checkTwoVarTree true (819200) (557056) (32768) (32768) (557056) (901120) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨32,19⟩ ⟨28,0⟩ ⟨41,-21⟩ 5) (.leaf ⟨46,29⟩ ⟨58,0⟩ ⟨42,-21⟩ 2)) (.splitX3 (.leaf ⟨58,36⟩ ⟨48,0⟩ ⟨81,-42⟩ 5) .skip)) (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY3 (.leaf ⟨91,60⟩ ⟨112,0⟩ ⟨116,-55⟩ 3) (.leaf ⟨91,60⟩ ⟨108,0⟩ ⟨123,-60⟩ 3)) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨14,-7⟩ 2)))
private theorem c_67 : checkTwoVarTree true (884736) (557056) (32768) (32768) (540672) (901120) (16384) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.splitX3 (.leaf ⟨43,67⟩ ⟨11,6⟩ ⟨128,0⟩ 5) .skip) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨114,-57⟩ 6) .skip)) .skip) (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨117,-52⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨58,-27⟩ 3)))
private theorem c_68 : checkTwoVarTree true (884736) (557056) (32768) (32768) (573440) (901120) (16384) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitX3 t_67 t_68
private theorem c_69 : checkTwoVarTree true (884736) (557056) (32768) (32768) (557056) (901120) (32768) (16384) t_69 = true := combine_splitX3 (by decide) c_67 c_68
private def t_70 : TwoVarTree := .splitX2 t_66 t_69
private theorem c_70 : checkTwoVarTree true (851968) (557056) (65536) (32768) (557056) (901120) (32768) (16384) t_70 = true := combine_splitX2 (by decide) c_66 c_69
private def t_71 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY2 .skip (.leaf ⟨13,23⟩ ⟨9,4⟩ ⟨72,0⟩ 6)) .skip) (.splitX3 (.leaf ⟨26,19⟩ ⟨22,0⟩ ⟨59,-25⟩ 3) (.leaf ⟨33,55⟩ ⟨54,23⟩ ⟨176,0⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨13,25⟩ ⟨23,10⟩ ⟨96,4⟩ 3) (.leaf ⟨17,27⟩ ⟨13,5⟩ ⟨160,0⟩ 3)) (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_71 : checkTwoVarTree true (819200) (622592) (32768) (32768) (540672) (892928) (16384) (8192) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨52,38⟩ ⟨38,0⟩ ⟨141,-59⟩ 4) .skip)) (.splitX2 (.splitX3 (.leaf ⟨15,32⟩ ⟨38,19⟩ ⟨200,16⟩ 4) .skip) (.splitX3 (.leaf ⟨0,0⟩ ⟨52,21⟩ ⟨128,0⟩ 7) .skip)))
private theorem c_72 : checkTwoVarTree true (819200) (622592) (32768) (32768) (540672) (909312) (16384) (8192) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitY3 t_71 t_72
private theorem c_73 : checkTwoVarTree true (819200) (622592) (32768) (32768) (540672) (901120) (16384) (16384) t_73 = true := combine_splitY3 (by decide) c_71 c_72
private def t_74 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨3,6⟩ ⟨0,0⟩ ⟨32,0⟩ 8) .skip)) (.splitX2 (.leaf ⟨8,13⟩ ⟨0,0⟩ ⟨144,0⟩ 4) (.leaf ⟨8,13⟩ ⟨0,0⟩ ⟨144,0⟩ 6))) .skip)
private theorem c_74 : checkTwoVarTree true (819200) (622592) (32768) (32768) (573440) (901120) (16384) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitX3 t_73 t_74
private theorem c_75 : checkTwoVarTree true (819200) (622592) (32768) (32768) (557056) (901120) (32768) (16384) t_75 = true := combine_splitX3 (by decide) c_73 c_74
private def t_76 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨7,-3⟩ 2) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨118,-49⟩ 2) .skip)) .skip) .skip)
private theorem c_76 : checkTwoVarTree true (884736) (622592) (32768) (32768) (557056) (901120) (32768) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitX2 t_75 t_76
private theorem c_77 : checkTwoVarTree true (851968) (622592) (65536) (32768) (557056) (901120) (32768) (16384) t_77 = true := combine_splitX2 (by decide) c_75 c_76
private def t_78 : TwoVarTree := .splitY2 t_70 t_77
private theorem c_78 : checkTwoVarTree true (851968) (589824) (65536) (65536) (557056) (901120) (32768) (16384) t_78 = true := combine_splitY2 (by decide) c_70 c_77
private def t_79 : TwoVarTree := .splitY3 t_65 t_78
private theorem c_79 : checkTwoVarTree true (851968) (589824) (65536) (65536) (557056) (884736) (32768) (32768) t_79 = true := combine_splitY3 (by decide) c_65 c_78
private def t_80 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨37,52⟩ ⟨6,3⟩ ⟨200,0⟩ 4)) .skip) .skip) (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨61,90⟩ ⟨51,23⟩ ⟨176,0⟩ 3) (.splitX2 (.splitX3 (.leaf ⟨20,29⟩ ⟨6,3⟩ ⟨64,0⟩ 2) (.leaf ⟨9,12⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 2))) .skip) .skip)) (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 6) (.leafQ3 3)) .skip) .skip) (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 2) .skip) .skip) .skip) .skip))) .skip)
private theorem c_80 : checkTwoVarTree true (851968) (589824) (65536) (65536) (622592) (884736) (32768) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitX3 t_79 t_80
private theorem c_81 : checkTwoVarTree true (851968) (589824) (65536) (65536) (589824) (884736) (65536) (32768) t_81 = true := combine_splitX3 (by decide) c_79 c_80
private def t_82 : TwoVarTree := .skip
private theorem c_82 : checkTwoVarTree true (983040) (589824) (65536) (65536) (589824) (884736) (65536) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitX2 t_81 t_82
private theorem c_83 : checkTwoVarTree true (917504) (589824) (131072) (65536) (589824) (884736) (65536) (32768) t_83 = true := combine_splitX2 (by decide) c_81 c_82
private def t_84 : TwoVarTree := .splitY3 t_50 t_83
private theorem c_84 : checkTwoVarTree true (917504) (589824) (131072) (65536) (589824) (851968) (65536) (65536) t_84 = true := combine_splitY3 (by decide) c_50 c_83
private def t_85 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leafQ3 2))) .skip) .skip)
private theorem c_85 : checkTwoVarTree true (819200) (557056) (32768) (32768) (688128) (802816) (32768) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 4)) (.splitX2 (.leafQ3 3) (.leaf ⟨13,8⟩ ⟨176,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_86 : checkTwoVarTree true (884736) (557056) (32768) (32768) (671744) (802816) (16384) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 2) (.leafQ3 3))) .skip)
private theorem c_87 : checkTwoVarTree true (884736) (557056) (32768) (32768) (704512) (802816) (16384) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitX3 t_86 t_87
private theorem c_88 : checkTwoVarTree true (884736) (557056) (32768) (32768) (688128) (802816) (32768) (16384) t_88 = true := combine_splitX3 (by decide) c_86 c_87
private def t_89 : TwoVarTree := .splitX2 t_85 t_88
private theorem c_89 : checkTwoVarTree true (851968) (557056) (65536) (32768) (688128) (802816) (32768) (16384) t_89 = true := combine_splitX2 (by decide) c_85 c_88
private def t_90 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 (.leafQ3 3) (.leafQ3 6))) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) .skip))
private theorem c_90 : checkTwoVarTree true (819200) (622592) (32768) (32768) (688128) (802816) (32768) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) .skip) .skip) (.splitY2 (.splitX2 (.leafQ3 3) .skip) .skip)) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) .skip) .skip) .skip))
private theorem c_91 : checkTwoVarTree true (884736) (622592) (32768) (32768) (688128) (802816) (32768) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitX2 t_90 t_91
private theorem c_92 : checkTwoVarTree true (851968) (622592) (65536) (32768) (688128) (802816) (32768) (16384) t_92 = true := combine_splitX2 (by decide) c_90 c_91
private def t_93 : TwoVarTree := .splitY2 t_89 t_92
private theorem c_93 : checkTwoVarTree true (851968) (589824) (65536) (65536) (688128) (802816) (32768) (16384) t_93 = true := combine_splitY2 (by decide) c_89 c_92
private def t_94 : TwoVarTree := .skip
private theorem c_94 : checkTwoVarTree true (851968) (589824) (65536) (65536) (688128) (835584) (32768) (16384) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitY3 t_93 t_94
private theorem c_95 : checkTwoVarTree true (851968) (589824) (65536) (65536) (688128) (819200) (32768) (32768) t_95 = true := combine_splitY3 (by decide) c_93 c_94
private def t_96 : TwoVarTree := .skip
private theorem c_96 : checkTwoVarTree true (851968) (589824) (65536) (65536) (753664) (819200) (32768) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitX3 t_95 t_96
private theorem c_97 : checkTwoVarTree true (851968) (589824) (65536) (65536) (720896) (819200) (65536) (32768) t_97 = true := combine_splitX3 (by decide) c_95 c_96
private def t_98 : TwoVarTree := .skip
private theorem c_98 : checkTwoVarTree true (983040) (589824) (65536) (65536) (720896) (819200) (65536) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitX2 t_97 t_98
private theorem c_99 : checkTwoVarTree true (917504) (589824) (131072) (65536) (720896) (819200) (65536) (32768) t_99 = true := combine_splitX2 (by decide) c_97 c_98
private def t_100 : TwoVarTree := .skip
private theorem c_100 : checkTwoVarTree true (917504) (589824) (131072) (65536) (720896) (884736) (65536) (32768) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitY3 t_99 t_100
private theorem c_101 : checkTwoVarTree true (917504) (589824) (131072) (65536) (720896) (851968) (65536) (65536) t_101 = true := combine_splitY3 (by decide) c_99 c_100
private def t_102 : TwoVarTree := .splitX3 t_84 t_101
private theorem c_102 : checkTwoVarTree true (917504) (589824) (131072) (65536) (655360) (851968) (131072) (65536) t_102 = true := combine_splitX3 (by decide) c_84 c_101
private def t_103 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 4) (.leaf ⟨6,5⟩ ⟨136,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitY2 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 3) (.leaf ⟨6,5⟩ ⟨136,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitY2 (.leaf ⟨6,5⟩ ⟨96,0⟩ ⟨0,0⟩ 3) (.leaf ⟨6,5⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.leaf ⟨6,5⟩ ⟨128,0⟩ ⟨0,0⟩ 2))))) .skip)
private theorem c_103 : checkTwoVarTree true (851968) (688128) (65536) (32768) (557056) (819200) (32768) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.leaf ⟨6,5⟩ ⟨136,0⟩ ⟨0,0⟩ 1)) (.splitY2 (.leaf ⟨6,5⟩ ⟨64,0⟩ ⟨0,0⟩ 7) (.leaf ⟨6,5⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 5) .skip) (.leaf ⟨6,5⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.leaf ⟨6,5⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))) .skip)
private theorem c_104 : checkTwoVarTree true (851968) (688128) (65536) (32768) (622592) (802816) (32768) (16384) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.leaf ⟨6,5⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leafQ3 2) .skip) (.leaf ⟨6,5⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) .skip) (.leaf ⟨6,5⟩ ⟨64,0⟩ ⟨0,0⟩ 5)) (.splitY2 (.leafQ3 3) (.splitX2 (.leafQ3 2) .skip)))) .skip)
private theorem c_105 : checkTwoVarTree true (851968) (688128) (65536) (32768) (622592) (835584) (32768) (16384) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .splitY3 t_104 t_105
private theorem c_106 : checkTwoVarTree true (851968) (688128) (65536) (32768) (622592) (819200) (32768) (32768) t_106 = true := combine_splitY3 (by decide) c_104 c_105
private def t_107 : TwoVarTree := .splitX3 t_103 t_106
private theorem c_107 : checkTwoVarTree true (851968) (688128) (65536) (32768) (589824) (819200) (65536) (32768) t_107 = true := combine_splitX3 (by decide) c_103 c_106
private def t_108 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.leaf ⟨6,5⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨6,5⟩ ⟨32,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨6,5⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) .skip) (.leaf ⟨6,5⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leafQ3 3) (.leafQ3 5)))) .skip)
private theorem c_108 : checkTwoVarTree true (851968) (688128) (65536) (32768) (557056) (868352) (32768) (16384) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨6,5⟩ ⟨32,0⟩ ⟨0,0⟩ 2) .skip) (.leafQ3 5)) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨3,6⟩ ⟨0,0⟩ ⟨64,4⟩ 5) .skip) .skip) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨13,-5⟩ 4))) (.splitY3 (.leafQ3 5) .skip)) .skip)
private theorem c_109 : checkTwoVarTree true (851968) (688128) (65536) (32768) (557056) (901120) (32768) (16384) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitY3 t_108 t_109
private theorem c_110 : checkTwoVarTree true (851968) (688128) (65536) (32768) (557056) (884736) (32768) (32768) t_110 = true := combine_splitY3 (by decide) c_108 c_109
private def t_111 : TwoVarTree := (.splitY3 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 8)) .skip) .skip) .skip) .skip)
private theorem c_111 : checkTwoVarTree true (851968) (688128) (65536) (32768) (622592) (884736) (32768) (32768) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := .splitX3 t_110 t_111
private theorem c_112 : checkTwoVarTree true (851968) (688128) (65536) (32768) (589824) (884736) (65536) (32768) t_112 = true := combine_splitX3 (by decide) c_110 c_111
private def t_113 : TwoVarTree := .splitY3 t_107 t_112
private theorem c_113 : checkTwoVarTree true (851968) (688128) (65536) (32768) (589824) (851968) (65536) (65536) t_113 = true := combine_splitY3 (by decide) c_107 c_112
private def t_114 : TwoVarTree := .skip
private theorem c_114 : checkTwoVarTree true (851968) (753664) (65536) (32768) (589824) (851968) (65536) (65536) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := .splitY2 t_113 t_114
private theorem c_115 : checkTwoVarTree true (851968) (720896) (65536) (65536) (589824) (851968) (65536) (65536) t_115 = true := combine_splitY2 (by decide) c_113 c_114
private def t_116 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.splitX2 (.leafQ3 3) .skip)) (.splitY2 (.splitX2 (.leafQ3 2) .skip) (.splitX2 (.leafQ3 2) .skip))) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) .skip) (.splitX2 (.leafQ3 2) .skip)) .skip)) .skip) .skip) .skip) .skip) .skip)
private theorem c_116 : checkTwoVarTree true (851968) (720896) (65536) (65536) (720896) (851968) (65536) (65536) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := .splitX3 t_115 t_116
private theorem c_117 : checkTwoVarTree true (851968) (720896) (65536) (65536) (655360) (851968) (131072) (65536) t_117 = true := combine_splitX3 (by decide) c_115 c_116
private def t_118 : TwoVarTree := .skip
private theorem c_118 : checkTwoVarTree true (983040) (720896) (65536) (65536) (655360) (851968) (131072) (65536) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := .splitX2 t_117 t_118
private theorem c_119 : checkTwoVarTree true (917504) (720896) (131072) (65536) (655360) (851968) (131072) (65536) t_119 = true := combine_splitX2 (by decide) c_117 c_118
private def t_120 : TwoVarTree := .splitY2 t_102 t_119
private theorem c_120 : checkTwoVarTree true (917504) (655360) (131072) (131072) (655360) (851968) (131072) (65536) t_120 = true := combine_splitY2 (by decide) c_102 c_119

def s3_tree_397 : TwoVarTree := t_120
theorem s3_cert_397 : checkTwoVarTree true (917504) (655360) (131072) (131072) (655360) (851968) (131072) (65536) s3_tree_397 = true := c_120

end DualSmale
