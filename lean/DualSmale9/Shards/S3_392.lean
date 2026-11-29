import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨89,141⟩ ⟨128,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨51,90⟩ ⟨128,6⟩ ⟨0,0⟩ 1) (.leaf ⟨47,-8⟩ ⟨30,-68⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨71,118⟩ ⟨128,2⟩ ⟨0,0⟩ 1) (.leaf ⟨31,70⟩ ⟨144,24⟩ ⟨0,0⟩ 2))) (.splitY2 (.leaf ⟨120,-16⟩ ⟨77,-133⟩ ⟨0,0⟩ 2) (.leaf ⟨38,51⟩ ⟨96,0⟩ ⟨0,0⟩ 1)))
private theorem c_0 : checkTwoVarTree true (589824) (819200) (65536) (32768) (589824) (589824) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.leaf ⟨136,-24⟩ ⟨54,-131⟩ ⟨0,0⟩ 3)
private theorem c_1 : checkTwoVarTree true (557056) (819200) (32768) (32768) (688128) (557056) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.leaf ⟨128,0⟩ ⟨53,-112⟩ ⟨0,0⟩ 6) (.leaf ⟨47,115⟩ ⟨128,18⟩ ⟨0,0⟩ 2))
private theorem c_2 : checkTwoVarTree true (557056) (819200) (32768) (32768) (753664) (540672) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨60,-4⟩ ⟨31,-58⟩ ⟨0,0⟩ 2) (.leaf ⟨51,92⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitY2 (.leaf ⟨128,-12⟩ ⟨61,-114⟩ ⟨11,-11⟩ 3) (.leaf ⟨51,86⟩ ⟨128,8⟩ ⟨0,0⟩ 2)) (.splitY2 (.leaf ⟨71,59⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.splitX2 (.leaf ⟨19,38⟩ ⟨66,8⟩ ⟨0,0⟩ 2) (.leaf ⟨53,84⟩ ⟨144,8⟩ ⟨0,0⟩ 1)))))
private theorem c_3 : checkTwoVarTree true (557056) (819200) (32768) (32768) (753664) (573440) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY3 t_2 t_3
private theorem c_4 : checkTwoVarTree true (557056) (819200) (32768) (32768) (753664) (557056) (32768) (32768) t_4 = true := combine_splitY3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitX3 t_1 t_4
private theorem c_5 : checkTwoVarTree true (557056) (819200) (32768) (32768) (720896) (557056) (65536) (32768) t_5 = true := combine_splitX3 (by decide) c_1 c_4
private def t_6 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨78,105⟩ ⟨104,0⟩ ⟨0,0⟩ 1) (.splitX2 (.leaf ⟨112,-18⟩ ⟨56,-111⟩ ⟨0,0⟩ 2) (.leaf ⟨40,50⟩ ⟨64,-1⟩ ⟨0,0⟩ 2))) (.splitX3 (.leaf ⟨65,87⟩ ⟨104,0⟩ ⟨0,0⟩ 1) (.leaf ⟨57,76⟩ ⟨120,0⟩ ⟨0,0⟩ 4)))
private theorem c_6 : checkTwoVarTree true (622592) (819200) (32768) (32768) (720896) (557056) (65536) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (589824) (819200) (65536) (32768) (720896) (557056) (65536) (32768) t_7 = true := combine_splitX2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨50,79⟩ ⟨144,0⟩ ⟨0,0⟩ 2) (.leaf ⟨53,73⟩ ⟨128,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨31,68⟩ ⟨120,16⟩ ⟨0,0⟩ 2))
private theorem c_8 : checkTwoVarTree true (557056) (819200) (32768) (32768) (688128) (606208) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨31,52⟩ ⟨104,4⟩ ⟨0,0⟩ 2) (.leaf ⟨34,59⟩ ⟨128,4⟩ ⟨0,0⟩ 1)) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨15,22⟩ ⟨48,0⟩ ⟨0,0⟩ 1) (.leaf ⟨16,30⟩ ⟨56,7⟩ ⟨0,0⟩ 1)) (.leaf ⟨34,59⟩ ⟨128,6⟩ ⟨0,0⟩ 2)) (.splitY2 (.leaf ⟨39,51⟩ ⟨4,0⟩ ⟨124,12⟩ 2) (.leaf ⟨31,46⟩ ⟨120,-4⟩ ⟨0,0⟩ 3))))
private theorem c_9 : checkTwoVarTree true (557056) (819200) (32768) (32768) (688128) (638976) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY3 t_8 t_9
private theorem c_10 : checkTwoVarTree true (557056) (819200) (32768) (32768) (688128) (622592) (32768) (32768) t_10 = true := combine_splitY3 (by decide) c_8 c_9
private def t_11 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨37,55⟩ ⟨112,4⟩ ⟨0,0⟩ 1) (.leaf ⟨39,49⟩ ⟨98,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨17,23⟩ ⟨52,0⟩ ⟨0,0⟩ 2))
private theorem c_11 : checkTwoVarTree true (622592) (819200) (32768) (32768) (688128) (622592) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX2 t_10 t_11
private theorem c_12 : checkTwoVarTree true (589824) (819200) (65536) (32768) (688128) (622592) (32768) (32768) t_12 = true := combine_splitX2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨112,-16⟩ ⟨55,-115⟩ ⟨21,-24⟩ 2) (.leaf ⟨31,66⟩ ⟨112,16⟩ ⟨0,0⟩ 2)) (.splitY2 (.leaf ⟨57,48⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.leaf ⟨31,62⟩ ⟨124,14⟩ ⟨0,0⟩ 5)))
private theorem c_13 : checkTwoVarTree true (557056) (819200) (32768) (32768) (737280) (606208) (16384) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨58,55⟩ ⟨0,0⟩ ⟨128,8⟩ 2) (.splitX2 (.leafQ3 3) (.leaf ⟨35,59⟩ ⟨112,4⟩ ⟨0,0⟩ 1))) (.splitY2 (.leaf ⟨21,19⟩ ⟨0,0⟩ ⟨52,2⟩ 3) (.splitX2 (.leafQ3 2) (.leafQ3 4))))
private theorem c_14 : checkTwoVarTree true (557056) (819200) (32768) (32768) (770048) (606208) (16384) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX3 t_13 t_14
private theorem c_15 : checkTwoVarTree true (557056) (819200) (32768) (32768) (753664) (606208) (32768) (16384) t_15 = true := combine_splitX3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨57,77⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨38,51⟩ ⟨96,0⟩ ⟨0,0⟩ 1)) (.splitY3 (.splitY2 (.leaf ⟨57,81⟩ ⟨128,2⟩ ⟨0,0⟩ 4) (.leaf ⟨38,51⟩ ⟨96,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨37,49⟩ ⟨96,-2⟩ ⟨0,0⟩ 2) (.leaf ⟨39,49⟩ ⟨90,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨17,23⟩ ⟨48,0⟩ ⟨0,0⟩ 3))))
private theorem c_16 : checkTwoVarTree true (622592) (819200) (32768) (32768) (753664) (606208) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (589824) (819200) (65536) (32768) (753664) (606208) (32768) (16384) t_17 = true := combine_splitX2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨41,43⟩ ⟨0,0⟩ ⟨112,0⟩ 2) (.splitX2 (.leafQ3 3) (.leaf ⟨16,23⟩ ⟨56,0⟩ ⟨0,0⟩ 1))) (.splitY2 (.leaf ⟨41,45⟩ ⟨0,0⟩ ⟨132,10⟩ 5) (.splitX2 (.leafQ3 2) (.leafQ3 4))))
private theorem c_18 : checkTwoVarTree true (557056) (819200) (32768) (32768) (737280) (638976) (16384) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨42,35⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_19 : checkTwoVarTree true (557056) (819200) (32768) (32768) (770048) (638976) (16384) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX3 t_18 t_19
private theorem c_20 : checkTwoVarTree true (557056) (819200) (32768) (32768) (753664) (638976) (32768) (16384) t_20 = true := combine_splitX3 (by decide) c_18 c_19
private def t_21 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨38,59⟩ ⟨112,8⟩ ⟨0,0⟩ 3) (.leaf ⟨38,51⟩ ⟨112,0⟩ ⟨0,0⟩ 1)) (.splitY2 (.splitX2 (.leaf ⟨33,44⟩ ⟨104,-2⟩ ⟨0,0⟩ 2) (.leaf ⟨35,44⟩ ⟨98,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨38,51⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_21 : checkTwoVarTree true (622592) (819200) (32768) (32768) (737280) (638976) (16384) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨35,44⟩ ⟨94,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leafQ3 5) (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 2))))
private theorem c_22 : checkTwoVarTree true (622592) (819200) (32768) (32768) (770048) (638976) (16384) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX3 t_21 t_22
private theorem c_23 : checkTwoVarTree true (622592) (819200) (32768) (32768) (753664) (638976) (32768) (16384) t_23 = true := combine_splitX3 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitX2 t_20 t_23
private theorem c_24 : checkTwoVarTree true (589824) (819200) (65536) (32768) (753664) (638976) (32768) (16384) t_24 = true := combine_splitX2 (by decide) c_20 c_23
private def t_25 : TwoVarTree := .splitY3 t_17 t_24
private theorem c_25 : checkTwoVarTree true (589824) (819200) (65536) (32768) (753664) (622592) (32768) (32768) t_25 = true := combine_splitY3 (by decide) c_17 c_24
private def t_26 : TwoVarTree := .splitX3 t_12 t_25
private theorem c_26 : checkTwoVarTree true (589824) (819200) (65536) (32768) (720896) (622592) (65536) (32768) t_26 = true := combine_splitX3 (by decide) c_12 c_25
private def t_27 : TwoVarTree := .splitY3 t_7 t_26
private theorem c_27 : checkTwoVarTree true (589824) (819200) (65536) (32768) (720896) (589824) (65536) (65536) t_27 = true := combine_splitY3 (by decide) c_7 c_26
private def t_28 : TwoVarTree := .splitX3 t_0 t_27
private theorem c_28 : checkTwoVarTree true (589824) (819200) (65536) (32768) (655360) (589824) (131072) (65536) t_28 = true := combine_splitX3 (by decide) c_0 c_27
private def t_29 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨31,48⟩ ⟨108,0⟩ ⟨0,0⟩ 2) (.leaf ⟨8,13⟩ ⟨160,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨9,13⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_29 : checkTwoVarTree true (589824) (884736) (65536) (32768) (589824) (589824) (65536) (65536) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨51,80⟩ ⟨120,0⟩ ⟨0,0⟩ 1) (.splitX2 (.leaf ⟨38,69⟩ ⟨128,4⟩ ⟨0,0⟩ 3) (.leaf ⟨35,53⟩ ⟨96,0⟩ ⟨0,0⟩ 2))) (.splitX3 (.leaf ⟨8,13⟩ ⟨160,0⟩ ⟨0,0⟩ 2) (.splitX2 (.splitY2 (.leaf ⟨12,17⟩ ⟨64,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨11,22⟩ ⟨144,16⟩ ⟨0,0⟩ 4)) (.leaf ⟨8,13⟩ ⟨176,0⟩ ⟨0,0⟩ 3))))
private theorem c_30 : checkTwoVarTree true (557056) (884736) (32768) (32768) (720896) (557056) (65536) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨17,30⟩ ⟨80,2⟩ ⟨0,0⟩ 2) (.leaf ⟨9,14⟩ ⟨36,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨8,13⟩ ⟨160,0⟩ ⟨0,0⟩ 4))
private theorem c_31 : checkTwoVarTree true (557056) (884736) (32768) (32768) (688128) (622592) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY2 (.leaf ⟨34,53⟩ ⟨120,0⟩ ⟨0,0⟩ 2) (.leaf ⟨8,13⟩ ⟨160,0⟩ ⟨0,0⟩ 3))
private theorem c_32 : checkTwoVarTree true (557056) (884736) (32768) (32768) (737280) (606208) (16384) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨31,48⟩ ⟨108,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨3,6⟩ ⟨64,8⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨35,53⟩ ⟨128,0⟩ ⟨0,0⟩ 1)) (.splitX2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))))
private theorem c_33 : checkTwoVarTree true (557056) (884736) (32768) (32768) (770048) (606208) (16384) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX3 t_32 t_33
private theorem c_34 : checkTwoVarTree true (557056) (884736) (32768) (32768) (753664) (606208) (32768) (16384) t_34 = true := combine_splitX3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨31,48⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨8,13⟩ ⟨144,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨9,14⟩ ⟨40,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨8,13⟩ ⟨144,0⟩ ⟨0,0⟩ 3)))
private theorem c_35 : checkTwoVarTree true (557056) (884736) (32768) (32768) (737280) (638976) (16384) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_36 : checkTwoVarTree true (557056) (884736) (32768) (32768) (770048) (638976) (16384) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX3 t_35 t_36
private theorem c_37 : checkTwoVarTree true (557056) (884736) (32768) (32768) (753664) (638976) (32768) (16384) t_37 = true := combine_splitX3 (by decide) c_35 c_36
private def t_38 : TwoVarTree := .splitY3 t_34 t_37
private theorem c_38 : checkTwoVarTree true (557056) (884736) (32768) (32768) (753664) (622592) (32768) (32768) t_38 = true := combine_splitY3 (by decide) c_34 c_37
private def t_39 : TwoVarTree := .splitX3 t_31 t_38
private theorem c_39 : checkTwoVarTree true (557056) (884736) (32768) (32768) (720896) (622592) (65536) (32768) t_39 = true := combine_splitX3 (by decide) c_31 c_38
private def t_40 : TwoVarTree := .splitY3 t_30 t_39
private theorem c_40 : checkTwoVarTree true (557056) (884736) (32768) (32768) (720896) (589824) (65536) (65536) t_40 = true := combine_splitY3 (by decide) c_30 c_39
private def t_41 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨9,12⟩ ⟨176,0⟩ ⟨0,0⟩ 1) (.leaf ⟨9,12⟩ ⟨176,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.leaf ⟨9,12⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨9,13⟩ ⟨144,0⟩ ⟨0,0⟩ 3) .skip))) .skip)
private theorem c_41 : checkTwoVarTree true (622592) (884736) (32768) (32768) (720896) (589824) (65536) (65536) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX2 t_40 t_41
private theorem c_42 : checkTwoVarTree true (589824) (884736) (65536) (32768) (720896) (589824) (65536) (65536) t_42 = true := combine_splitX2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitX3 t_29 t_42
private theorem c_43 : checkTwoVarTree true (589824) (884736) (65536) (32768) (655360) (589824) (131072) (65536) t_43 = true := combine_splitX3 (by decide) c_29 c_42
private def t_44 : TwoVarTree := .splitY2 t_28 t_43
private theorem c_44 : checkTwoVarTree true (589824) (851968) (65536) (65536) (655360) (589824) (131072) (65536) t_44 = true := combine_splitY2 (by decide) c_28 c_43

def s3_tree_392 : TwoVarTree := t_44
theorem s3_cert_392 : checkTwoVarTree true (589824) (851968) (65536) (65536) (655360) (589824) (131072) (65536) s3_tree_392 = true := c_44

end DualSmale
