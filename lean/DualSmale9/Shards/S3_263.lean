import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨47,110⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))) .skip)))) .skip)
private theorem c_0 : checkTwoVarTree true (589824) (589824) (65536) (65536) (-720896) (720896) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨27,32⟩ ⟨218,10⟩ ⟨1,0⟩ 3))))) .skip))
private theorem c_1 : checkTwoVarTree true (720896) (557056) (65536) (32768) (-753664) (688128) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨12,26⟩ ⟨164,16⟩ ⟨1,-1⟩ 4))))))) .skip)
private theorem c_2 : checkTwoVarTree true (688128) (622592) (32768) (32768) (-753664) (688128) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨20,23⟩ ⟨210,-6⟩ ⟨1,-1⟩ 7)))) .skip) (.splitY2 (.splitY3 (.leaf ⟨25,28⟩ ⟨218,-24⟩ ⟨1,0⟩ 7) .skip) (.splitY3 (.splitX3 (.leaf ⟨23,30⟩ ⟨218,-20⟩ ⟨1,0⟩ 3) (.leaf ⟨21,27⟩ ⟨218,14⟩ ⟨1,-1⟩ 3)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨10,13⟩ ⟨218,18⟩ ⟨1,-1⟩ 3))))))
private theorem c_3 : checkTwoVarTree true (753664) (606208) (32768) (16384) (-753664) (688128) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨18,33⟩ ⟨218,30⟩ ⟨1,0⟩ 3)) .skip) (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨10,10⟩ ⟨192,0⟩ ⟨1,-1⟩ 6))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 6)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 4)))))
private theorem c_4 : checkTwoVarTree true (737280) (638976) (16384) (16384) (-753664) (688128) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨21,32⟩ ⟨124,-8⟩ ⟨0,0⟩ 8) (.leaf ⟨12,21⟩ ⟨218,30⟩ ⟨1,-1⟩ 4)) (.leaf ⟨13,19⟩ ⟨108,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨12,19⟩ ⟨218,32⟩ ⟨1,0⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨10,22⟩ ⟨196,76⟩ ⟨1,-1⟩ 3)) (.leaf ⟨12,18⟩ ⟨218,10⟩ ⟨1,-1⟩ 6)))
private theorem c_5 : checkTwoVarTree true (770048) (638976) (16384) (16384) (-753664) (688128) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (753664) (638976) (32768) (16384) (-753664) (688128) (32768) (32768) t_6 = true := combine_splitX2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitY2 t_3 t_6
private theorem c_7 : checkTwoVarTree true (753664) (622592) (32768) (32768) (-753664) (688128) (32768) (32768) t_7 = true := combine_splitY2 (by decide) c_3 c_6
private def t_8 : TwoVarTree := .splitX2 t_2 t_7
private theorem c_8 : checkTwoVarTree true (720896) (622592) (65536) (32768) (-753664) (688128) (32768) (32768) t_8 = true := combine_splitX2 (by decide) c_2 c_7
private def t_9 : TwoVarTree := .splitY2 t_1 t_8
private theorem c_9 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-753664) (688128) (32768) (32768) t_9 = true := combine_splitY2 (by decide) c_1 c_8
private def t_10 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX3 .skip (.leaf ⟨25,33⟩ ⟨64,0⟩ ⟨0,0⟩ 5))))) .skip)
private theorem c_10 : checkTwoVarTree true (688128) (557056) (32768) (32768) (-688128) (688128) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨79,91⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨64,0⟩ ⟨41,-49⟩ ⟨0,0⟩ 4) .skip)) (.splitY2 (.splitY3 (.leaf ⟨80,16⟩ ⟨140,-127⟩ ⟨0,0⟩ 6) (.splitX3 .skip (.leaf ⟨40,9⟩ ⟨76,-70⟩ ⟨0,0⟩ 5))) (.splitY3 (.leaf ⟨72,10⟩ ⟨131,-142⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.leaf ⟨24,45⟩ ⟨148,12⟩ ⟨0,0⟩ 4)))))
private theorem c_11 : checkTwoVarTree true (753664) (540672) (32768) (16384) (-688128) (688128) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨21,37⟩ ⟨64,0⟩ ⟨0,0⟩ 4) .skip) (.splitY3 (.splitX3 (.leaf ⟨32,0⟩ ⟨20,-25⟩ ⟨0,0⟩ 3) (.leaf ⟨25,48⟩ ⟨132,26⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨21,34⟩ ⟨184,32⟩ ⟨1,-1⟩ 3)))))
private theorem c_12 : checkTwoVarTree true (737280) (573440) (16384) (16384) (-688128) (688128) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨64,-16⟩ ⟨69,-187⟩ ⟨0,0⟩ 4) (.leaf ⟨21,42⟩ ⟨212,40⟩ ⟨1,0⟩ 3)) (.splitY3 (.leaf ⟨28,29⟩ ⟨136,-20⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨21,32⟩ ⟨218,22⟩ ⟨1,-1⟩ 3)) (.leaf ⟨21,34⟩ ⟨196,52⟩ ⟨1,-1⟩ 3))))
private theorem c_13 : checkTwoVarTree true (770048) (573440) (16384) (16384) (-688128) (688128) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (753664) (573440) (32768) (16384) (-688128) (688128) (32768) (32768) t_14 = true := combine_splitX2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitY2 t_11 t_14
private theorem c_15 : checkTwoVarTree true (753664) (557056) (32768) (32768) (-688128) (688128) (32768) (32768) t_15 = true := combine_splitY2 (by decide) c_11 c_14
private def t_16 : TwoVarTree := .splitX2 t_10 t_15
private theorem c_16 : checkTwoVarTree true (720896) (557056) (65536) (32768) (-688128) (688128) (32768) (32768) t_16 = true := combine_splitX2 (by decide) c_10 c_15
private def t_17 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨64,0⟩ ⟨33,-55⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitX3 .skip (.leaf ⟨96,8⟩ ⟨115,-137⟩ ⟨0,0⟩ 5)) (.splitX3 (.leaf ⟨38,75⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨24,53⟩ ⟨128,24⟩ ⟨0,0⟩ 4))))
private theorem c_17 : checkTwoVarTree true (688128) (606208) (32768) (16384) (-688128) (671744) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 .skip (.leaf ⟨49,71⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨19,26⟩ ⟨178,-2⟩ ⟨1,-1⟩ 3))) (.leaf ⟨29,33⟩ ⟨218,-10⟩ ⟨1,-1⟩ 6))) (.splitY2 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨23,28⟩ ⟨194,-4⟩ ⟨1,-1⟩ 3)) (.leaf ⟨19,32⟩ ⟨204,28⟩ ⟨1,-1⟩ 4)) (.leaf ⟨19,35⟩ ⟨160,32⟩ ⟨1,-1⟩ 3)) (.leaf ⟨36,51⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_18 : checkTwoVarTree true (688128) (638976) (32768) (16384) (-688128) (671744) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (688128) (622592) (32768) (32768) (-688128) (671744) (32768) (16384) t_19 = true := combine_splitY2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨11,21⟩ ⟨154,22⟩ ⟨1,-1⟩ 5))))) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨20,31⟩ ⟨204,20⟩ ⟨1,-1⟩ 6)))) (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨15,22⟩ ⟨154,10⟩ ⟨1,-1⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨21,30⟩ ⟨208,4⟩ ⟨1,-1⟩ 5) (.leaf ⟨20,27⟩ ⟨212,20⟩ ⟨1,-1⟩ 3)) (.leaf ⟨20,26⟩ ⟨218,10⟩ ⟨1,-1⟩ 4)))))
private theorem c_20 : checkTwoVarTree true (688128) (622592) (32768) (32768) (-688128) (704512) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitY3 t_19 t_20
private theorem c_21 : checkTwoVarTree true (688128) (622592) (32768) (32768) (-688128) (688128) (32768) (32768) t_21 = true := combine_splitY3 (by decide) c_19 c_20
private def t_22 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨37,49⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨37,49⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨21,48⟩ ⟨146,16⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 .skip (.leaf ⟨14,29⟩ ⟨204,32⟩ ⟨1,-1⟩ 5)) (.leaf ⟨21,31⟩ ⟨214,32⟩ ⟨1,-1⟩ 3)))) (.splitY2 (.splitY3 (.leaf ⟨21,36⟩ ⟨204,66⟩ ⟨1,-1⟩ 3) (.leaf ⟨21,30⟩ ⟨218,18⟩ ⟨1,-1⟩ 4)) (.leaf ⟨21,27⟩ ⟨218,24⟩ ⟨1,-1⟩ 3)))
private theorem c_22 : checkTwoVarTree true (753664) (606208) (32768) (16384) (-688128) (688128) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨19,33⟩ ⟨218,26⟩ ⟨1,0⟩ 3) (.splitY3 (.leaf ⟨20,30⟩ ⟨216,42⟩ ⟨1,-1⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 5) (.leaf ⟨21,28⟩ ⟨218,22⟩ ⟨1,-1⟩ 2)))) (.splitY2 (.leaf ⟨21,29⟩ ⟨218,20⟩ ⟨1,-1⟩ 2) (.leaf ⟨17,19⟩ ⟨148,-16⟩ ⟨0,0⟩ 3)))
private theorem c_23 : checkTwoVarTree true (753664) (638976) (32768) (16384) (-688128) (688128) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (753664) (622592) (32768) (32768) (-688128) (688128) (32768) (32768) t_24 = true := combine_splitY2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitX2 t_21 t_24
private theorem c_25 : checkTwoVarTree true (720896) (622592) (65536) (32768) (-688128) (688128) (32768) (32768) t_25 = true := combine_splitX2 (by decide) c_21 c_24
private def t_26 : TwoVarTree := .splitY2 t_16 t_25
private theorem c_26 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-688128) (688128) (32768) (32768) t_26 = true := combine_splitY2 (by decide) c_16 c_25
private def t_27 : TwoVarTree := .splitX3 t_9 t_26
private theorem c_27 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-720896) (688128) (65536) (32768) t_27 = true := combine_splitX3 (by decide) c_9 c_26
private def t_28 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨12,16⟩ ⟨218,-14⟩ ⟨1,-1⟩ 3) .skip))))))
private theorem c_28 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-753664) (753664) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨10,19⟩ ⟨212,58⟩ ⟨1,-1⟩ 3)))))) .skip))
private theorem c_29 : checkTwoVarTree true (720896) (557056) (65536) (32768) (-688128) (753664) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨11,19⟩ ⟨154,14⟩ ⟨1,-1⟩ 3)))))) .skip)
private theorem c_30 : checkTwoVarTree true (688128) (622592) (32768) (32768) (-688128) (753664) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY3 (.splitX2 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨10,23⟩ ⟨200,50⟩ ⟨1,-1⟩ 5)))) (.splitY2 (.splitX3 .skip (.leaf ⟨13,15⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.leaf ⟨10,9⟩ ⟨208,-16⟩ ⟨1,-1⟩ 6) (.leaf ⟨10,23⟩ ⟨176,50⟩ ⟨1,-1⟩ 3)))) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨13,17⟩ ⟨214,-18⟩ ⟨1,-1⟩ 3)))))
private theorem c_31 : checkTwoVarTree true (753664) (606208) (32768) (16384) (-688128) (753664) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨10,21⟩ ⟨212,46⟩ ⟨1,-1⟩ 3)) (.leaf ⟨10,21⟩ ⟨212,56⟩ ⟨1,-1⟩ 3))) .skip) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨8,20⟩ ⟨218,40⟩ ⟨1,-1⟩ 4)) (.leaf ⟨10,19⟩ ⟨214,52⟩ ⟨1,-1⟩ 4)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨17,35⟩ ⟨128,0⟩ ⟨0,0⟩ 6))))) (.splitY2 (.splitY3 (.leaf ⟨10,11⟩ ⟨218,10⟩ ⟨1,-1⟩ 4) (.splitX3 .skip (.leaf ⟨10,9⟩ ⟨200,-20⟩ ⟨1,-1⟩ 3))) (.leaf ⟨10,9⟩ ⟨204,-12⟩ ⟨1,-1⟩ 3)))
private theorem c_32 : checkTwoVarTree true (753664) (638976) (32768) (16384) (-688128) (753664) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (753664) (622592) (32768) (32768) (-688128) (753664) (32768) (32768) t_33 = true := combine_splitY2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitX2 t_30 t_33
private theorem c_34 : checkTwoVarTree true (720896) (622592) (65536) (32768) (-688128) (753664) (32768) (32768) t_34 = true := combine_splitX2 (by decide) c_30 c_33
private def t_35 : TwoVarTree := .splitY2 t_29 t_34
private theorem c_35 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-688128) (753664) (32768) (32768) t_35 = true := combine_splitY2 (by decide) c_29 c_34
private def t_36 : TwoVarTree := .splitX3 t_28 t_35
private theorem c_36 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-720896) (753664) (65536) (32768) t_36 = true := combine_splitX3 (by decide) c_28 c_35
private def t_37 : TwoVarTree := .splitY3 t_27 t_36
private theorem c_37 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-720896) (720896) (65536) (65536) t_37 = true := combine_splitY3 (by decide) c_27 c_36
private def t_38 : TwoVarTree := .splitX2 t_0 t_37
private theorem c_38 : checkTwoVarTree true (655360) (589824) (131072) (65536) (-720896) (720896) (65536) (65536) t_38 = true := combine_splitX2 (by decide) c_0 c_37

def s3_tree_263 : TwoVarTree := t_38
theorem s3_cert_263 : checkTwoVarTree true (655360) (589824) (131072) (65536) (-720896) (720896) (65536) (65536) s3_tree_263 = true := c_38

end DualSmale
