import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨27,-82⟩ ⟨0,0⟩ 4) .skip) (.splitY3 (.leaf ⟨128,0⟩ ⟨25,-80⟩ ⟨0,0⟩ 3) .skip))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_0 : checkTwoVarTree true (557056) (671744) (32768) (16384) (-720896) (557056) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨36,0⟩ ⟨11,-30⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨120,-16⟩ ⟨25,-125⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨56,4⟩ ⟨21,-62⟩ ⟨0,0⟩ 3))))) (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨3,94⟩ ⟨144,42⟩ ⟨0,1⟩ 3)) (.leaf ⟨112,-8⟩ ⟨37,-122⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨37,-123⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨16,119⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨35,-123⟩ ⟨0,0⟩ 2)))))
private theorem c_1 : checkTwoVarTree true (557056) (704512) (32768) (16384) (-753664) (557056) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_2 : checkTwoVarTree true (557056) (704512) (32768) (16384) (-688128) (557056) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (557056) (704512) (32768) (16384) (-720896) (557056) (65536) (32768) t_3 = true := combine_splitX3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitY2 t_0 t_3
private theorem c_4 : checkTwoVarTree true (557056) (688128) (32768) (32768) (-720896) (557056) (65536) (32768) t_4 = true := combine_splitY2 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨128,-16⟩ ⟨47,-135⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨47,-119⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨55,107⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.leaf ⟨7,24⟩ ⟨32,3⟩ ⟨0,0⟩ 5))))
private theorem c_5 : checkTwoVarTree true (606208) (671744) (16384) (16384) (-753664) (557056) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨30,103⟩ ⟨144,16⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨35,111⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨43,80⟩ ⟨136,-8⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨96,8⟩ ⟨79,-133⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨128,0⟩ ⟨51,-117⟩ ⟨0,0⟩ 4) (.leaf ⟨96,4⟩ ⟨78,-149⟩ ⟨0,0⟩ 3))))
private theorem c_6 : checkTwoVarTree true (638976) (671744) (16384) (16384) (-753664) (557056) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (622592) (671744) (32768) (16384) (-753664) (557056) (32768) (32768) t_7 = true := combine_splitX2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_8 : checkTwoVarTree true (622592) (671744) (32768) (16384) (-688128) (557056) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX3 t_7 t_8
private theorem c_9 : checkTwoVarTree true (622592) (671744) (32768) (16384) (-720896) (557056) (65536) (32768) t_9 = true := combine_splitX3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨112,10⟩ ⟨69,-137⟩ ⟨0,0⟩ 8) (.splitX3 (.splitX2 .skip (.leaf ⟨17,37⟩ ⟨176,6⟩ ⟨1,0⟩ 5)) (.leaf ⟨32,79⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨31,83⟩ ⟨144,-4⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨13,27⟩ ⟨152,20⟩ ⟨1,0⟩ 5) (.leaf ⟨16,31⟩ ⟨186,18⟩ ⟨1,0⟩ 3)) (.leaf ⟨14,43⟩ ⟨82,2⟩ ⟨0,0⟩ 3))))
private theorem c_10 : checkTwoVarTree true (606208) (704512) (16384) (16384) (-753664) (557056) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY2 (.leaf ⟨22,39⟩ ⟨64,0⟩ ⟨0,0⟩ 5) (.splitY3 (.leaf ⟨23,58⟩ ⟨136,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨13,28⟩ ⟨64,-4⟩ ⟨0,0⟩ 5) (.leaf ⟨17,30⟩ ⟨212,48⟩ ⟨1,-1⟩ 3))))
private theorem c_11 : checkTwoVarTree true (638976) (704512) (16384) (16384) (-753664) (557056) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX2 t_10 t_11
private theorem c_12 : checkTwoVarTree true (622592) (704512) (32768) (16384) (-753664) (557056) (32768) (32768) t_12 = true := combine_splitX2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨47,-119⟩ ⟨0,0⟩ 2)
private theorem c_13 : checkTwoVarTree true (622592) (704512) (32768) (16384) (-688128) (557056) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX3 t_12 t_13
private theorem c_14 : checkTwoVarTree true (622592) (704512) (32768) (16384) (-720896) (557056) (65536) (32768) t_14 = true := combine_splitX3 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitY2 t_9 t_14
private theorem c_15 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-720896) (557056) (65536) (32768) t_15 = true := combine_splitY2 (by decide) c_9 c_14
private def t_16 : TwoVarTree := .splitX2 t_4 t_15
private theorem c_16 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-720896) (557056) (65536) (32768) t_16 = true := combine_splitX2 (by decide) c_4 c_15
private def t_17 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨25,-125⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.leaf ⟨9,29⟩ ⟨32,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨29,122⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨3,41⟩ ⟨158,18⟩ ⟨1,0⟩ 5)) (.leaf ⟨128,0⟩ ⟨25,-126⟩ ⟨0,0⟩ 2))))
private theorem c_17 : checkTwoVarTree true (540672) (737280) (16384) (16384) (-753664) (557056) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨33,-124⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨34,-123⟩ ⟨0,0⟩ 5)) (.leaf ⟨21,81⟩ ⟨136,0⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨21,69⟩ ⟨128,4⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨29,79⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨7,26⟩ ⟨180,42⟩ ⟨1,0⟩ 3)) (.leaf ⟨16,27⟩ ⟨218,4⟩ ⟨1,-1⟩ 4))))
private theorem c_18 : checkTwoVarTree true (573440) (737280) (16384) (16384) (-753664) (557056) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-753664) (557056) (32768) (32768) t_19 = true := combine_splitX2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨28,-125⟩ ⟨0,0⟩ 2) (.leaf ⟨25,59⟩ ⟨124,-8⟩ ⟨0,0⟩ 4))
private theorem c_20 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-688128) (557056) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX3 t_19 t_20
private theorem c_21 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-720896) (557056) (65536) (32768) t_21 = true := combine_splitX3 (by decide) c_19 c_20
private def t_22 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨15,86⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨9,16⟩ ⟨146,-6⟩ ⟨1,-1⟩ 4)) (.leaf ⟨17,83⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨11,26⟩ ⟨192,20⟩ ⟨1,0⟩ 4))) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 5) (.splitX3 (.leaf ⟨3,21⟩ ⟨154,40⟩ ⟨1,0⟩ 6) (.leaf ⟨7,20⟩ ⟨206,48⟩ ⟨1,-1⟩ 4))))
private theorem c_22 : checkTwoVarTree true (540672) (770048) (16384) (16384) (-753664) (557056) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨16,23⟩ ⟨218,8⟩ ⟨1,-1⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨16,24⟩ ⟨184,-24⟩ ⟨1,0⟩ 2) (.leaf ⟨8,19⟩ ⟨174,22⟩ ⟨1,-1⟩ 3)) (.leaf ⟨16,23⟩ ⟨218,2⟩ ⟨1,-1⟩ 2))) (.leaf ⟨17,62⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_23 : checkTwoVarTree true (573440) (770048) (16384) (16384) (-753664) (557056) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (557056) (770048) (32768) (16384) (-753664) (557056) (32768) (32768) t_24 = true := combine_splitX2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := (.splitX2 (.leaf ⟨11,62⟩ ⟨140,14⟩ ⟨0,0⟩ 4) (.leaf ⟨13,41⟩ ⟨136,4⟩ ⟨0,0⟩ 3))
private theorem c_25 : checkTwoVarTree true (557056) (770048) (32768) (16384) (-688128) (557056) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (557056) (770048) (32768) (16384) (-720896) (557056) (65536) (32768) t_26 = true := combine_splitX3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitY2 t_21 t_26
private theorem c_27 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-720896) (557056) (65536) (32768) t_27 = true := combine_splitY2 (by decide) c_21 c_26
private def t_28 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨16,36⟩ ⟨218,52⟩ ⟨1,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨9,69⟩ ⟨128,16⟩ ⟨0,0⟩ 5) (.leaf ⟨16,23⟩ ⟨198,0⟩ ⟨1,-1⟩ 4)) (.leaf ⟨16,25⟩ ⟨218,36⟩ ⟨1,-1⟩ 5))) (.splitY3 (.leaf ⟨15,29⟩ ⟨218,32⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 8))) (.leaf ⟨14,29⟩ ⟨218,66⟩ ⟨1,0⟩ 5)) (.leaf ⟨32,0⟩ ⟨11,-30⟩ ⟨0,0⟩ 2))
private theorem c_28 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-720896) (557056) (65536) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨17,30⟩ ⟨218,8⟩ ⟨1,0⟩ 2) (.leaf ⟨4,23⟩ ⟨212,90⟩ ⟨1,-1⟩ 5)) (.leaf ⟨8,23⟩ ⟨218,90⟩ ⟨1,-1⟩ 5)) (.leaf ⟨11,24⟩ ⟨128,0⟩ ⟨0,0⟩ 5))
private theorem c_29 : checkTwoVarTree true (622592) (770048) (32768) (16384) (-720896) (557056) (65536) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-720896) (557056) (65536) (32768) t_30 = true := combine_splitY2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .splitX2 t_27 t_30
private theorem c_31 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-720896) (557056) (65536) (32768) t_31 = true := combine_splitX2 (by decide) c_27 c_30
private def t_32 : TwoVarTree := .splitY2 t_16 t_31
private theorem c_32 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-720896) (557056) (65536) (32768) t_32 = true := combine_splitY2 (by decide) c_16 c_31
private def t_33 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨5,24⟩ ⟨120,40⟩ ⟨1,0⟩ 5)))))) .skip)
private theorem c_33 : checkTwoVarTree true (557056) (688128) (32768) (32768) (-753664) (622592) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨14,25⟩ ⟨178,22⟩ ⟨1,0⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨11,20⟩ ⟨162,32⟩ ⟨1,0⟩ 3) (.leaf ⟨13,20⟩ ⟨156,-8⟩ ⟨1,-1⟩ 3)) (.leaf ⟨14,19⟩ ⟨166,0⟩ ⟨1,-1⟩ 4)))))
private theorem c_34 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-770048) (606208) (16384) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 (.leaf ⟨64,0⟩ ⟨27,-58⟩ ⟨0,0⟩ 3) (.leaf ⟨20,83⟩ ⟨128,0⟩ ⟨0,0⟩ 6))) (.splitX2 (.splitY2 (.splitX2 .skip (.leaf ⟨15,38⟩ ⟨64,-2⟩ ⟨0,0⟩ 4)) (.leaf ⟨26,81⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitY2 (.leaf ⟨13,37⟩ ⟨214,52⟩ ⟨1,0⟩ 5) (.leaf ⟨18,26⟩ ⟨218,14⟩ ⟨1,-1⟩ 4))))
private theorem c_35 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-737280) (606208) (16384) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX3 t_34 t_35
private theorem c_36 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-753664) (606208) (32768) (16384) t_36 = true := combine_splitX3 (by decide) c_34 c_35
private def t_37 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨9,19⟩ ⟨154,44⟩ ⟨1,0⟩ 2) .skip)))) (.splitY2 (.splitX2 .skip (.splitY2 (.leaf ⟨13,24⟩ ⟨166,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨12,23⟩ ⟨172,8⟩ ⟨1,-1⟩ 3))) (.splitX2 (.leaf ⟨23,21⟩ ⟨218,-64⟩ ⟨1,-1⟩ 3) (.leaf ⟨7,26⟩ ⟨176,32⟩ ⟨1,-1⟩ 4))))))
private theorem c_37 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-753664) (638976) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY3 t_36 t_37
private theorem c_38 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-753664) (622592) (32768) (32768) t_38 = true := combine_splitY3 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitX2 t_33 t_38
private theorem c_39 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-753664) (622592) (32768) (32768) t_39 = true := combine_splitX2 (by decide) c_33 c_38
private def t_40 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨11,16⟩ ⟨152,-16⟩ ⟨1,-1⟩ 3))))) (.splitX2 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-3,80⟩ ⟨128,36⟩ ⟨0,0⟩ 4)))) (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨11,17⟩ ⟨136,0⟩ ⟨1,-1⟩ 4)) (.leaf ⟨12,21⟩ ⟨158,0⟩ ⟨1,-1⟩ 6)) (.splitX2 (.leaf ⟨7,81⟩ ⟨144,24⟩ ⟨0,0⟩ 5) (.leaf ⟨11,18⟩ ⟨178,12⟩ ⟨1,-1⟩ 3)))))
private theorem c_40 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-753664) (606208) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨5,41⟩ ⟨64,0⟩ ⟨0,0⟩ 5) (.leaf ⟨10,21⟩ ⟨186,-4⟩ ⟨1,-1⟩ 3))) (.splitX3 (.splitX2 .skip (.leaf ⟨8,24⟩ ⟨160,-20⟩ ⟨1,0⟩ 4)) (.splitX2 (.leaf ⟨12,15⟩ ⟨102,-50⟩ ⟨0,-1⟩ 4) (.leaf ⟨4,15⟩ ⟨184,36⟩ ⟨1,-1⟩ 3))))
private theorem c_41 : checkTwoVarTree true (540672) (770048) (16384) (16384) (-753664) (606208) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨11,20⟩ ⟨156,-18⟩ ⟨1,0⟩ 3)) (.splitY2 (.leaf ⟨9,14⟩ ⟨150,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨9,16⟩ ⟨168,0⟩ ⟨1,-2⟩ 7))) (.leaf ⟨19,59⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨9,15⟩ ⟨174,0⟩ ⟨1,-2⟩ 3) .skip) (.leaf ⟨5,13⟩ ⟨140,16⟩ ⟨1,-2⟩ 8)) (.leaf ⟨9,15⟩ ⟨188,8⟩ ⟨1,-2⟩ 5)) (.leaf ⟨4,19⟩ ⟨214,72⟩ ⟨1,-1⟩ 4)))
private theorem c_42 : checkTwoVarTree true (573440) (770048) (16384) (16384) (-753664) (606208) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX2 t_41 t_42
private theorem c_43 : checkTwoVarTree true (557056) (770048) (32768) (16384) (-753664) (606208) (32768) (16384) t_43 = true := combine_splitX2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .splitY2 t_40 t_43
private theorem c_44 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-753664) (606208) (32768) (16384) t_44 = true := combine_splitY2 (by decide) c_40 c_43
private def t_45 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨8,13⟩ ⟨198,-2⟩ ⟨1,-1⟩ 4))) .skip))) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨7,20⟩ ⟨160,-2⟩ ⟨1,-1⟩ 5)))) (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨7,13⟩ ⟨184,0⟩ ⟨1,-2⟩ 5)) (.leaf ⟨4,14⟩ ⟨158,20⟩ ⟨1,-1⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨8,11⟩ ⟨154,6⟩ ⟨1,-1⟩ 8) (.leaf ⟨21,57⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨5,17⟩ ⟨196,16⟩ ⟨1,-1⟩ 3) (.leaf ⟨5,13⟩ ⟨198,52⟩ ⟨1,-1⟩ 3))))))
private theorem c_45 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-753664) (638976) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY3 t_44 t_45
private theorem c_46 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-753664) (622592) (32768) (32768) t_46 = true := combine_splitY3 (by decide) c_44 c_45
private def t_47 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨15,24⟩ ⟨182,-12⟩ ⟨1,0⟩ 3)) (.splitX2 (.leaf ⟨10,25⟩ ⟨178,16⟩ ⟨1,-1⟩ 4) (.leaf ⟨8,25⟩ ⟨188,42⟩ ⟨1,-1⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨7,23⟩ ⟨178,24⟩ ⟨1,0⟩ 4) (.leaf ⟨11,18⟩ ⟨190,0⟩ ⟨1,-1⟩ 4)) (.leaf ⟨8,21⟩ ⟨194,50⟩ ⟨1,-1⟩ 6)))
private theorem c_47 : checkTwoVarTree true (606208) (737280) (16384) (16384) (-753664) (606208) (32768) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨10,12⟩ ⟨140,0⟩ ⟨1,-2⟩ 4)))) .skip) (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨10,23⟩ ⟨170,4⟩ ⟨1,0⟩ 3)) (.splitY2 (.leaf ⟨17,22⟩ ⟨182,-28⟩ ⟨1,0⟩ 3) (.leaf ⟨12,21⟩ ⟨180,-2⟩ ⟨1,-2⟩ 4))) (.splitX2 (.splitY2 (.leaf ⟨11,18⟩ ⟨170,0⟩ ⟨1,-2⟩ 5) (.leaf ⟨10,18⟩ ⟨200,8⟩ ⟨1,-2⟩ 4)) (.leaf ⟨11,14⟩ ⟨202,16⟩ ⟨1,-1⟩ 3))))
private theorem c_48 : checkTwoVarTree true (606208) (737280) (16384) (16384) (-753664) (638976) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitY3 t_47 t_48
private theorem c_49 : checkTwoVarTree true (606208) (737280) (16384) (16384) (-753664) (622592) (32768) (32768) t_49 = true := combine_splitY3 (by decide) c_47 c_48
private def t_50 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨12,19⟩ ⟨174,4⟩ ⟨1,-1⟩ 4) (.leaf ⟨8,19⟩ ⟨184,24⟩ ⟨1,-1⟩ 3)) (.leaf ⟨8,25⟩ ⟨210,76⟩ ⟨1,-1⟩ 5)) (.splitX3 (.splitX2 .skip (.leaf ⟨11,16⟩ ⟨178,-4⟩ ⟨1,-1⟩ 5)) (.leaf ⟨14,19⟩ ⟨218,18⟩ ⟨1,0⟩ 4)))
private theorem c_50 : checkTwoVarTree true (638976) (729088) (16384) (8192) (-753664) (622592) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY3 (.leaf ⟨13,21⟩ ⟨218,32⟩ ⟨1,0⟩ 3) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨11,14⟩ ⟨154,0⟩ ⟨1,-2⟩ 4) .skip) (.leaf ⟨5,16⟩ ⟨154,38⟩ ⟨1,0⟩ 2)) (.leaf ⟨9,15⟩ ⟨208,24⟩ ⟨1,-1⟩ 4)) (.leaf ⟨5,21⟩ ⟨212,72⟩ ⟨1,-1⟩ 4)))
private theorem c_51 : checkTwoVarTree true (638976) (745472) (16384) (8192) (-753664) (622592) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitY2 t_50 t_51
private theorem c_52 : checkTwoVarTree true (638976) (737280) (16384) (16384) (-753664) (622592) (32768) (32768) t_52 = true := combine_splitY2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := .splitX2 t_49 t_52
private theorem c_53 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-753664) (622592) (32768) (32768) t_53 = true := combine_splitX2 (by decide) c_49 c_52
private def t_54 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨9,57⟩ ⟨140,22⟩ ⟨0,0⟩ 7) (.leaf ⟨9,15⟩ ⟨196,28⟩ ⟨1,-1⟩ 3)) (.leaf ⟨8,19⟩ ⟨218,72⟩ ⟨1,-1⟩ 3)) (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨7,9⟩ ⟨152,18⟩ ⟨1,-1⟩ 3) .skip)) (.leaf ⟨7,12⟩ ⟨148,4⟩ ⟨1,-1⟩ 2)) (.splitX2 (.leaf ⟨6,17⟩ ⟨204,32⟩ ⟨1,-1⟩ 3) (.leaf ⟨4,19⟩ ⟨212,62⟩ ⟨1,-1⟩ 3))))
private theorem c_54 : checkTwoVarTree true (606208) (761856) (16384) (8192) (-753664) (622592) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨6,17⟩ ⟨216,-2⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-2⟩ 3)) (.leaf ⟨6,15⟩ ⟨218,58⟩ ⟨1,-1⟩ 3)))
private theorem c_55 : checkTwoVarTree true (606208) (778240) (16384) (8192) (-753664) (622592) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitY2 t_54 t_55
private theorem c_56 : checkTwoVarTree true (606208) (770048) (16384) (16384) (-753664) (622592) (32768) (32768) t_56 = true := combine_splitY2 (by decide) c_54 c_55
private def t_57 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨12,17⟩ ⟨218,24⟩ ⟨1,-1⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨9,14⟩ ⟨214,12⟩ ⟨1,-1⟩ 3) (.leaf ⟨9,13⟩ ⟨218,26⟩ ⟨1,-1⟩ 2)) (.leaf ⟨7,17⟩ ⟨218,66⟩ ⟨1,-1⟩ 2))) (.leaf ⟨6,15⟩ ⟨218,58⟩ ⟨1,-1⟩ 5))
private theorem c_57 : checkTwoVarTree true (638976) (770048) (16384) (16384) (-753664) (622592) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX2 t_56 t_57
private theorem c_58 : checkTwoVarTree true (622592) (770048) (32768) (16384) (-753664) (622592) (32768) (32768) t_58 = true := combine_splitX2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitY2 t_53 t_58
private theorem c_59 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-753664) (622592) (32768) (32768) t_59 = true := combine_splitY2 (by decide) c_53 c_58
private def t_60 : TwoVarTree := .splitX2 t_46 t_59
private theorem c_60 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-753664) (622592) (32768) (32768) t_60 = true := combine_splitX2 (by decide) c_46 c_59
private def t_61 : TwoVarTree := .splitY2 t_39 t_60
private theorem c_61 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-753664) (622592) (32768) (32768) t_61 = true := combine_splitY2 (by decide) c_39 c_60
private def t_62 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨128,0⟩ ⟨23,-85⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨29,-83⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨128,0⟩ ⟨40,-121⟩ ⟨0,0⟩ 8) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨41,-121⟩ ⟨0,0⟩ 3)))))
private theorem c_62 : checkTwoVarTree true (557056) (671744) (32768) (16384) (-688128) (622592) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨118,-12⟩ ⟨33,-124⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.leaf ⟨64,0⟩ ⟨15,-62⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨11,28⟩ ⟨32,0⟩ ⟨0,0⟩ 4)))) (.splitY2 (.splitY3 (.leaf ⟨27,116⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨28,119⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨128,0⟩ ⟨37,-123⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨39,-122⟩ ⟨0,0⟩ 4)) (.leaf ⟨14,85⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))))
private theorem c_63 : checkTwoVarTree true (557056) (704512) (32768) (16384) (-688128) (622592) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitY2 t_62 t_63
private theorem c_64 : checkTwoVarTree true (557056) (688128) (32768) (32768) (-688128) (622592) (32768) (32768) t_64 = true := combine_splitY2 (by decide) c_62 c_63
private def t_65 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨49,-118⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨49,-118⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨104,0⟩ ⟨59,-135⟩ ⟨0,0⟩ 6) (.splitX3 (.splitX2 .skip (.leaf ⟨23,29⟩ ⟨168,-32⟩ ⟨1,-1⟩ 7)) (.leaf ⟨32,0⟩ ⟨19,-45⟩ ⟨0,0⟩ 4))))
private theorem c_65 : checkTwoVarTree true (606208) (671744) (16384) (16384) (-688128) (622592) (32768) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨96,-4⟩ ⟨65,-148⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨128,0⟩ ⟨55,-116⟩ ⟨0,0⟩ 3) (.leaf ⟨96,12⟩ ⟨103,-147⟩ ⟨0,0⟩ 3))) (.leaf ⟨22,85⟩ ⟨128,0⟩ ⟨0,0⟩ 5))
private theorem c_66 : checkTwoVarTree true (638976) (671744) (16384) (16384) (-688128) (622592) (32768) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitX2 t_65 t_66
private theorem c_67 : checkTwoVarTree true (622592) (671744) (32768) (16384) (-688128) (622592) (32768) (32768) t_67 = true := combine_splitX2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨96,-4⟩ ⟨49,-152⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨32,0⟩ ⟨11,-30⟩ ⟨0,0⟩ 3) (.leaf ⟨15,28⟩ ⟨176,0⟩ ⟨1,-1⟩ 4)) (.leaf ⟨22,67⟩ ⟨128,4⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨17,34⟩ ⟨216,28⟩ ⟨1,-1⟩ 4) (.splitX3 (.leaf ⟨27,84⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨17,30⟩ ⟨214,20⟩ ⟨1,-1⟩ 2))))
private theorem c_68 : checkTwoVarTree true (606208) (704512) (16384) (16384) (-688128) (622592) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨18,37⟩ ⟨204,42⟩ ⟨1,-1⟩ 3) (.splitX3 (.leaf ⟨29,54⟩ ⟨132,-12⟩ ⟨0,0⟩ 6) (.leaf ⟨17,38⟩ ⟨192,24⟩ ⟨1,-1⟩ 2))) (.leaf ⟨18,30⟩ ⟨218,24⟩ ⟨1,-1⟩ 3))
private theorem c_69 : checkTwoVarTree true (638976) (704512) (16384) (16384) (-688128) (622592) (32768) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitX2 t_68 t_69
private theorem c_70 : checkTwoVarTree true (622592) (704512) (32768) (16384) (-688128) (622592) (32768) (32768) t_70 = true := combine_splitX2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := .splitY2 t_67 t_70
private theorem c_71 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-688128) (622592) (32768) (32768) t_71 = true := combine_splitY2 (by decide) c_67 c_70
private def t_72 : TwoVarTree := .splitX2 t_64 t_71
private theorem c_72 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-688128) (622592) (32768) (32768) t_72 = true := combine_splitX2 (by decide) c_64 c_71
private def t_73 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨28,-125⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨29,-125⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨21,84⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 .skip (.leaf ⟨23,80⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨21,66⟩ ⟨126,-16⟩ ⟨0,0⟩ 7))))
private theorem c_73 : checkTwoVarTree true (540672) (737280) (16384) (16384) (-688128) (622592) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨19,42⟩ ⟨80,-16⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨34,77⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨13,18⟩ ⟨154,-4⟩ ⟨1,-1⟩ 2)) (.leaf ⟨16,26⟩ ⟨216,2⟩ ⟨1,-1⟩ 3))) (.splitY3 (.leaf ⟨16,25⟩ ⟨218,12⟩ ⟨1,-1⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨10,18⟩ ⟨182,10⟩ ⟨1,-1⟩ 4) (.leaf ⟨8,21⟩ ⟨200,32⟩ ⟨1,-1⟩ 3)) (.leaf ⟨3,20⟩ ⟨48,8⟩ ⟨0,0⟩ 3))))
private theorem c_74 : checkTwoVarTree true (573440) (737280) (16384) (16384) (-688128) (622592) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitX2 t_73 t_74
private theorem c_75 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-688128) (622592) (32768) (32768) t_75 = true := combine_splitX2 (by decide) c_73 c_74
private def t_76 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨15,23⟩ ⟨218,-10⟩ ⟨1,-1⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨11,85⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨13,17⟩ ⟨206,-28⟩ ⟨1,-1⟩ 3)) (.leaf ⟨7,19⟩ ⟨208,52⟩ ⟨1,-1⟩ 4))) (.splitY3 (.leaf ⟨12,11⟩ ⟨156,-58⟩ ⟨0,-1⟩ 5) (.splitX3 (.leaf ⟨4,31⟩ ⟨64,0⟩ ⟨0,0⟩ 7) (.leaf ⟨12,13⟩ ⟨180,-64⟩ ⟨0,-1⟩ 3))))
private theorem c_76 : checkTwoVarTree true (540672) (770048) (16384) (16384) (-688128) (622592) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitY2 (.leaf ⟨5,15⟩ ⟨32,0⟩ ⟨0,0⟩ 5) (.splitY3 (.leaf ⟨12,41⟩ ⟨152,4⟩ ⟨0,0⟩ 2) (.leaf ⟨13,39⟩ ⟨136,-6⟩ ⟨0,0⟩ 5)))
private theorem c_77 : checkTwoVarTree true (573440) (770048) (16384) (16384) (-688128) (622592) (32768) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX2 t_76 t_77
private theorem c_78 : checkTwoVarTree true (557056) (770048) (32768) (16384) (-688128) (622592) (32768) (32768) t_78 = true := combine_splitX2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitY2 t_75 t_78
private theorem c_79 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-688128) (622592) (32768) (32768) t_79 = true := combine_splitY2 (by decide) c_75 c_78
private def t_80 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨17,30⟩ ⟨216,26⟩ ⟨1,-1⟩ 2) (.leaf ⟨4,15⟩ ⟨32,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨8,25⟩ ⟨214,66⟩ ⟨1,-1⟩ 5)) (.leaf ⟨18,26⟩ ⟨218,14⟩ ⟨1,-1⟩ 3)) (.splitX2 (.leaf ⟨17,39⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨12,23⟩ ⟨144,-14⟩ ⟨0,0⟩ 3)))
private theorem c_80 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-688128) (622592) (32768) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitX2 t_79 t_80
private theorem c_81 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-688128) (622592) (32768) (32768) t_81 = true := combine_splitX2 (by decide) c_79 c_80
private def t_82 : TwoVarTree := .splitY2 t_72 t_81
private theorem c_82 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-688128) (622592) (32768) (32768) t_82 = true := combine_splitY2 (by decide) c_72 c_81
private def t_83 : TwoVarTree := .splitX3 t_61 t_82
private theorem c_83 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-720896) (622592) (65536) (32768) t_83 = true := combine_splitX3 (by decide) c_61 c_82
private def t_84 : TwoVarTree := .splitY3 t_32 t_83
private theorem c_84 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-720896) (589824) (65536) (65536) t_84 = true := combine_splitY3 (by decide) c_32 c_83
private def t_85 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨39,79⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨64,0⟩ ⟨29,-57⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨65,-110⟩ ⟨0,0⟩ 3)) (.leaf ⟨64,0⟩ ⟨31,-56⟩ ⟨0,0⟩ 2))
private theorem c_85 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-720896) (557056) (65536) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨18,34⟩ ⟨204,28⟩ ⟨1,0⟩ 4)) (.leaf ⟨26,41⟩ ⟨218,22⟩ ⟨1,0⟩ 3)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨19,26⟩ ⟨176,-4⟩ ⟨1,-1⟩ 5)))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨17,30⟩ ⟨190,16⟩ ⟨1,0⟩ 3) (.leaf ⟨17,28⟩ ⟨172,0⟩ ⟨1,-1⟩ 5)) (.leaf ⟨20,29⟩ ⟨84,-12⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨19,30⟩ ⟨214,8⟩ ⟨1,0⟩ 3) (.leaf ⟨9,26⟩ ⟨152,32⟩ ⟨1,-1⟩ 4)))))
private theorem c_86 : checkTwoVarTree true (671744) (671744) (16384) (16384) (-753664) (622592) (32768) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨33,53⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 .skip (.leaf ⟨17,26⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨20,33⟩ ⟨218,30⟩ ⟨1,0⟩ 2))) (.leaf ⟨18,29⟩ ⟨218,20⟩ ⟨1,0⟩ 5))
private theorem c_87 : checkTwoVarTree true (704512) (671744) (16384) (16384) (-753664) (622592) (32768) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitX2 t_86 t_87
private theorem c_88 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-753664) (622592) (32768) (32768) t_88 = true := combine_splitX2 (by decide) c_86 c_87
private def t_89 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨64,0⟩ ⟨31,-56⟩ ⟨0,0⟩ 3) (.leaf ⟨25,43⟩ ⟨128,-8⟩ ⟨0,0⟩ 4)) (.leaf ⟨21,36⟩ ⟨148,0⟩ ⟨0,0⟩ 5))
private theorem c_89 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-688128) (622592) (32768) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitX3 t_88 t_89
private theorem c_90 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-720896) (622592) (65536) (32768) t_90 = true := combine_splitX3 (by decide) c_88 c_89
private def t_91 : TwoVarTree := .splitY3 t_85 t_90
private theorem c_91 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-720896) (589824) (65536) (65536) t_91 = true := combine_splitY3 (by decide) c_85 c_90
private def t_92 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨21,55⟩ ⟨142,24⟩ ⟨0,0⟩ 4) (.leaf ⟨21,31⟩ ⟨218,24⟩ ⟨1,-1⟩ 3)) (.leaf ⟨17,32⟩ ⟨218,62⟩ ⟨1,-1⟩ 6)) (.leaf ⟨7,11⟩ ⟨64,0⟩ ⟨0,0⟩ 5))
private theorem c_92 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-720896) (557056) (65536) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨17,22⟩ ⟨182,-6⟩ ⟨1,-1⟩ 5) (.leaf ⟨11,26⟩ ⟨178,30⟩ ⟨1,-1⟩ 4)) (.leaf ⟨18,29⟩ ⟨218,36⟩ ⟨1,-1⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨20,57⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 4)))
private theorem c_93 : checkTwoVarTree true (671744) (696320) (16384) (8192) (-753664) (622592) (32768) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 6) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨10,16⟩ ⟨154,4⟩ ⟨1,-1⟩ 4) (.leaf ⟨9,14⟩ ⟨152,14⟩ ⟨1,-1⟩ 3)) (.leaf ⟨11,18⟩ ⟨192,16⟩ ⟨1,-1⟩ 4)) (.leaf ⟨9,22⟩ ⟨204,60⟩ ⟨1,-1⟩ 6)))
private theorem c_94 : checkTwoVarTree true (671744) (712704) (16384) (8192) (-753664) (622592) (32768) (32768) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitY2 t_93 t_94
private theorem c_95 : checkTwoVarTree true (671744) (704512) (16384) (16384) (-753664) (622592) (32768) (32768) t_95 = true := combine_splitY2 (by decide) c_93 c_94
private def t_96 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨17,25⟩ ⟨218,32⟩ ⟨1,-1⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨9,26⟩ ⟨200,72⟩ ⟨1,-1⟩ 2))) (.leaf ⟨14,19⟩ ⟨218,24⟩ ⟨1,-1⟩ 5))
private theorem c_96 : checkTwoVarTree true (704512) (704512) (16384) (16384) (-753664) (622592) (32768) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitX2 t_95 t_96
private theorem c_97 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-753664) (622592) (32768) (32768) t_97 = true := combine_splitX2 (by decide) c_95 c_96
private def t_98 : TwoVarTree := (.splitX2 (.leaf ⟨18,34⟩ ⟨214,38⟩ ⟨1,-1⟩ 3) (.leaf ⟨15,21⟩ ⟨136,-4⟩ ⟨0,0⟩ 3))
private theorem c_98 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-688128) (622592) (32768) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitX3 t_97 t_98
private theorem c_99 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-720896) (622592) (65536) (32768) t_99 = true := combine_splitX3 (by decide) c_97 c_98
private def t_100 : TwoVarTree := .splitY3 t_92 t_99
private theorem c_100 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-720896) (589824) (65536) (65536) t_100 = true := combine_splitY3 (by decide) c_92 c_99
private def t_101 : TwoVarTree := .splitY2 t_91 t_100
private theorem c_101 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-720896) (589824) (65536) (65536) t_101 = true := combine_splitY2 (by decide) c_91 c_100
private def t_102 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨7,10⟩ ⟨51,0⟩ ⟨0,0⟩ 3) (.leaf ⟨4,5⟩ ⟨48,8⟩ ⟨0,0⟩ 2)) (.leaf ⟨23,21⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_102 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-720896) (557056) (65536) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨20,28⟩ ⟨218,42⟩ ⟨1,-1⟩ 4) (.splitX3 (.leaf ⟨24,33⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨21,28⟩ ⟨218,30⟩ ⟨1,-1⟩ 2))) (.leaf ⟨13,36⟩ ⟨144,12⟩ ⟨0,0⟩ 5)) (.leaf ⟨4,5⟩ ⟨36,-4⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨14,21⟩ ⟨156,12⟩ ⟨0,0⟩ 3) (.leaf ⟨11,10⟩ ⟨112,0⟩ ⟨0,0⟩ 2)))
private theorem c_103 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-720896) (622592) (65536) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitY3 t_102 t_103
private theorem c_104 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-720896) (589824) (65536) (65536) t_104 = true := combine_splitY3 (by decide) c_102 c_103
private def t_105 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨4,5⟩ ⟨56,8⟩ ⟨0,0⟩ 5) (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨12,21⟩ ⟨118,0⟩ ⟨0,0⟩ 3) (.leaf ⟨8,22⟩ ⟨212,90⟩ ⟨1,-1⟩ 3)) (.leaf ⟨9,10⟩ ⟨134,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨11,10⟩ ⟨144,0⟩ ⟨0,0⟩ 3)))
private theorem c_105 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-720896) (589824) (65536) (65536) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .splitY2 t_104 t_105
private theorem c_106 : checkTwoVarTree true (753664) (688128) (32768) (32768) (-720896) (589824) (65536) (65536) t_106 = true := combine_splitY2 (by decide) c_104 c_105
private def t_107 : TwoVarTree := .splitX2 t_101 t_106
private theorem c_107 : checkTwoVarTree true (720896) (688128) (65536) (32768) (-720896) (589824) (65536) (65536) t_107 = true := combine_splitX2 (by decide) c_101 c_106
private def t_108 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨14,31⟩ ⟨218,50⟩ ⟨1,-1⟩ 3) (.leaf ⟨6,11⟩ ⟨80,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_108 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-720896) (557056) (65536) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨19,37⟩ ⟨138,-14⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 5) (.leaf ⟨9,19⟩ ⟨214,76⟩ ⟨1,-1⟩ 3))) (.leaf ⟨10,17⟩ ⟨218,40⟩ ⟨1,-1⟩ 7)) (.splitY2 (.leaf ⟨9,19⟩ ⟨218,72⟩ ⟨1,-1⟩ 5) (.leaf ⟨7,19⟩ ⟨218,82⟩ ⟨1,-1⟩ 3))) (.splitX2 (.leaf ⟨11,22⟩ ⟨140,16⟩ ⟨0,0⟩ 3) (.leaf ⟨4,5⟩ ⟨65,-4⟩ ⟨0,0⟩ 2)))
private theorem c_109 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-720896) (622592) (65536) (32768) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitY3 t_108 t_109
private theorem c_110 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-720896) (589824) (65536) (65536) t_110 = true := combine_splitY3 (by decide) c_108 c_109
private def t_111 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨10,11⟩ ⟨194,0⟩ ⟨0,-1⟩ 6) (.leaf ⟨8,11⟩ ⟨160,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨5,11⟩ ⟨218,58⟩ ⟨1,-1⟩ 4) (.leaf ⟨7,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨7,11⟩ ⟨184,32⟩ ⟨0,0⟩ 5)))
private theorem c_111 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-720896) (589824) (65536) (65536) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := .splitY2 t_110 t_111
private theorem c_112 : checkTwoVarTree true (688128) (753664) (32768) (32768) (-720896) (589824) (65536) (65536) t_112 = true := combine_splitY2 (by decide) c_110 c_111
private def t_113 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨7,11⟩ ⟨106,0⟩ ⟨0,0⟩ 3) (.leaf ⟨8,9⟩ ⟨192,28⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨4,15⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_113 : checkTwoVarTree true (753664) (753664) (32768) (32768) (-720896) (589824) (65536) (65536) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := .splitX2 t_112 t_113
private theorem c_114 : checkTwoVarTree true (720896) (753664) (65536) (32768) (-720896) (589824) (65536) (65536) t_114 = true := combine_splitX2 (by decide) c_112 c_113
private def t_115 : TwoVarTree := .splitY2 t_107 t_114
private theorem c_115 : checkTwoVarTree true (720896) (720896) (65536) (65536) (-720896) (589824) (65536) (65536) t_115 = true := combine_splitY2 (by decide) c_107 c_114
private def t_116 : TwoVarTree := .splitX2 t_84 t_115
private theorem c_116 : checkTwoVarTree true (655360) (720896) (131072) (65536) (-720896) (589824) (65536) (65536) t_116 = true := combine_splitX2 (by decide) c_84 c_115

def s3_tree_261 : TwoVarTree := t_116
theorem s3_cert_261 : checkTwoVarTree true (655360) (720896) (131072) (65536) (-720896) (589824) (65536) (65536) s3_tree_261 = true := c_116

end DualSmale
