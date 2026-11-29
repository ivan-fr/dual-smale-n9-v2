import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_0 : checkTwoVarTree true (589824) (557056) (65536) (32768) (-851968) (327680) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 .skip (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))))
private theorem c_1 : checkTwoVarTree true (557056) (622592) (32768) (32768) (-851968) (327680) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨32,0⟩ ⟨8,-19⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨104,-4⟩ ⟨32,-79⟩ ⟨0,0⟩ 3))))) (.leaf ⟨8,0⟩ ⟨2,-3⟩ ⟨0,0⟩ 2))))
private theorem c_2 : checkTwoVarTree true (622592) (622592) (32768) (32768) (-851968) (327680) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (589824) (622592) (65536) (32768) (-851968) (327680) (65536) (65536) t_3 = true := combine_splitX2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitY2 t_0 t_3
private theorem c_4 : checkTwoVarTree true (589824) (589824) (65536) (65536) (-851968) (327680) (65536) (65536) t_4 = true := combine_splitY2 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨128,0⟩ ⟨29,-47⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))))
private theorem c_5 : checkTwoVarTree true (688128) (557056) (32768) (32768) (-851968) (327680) (65536) (65536) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨52,6⟩ ⟨56,-55⟩ ⟨0,0⟩ 4)) (.leaf ⟨71,70⟩ ⟨160,0⟩ ⟨0,0⟩ 4))))
private theorem c_6 : checkTwoVarTree true (753664) (557056) (32768) (32768) (-851968) (327680) (65536) (65536) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (720896) (557056) (65536) (32768) (-851968) (327680) (65536) (65536) t_7 = true := combine_splitX2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨41,-77⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨128,0⟩ ⟨38,-73⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨51,8⟩ ⟨30,-36⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨136,8⟩ ⟨80,-109⟩ ⟨0,0⟩ 2))) (.leaf ⟨41,50⟩ ⟨64,-14⟩ ⟨0,0⟩ 7))) (.leaf ⟨128,0⟩ ⟨60,-73⟩ ⟨0,0⟩ 3)))
private theorem c_8 : checkTwoVarTree true (688128) (606208) (32768) (16384) (-851968) (327680) (65536) (65536) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨36,-71⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨128,0⟩ ⟨58,-115⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨128,16⟩ ⟨81,-115⟩ ⟨0,0⟩ 2)))) (.leaf ⟨128,0⟩ ⟨63,-111⟩ ⟨0,0⟩ 4)) (.leaf ⟨73,105⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_9 : checkTwoVarTree true (688128) (638976) (32768) (16384) (-851968) (327680) (65536) (65536) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (688128) (622592) (32768) (32768) (-851968) (327680) (65536) (65536) t_10 = true := combine_splitY2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨75,-104⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨64,0⟩ ⟨36,-53⟩ ⟨0,0⟩ 3) (.leaf ⟨48,2⟩ ⟨57,-67⟩ ⟨0,0⟩ 3)) (.leaf ⟨43,40⟩ ⟨128,-8⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨64,0⟩ ⟨36,-53⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨12,17⟩ ⟨36,-3⟩ ⟨0,0⟩ 8) (.leaf ⟨80,0⟩ ⟨119,-160⟩ ⟨0,0⟩ 3)) (.leaf ⟨30,35⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_11 : checkTwoVarTree true (753664) (622592) (32768) (32768) (-851968) (327680) (65536) (65536) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX2 t_10 t_11
private theorem c_12 : checkTwoVarTree true (720896) (622592) (65536) (32768) (-851968) (327680) (65536) (65536) t_12 = true := combine_splitX2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitY2 t_7 t_12
private theorem c_13 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-851968) (327680) (65536) (65536) t_13 = true := combine_splitY2 (by decide) c_7 c_12
private def t_14 : TwoVarTree := .splitX2 t_4 t_13
private theorem c_14 : checkTwoVarTree true (655360) (589824) (131072) (65536) (-851968) (327680) (65536) (65536) t_14 = true := combine_splitX2 (by decide) c_4 c_13
private def t_15 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_15 : checkTwoVarTree true (557056) (671744) (32768) (16384) (-851968) (327680) (65536) (65536) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨9,-51⟩ ⟨0,0⟩ 5) (.splitY2 (.leaf ⟨64,-6⟩ ⟨10,-41⟩ ⟨0,0⟩ 7) (.leaf ⟨122,-6⟩ ⟨21,-91⟩ ⟨0,0⟩ 5))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨19,-78⟩ ⟨0,0⟩ 5) .skip) (.splitY3 (.leaf ⟨128,0⟩ ⟨17,-76⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.leaf ⟨18,117⟩ ⟨184,40⟩ ⟨0,1⟩ 4))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_16 : checkTwoVarTree true (557056) (704512) (32768) (16384) (-851968) (327680) (65536) (65536) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (557056) (688128) (32768) (32768) (-851968) (327680) (65536) (65536) t_17 = true := combine_splitY2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨56,0⟩ ⟨25,-41⟩ ⟨0,0⟩ 4))
private theorem c_18 : checkTwoVarTree true (622592) (671744) (32768) (16384) (-851968) (294912) (65536) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨102,-10⟩ ⟨28,-63⟩ ⟨0,0⟩ 2)) .skip) (.splitY3 (.leaf ⟨128,0⟩ ⟨25,-77⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨56,2⟩ ⟨19,-45⟩ ⟨0,0⟩ 3)))) (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨30,-75⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨144,18⟩ ⟨69,-118⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨37,71⟩ ⟨80,-12⟩ ⟨0,0⟩ 8) (.splitX3 .skip (.leaf ⟨41,106⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))) (.leaf ⟨128,0⟩ ⟨48,-77⟩ ⟨0,0⟩ 4))
private theorem c_19 : checkTwoVarTree true (622592) (671744) (32768) (16384) (-851968) (360448) (65536) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY3 t_18 t_19
private theorem c_20 : checkTwoVarTree true (622592) (671744) (32768) (16384) (-851968) (327680) (65536) (65536) t_20 = true := combine_splitY3 (by decide) c_18 c_19
private def t_21 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨48,-2⟩ ⟨12,-39⟩ ⟨0,0⟩ 4) (.leaf ⟨64,0⟩ ⟨17,-59⟩ ⟨0,0⟩ 3)) (.leaf ⟨112,4⟩ ⟨51,-120⟩ ⟨0,0⟩ 7)) (.leaf ⟨112,-4⟩ ⟨64,-119⟩ ⟨0,0⟩ 3))
private theorem c_21 : checkTwoVarTree true (622592) (704512) (32768) (16384) (-851968) (294912) (65536) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨136,-16⟩ ⟨39,-122⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨61,117⟩ ⟨206,0⟩ ⟨0,1⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨35,108⟩ ⟨208,24⟩ ⟨0,1⟩ 5) (.leaf ⟨51,106⟩ ⟨128,-8⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨23,52⟩ ⟨64,-8⟩ ⟨0,0⟩ 3)))) (.splitY2 (.splitY3 (.leaf ⟨17,109⟩ ⟨128,28⟩ ⟨0,0⟩ 6) (.leaf ⟨128,0⟩ ⟨45,-120⟩ ⟨0,0⟩ 5)) (.leaf ⟨128,0⟩ ⟨43,-121⟩ ⟨0,0⟩ 3)))
private theorem c_22 : checkTwoVarTree true (622592) (704512) (32768) (16384) (-884736) (360448) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.leaf ⟨51,117⟩ ⟨128,0⟩ ⟨0,0⟩ 5)
private theorem c_23 : checkTwoVarTree true (622592) (704512) (32768) (16384) (-819200) (360448) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX3 t_22 t_23
private theorem c_24 : checkTwoVarTree true (622592) (704512) (32768) (16384) (-851968) (360448) (65536) (32768) t_24 = true := combine_splitX3 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitY3 t_21 t_24
private theorem c_25 : checkTwoVarTree true (622592) (704512) (32768) (16384) (-851968) (327680) (65536) (65536) t_25 = true := combine_splitY3 (by decide) c_21 c_24
private def t_26 : TwoVarTree := .splitY2 t_20 t_25
private theorem c_26 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-851968) (327680) (65536) (65536) t_26 = true := combine_splitY2 (by decide) c_20 c_25
private def t_27 : TwoVarTree := .splitX2 t_17 t_26
private theorem c_27 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-851968) (327680) (65536) (65536) t_27 = true := combine_splitX2 (by decide) c_17 c_26
private def t_28 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨12,-81⟩ ⟨0,0⟩ 6) (.splitY2 (.leaf ⟨68,6⟩ ⟨21,-58⟩ ⟨0,0⟩ 5) (.leaf ⟨124,8⟩ ⟨37,-126⟩ ⟨0,0⟩ 4))) (.leaf ⟨49,121⟩ ⟨128,4⟩ ⟨0,0⟩ 5))
private theorem c_28 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-851968) (294912) (65536) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨130,6⟩ ⟨41,-98⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨62,-28⟩ ⟨-6,-63⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨33,114⟩ ⟨168,-4⟩ ⟨0,1⟩ 3))))
private theorem c_29 : checkTwoVarTree true (540672) (737280) (16384) (16384) (-884736) (360448) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨35,87⟩ ⟨96,-20⟩ ⟨0,0⟩ 3)) (.leaf ⟨124,-16⟩ ⟨29,-125⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨120,2⟩ ⟨36,-125⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨64,0⟩ ⟨12,-63⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨26,-125⟩ ⟨0,0⟩ 3)) (.leaf ⟨104,0⟩ ⟨30,-125⟩ ⟨0,0⟩ 3))))
private theorem c_30 : checkTwoVarTree true (573440) (737280) (16384) (16384) (-884736) (360448) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitX2 t_29 t_30
private theorem c_31 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-884736) (360448) (32768) (32768) t_31 = true := combine_splitX2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_32 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-819200) (360448) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX3 t_31 t_32
private theorem c_33 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-851968) (360448) (65536) (32768) t_33 = true := combine_splitX3 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitY3 t_28 t_33
private theorem c_34 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-851968) (327680) (65536) (65536) t_34 = true := combine_splitY3 (by decide) c_28 c_33
private def t_35 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨128,-18⟩ ⟨7,-127⟩ ⟨0,0⟩ 5) (.leaf ⟨25,112⟩ ⟨136,-8⟩ ⟨0,0⟩ 4)) (.leaf ⟨64,0⟩ ⟨11,-63⟩ ⟨0,0⟩ 3)) (.leaf ⟨96,0⟩ ⟨53,-134⟩ ⟨0,0⟩ 5))
private theorem c_35 : checkTwoVarTree true (557056) (770048) (32768) (16384) (-851968) (294912) (65536) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨112,-20⟩ ⟨-2,-127⟩ ⟨0,0⟩ 3)) (.leaf ⟨-12,63⟩ ⟨64,32⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨114,10⟩ ⟨33,-129⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨5,62⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨7,61⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨24,87⟩ ⟨128,-12⟩ ⟨0,0⟩ 3))))
private theorem c_36 : checkTwoVarTree true (540672) (770048) (16384) (16384) (-884736) (360448) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨43,80⟩ ⟨196,0⟩ ⟨0,1⟩ 7) (.leaf ⟨26,75⟩ ⟨218,14⟩ ⟨1,1⟩ 3)) (.splitY3 (.leaf ⟨-13,87⟩ ⟨128,48⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨15,23⟩ ⟨154,-4⟩ ⟨1,0⟩ 5) (.leaf ⟨16,25⟩ ⟨172,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨15,31⟩ ⟨214,40⟩ ⟨1,0⟩ 3))))
private theorem c_37 : checkTwoVarTree true (573440) (770048) (16384) (16384) (-884736) (360448) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (557056) (770048) (32768) (16384) (-884736) (360448) (32768) (32768) t_38 = true := combine_splitX2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨23,-126⟩ ⟨0,0⟩ 3)
private theorem c_39 : checkTwoVarTree true (557056) (770048) (32768) (16384) (-819200) (360448) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitX3 t_38 t_39
private theorem c_40 : checkTwoVarTree true (557056) (770048) (32768) (16384) (-851968) (360448) (65536) (32768) t_40 = true := combine_splitX3 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .splitY3 t_35 t_40
private theorem c_41 : checkTwoVarTree true (557056) (770048) (32768) (16384) (-851968) (327680) (65536) (65536) t_41 = true := combine_splitY3 (by decide) c_35 c_40
private def t_42 : TwoVarTree := .splitY2 t_34 t_41
private theorem c_42 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-851968) (327680) (65536) (65536) t_42 = true := combine_splitY2 (by decide) c_34 c_41
private def t_43 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨33,-124⟩ ⟨0,0⟩ 3) (.leaf ⟨48,16⟩ ⟨48,-65⟩ ⟨0,0⟩ 4)) (.leaf ⟨35,63⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_43 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-851968) (294912) (65536) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨28,121⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨128,0⟩ ⟨33,-124⟩ ⟨0,0⟩ 4) (.leaf ⟨44,85⟩ ⟨128,-30⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨48,-5⟩ ⟨12,-70⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨32,0⟩ ⟨8,-31⟩ ⟨0,0⟩ 5) (.leaf ⟨17,77⟩ ⟨128,18⟩ ⟨0,0⟩ 3)))) (.splitY2 (.leaf ⟨128,0⟩ ⟨41,-121⟩ ⟨0,0⟩ 4) (.leaf ⟨64,0⟩ ⟨20,-61⟩ ⟨0,0⟩ 4)))
private theorem c_44 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-884736) (360448) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.leaf ⟨64,0⟩ ⟨20,-61⟩ ⟨0,0⟩ 2)
private theorem c_45 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-819200) (360448) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitX3 t_44 t_45
private theorem c_46 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-851968) (360448) (65536) (32768) t_46 = true := combine_splitX3 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitY3 t_43 t_46
private theorem c_47 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-851968) (327680) (65536) (65536) t_47 = true := combine_splitY3 (by decide) c_43 c_46
private def t_48 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨96,0⟩ ⟨45,-157⟩ ⟨0,0⟩ 4) (.leaf ⟨80,-2⟩ ⟨68,-171⟩ ⟨0,0⟩ 3)) (.leaf ⟨10,21⟩ ⟨64,0⟩ ⟨0,0⟩ 2))
private theorem c_48 : checkTwoVarTree true (622592) (770048) (32768) (16384) (-851968) (294912) (65536) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨64,0⟩ ⟨15,-62⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨64,0⟩ ⟨15,-62⟩ ⟨0,0⟩ 4) (.leaf ⟨15,37⟩ ⟨218,54⟩ ⟨1,0⟩ 3))) (.splitY3 (.leaf ⟨8,31⟩ ⟨200,48⟩ ⟨1,0⟩ 4) (.leaf ⟨24,59⟩ ⟨128,-14⟩ ⟨0,0⟩ 4))) (.splitY2 (.leaf ⟨17,48⟩ ⟨114,4⟩ ⟨0,0⟩ 4) (.leaf ⟨11,31⟩ ⟨218,74⟩ ⟨1,0⟩ 4))) (.leaf ⟨128,0⟩ ⟨36,-123⟩ ⟨0,0⟩ 2))
private theorem c_49 : checkTwoVarTree true (622592) (770048) (32768) (16384) (-851968) (360448) (65536) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY3 t_48 t_49
private theorem c_50 : checkTwoVarTree true (622592) (770048) (32768) (16384) (-851968) (327680) (65536) (65536) t_50 = true := combine_splitY3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitY2 t_47 t_50
private theorem c_51 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-851968) (327680) (65536) (65536) t_51 = true := combine_splitY2 (by decide) c_47 c_50
private def t_52 : TwoVarTree := .splitX2 t_42 t_51
private theorem c_52 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-851968) (327680) (65536) (65536) t_52 = true := combine_splitX2 (by decide) c_42 c_51
private def t_53 : TwoVarTree := .splitY2 t_27 t_52
private theorem c_53 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-851968) (327680) (65536) (65536) t_53 = true := combine_splitY2 (by decide) c_27 c_52
private def t_54 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨51,101⟩ ⟨128,-6⟩ ⟨0,0⟩ 4) (.leaf ⟨96,-2⟩ ⟨69,-129⟩ ⟨0,0⟩ 3)) (.leaf ⟨33,62⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨55,-116⟩ ⟨0,0⟩ 5) (.leaf ⟨128,0⟩ ⟨53,-116⟩ ⟨0,0⟩ 3)) (.leaf ⟨47,80⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨128,0⟩ ⟨59,-114⟩ ⟨0,0⟩ 2)))
private theorem c_54 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-851968) (327680) (65536) (65536) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨53,-117⟩ ⟨0,0⟩ 3) (.leaf ⟨25,38⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨13,42⟩ ⟨64,0⟩ ⟨0,0⟩ 5) (.leaf ⟨33,78⟩ ⟨152,16⟩ ⟨0,0⟩ 5)) (.leaf ⟨27,54⟩ ⟨136,4⟩ ⟨0,0⟩ 6)) (.leaf ⟨80,0⟩ ⟨115,-163⟩ ⟨0,0⟩ 4)))
private theorem c_55 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-851968) (327680) (65536) (65536) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitY2 t_54 t_55
private theorem c_56 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-851968) (327680) (65536) (65536) t_56 = true := combine_splitY2 (by decide) c_54 c_55
private def t_57 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨69,-108⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨80,6⟩ ⟨107,-141⟩ ⟨0,0⟩ 3) (.leaf ⟨14,18⟩ ⟨73,-2⟩ ⟨0,0⟩ 2)) (.leaf ⟨9,10⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨17,21⟩ ⟨100,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨24,27⟩ ⟨116,-12⟩ ⟨0,0⟩ 3) (.leaf ⟨18,21⟩ ⟨128,-12⟩ ⟨0,0⟩ 2)) (.leaf ⟨23,22⟩ ⟨128,0⟩ ⟨0,0⟩ 2))))
private theorem c_57 : checkTwoVarTree true (753664) (688128) (32768) (32768) (-851968) (327680) (65536) (65536) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX2 t_56 t_57
private theorem c_58 : checkTwoVarTree true (720896) (688128) (65536) (32768) (-851968) (327680) (65536) (65536) t_58 = true := combine_splitX2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨51,-118⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨15,30⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨15,38⟩ ⟨218,90⟩ ⟨1,0⟩ 5)) (.leaf ⟨8,11⟩ ⟨64,0⟩ ⟨0,0⟩ 3)))
private theorem c_59 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-851968) (327680) (65536) (65536) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨15,23⟩ ⟨104,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨11,33⟩ ⟨218,90⟩ ⟨1,0⟩ 4) (.leaf ⟨15,22⟩ ⟨124,-10⟩ ⟨0,0⟩ 2)) (.leaf ⟨7,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_60 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-851968) (327680) (65536) (65536) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitY2 t_59 t_60
private theorem c_61 : checkTwoVarTree true (688128) (753664) (32768) (32768) (-851968) (327680) (65536) (65536) t_61 = true := combine_splitY2 (by decide) c_59 c_60
private def t_62 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨8,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨8,11⟩ ⟨74,0⟩ ⟨0,0⟩ 8)) (.leaf ⟨9,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_62 : checkTwoVarTree true (753664) (753664) (32768) (32768) (-851968) (327680) (65536) (65536) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitX2 t_61 t_62
private theorem c_63 : checkTwoVarTree true (720896) (753664) (65536) (32768) (-851968) (327680) (65536) (65536) t_63 = true := combine_splitX2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitY2 t_58 t_63
private theorem c_64 : checkTwoVarTree true (720896) (720896) (65536) (65536) (-851968) (327680) (65536) (65536) t_64 = true := combine_splitY2 (by decide) c_58 c_63
private def t_65 : TwoVarTree := .splitX2 t_53 t_64
private theorem c_65 : checkTwoVarTree true (655360) (720896) (131072) (65536) (-851968) (327680) (65536) (65536) t_65 = true := combine_splitX2 (by decide) c_53 c_64
private def t_66 : TwoVarTree := .splitY2 t_14 t_65
private theorem c_66 : checkTwoVarTree true (655360) (655360) (131072) (131072) (-851968) (327680) (65536) (65536) t_66 = true := combine_splitY2 (by decide) c_14 c_65

def s3_tree_223 : TwoVarTree := t_66
theorem s3_cert_223 : checkTwoVarTree true (655360) (655360) (131072) (131072) (-851968) (327680) (65536) (65536) s3_tree_223 = true := c_66

end DualSmale
