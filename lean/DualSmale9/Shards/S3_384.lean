import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨10,-11⟩ ⟨0,0⟩ 4)))
private theorem c_0 : checkTwoVarTree true (655360) (589824) (131072) (65536) (589824) (589824) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX2 (.leaf ⟨68,109⟩ ⟨136,0⟩ ⟨0,0⟩ 2) (.leaf ⟨73,113⟩ ⟨128,0⟩ ⟨0,0⟩ 1))))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨144,0⟩ ⟨82,-105⟩ ⟨0,0⟩ 4))))
private theorem c_1 : checkTwoVarTree true (589824) (688128) (65536) (32768) (589824) (589824) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨128,-20⟩ ⟨43,-98⟩ ⟨0,0⟩ 1) (.splitX2 (.leaf ⟨52,89⟩ ⟨128,4⟩ ⟨0,0⟩ 1) (.leaf ⟨120,-32⟩ ⟨45,-133⟩ ⟨0,0⟩ 1)))) (.splitY3 (.leaf ⟨112,-22⟩ ⟨25,-65⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨40,-4⟩ ⟨19,-38⟩ ⟨0,0⟩ 1) (.leaf ⟨51,79⟩ ⟨128,0⟩ ⟨0,0⟩ 5))))
private theorem c_2 : checkTwoVarTree true (557056) (753664) (32768) (32768) (589824) (589824) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨42,-5⟩ ⟨8,-13⟩ ⟨0,0⟩ 1) (.leaf ⟨67,94⟩ ⟨128,8⟩ ⟨0,0⟩ 3)) (.leaf ⟨57,85⟩ ⟨112,8⟩ ⟨0,0⟩ 5))
private theorem c_3 : checkTwoVarTree true (622592) (753664) (32768) (32768) (589824) (589824) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (589824) (753664) (65536) (32768) (589824) (589824) (65536) (65536) t_4 = true := combine_splitX2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitY2 t_1 t_4
private theorem c_5 : checkTwoVarTree true (589824) (720896) (65536) (65536) (589824) (589824) (65536) (65536) t_5 = true := combine_splitY2 (by decide) c_1 c_4
private def t_6 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨41,46⟩ ⟨32,0⟩ ⟨0,0⟩ 7) (.leaf ⟨128,-16⟩ ⟨31,-38⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨45,51⟩ ⟨56,0⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨76,-103⟩ ⟨0,0⟩ 1)))
private theorem c_6 : checkTwoVarTree true (720896) (720896) (65536) (65536) (589824) (589824) (65536) (65536) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (655360) (720896) (131072) (65536) (589824) (589824) (65536) (65536) t_7 = true := combine_splitX2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitY2 t_0 t_7
private theorem c_8 : checkTwoVarTree true (655360) (655360) (131072) (131072) (589824) (589824) (65536) (65536) t_8 = true := combine_splitY2 (by decide) c_0 c_7
private def t_9 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.splitY3 (.leaf ⟨48,0⟩ ⟨0,0⟩ ⟨6,-5⟩ 2) (.splitX2 .skip (.leaf ⟨142,-16⟩ ⟨0,0⟩ ⟨37,-37⟩ 3))))) (.splitY2 (.leaf ⟨208,4⟩ ⟨2,-1⟩ ⟨0,0⟩ 4) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨88,-4⟩ ⟨0,0⟩ ⟨11,-10⟩ 5)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨112,-16⟩ ⟨5,-5⟩ ⟨0,0⟩ 3)))))
private theorem c_9 : checkTwoVarTree true (655360) (589824) (131072) (65536) (720896) (557056) (65536) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitY2 (.leaf ⟨93,142⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.leaf ⟨28,0⟩ ⟨12,-19⟩ ⟨0,0⟩ 2)) (.leaf ⟨144,-16⟩ ⟨45,-73⟩ ⟨0,0⟩ 2)))
private theorem c_10 : checkTwoVarTree true (589824) (720896) (65536) (65536) (688128) (557056) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨39,-38⟩ 5) (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨29,-46⟩ ⟨12,-10⟩ 1) (.leaf ⟨64,-6⟩ ⟨0,0⟩ ⟨31,-30⟩ 2)) (.splitY2 (.leaf ⟨115,154⟩ ⟨96,2⟩ ⟨0,0⟩ 2) (.leaf ⟨124,-16⟩ ⟨40,-69⟩ ⟨0,0⟩ 2))))
private theorem c_11 : checkTwoVarTree true (589824) (720896) (65536) (65536) (753664) (540672) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨133,123⟩ ⟨0,0⟩ ⟨112,4⟩ 1) .skip) (.splitX3 (.leaf ⟨112,-12⟩ ⟨0,0⟩ ⟨37,-38⟩ 1) (.leaf ⟨147,120⟩ ⟨0,0⟩ ⟨112,0⟩ 2)))
private theorem c_12 : checkTwoVarTree true (589824) (688128) (65536) (32768) (753664) (573440) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨109,87⟩ ⟨0,0⟩ ⟨128,-4⟩ 2) (.leaf ⟨128,-8⟩ ⟨0,0⟩ ⟨107,-90⟩ 4)) (.splitX3 (.leaf ⟨116,-6⟩ ⟨47,-69⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨128,-12⟩ ⟨44,-68⟩ ⟨9,-10⟩ 5) (.splitY2 (.leaf ⟨118,89⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.leaf ⟨81,102⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))))
private theorem c_13 : checkTwoVarTree true (589824) (753664) (65536) (32768) (753664) (573440) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (589824) (720896) (65536) (65536) (753664) (573440) (32768) (16384) t_14 = true := combine_splitY2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitY3 t_11 t_14
private theorem c_15 : checkTwoVarTree true (589824) (720896) (65536) (65536) (753664) (557056) (32768) (32768) t_15 = true := combine_splitY3 (by decide) c_11 c_14
private def t_16 : TwoVarTree := .splitX3 t_10 t_15
private theorem c_16 : checkTwoVarTree true (589824) (720896) (65536) (65536) (720896) (557056) (65536) (32768) t_16 = true := combine_splitX3 (by decide) c_10 c_15
private def t_17 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨70,0⟩ ⟨10,-11⟩ ⟨0,0⟩ 1) (.splitY2 (.splitX2 (.leaf ⟨136,-2⟩ ⟨33,-40⟩ ⟨0,0⟩ 2) (.leaf ⟨152,-16⟩ ⟨33,-38⟩ ⟨0,0⟩ 2)) (.leaf ⟨32,0⟩ ⟨13,-16⟩ ⟨0,0⟩ 4))) (.splitX3 (.leaf ⟨64,0⟩ ⟨5,-5⟩ ⟨0,0⟩ 1) (.leaf ⟨128,0⟩ ⟨34,-35⟩ ⟨0,0⟩ 3)))
private theorem c_17 : checkTwoVarTree true (720896) (688128) (65536) (32768) (720896) (557056) (65536) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨47,53⟩ ⟨32,0⟩ ⟨0,0⟩ 1) (.splitY2 (.leaf ⟨87,94⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨72,-16⟩ ⟨27,-47⟩ ⟨0,0⟩ 5))) (.splitY2 (.leaf ⟨128,0⟩ ⟨85,-96⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2))))
private theorem c_18 : checkTwoVarTree true (720896) (753664) (65536) (32768) (720896) (557056) (65536) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (720896) (720896) (65536) (65536) (720896) (557056) (65536) (32768) t_19 = true := combine_splitY2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitX2 t_16 t_19
private theorem c_20 : checkTwoVarTree true (655360) (720896) (131072) (65536) (720896) (557056) (65536) (32768) t_20 = true := combine_splitX2 (by decide) c_16 c_19
private def t_21 : TwoVarTree := .splitY2 t_9 t_20
private theorem c_21 : checkTwoVarTree true (655360) (655360) (131072) (131072) (720896) (557056) (65536) (32768) t_21 = true := combine_splitY2 (by decide) c_9 c_20
private def t_22 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨120,0⟩ ⟨0,0⟩ ⟨22,-23⟩ 2) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨19,-20⟩ 5)) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨125,128⟩ ⟨0,0⟩ ⟨112,0⟩ 1) .skip)))) .skip)
private theorem c_22 : checkTwoVarTree true (589824) (589824) (65536) (65536) (720896) (622592) (65536) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨19,-23⟩ 5) (.leaf ⟨136,-8⟩ ⟨11,-10⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY3 (.leaf ⟨96,-12⟩ ⟨19,-23⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨120,-8⟩ ⟨36,-41⟩ ⟨0,0⟩ 2) (.leaf ⟨123,122⟩ ⟨0,0⟩ ⟨96,0⟩ 2))) (.splitY2 (.leaf ⟨168,-16⟩ ⟨37,-36⟩ ⟨0,0⟩ 2) (.leaf ⟨112,-8⟩ ⟨34,-35⟩ ⟨0,0⟩ 2))))
private theorem c_23 : checkTwoVarTree true (720896) (589824) (65536) (65536) (688128) (622592) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨56,-4⟩ ⟨0,0⟩ ⟨5,-5⟩ 1) .skip) (.leaf ⟨108,0⟩ ⟨0,0⟩ ⟨10,-9⟩ 4)) (.splitX2 (.splitX3 (.leaf ⟨142,-8⟩ ⟨0,0⟩ ⟨36,-37⟩ 2) (.leaf ⟨73,-16⟩ ⟨0,0⟩ ⟨22,-28⟩ 4)) (.splitX3 (.leaf ⟨63,-1⟩ ⟨10,-10⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨38,-33⟩ 3))))
private theorem c_24 : checkTwoVarTree true (720896) (589824) (65536) (65536) (753664) (606208) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨28,-2⟩ ⟨0,0⟩ ⟨5,-5⟩ 3) (.splitY3 (.leaf ⟨116,-8⟩ ⟨0,0⟩ ⟨20,-19⟩ 3) .skip))) (.splitX2 (.splitX3 (.leaf ⟨97,84⟩ ⟨0,0⟩ ⟨128,0⟩ 2) .skip) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨50,-61⟩ 3) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨51,-57⟩ 3) (.leaf ⟨49,41⟩ ⟨0,0⟩ ⟨64,0⟩ 3)))))
private theorem c_25 : checkTwoVarTree true (720896) (589824) (65536) (65536) (753664) (638976) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (720896) (589824) (65536) (65536) (753664) (622592) (32768) (32768) t_26 = true := combine_splitY3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitX3 t_23 t_26
private theorem c_27 : checkTwoVarTree true (720896) (589824) (65536) (65536) (720896) (622592) (65536) (32768) t_27 = true := combine_splitX3 (by decide) c_23 c_26
private def t_28 : TwoVarTree := .splitX2 t_22 t_27
private theorem c_28 : checkTwoVarTree true (655360) (589824) (131072) (65536) (720896) (622592) (65536) (32768) t_28 = true := combine_splitX2 (by decide) c_22 c_27
private def t_29 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨68,0⟩ ⟨0,0⟩ ⟨33,-35⟩ 1) (.leaf ⟨113,99⟩ ⟨0,0⟩ ⟨128,-6⟩ 1)) (.splitY2 (.leaf ⟨132,-16⟩ ⟨0,0⟩ ⟨56,-69⟩ 2) (.leaf ⟨101,124⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_29 : checkTwoVarTree true (589824) (688128) (65536) (32768) (688128) (606208) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨136,-32⟩ ⟨44,-133⟩ ⟨0,0⟩ 4) (.splitY3 (.splitY2 (.leaf ⟨77,110⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨64,0⟩ ⟨39,-58⟩ ⟨0,0⟩ 1)) (.leaf ⟨81,64⟩ ⟨0,0⟩ ⟨128,-8⟩ 2))) (.splitY2 (.leaf ⟨144,-30⟩ ⟨64,-123⟩ ⟨0,0⟩ 2) (.leaf ⟨57,86⟩ ⟨112,8⟩ ⟨0,0⟩ 2)))
private theorem c_30 : checkTwoVarTree true (589824) (753664) (65536) (32768) (688128) (606208) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitY2 t_29 t_30
private theorem c_31 : checkTwoVarTree true (589824) (720896) (65536) (65536) (688128) (606208) (32768) (16384) t_31 = true := combine_splitY2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨77,84⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.leaf ⟨56,-2⟩ ⟨0,0⟩ ⟨47,-51⟩ 2)) (.splitX3 (.leaf ⟨93,104⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.leaf ⟨128,-8⟩ ⟨0,0⟩ ⟨97,-99⟩ 4)))
private theorem c_32 : checkTwoVarTree true (589824) (688128) (65536) (32768) (688128) (638976) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨77,106⟩ ⟨128,-4⟩ ⟨32,4⟩ 2) (.leaf ⟨51,78⟩ ⟨128,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨62,55⟩ ⟨0,0⟩ ⟨128,-10⟩ 2)) (.splitY3 (.leaf ⟨65,62⟩ ⟨0,0⟩ ⟨128,-4⟩ 2) (.leaf ⟨55,51⟩ ⟨0,0⟩ ⟨128,-4⟩ 3)))
private theorem c_33 : checkTwoVarTree true (557056) (753664) (32768) (32768) (688128) (638976) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitX3 (.leaf ⟨57,89⟩ ⟨128,12⟩ ⟨0,0⟩ 3) (.splitY3 (.splitY2 (.leaf ⟨73,87⟩ ⟨128,-6⟩ ⟨0,0⟩ 2) (.leaf ⟨57,80⟩ ⟨128,6⟩ ⟨0,0⟩ 1)) (.splitY2 (.leaf ⟨65,67⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.leaf ⟨38,63⟩ ⟨112,16⟩ ⟨0,0⟩ 2))))
private theorem c_34 : checkTwoVarTree true (622592) (753664) (32768) (32768) (688128) (638976) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (589824) (753664) (65536) (32768) (688128) (638976) (32768) (16384) t_35 = true := combine_splitX2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitY2 t_32 t_35
private theorem c_36 : checkTwoVarTree true (589824) (720896) (65536) (65536) (688128) (638976) (32768) (16384) t_36 = true := combine_splitY2 (by decide) c_32 c_35
private def t_37 : TwoVarTree := .splitY3 t_31 t_36
private theorem c_37 : checkTwoVarTree true (589824) (720896) (65536) (65536) (688128) (622592) (32768) (32768) t_37 = true := combine_splitY3 (by decide) c_31 c_36
private def t_38 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,-16⟩ ⟨0,0⟩ ⟨83,-94⟩ 2) .skip) (.splitX3 (.leaf ⟨115,113⟩ ⟨0,0⟩ ⟨128,4⟩ 2) (.splitY3 (.leaf ⟨148,-16⟩ ⟨0,0⟩ ⟨83,-85⟩ 2) (.leaf ⟨128,-16⟩ ⟨0,0⟩ ⟨85,-92⟩ 3))))
private theorem c_38 : checkTwoVarTree true (589824) (688128) (65536) (32768) (753664) (606208) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitX3 (.leaf ⟨68,55⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitY3 (.leaf ⟨71,67⟩ ⟨0,0⟩ ⟨128,8⟩ 3) (.splitY2 .skip (.leaf ⟨21,17⟩ ⟨0,0⟩ ⟨44,0⟩ 2))))
private theorem c_39 : checkTwoVarTree true (557056) (753664) (32768) (32768) (753664) (606208) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨91,110⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨65,107⟩ ⟨128,14⟩ ⟨0,0⟩ 1)) (.splitY2 (.splitX2 (.leaf ⟨21,18⟩ ⟨0,0⟩ ⟨32,0⟩ 1) (.leaf ⟨128,-4⟩ ⟨81,-105⟩ ⟨0,0⟩ 1)) (.leaf ⟨57,86⟩ ⟨128,12⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨87,75⟩ ⟨0,0⟩ ⟨128,4⟩ 8) (.splitY2 (.leaf ⟨91,56⟩ ⟨0,0⟩ ⟨128,-18⟩ 3) (.leaf ⟨71,60⟩ ⟨0,0⟩ ⟨128,0⟩ 4))))
private theorem c_40 : checkTwoVarTree true (622592) (753664) (32768) (32768) (753664) (606208) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitX2 t_39 t_40
private theorem c_41 : checkTwoVarTree true (589824) (753664) (65536) (32768) (753664) (606208) (32768) (16384) t_41 = true := combine_splitX2 (by decide) c_39 c_40
private def t_42 : TwoVarTree := .splitY2 t_38 t_41
private theorem c_42 : checkTwoVarTree true (589824) (720896) (65536) (65536) (753664) (606208) (32768) (16384) t_42 = true := combine_splitY2 (by decide) c_38 c_41
private def t_43 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨81,95⟩ ⟨0,0⟩ ⟨128,16⟩ 2) (.leaf ⟨68,79⟩ ⟨0,0⟩ ⟨128,16⟩ 4)) .skip))
private theorem c_43 : checkTwoVarTree true (589824) (688128) (65536) (32768) (753664) (638976) (32768) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨57,55⟩ ⟨0,0⟩ ⟨128,2⟩ 3) (.leaf ⟨41,35⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitY3 (.leaf ⟨42,35⟩ ⟨0,0⟩ ⟨128,0⟩ 3) .skip))
private theorem c_44 : checkTwoVarTree true (557056) (753664) (32768) (32768) (753664) (638976) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨34,41⟩ ⟨4,0⟩ ⟨64,8⟩ 2) (.leaf ⟨34,31⟩ ⟨11,-3⟩ ⟨56,0⟩ 3)) (.splitY2 (.leaf ⟨68,67⟩ ⟨15,-1⟩ ⟨128,4⟩ 6) (.splitX2 (.leafQ3 4) (.leaf ⟨35,50⟩ ⟨96,4⟩ ⟨0,0⟩ 2))))
private theorem c_45 : checkTwoVarTree true (622592) (753664) (32768) (32768) (737280) (638976) (16384) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leaf ⟨58,49⟩ ⟨0,0⟩ ⟨116,0⟩ 4))) (.splitY2 (.leaf ⟨21,18⟩ ⟨0,0⟩ ⟨64,0⟩ 4) (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_46 : checkTwoVarTree true (622592) (753664) (32768) (32768) (770048) (638976) (16384) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX3 t_45 t_46
private theorem c_47 : checkTwoVarTree true (622592) (753664) (32768) (32768) (753664) (638976) (32768) (16384) t_47 = true := combine_splitX3 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .splitX2 t_44 t_47
private theorem c_48 : checkTwoVarTree true (589824) (753664) (65536) (32768) (753664) (638976) (32768) (16384) t_48 = true := combine_splitX2 (by decide) c_44 c_47
private def t_49 : TwoVarTree := .splitY2 t_43 t_48
private theorem c_49 : checkTwoVarTree true (589824) (720896) (65536) (65536) (753664) (638976) (32768) (16384) t_49 = true := combine_splitY2 (by decide) c_43 c_48
private def t_50 : TwoVarTree := .splitY3 t_42 t_49
private theorem c_50 : checkTwoVarTree true (589824) (720896) (65536) (65536) (753664) (622592) (32768) (32768) t_50 = true := combine_splitY3 (by decide) c_42 c_49
private def t_51 : TwoVarTree := .splitX3 t_37 t_50
private theorem c_51 : checkTwoVarTree true (589824) (720896) (65536) (65536) (720896) (622592) (65536) (32768) t_51 = true := combine_splitX3 (by decide) c_37 c_50
private def t_52 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨152,-16⟩ ⟨49,-66⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨107,118⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨116,-8⟩ ⟨53,-64⟩ ⟨0,0⟩ 2) (.leaf ⟨144,0⟩ ⟨85,-95⟩ ⟨0,0⟩ 7)))) (.leaf ⟨95,86⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_52 : checkTwoVarTree true (720896) (688128) (65536) (32768) (688128) (622592) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨63,67⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨71,80⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 1)))
private theorem c_53 : checkTwoVarTree true (720896) (753664) (65536) (32768) (688128) (622592) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitY2 t_52 t_53
private theorem c_54 : checkTwoVarTree true (720896) (720896) (65536) (65536) (688128) (622592) (32768) (32768) t_54 = true := combine_splitY2 (by decide) c_52 c_53
private def t_55 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨123,142⟩ ⟨96,4⟩ ⟨0,0⟩ 2) (.leaf ⟨115,120⟩ ⟨112,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨101,79⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitX3 (.leaf ⟨95,86⟩ ⟨60,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨164,-24⟩ ⟨47,-58⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨144,121⟩ ⟨96,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨94,87⟩ ⟨82,0⟩ ⟨0,0⟩ 2)))))
private theorem c_55 : checkTwoVarTree true (720896) (688128) (65536) (32768) (753664) (606208) (32768) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitX3 (.leaf ⟨43,51⟩ ⟨60,2⟩ ⟨0,0⟩ 3) (.splitY3 (.splitY2 (.leaf ⟨95,100⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.leaf ⟨17,19⟩ ⟨24,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨128,-16⟩ ⟨73,-110⟩ ⟨0,0⟩ 2) (.leaf ⟨96,101⟩ ⟨126,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨71,80⟩ ⟨120,0⟩ ⟨0,0⟩ 3))))
private theorem c_56 : checkTwoVarTree true (688128) (753664) (32768) (32768) (753664) (606208) (32768) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨91,90⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 3))
private theorem c_57 : checkTwoVarTree true (753664) (753664) (32768) (32768) (753664) (606208) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX2 t_56 t_57
private theorem c_58 : checkTwoVarTree true (720896) (753664) (65536) (32768) (753664) (606208) (32768) (16384) t_58 = true := combine_splitX2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitY2 t_55 t_58
private theorem c_59 : checkTwoVarTree true (720896) (720896) (65536) (65536) (753664) (606208) (32768) (16384) t_59 = true := combine_splitY2 (by decide) c_55 c_58
private def t_60 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨113,101⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitY2 (.leaf ⟨48,49⟩ ⟨0,0⟩ ⟨64,4⟩ 2) (.leaf ⟨84,83⟩ ⟨0,0⟩ ⟨128,4⟩ 3))) (.splitY3 (.splitY2 (.leaf ⟨115,97⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨41,-49⟩ 5)) (.leaf ⟨70,59⟩ ⟨0,0⟩ ⟨128,0⟩ 4)))
private theorem c_60 : checkTwoVarTree true (688128) (688128) (32768) (32768) (753664) (638976) (32768) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨68,-87⟩ ⟨0,0⟩ 4) (.splitY3 (.splitY2 (.leaf ⟨128,0⟩ ⟨72,-85⟩ ⟨0,0⟩ 3) (.leaf ⟨94,87⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨61,41⟩ ⟨0,0⟩ ⟨64,-8⟩ 5) (.leaf ⟨27,24⟩ ⟨28,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨68,-1⟩ ⟨48,-50⟩ ⟨0,0⟩ 3) (.leaf ⟨144,0⟩ ⟨101,-96⟩ ⟨0,0⟩ 2)))))
private theorem c_61 : checkTwoVarTree true (753664) (688128) (32768) (32768) (753664) (638976) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitX2 t_60 t_61
private theorem c_62 : checkTwoVarTree true (720896) (688128) (65536) (32768) (753664) (638976) (32768) (16384) t_62 = true := combine_splitX2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := (.splitY3 (.leaf ⟨63,69⟩ ⟨104,0⟩ ⟨0,0⟩ 6) (.splitY2 (.leaf ⟨63,67⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨42,47⟩ ⟨88,0⟩ ⟨0,0⟩ 2)))
private theorem c_63 : checkTwoVarTree true (688128) (753664) (32768) (32768) (737280) (638976) (16384) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨71,58⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.splitX2 (.leaf ⟨31,39⟩ ⟨68,2⟩ ⟨0,0⟩ 2) (.leaf ⟨43,47⟩ ⟨80,0⟩ ⟨0,0⟩ 1))) (.splitY2 (.splitX2 (.leafQ3 4) (.leaf ⟨65,75⟩ ⟨128,2⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨37,46⟩ ⟨96,4⟩ ⟨0,0⟩ 2) (.leaf ⟨43,47⟩ ⟨96,0⟩ ⟨0,0⟩ 2))))
private theorem c_64 : checkTwoVarTree true (688128) (753664) (32768) (32768) (770048) (638976) (16384) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX3 t_63 t_64
private theorem c_65 : checkTwoVarTree true (688128) (753664) (32768) (32768) (753664) (638976) (32768) (16384) t_65 = true := combine_splitX3 (by decide) c_63 c_64
private def t_66 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 1)) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨91,90⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨67,67⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 3))))
private theorem c_66 : checkTwoVarTree true (753664) (753664) (32768) (32768) (753664) (638976) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitX2 t_65 t_66
private theorem c_67 : checkTwoVarTree true (720896) (753664) (65536) (32768) (753664) (638976) (32768) (16384) t_67 = true := combine_splitX2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .splitY2 t_62 t_67
private theorem c_68 : checkTwoVarTree true (720896) (720896) (65536) (65536) (753664) (638976) (32768) (16384) t_68 = true := combine_splitY2 (by decide) c_62 c_67
private def t_69 : TwoVarTree := .splitY3 t_59 t_68
private theorem c_69 : checkTwoVarTree true (720896) (720896) (65536) (65536) (753664) (622592) (32768) (32768) t_69 = true := combine_splitY3 (by decide) c_59 c_68
private def t_70 : TwoVarTree := .splitX3 t_54 t_69
private theorem c_70 : checkTwoVarTree true (720896) (720896) (65536) (65536) (720896) (622592) (65536) (32768) t_70 = true := combine_splitX3 (by decide) c_54 c_69
private def t_71 : TwoVarTree := .splitX2 t_51 t_70
private theorem c_71 : checkTwoVarTree true (655360) (720896) (131072) (65536) (720896) (622592) (65536) (32768) t_71 = true := combine_splitX2 (by decide) c_51 c_70
private def t_72 : TwoVarTree := .splitY2 t_28 t_71
private theorem c_72 : checkTwoVarTree true (655360) (655360) (131072) (131072) (720896) (622592) (65536) (32768) t_72 = true := combine_splitY2 (by decide) c_28 c_71
private def t_73 : TwoVarTree := .splitY3 t_21 t_72
private theorem c_73 : checkTwoVarTree true (655360) (655360) (131072) (131072) (720896) (589824) (65536) (65536) t_73 = true := combine_splitY3 (by decide) c_21 c_72
private def t_74 : TwoVarTree := .splitX3 t_8 t_73
private theorem c_74 : checkTwoVarTree true (655360) (655360) (131072) (131072) (655360) (589824) (131072) (65536) t_74 = true := combine_splitX3 (by decide) c_8 c_73
private def t_75 : TwoVarTree := (.leaf ⟨160,0⟩ ⟨13,-9⟩ ⟨0,0⟩ 3)
private theorem c_75 : checkTwoVarTree true (851968) (589824) (65536) (65536) (589824) (589824) (65536) (65536) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨200,0⟩ ⟨7,-5⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨152,0⟩ ⟨11,-8⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨10,-9⟩ 4) (.splitY2 (.leaf ⟨104,-8⟩ ⟨0,0⟩ ⟨9,-9⟩ 3) (.splitX2 (.leaf ⟨86,-8⟩ ⟨0,0⟩ ⟨16,-17⟩ 2) (.leaf ⟨128,-16⟩ ⟨20,-17⟩ ⟨0,0⟩ 2))))))))
private theorem c_76 : checkTwoVarTree true (819200) (557056) (32768) (32768) (720896) (589824) (65536) (65536) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨27,17⟩ ⟨20,0⟩ ⟨0,0⟩ 3)))))
private theorem c_77 : checkTwoVarTree true (884736) (557056) (32768) (32768) (720896) (589824) (65536) (65536) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX2 t_76 t_77
private theorem c_78 : checkTwoVarTree true (851968) (557056) (65536) (32768) (720896) (589824) (65536) (65536) t_78 = true := combine_splitX2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := (.splitY3 (.leaf ⟨176,-16⟩ ⟨10,-9⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨60,-4⟩ ⟨10,-9⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨102,77⟩ ⟨38,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨4,0⟩ ⟨1,-1⟩ ⟨0,0⟩ 7) (.splitY3 (.leaf ⟨128,0⟩ ⟨33,-31⟩ ⟨0,0⟩ 6) (.splitY2 (.splitX2 (.leaf ⟨184,-16⟩ ⟨55,-52⟩ ⟨0,0⟩ 3) (.leaf ⟨104,75⟩ ⟨42,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨53,-49⟩ ⟨0,0⟩ 3)))))))
private theorem c_79 : checkTwoVarTree true (819200) (622592) (32768) (32768) (720896) (589824) (65536) (65536) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨13,9⟩ ⟨176,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨13,9⟩ ⟨176,0⟩ ⟨0,0⟩ 1) (.splitX2 (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 2) .skip))) .skip)
private theorem c_80 : checkTwoVarTree true (884736) (622592) (32768) (32768) (720896) (589824) (65536) (65536) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitX2 t_79 t_80
private theorem c_81 : checkTwoVarTree true (851968) (622592) (65536) (32768) (720896) (589824) (65536) (65536) t_81 = true := combine_splitX2 (by decide) c_79 c_80
private def t_82 : TwoVarTree := .splitY2 t_78 t_81
private theorem c_82 : checkTwoVarTree true (851968) (589824) (65536) (65536) (720896) (589824) (65536) (65536) t_82 = true := combine_splitY2 (by decide) c_78 c_81
private def t_83 : TwoVarTree := .splitX3 t_75 t_82
private theorem c_83 : checkTwoVarTree true (851968) (589824) (65536) (65536) (655360) (589824) (131072) (65536) t_83 = true := combine_splitX3 (by decide) c_75 c_82
private def t_84 : TwoVarTree := .skip
private theorem c_84 : checkTwoVarTree true (983040) (589824) (65536) (65536) (655360) (589824) (131072) (65536) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitX2 t_83 t_84
private theorem c_85 : checkTwoVarTree true (917504) (589824) (131072) (65536) (655360) (589824) (131072) (65536) t_85 = true := combine_splitX2 (by decide) c_83 c_84
private def t_86 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨91,-90⟩ ⟨0,0⟩ 2)
private theorem c_86 : checkTwoVarTree true (851968) (688128) (65536) (32768) (589824) (589824) (65536) (65536) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨95,-86⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨128,0⟩ ⟨89,-92⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨6,5⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨49,41⟩ ⟨48,0⟩ ⟨0,0⟩ 2) .skip))))))
private theorem c_87 : checkTwoVarTree true (819200) (671744) (32768) (16384) (720896) (589824) (65536) (65536) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitY3 (.leaf ⟨6,5⟩ ⟨136,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨6,5⟩ ⟨136,0⟩ ⟨0,0⟩ 1) (.splitX2 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 2) .skip)))
private theorem c_88 : checkTwoVarTree true (819200) (704512) (32768) (16384) (720896) (589824) (65536) (65536) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitY2 t_87 t_88
private theorem c_89 : checkTwoVarTree true (819200) (688128) (32768) (32768) (720896) (589824) (65536) (65536) t_89 = true := combine_splitY2 (by decide) c_87 c_88
private def t_90 : TwoVarTree := .skip
private theorem c_90 : checkTwoVarTree true (884736) (688128) (32768) (32768) (720896) (589824) (65536) (65536) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitX2 t_89 t_90
private theorem c_91 : checkTwoVarTree true (851968) (688128) (65536) (32768) (720896) (589824) (65536) (65536) t_91 = true := combine_splitX2 (by decide) c_89 c_90
private def t_92 : TwoVarTree := .splitX3 t_86 t_91
private theorem c_92 : checkTwoVarTree true (851968) (688128) (65536) (32768) (655360) (589824) (131072) (65536) t_92 = true := combine_splitX3 (by decide) c_86 c_91
private def t_93 : TwoVarTree := .skip
private theorem c_93 : checkTwoVarTree true (851968) (753664) (65536) (32768) (655360) (589824) (131072) (65536) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitY2 t_92 t_93
private theorem c_94 : checkTwoVarTree true (851968) (720896) (65536) (65536) (655360) (589824) (131072) (65536) t_94 = true := combine_splitY2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .skip
private theorem c_95 : checkTwoVarTree true (983040) (720896) (65536) (65536) (655360) (589824) (131072) (65536) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitX2 t_94 t_95
private theorem c_96 : checkTwoVarTree true (917504) (720896) (131072) (65536) (655360) (589824) (131072) (65536) t_96 = true := combine_splitX2 (by decide) c_94 c_95
private def t_97 : TwoVarTree := .splitY2 t_85 t_96
private theorem c_97 : checkTwoVarTree true (917504) (655360) (131072) (131072) (655360) (589824) (131072) (65536) t_97 = true := combine_splitY2 (by decide) c_85 c_96
private def t_98 : TwoVarTree := .splitX2 t_74 t_97
private theorem c_98 : checkTwoVarTree true (786432) (655360) (262144) (131072) (655360) (589824) (131072) (65536) t_98 = true := combine_splitX2 (by decide) c_74 c_97

def s3_tree_384 : TwoVarTree := t_98
theorem s3_cert_384 : checkTwoVarTree true (786432) (655360) (262144) (131072) (655360) (589824) (131072) (65536) s3_tree_384 = true := c_98

end DualSmale
