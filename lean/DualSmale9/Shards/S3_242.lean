import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (131072) (655360) (131072) (131072) (-655360) (655360) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree true (393216) (589824) (131072) (65536) (-720896) (589824) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))) .skip)
private theorem c_2 : checkTwoVarTree true (327680) (720896) (65536) (65536) (-720896) (589824) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX3 .skip (.leaf ⟨112,6⟩ ⟨35,-85⟩ ⟨0,0⟩ 3))))) .skip))
private theorem c_3 : checkTwoVarTree true (458752) (688128) (65536) (32768) (-753664) (557056) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitX3 .skip (.leaf ⟨110,4⟩ ⟨27,-98⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.leaf ⟨112,8⟩ ⟨33,-124⟩ ⟨0,0⟩ 3))))) .skip)
private theorem c_4 : checkTwoVarTree true (425984) (753664) (32768) (32768) (-753664) (557056) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨108,2⟩ ⟨29,-101⟩ ⟨0,0⟩ 4))) .skip) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨72,-10⟩ ⟨10,-69⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨110,0⟩ ⟨21,-127⟩ ⟨0,0⟩ 4)) (.leaf ⟨112,-14⟩ ⟨18,-135⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨17,-127⟩ ⟨0,0⟩ 3)))))
private theorem c_5 : checkTwoVarTree true (491520) (737280) (32768) (16384) (-753664) (557056) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨56,-8⟩ ⟨5,-64⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨16,0⟩ ⟨1,-16⟩ ⟨0,0⟩ 5))) (.splitY3 (.splitX3 (.leaf ⟨17,119⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨13,33⟩ ⟨164,-8⟩ ⟨1,0⟩ 4)) (.splitX3 .skip (.leaf ⟨64,0⟩ ⟨3,-64⟩ ⟨0,0⟩ 3))))
private theorem c_6 : checkTwoVarTree true (475136) (770048) (16384) (16384) (-753664) (557056) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨14,-127⟩ ⟨0,0⟩ 7) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨15,-127⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨128,0⟩ ⟨13,-127⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 .skip (.leaf ⟨8,28⟩ ⟨154,-2⟩ ⟨1,0⟩ 4)) (.leaf ⟨13,43⟩ ⟨64,0⟩ ⟨0,0⟩ 3))))
private theorem c_7 : checkTwoVarTree true (507904) (770048) (16384) (16384) (-753664) (557056) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (491520) (770048) (32768) (16384) (-753664) (557056) (32768) (32768) t_8 = true := combine_splitX2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .splitY2 t_5 t_8
private theorem c_9 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-753664) (557056) (32768) (32768) t_9 = true := combine_splitY2 (by decide) c_5 c_8
private def t_10 : TwoVarTree := .splitX2 t_4 t_9
private theorem c_10 : checkTwoVarTree true (458752) (753664) (65536) (32768) (-753664) (557056) (32768) (32768) t_10 = true := combine_splitX2 (by decide) c_4 c_9
private def t_11 : TwoVarTree := .splitY2 t_3 t_10
private theorem c_11 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-753664) (557056) (32768) (32768) t_11 = true := combine_splitY2 (by decide) c_3 c_10
private def t_12 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨23,126⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨15,45⟩ ⟨64,0⟩ ⟨0,0⟩ 3)))))
private theorem c_12 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-688128) (557056) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX3 t_11 t_12
private theorem c_13 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-720896) (557056) (65536) (32768) t_13 = true := combine_splitX3 (by decide) c_11 c_12
private def t_14 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨9,20⟩ ⟨170,0⟩ ⟨1,-2⟩ 4) .skip))) (.splitX2 (.splitY2 .skip (.leaf ⟨22,81⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,22⟩ ⟨144,16⟩ ⟨1,0⟩ 3)))))) .skip)))
private theorem c_14 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-753664) (622592) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX3 .skip (.leaf ⟨53,-7⟩ ⟨10,-51⟩ ⟨0,0⟩ 3))))) .skip))
private theorem c_15 : checkTwoVarTree true (458752) (688128) (65536) (32768) (-688128) (622592) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX3 .skip (.leaf ⟨57,2⟩ ⟨15,-50⟩ ⟨0,0⟩ 4)))) (.splitX2 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨21,109⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.splitY2 (.splitX3 .skip (.leaf ⟨128,4⟩ ⟨35,-139⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨48,2⟩ ⟨5,-64⟩ ⟨0,0⟩ 4)) (.leaf ⟨16,69⟩ ⟨144,0⟩ ⟨0,-1⟩ 5))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,40⟩ ⟨128,16⟩ ⟨1,0⟩ 3)))))))
private theorem c_16 : checkTwoVarTree true (425984) (753664) (32768) (32768) (-688128) (622592) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨64,16⟩ ⟨31,-55⟩ ⟨0,0⟩ 4)) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨7,27⟩ ⟨32,0⟩ ⟨0,0⟩ 3)) .skip)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨110,-4⟩ ⟨33,-126⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨64,0⟩ ⟨11,-63⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨6,121⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨64,0⟩ ⟨10,-63⟩ ⟨0,0⟩ 3)))))
private theorem c_17 : checkTwoVarTree true (491520) (737280) (32768) (16384) (-688128) (622592) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨25,117⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨28,101⟩ ⟨144,-8⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨11,-128⟩ ⟨0,0⟩ 4))) (.splitY3 (.splitX3 (.leaf ⟨16,0⟩ ⟨1,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨5,25⟩ ⟨44,0⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨13,85⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))
private theorem c_18 : checkTwoVarTree true (475136) (770048) (16384) (16384) (-688128) (622592) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨18,-127⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,84⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨31,84⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_19 : checkTwoVarTree true (507904) (761856) (16384) (8192) (-688128) (622592) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨16,-127⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨5,16⟩ ⟨154,16⟩ ⟨1,-2⟩ 5) (.leaf ⟨7,13⟩ ⟨176,12⟩ ⟨1,-2⟩ 3)) (.splitY2 (.leaf ⟨4,14⟩ ⟨154,32⟩ ⟨1,-2⟩ 6) (.leaf ⟨6,13⟩ ⟨180,32⟩ ⟨1,-2⟩ 3))) (.leaf ⟨18,59⟩ ⟨128,-20⟩ ⟨0,0⟩ 4)))
private theorem c_20 : checkTwoVarTree true (507904) (778240) (16384) (8192) (-688128) (622592) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitY2 t_19 t_20
private theorem c_21 : checkTwoVarTree true (507904) (770048) (16384) (16384) (-688128) (622592) (32768) (32768) t_21 = true := combine_splitY2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .splitX2 t_18 t_21
private theorem c_22 : checkTwoVarTree true (491520) (770048) (32768) (16384) (-688128) (622592) (32768) (32768) t_22 = true := combine_splitX2 (by decide) c_18 c_21
private def t_23 : TwoVarTree := .splitY2 t_17 t_22
private theorem c_23 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-688128) (622592) (32768) (32768) t_23 = true := combine_splitY2 (by decide) c_17 c_22
private def t_24 : TwoVarTree := .splitX2 t_16 t_23
private theorem c_24 : checkTwoVarTree true (458752) (753664) (65536) (32768) (-688128) (622592) (32768) (32768) t_24 = true := combine_splitX2 (by decide) c_16 c_23
private def t_25 : TwoVarTree := .splitY2 t_15 t_24
private theorem c_25 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-688128) (622592) (32768) (32768) t_25 = true := combine_splitY2 (by decide) c_15 c_24
private def t_26 : TwoVarTree := .splitX3 t_14 t_25
private theorem c_26 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-720896) (622592) (65536) (32768) t_26 = true := combine_splitX3 (by decide) c_14 c_25
private def t_27 : TwoVarTree := .splitY3 t_13 t_26
private theorem c_27 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-720896) (589824) (65536) (65536) t_27 = true := combine_splitY3 (by decide) c_13 c_26
private def t_28 : TwoVarTree := .splitX2 t_2 t_27
private theorem c_28 : checkTwoVarTree true (393216) (720896) (131072) (65536) (-720896) (589824) (65536) (65536) t_28 = true := combine_splitX2 (by decide) c_2 c_27
private def t_29 : TwoVarTree := .splitY2 t_1 t_28
private theorem c_29 : checkTwoVarTree true (393216) (655360) (131072) (131072) (-720896) (589824) (65536) (65536) t_29 = true := combine_splitY2 (by decide) c_1 c_28
private def t_30 : TwoVarTree := .skip
private theorem c_30 : checkTwoVarTree true (393216) (589824) (131072) (65536) (-589824) (589824) (65536) (65536) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_31 : checkTwoVarTree true (327680) (720896) (65536) (65536) (-589824) (589824) (65536) (65536) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_32 : checkTwoVarTree true (458752) (688128) (65536) (32768) (-589824) (589824) (65536) (65536) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨64,0⟩ ⟨3,-64⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))))
private theorem c_33 : checkTwoVarTree true (425984) (753664) (32768) (32768) (-589824) (589824) (65536) (65536) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) (.splitY3 (.leaf ⟨128,0⟩ ⟨42,-121⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨13,-127⟩ ⟨0,0⟩ 2) (.leaf ⟨64,0⟩ ⟨10,-63⟩ ⟨0,0⟩ 2)) (.leaf ⟨19,67⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))
private theorem c_34 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-589824) (589824) (65536) (65536) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (458752) (753664) (65536) (32768) (-589824) (589824) (65536) (65536) t_35 = true := combine_splitX2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitY2 t_32 t_35
private theorem c_36 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-589824) (589824) (65536) (65536) t_36 = true := combine_splitY2 (by decide) c_32 c_35
private def t_37 : TwoVarTree := .splitX2 t_31 t_36
private theorem c_37 : checkTwoVarTree true (393216) (720896) (131072) (65536) (-589824) (589824) (65536) (65536) t_37 = true := combine_splitX2 (by decide) c_31 c_36
private def t_38 : TwoVarTree := .splitY2 t_30 t_37
private theorem c_38 : checkTwoVarTree true (393216) (655360) (131072) (131072) (-589824) (589824) (65536) (65536) t_38 = true := combine_splitY2 (by decide) c_30 c_37
private def t_39 : TwoVarTree := .splitX3 t_29 t_38
private theorem c_39 : checkTwoVarTree true (393216) (655360) (131072) (131072) (-655360) (589824) (131072) (65536) t_39 = true := combine_splitX3 (by decide) c_29 c_38
private def t_40 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨8,43⟩ ⟨80,-12⟩ ⟨0,0⟩ 3) .skip)))) (.splitY2 (.splitX2 .skip (.leaf ⟨2,14⟩ ⟨128,30⟩ ⟨1,-1⟩ 8)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨7,15⟩ ⟨146,0⟩ ⟨0,-3⟩ 5) .skip) (.leaf ⟨7,40⟩ ⟨144,-16⟩ ⟨0,-1⟩ 4)) (.leaf ⟨6,16⟩ ⟨218,18⟩ ⟨1,-2⟩ 4)))))) .skip)))) .skip)))
private theorem c_40 : checkTwoVarTree true (393216) (655360) (131072) (131072) (-720896) (720896) (65536) (65536) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .skip
private theorem c_41 : checkTwoVarTree true (393216) (589824) (131072) (65536) (-589824) (720896) (65536) (65536) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨64,-2⟩ ⟨12,-79⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨118,0⟩ ⟨25,-158⟩ ⟨0,0⟩ 3))))))))) .skip)
private theorem c_42 : checkTwoVarTree true (327680) (720896) (65536) (65536) (-589824) (720896) (65536) (65536) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX3 .skip (.leaf ⟨112,-4⟩ ⟨27,-127⟩ ⟨0,0⟩ 4))))) .skip))
private theorem c_43 : checkTwoVarTree true (458752) (688128) (65536) (32768) (-622592) (688128) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨9,-128⟩ ⟨0,0⟩ 3)))) (.splitX2 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨13,47⟩ ⟨64,-10⟩ ⟨0,0⟩ 6))) (.splitY2 (.splitX3 .skip (.leaf ⟨16,0⟩ ⟨1,-16⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 .skip (.leaf ⟨1,41⟩ ⟨64,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨48,0⟩ ⟨9,-80⟩ ⟨0,0⟩ 4))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨3,83⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))))))
private theorem c_44 : checkTwoVarTree true (425984) (753664) (32768) (32768) (-622592) (688128) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨18,-127⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨6,35⟩ ⟨48,0⟩ ⟨0,0⟩ 5))) (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨112,16⟩ ⟨57,-144⟩ ⟨0,0⟩ 5)) (.leaf ⟨34,95⟩ ⟨144,-18⟩ ⟨0,0⟩ 4)) (.splitX3 (.leaf ⟨128,0⟩ ⟨21,-126⟩ ⟨0,0⟩ 5) (.leaf ⟨19,69⟩ ⟨126,-4⟩ ⟨0,0⟩ 3))))
private theorem c_45 : checkTwoVarTree true (491520) (737280) (32768) (16384) (-622592) (671744) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨21,120⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨96,0⟩ ⟨22,-151⟩ ⟨0,0⟩ 4)) (.leaf ⟨92,-2⟩ ⟨23,-151⟩ ⟨0,0⟩ 4)) (.splitX3 (.leaf ⟨7,43⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨11,61⟩ ⟨132,-4⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX3 (.leaf ⟨64,0⟩ ⟨10,-63⟩ ⟨0,0⟩ 3) (.leaf ⟨4,10⟩ ⟨104,4⟩ ⟨0,-1⟩ 5)) (.leaf ⟨19,60⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_46 : checkTwoVarTree true (491520) (770048) (32768) (16384) (-622592) (671744) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitY2 t_45 t_46
private theorem c_47 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-622592) (671744) (32768) (16384) t_47 = true := combine_splitY2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨9,18⟩ ⟨218,22⟩ ⟨1,-4⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨8,3⟩ ⟨72,-72⟩ ⟨0,-1⟩ 3) (.splitY3 (.leaf ⟨5,19⟩ ⟨218,26⟩ ⟨1,-3⟩ 2) .skip)) (.leaf ⟨7,14⟩ ⟨218,30⟩ ⟨1,-3⟩ 3)))))
private theorem c_48 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-638976) (704512) (16384) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨18,33⟩ ⟨160,-48⟩ ⟨1,-1⟩ 4) (.leaf ⟨11,84⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))) (.splitX2 (.splitY2 (.splitX2 .skip (.leaf ⟨21,81⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨11,86⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨6,5⟩ ⟨96,-40⟩ ⟨0,-1⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨10,39⟩ ⟨148,-20⟩ ⟨0,-1⟩ 5) (.leaf ⟨9,22⟩ ⟨218,4⟩ ⟨0,-3⟩ 3)) (.leaf ⟨19,60⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_49 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-606208) (704512) (16384) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitX3 t_48 t_49
private theorem c_50 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-622592) (704512) (32768) (16384) t_50 = true := combine_splitX3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitY3 t_47 t_50
private theorem c_51 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-622592) (688128) (32768) (32768) t_51 = true := combine_splitY3 (by decide) c_47 c_50
private def t_52 : TwoVarTree := .splitX2 t_44 t_51
private theorem c_52 : checkTwoVarTree true (458752) (753664) (65536) (32768) (-622592) (688128) (32768) (32768) t_52 = true := combine_splitX2 (by decide) c_44 c_51
private def t_53 : TwoVarTree := .splitY2 t_43 t_52
private theorem c_53 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-622592) (688128) (32768) (32768) t_53 = true := combine_splitY2 (by decide) c_43 c_52
private def t_54 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6))))
private theorem c_54 : checkTwoVarTree true (458752) (688128) (65536) (32768) (-557056) (688128) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨56,0⟩ ⟨19,-61⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨30,125⟩ ⟨164,0⟩ ⟨0,0⟩ 3)))))
private theorem c_55 : checkTwoVarTree true (425984) (737280) (32768) (16384) (-557056) (688128) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨104,0⟩ ⟨31,-124⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨56,8⟩ ⟨25,-70⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨48,0⟩ ⟨17,-70⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨128,0⟩ ⟨-1,-128⟩ ⟨0,0⟩ 3) (.leaf ⟨16,87⟩ ⟨144,-2⟩ ⟨0,0⟩ 3)))) (.splitY2 (.splitY3 (.leaf ⟨96,0⟩ ⟨37,-143⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨9,-128⟩ ⟨0,0⟩ 4)) (.leaf ⟨2,89⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_56 : checkTwoVarTree true (425984) (770048) (32768) (16384) (-557056) (688128) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitY2 t_55 t_56
private theorem c_57 : checkTwoVarTree true (425984) (753664) (32768) (32768) (-557056) (688128) (32768) (32768) t_57 = true := combine_splitY2 (by decide) c_55 c_56
private def t_58 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨64,0⟩ ⟨10,-63⟩ ⟨0,0⟩ 8) (.leaf ⟨128,0⟩ ⟨18,-127⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨128,0⟩ ⟨27,-125⟩ ⟨0,0⟩ 2) (.leaf ⟨10,89⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨10,43⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨11,61⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨64,0⟩ ⟨11,-63⟩ ⟨0,0⟩ 3)))
private theorem c_58 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-557056) (688128) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX2 t_57 t_58
private theorem c_59 : checkTwoVarTree true (458752) (753664) (65536) (32768) (-557056) (688128) (32768) (32768) t_59 = true := combine_splitX2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := .splitY2 t_54 t_59
private theorem c_60 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-557056) (688128) (32768) (32768) t_60 = true := combine_splitY2 (by decide) c_54 c_59
private def t_61 : TwoVarTree := .splitX3 t_53 t_60
private theorem c_61 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-589824) (688128) (65536) (32768) t_61 = true := combine_splitX3 (by decide) c_53 c_60
private def t_62 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitY3 (.splitX2 .skip (.leaf ⟨10,18⟩ ⟨218,6⟩ ⟨0,-5⟩ 3)) .skip) (.splitX2 (.splitY2 .skip (.leaf ⟨2,14⟩ ⟨212,74⟩ ⟨1,-4⟩ 3)) (.leaf ⟨5,9⟩ ⟨154,16⟩ ⟨0,-3⟩ 4)))))) .skip)))
private theorem c_62 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-622592) (753664) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨25,114⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))) .skip))
private theorem c_63 : checkTwoVarTree true (458752) (688128) (65536) (32768) (-557056) (753664) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨19,83⟩ ⟨218,0⟩ ⟨7,-14⟩ 3))) (.splitY2 (.splitX2 .skip (.leaf ⟨90,4⟩ ⟨39,-201⟩ ⟨-9,-7⟩ 2)) (.leaf ⟨2,89⟩ ⟨128,0⟩ ⟨0,0⟩ 5))))) .skip)
private theorem c_64 : checkTwoVarTree true (425984) (753664) (32768) (32768) (-557056) (753664) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX3 .skip (.splitX2 .skip (.leaf ⟨8,81⟩ ⟨136,8⟩ ⟨0,0⟩ 4)))) (.splitY2 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨27,-125⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨11,84⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨7,18⟩ ⟨200,24⟩ ⟨1,-2⟩ 6))))
private theorem c_65 : checkTwoVarTree true (491520) (737280) (32768) (16384) (-557056) (737280) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨20,79⟩ ⟨218,-2⟩ ⟨6,-12⟩ 4)) (.leaf ⟨10,43⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨7,12⟩ ⟨192,-24⟩ ⟨1,-2⟩ 4) (.leaf ⟨6,29⟩ ⟨64,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨6,19⟩ ⟨216,12⟩ ⟨0,-4⟩ 2)))
private theorem c_66 : checkTwoVarTree true (475136) (770048) (16384) (16384) (-557056) (737280) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨3,15⟩ ⟨192,40⟩ ⟨1,-2⟩ 4) (.leaf ⟨5,13⟩ ⟨154,20⟩ ⟨0,-3⟩ 3)) (.leaf ⟨6,59⟩ ⟨148,20⟩ ⟨0,0⟩ 5)) (.leaf ⟨12,12⟩ ⟨218,-52⟩ ⟨1,-2⟩ 4))
private theorem c_67 : checkTwoVarTree true (507904) (770048) (16384) (16384) (-557056) (737280) (32768) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitX2 t_66 t_67
private theorem c_68 : checkTwoVarTree true (491520) (770048) (32768) (16384) (-557056) (737280) (32768) (16384) t_68 = true := combine_splitX2 (by decide) c_66 c_67
private def t_69 : TwoVarTree := .splitY2 t_65 t_68
private theorem c_69 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-557056) (737280) (32768) (16384) t_69 = true := combine_splitY2 (by decide) c_65 c_68
private def t_70 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨5,8⟩ ⟨154,8⟩ ⟨0,-3⟩ 3)) .skip))) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨5,35⟩ ⟨218,30⟩ ⟨3,-4⟩ 2)))) (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨8,38⟩ ⟨218,28⟩ ⟨5,-7⟩ 3) (.leaf ⟨1,9⟩ ⟨154,34⟩ ⟨0,-3⟩ 4))) (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨5,16⟩ ⟨218,42⟩ ⟨-1,-6⟩ 4)) (.leaf ⟨8,15⟩ ⟨218,10⟩ ⟨-1,-5⟩ 3)) (.leaf ⟨5,13⟩ ⟨218,38⟩ ⟨0,-4⟩ 3)))))
private theorem c_70 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-557056) (770048) (32768) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitY3 t_69 t_70
private theorem c_71 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-557056) (753664) (32768) (32768) t_71 = true := combine_splitY3 (by decide) c_69 c_70
private def t_72 : TwoVarTree := .splitX2 t_64 t_71
private theorem c_72 : checkTwoVarTree true (458752) (753664) (65536) (32768) (-557056) (753664) (32768) (32768) t_72 = true := combine_splitX2 (by decide) c_64 c_71
private def t_73 : TwoVarTree := .splitY2 t_63 t_72
private theorem c_73 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-557056) (753664) (32768) (32768) t_73 = true := combine_splitY2 (by decide) c_63 c_72
private def t_74 : TwoVarTree := .splitX3 t_62 t_73
private theorem c_74 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-589824) (753664) (65536) (32768) t_74 = true := combine_splitX3 (by decide) c_62 c_73
private def t_75 : TwoVarTree := .splitY3 t_61 t_74
private theorem c_75 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-589824) (720896) (65536) (65536) t_75 = true := combine_splitY3 (by decide) c_61 c_74
private def t_76 : TwoVarTree := .splitX2 t_42 t_75
private theorem c_76 : checkTwoVarTree true (393216) (720896) (131072) (65536) (-589824) (720896) (65536) (65536) t_76 = true := combine_splitX2 (by decide) c_42 c_75
private def t_77 : TwoVarTree := .splitY2 t_41 t_76
private theorem c_77 : checkTwoVarTree true (393216) (655360) (131072) (131072) (-589824) (720896) (65536) (65536) t_77 = true := combine_splitY2 (by decide) c_41 c_76
private def t_78 : TwoVarTree := .splitX3 t_40 t_77
private theorem c_78 : checkTwoVarTree true (393216) (655360) (131072) (131072) (-655360) (720896) (131072) (65536) t_78 = true := combine_splitX3 (by decide) c_40 c_77
private def t_79 : TwoVarTree := .splitY3 t_39 t_78
private theorem c_79 : checkTwoVarTree true (393216) (655360) (131072) (131072) (-655360) (655360) (131072) (131072) t_79 = true := combine_splitY3 (by decide) c_39 c_78
private def t_80 : TwoVarTree := .splitX2 t_0 t_79
private theorem c_80 : checkTwoVarTree true (262144) (655360) (262144) (131072) (-655360) (655360) (131072) (131072) t_80 = true := combine_splitX2 (by decide) c_0 c_79

def s3_tree_242 : TwoVarTree := t_80
theorem s3_cert_242 : checkTwoVarTree true (262144) (655360) (262144) (131072) (-655360) (655360) (131072) (131072) s3_tree_242 = true := c_80

end DualSmale
