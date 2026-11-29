import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨13,-29⟩ ⟨0,0⟩ 1) (.splitX3 (.splitY3 (.leaf ⟨112,-16⟩ ⟨0,0⟩ ⟨5,-128⟩ 5) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨1,-32⟩ 3)) (.splitY3 (.leaf ⟨17,94⟩ ⟨0,0⟩ ⟨128,0⟩ 4) .skip)))
private theorem c_0 : checkTwoVarTree true (540672) (671744) (16384) (16384) (294912) (819200) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨46,0⟩ ⟨7,-14⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨32,45⟩ ⟨144,0⟩ ⟨33,-13⟩ 7) (.leaf ⟨32,37⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨16,23⟩ ⟨64,-2⟩ ⟨0,0⟩ 1) (.leaf ⟨18,37⟩ ⟨154,24⟩ ⟨0,0⟩ 2)))
private theorem c_1 : checkTwoVarTree true (573440) (671744) (16384) (16384) (294912) (819200) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitX2 t_0 t_1
private theorem c_2 : checkTwoVarTree true (557056) (671744) (32768) (16384) (294912) (819200) (32768) (32768) t_2 = true := combine_splitX2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨10,-63⟩ 3) (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨51,-141⟩ 5) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨26,-125⟩ 2))) (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨19,-127⟩ 3) (.splitX2 .skip (.splitX3 (.leaf ⟨18,37⟩ ⟨144,26⟩ ⟨8,-2⟩ 3) (.leaf ⟨17,65⟩ ⟨61,20⟩ ⟨130,0⟩ 5)))) (.splitY3 (.splitX2 .skip (.splitX3 (.leaf ⟨21,65⟩ ⟨46,16⟩ ⟨166,4⟩ 4) (.leaf ⟨7,20⟩ ⟨0,0⟩ ⟨62,0⟩ 4))) .skip)))
private theorem c_3 : checkTwoVarTree true (557056) (671744) (32768) (16384) (360448) (819200) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX3 t_2 t_3
private theorem c_4 : checkTwoVarTree true (557056) (671744) (32768) (16384) (327680) (819200) (65536) (32768) t_4 = true := combine_splitX3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨64,-16⟩ ⟨48,-159⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨17,21⟩ ⟨112,-8⟩ ⟨0,0⟩ 2) (.leaf ⟨17,27⟩ ⟨136,2⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨64,-16⟩ ⟨54,-175⟩ ⟨0,0⟩ 1) (.leaf ⟨17,22⟩ ⟨130,-8⟩ ⟨0,0⟩ 3))) (.splitY2 (.leaf ⟨18,23⟩ ⟨114,-2⟩ ⟨0,0⟩ 2) (.leaf ⟨9,11⟩ ⟨57,-4⟩ ⟨0,0⟩ 2)))
private theorem c_5 : checkTwoVarTree true (557056) (704512) (32768) (16384) (294912) (819200) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨53,-117⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨31,47⟩ ⟨160,0⟩ ⟨0,0⟩ 2) (.leaf ⟨14,41⟩ ⟨15,4⟩ ⟨128,0⟩ 5)))
private theorem c_6 : checkTwoVarTree true (557056) (704512) (32768) (16384) (360448) (802816) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨17,22⟩ ⟨110,-8⟩ ⟨0,0⟩ 3) (.splitX3 (.splitY3 (.leaf ⟨9,41⟩ ⟨31,9⟩ ⟨132,4⟩ 3) (.leaf ⟨8,41⟩ ⟨0,0⟩ ⟨134,8⟩ 4)) (.leaf ⟨12,41⟩ ⟨15,4⟩ ⟨152,0⟩ 6))) (.leaf ⟨9,11⟩ ⟨58,-4⟩ ⟨0,0⟩ 3))
private theorem c_7 : checkTwoVarTree true (557056) (704512) (32768) (16384) (344064) (835584) (16384) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY3 (.splitX2 (.leaf ⟨13,41⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨14,41⟩ ⟨31,9⟩ ⟨128,2⟩ 4)) (.splitX2 (.splitX3 (.leaf ⟨11,42⟩ ⟨13,5⟩ ⟨178,16⟩ 5) .skip) (.splitX3 (.leaf ⟨12,41⟩ ⟨23,8⟩ ⟨152,12⟩ 4) (.leaf ⟨8,23⟩ ⟨0,0⟩ ⟨100,2⟩ 4))))
private theorem c_8 : checkTwoVarTree true (557056) (704512) (32768) (16384) (376832) (835584) (16384) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX3 t_7 t_8
private theorem c_9 : checkTwoVarTree true (557056) (704512) (32768) (16384) (360448) (835584) (32768) (16384) t_9 = true := combine_splitX3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitY3 t_6 t_9
private theorem c_10 : checkTwoVarTree true (557056) (704512) (32768) (16384) (360448) (819200) (32768) (32768) t_10 = true := combine_splitY3 (by decide) c_6 c_9
private def t_11 : TwoVarTree := .splitX3 t_5 t_10
private theorem c_11 : checkTwoVarTree true (557056) (704512) (32768) (16384) (327680) (819200) (65536) (32768) t_11 = true := combine_splitX3 (by decide) c_5 c_10
private def t_12 : TwoVarTree := .splitY2 t_4 t_11
private theorem c_12 : checkTwoVarTree true (557056) (688128) (32768) (32768) (327680) (819200) (65536) (32768) t_12 = true := combine_splitY2 (by decide) c_4 c_11
private def t_13 : TwoVarTree := (.splitX2 (.leaf ⟨34,37⟩ ⟨160,-16⟩ ⟨0,0⟩ 4) (.leaf ⟨35,35⟩ ⟨144,-12⟩ ⟨0,0⟩ 1))
private theorem c_13 : checkTwoVarTree true (622592) (671744) (32768) (16384) (294912) (819200) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨33,36⟩ ⟨126,-8⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨34,45⟩ ⟨156,4⟩ ⟨29,-9⟩ 2) (.leaf ⟨19,36⟩ ⟨128,24⟩ ⟨8,-2⟩ 4))) (.splitY3 (.leaf ⟨34,45⟩ ⟨152,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨19,37⟩ ⟨142,32⟩ ⟨0,0⟩ 1) (.leaf ⟨19,29⟩ ⟨120,4⟩ ⟨0,0⟩ 2)))) (.splitY2 (.leaf ⟨5,7⟩ ⟨26,2⟩ ⟨0,0⟩ 2) (.leaf ⟨20,37⟩ ⟨132,28⟩ ⟨0,0⟩ 2)))
private theorem c_14 : checkTwoVarTree true (622592) (671744) (32768) (16384) (360448) (819200) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX3 t_13 t_14
private theorem c_15 : checkTwoVarTree true (622592) (671744) (32768) (16384) (327680) (819200) (65536) (32768) t_15 = true := combine_splitX3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨19,22⟩ ⟨104,-4⟩ ⟨0,0⟩ 2) (.leaf ⟨10,11⟩ ⟨48,-2⟩ ⟨0,0⟩ 1)) (.splitX2 (.splitY3 (.leaf ⟨34,35⟩ ⟨142,-16⟩ ⟨0,0⟩ 1) (.splitY2 (.leaf ⟨19,21⟩ ⟨108,-8⟩ ⟨0,0⟩ 2) (.leaf ⟨19,22⟩ ⟨120,0⟩ ⟨0,0⟩ 2))) (.leaf ⟨10,11⟩ ⟨52,0⟩ ⟨0,0⟩ 2)))
private theorem c_16 : checkTwoVarTree true (622592) (704512) (32768) (16384) (327680) (819200) (65536) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (622592) (688128) (32768) (32768) (327680) (819200) (65536) (32768) t_17 = true := combine_splitY2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .splitX2 t_12 t_17
private theorem c_18 : checkTwoVarTree true (589824) (688128) (65536) (32768) (327680) (819200) (65536) (32768) t_18 = true := combine_splitX2 (by decide) c_12 c_17
private def t_19 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨3,5⟩ ⟨27,3⟩ ⟨0,0⟩ 3)) .skip) (.splitX3 (.splitX2 (.leaf ⟨13,20⟩ ⟨120,4⟩ ⟨0,0⟩ 3) (.leaf ⟨18,21⟩ ⟨120,-6⟩ ⟨14,-6⟩ 5)) (.splitX2 .skip (.leaf ⟨18,21⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))))
private theorem c_19 : checkTwoVarTree true (557056) (671744) (32768) (16384) (294912) (868352) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨3,5⟩ ⟨32,0⟩ ⟨0,0⟩ 3)) .skip) (.splitX3 (.splitX2 (.leaf ⟨8,11⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨17,22⟩ ⟨160,-12⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.splitY3 (.leaf ⟨17,22⟩ ⟨112,-8⟩ ⟨30,-11⟩ 2) .skip))))
private theorem c_20 : checkTwoVarTree true (540672) (704512) (16384) (16384) (294912) (868352) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨18,21⟩ ⟨144,-10⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨17,21⟩ ⟨128,-6⟩ ⟨16,-6⟩ 8) (.leaf ⟨18,21⟩ ⟨124,-6⟩ ⟨16,-6⟩ 3))) (.splitX3 (.leaf ⟨9,11⟩ ⟨76,-6⟩ ⟨0,0⟩ 2) (.leaf ⟨20,24⟩ ⟨160,0⟩ ⟨14,-5⟩ 3)))
private theorem c_21 : checkTwoVarTree true (573440) (704512) (16384) (16384) (294912) (868352) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (557056) (704512) (32768) (16384) (294912) (868352) (32768) (16384) t_22 = true := combine_splitX2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitY2 t_19 t_22
private theorem c_23 : checkTwoVarTree true (557056) (688128) (32768) (32768) (294912) (868352) (32768) (16384) t_23 = true := combine_splitY2 (by decide) c_19 c_22
private def t_24 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨9,10⟩ ⟨96,0⟩ ⟨0,0⟩ 3))))) .skip)
private theorem c_24 : checkTwoVarTree true (557056) (688128) (32768) (32768) (294912) (901120) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY3 t_23 t_24
private theorem c_25 : checkTwoVarTree true (557056) (688128) (32768) (32768) (294912) (884736) (32768) (32768) t_25 = true := combine_splitY3 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨19,20⟩ ⟨120,-8⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨9,10⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨19,20⟩ ⟨118,-8⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.leaf ⟨19,21⟩ ⟨128,-8⟩ ⟨0,0⟩ 2) (.leaf ⟨19,23⟩ ⟨122,0⟩ ⟨14,-6⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨9,10⟩ ⟨80,0⟩ ⟨0,0⟩ 3)) .skip)))
private theorem c_26 : checkTwoVarTree true (606208) (671744) (16384) (16384) (294912) (884736) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨10,14⟩ ⟨69,5⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨19,20⟩ ⟨144,-12⟩ ⟨0,0⟩ 2) (.leaf ⟨20,20⟩ ⟨128,-8⟩ ⟨13,-8⟩ 4)) (.splitX2 .skip (.leaf ⟨20,20⟩ ⟨132,0⟩ ⟨14,-7⟩ 4)))) (.splitY3 (.leaf ⟨20,21⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨9,10⟩ ⟨74,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨9,10⟩ ⟨76,0⟩ ⟨0,0⟩ 3) (.leaf ⟨5,5⟩ ⟨64,0⟩ ⟨0,0⟩ 2)))))
private theorem c_27 : checkTwoVarTree true (638976) (671744) (16384) (16384) (294912) (884736) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (622592) (671744) (32768) (16384) (294912) (884736) (32768) (32768) t_28 = true := combine_splitX2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := (.splitY3 (.leaf ⟨19,21⟩ ⟨144,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨9,10⟩ ⟨88,0⟩ ⟨0,0⟩ 3) (.leaf ⟨9,10⟩ ⟨84,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨9,10⟩ ⟨82,-2⟩ ⟨0,0⟩ 3))))
private theorem c_29 : checkTwoVarTree true (606208) (696320) (16384) (8192) (294912) (884736) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY3 (.leaf ⟨19,22⟩ ⟨144,-12⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨9,10⟩ ⟨88,0⟩ ⟨0,0⟩ 4) (.splitX2 (.splitY2 (.leaf ⟨9,10⟩ ⟨88,-4⟩ ⟨0,0⟩ 2) (.leaf ⟨9,10⟩ ⟨76,0⟩ ⟨14,-5⟩ 4)) (.leaf ⟨9,10⟩ ⟨70,0⟩ ⟨14,-6⟩ 4))))
private theorem c_30 : checkTwoVarTree true (606208) (712704) (16384) (8192) (294912) (884736) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitY2 t_29 t_30
private theorem c_31 : checkTwoVarTree true (606208) (704512) (16384) (16384) (294912) (884736) (32768) (32768) t_31 = true := combine_splitY2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨20,21⟩ ⟨128,-8⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨9,10⟩ ⟨76,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨5,6⟩ ⟨38,0⟩ ⟨7,-3⟩ 5) (.leaf ⟨5,6⟩ ⟨36,0⟩ ⟨7,-3⟩ 3)))) (.splitY3 (.leaf ⟨10,11⟩ ⟨70,0⟩ ⟨0,0⟩ 1) (.leaf ⟨9,10⟩ ⟨80,-4⟩ ⟨0,0⟩ 3)))
private theorem c_32 : checkTwoVarTree true (638976) (704512) (16384) (16384) (294912) (884736) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (622592) (704512) (32768) (16384) (294912) (884736) (32768) (32768) t_33 = true := combine_splitX2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitY2 t_28 t_33
private theorem c_34 : checkTwoVarTree true (622592) (688128) (32768) (32768) (294912) (884736) (32768) (32768) t_34 = true := combine_splitY2 (by decide) c_28 c_33
private def t_35 : TwoVarTree := .splitX2 t_25 t_34
private theorem c_35 : checkTwoVarTree true (589824) (688128) (65536) (32768) (294912) (884736) (32768) (32768) t_35 = true := combine_splitX2 (by decide) c_25 c_34
private def t_36 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitY3 (.splitX2 .skip (.splitY2 (.leaf ⟨18,21⟩ ⟨120,0⟩ ⟨14,-5⟩ 3) (.leaf ⟨9,11⟩ ⟨62,-2⟩ ⟨8,-3⟩ 2))) (.splitX2 .skip (.splitY2 .skip (.splitX3 (.leaf ⟨8,57⟩ ⟨135,65⟩ ⟨144,16⟩ 4) .skip))))) (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨11,42⟩ ⟨50,17⟩ ⟨144,6⟩ 7) .skip))) .skip)) .skip)
private theorem c_36 : checkTwoVarTree true (557056) (688128) (32768) (32768) (360448) (884736) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.leaf ⟨19,20⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨18,21⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.leaf ⟨19,21⟩ ⟨116,0⟩ ⟨14,-6⟩ 2))) (.splitY2 .skip (.splitX2 .skip (.splitY3 (.leaf ⟨23,56⟩ ⟨116,34⟩ ⟨128,0⟩ 6) .skip))))
private theorem c_37 : checkTwoVarTree true (606208) (671744) (16384) (16384) (360448) (868352) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨11,11⟩ ⟨56,-4⟩ ⟨7,-3⟩ 3) (.splitX2 (.splitY3 (.leaf ⟨19,20⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨5,5⟩ ⟨29,-1⟩ ⟨0,0⟩ 2))) (.splitX3 (.leaf ⟨12,13⟩ ⟨60,0⟩ ⟨15,-6⟩ 3) (.leaf ⟨22,23⟩ ⟨104,-6⟩ ⟨30,-13⟩ 8)))
private theorem c_38 : checkTwoVarTree true (638976) (671744) (16384) (16384) (360448) (868352) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitX2 t_37 t_38
private theorem c_39 : checkTwoVarTree true (622592) (671744) (32768) (16384) (360448) (868352) (32768) (16384) t_39 = true := combine_splitX2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.leaf ⟨20,24⟩ ⟨112,8⟩ ⟨37,-12⟩ 3) .skip)))) .skip)
private theorem c_40 : checkTwoVarTree true (622592) (671744) (32768) (16384) (360448) (901120) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY3 t_39 t_40
private theorem c_41 : checkTwoVarTree true (622592) (671744) (32768) (16384) (360448) (884736) (32768) (32768) t_41 = true := combine_splitY3 (by decide) c_39 c_40
private def t_42 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨21,24⟩ ⟨124,-4⟩ ⟨30,-11⟩ 4) (.splitY3 (.leaf ⟨19,21⟩ ⟨128,-2⟩ ⟨0,0⟩ 2) (.splitX2 .skip (.leaf ⟨19,37⟩ ⟨108,24⟩ ⟨92,-7⟩ 5)))) .skip) (.splitY3 (.splitX3 (.leaf ⟨19,22⟩ ⟨146,-8⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨14,41⟩ ⟨62,19⟩ ⟨132,4⟩ 4) (.leaf ⟨21,24⟩ ⟨110,0⟩ ⟨54,-17⟩ 3))) (.splitX3 (.splitX2 .skip (.leaf ⟨10,12⟩ ⟨82,2⟩ ⟨16,-5⟩ 4)) .skip)))
private theorem c_42 : checkTwoVarTree true (606208) (704512) (16384) (16384) (360448) (884736) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨20,21⟩ ⟨128,-6⟩ ⟨0,0⟩ 2) (.leaf ⟨22,31⟩ ⟨116,12⟩ ⟨54,-11⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨10,11⟩ ⟨72,0⟩ ⟨14,-5⟩ 6) (.leaf ⟨5,6⟩ ⟨36,0⟩ ⟨7,-3⟩ 3)) (.splitX2 .skip (.splitY3 (.leaf ⟨20,25⟩ ⟨100,4⟩ ⟨57,-19⟩ 3) .skip))))
private theorem c_43 : checkTwoVarTree true (638976) (696320) (16384) (8192) (360448) (884736) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitY3 (.leaf ⟨10,11⟩ ⟨72,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨9,10⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨6,7⟩ ⟨36,0⟩ ⟨15,-6⟩ 7)) (.splitX2 (.splitY3 (.leaf ⟨13,22⟩ ⟨68,8⟩ ⟨67,-14⟩ 4) .skip) (.leaf ⟨22,24⟩ ⟨134,0⟩ ⟨53,-19⟩ 3))))
private theorem c_44 : checkTwoVarTree true (638976) (712704) (16384) (8192) (360448) (884736) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitY2 t_43 t_44
private theorem c_45 : checkTwoVarTree true (638976) (704512) (16384) (16384) (360448) (884736) (32768) (32768) t_45 = true := combine_splitY2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := .splitX2 t_42 t_45
private theorem c_46 : checkTwoVarTree true (622592) (704512) (32768) (16384) (360448) (884736) (32768) (32768) t_46 = true := combine_splitX2 (by decide) c_42 c_45
private def t_47 : TwoVarTree := .splitY2 t_41 t_46
private theorem c_47 : checkTwoVarTree true (622592) (688128) (32768) (32768) (360448) (884736) (32768) (32768) t_47 = true := combine_splitY2 (by decide) c_41 c_46
private def t_48 : TwoVarTree := .splitX2 t_36 t_47
private theorem c_48 : checkTwoVarTree true (589824) (688128) (65536) (32768) (360448) (884736) (32768) (32768) t_48 = true := combine_splitX2 (by decide) c_36 c_47
private def t_49 : TwoVarTree := .splitX3 t_35 t_48
private theorem c_49 : checkTwoVarTree true (589824) (688128) (65536) (32768) (327680) (884736) (65536) (32768) t_49 = true := combine_splitX3 (by decide) c_35 c_48
private def t_50 : TwoVarTree := .splitY3 t_18 t_49
private theorem c_50 : checkTwoVarTree true (589824) (688128) (65536) (32768) (327680) (851968) (65536) (65536) t_50 = true := combine_splitY3 (by decide) c_18 c_49
private def t_51 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨17,22⟩ ⟨130,-8⟩ ⟨0,0⟩ 2) (.leaf ⟨17,23⟩ ⟨142,-2⟩ ⟨0,0⟩ 2)) (.leaf ⟨18,23⟩ ⟨128,-4⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨17,24⟩ ⟨148,-12⟩ ⟨0,0⟩ 2) (.leaf ⟨3,4⟩ ⟨24,0⟩ ⟨0,0⟩ 1))) (.splitY2 (.leaf ⟨19,23⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.leaf ⟨19,24⟩ ⟨126,0⟩ ⟨0,0⟩ 1)))
private theorem c_51 : checkTwoVarTree true (589824) (753664) (65536) (32768) (294912) (819200) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨17,39⟩ ⟨144,24⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨31,41⟩ ⟨164,-8⟩ ⟨0,0⟩ 1) (.leaf ⟨17,23⟩ ⟨104,-8⟩ ⟨0,0⟩ 2))) (.leaf ⟨17,24⟩ ⟨120,-2⟩ ⟨0,0⟩ 2)) (.leaf ⟨19,23⟩ ⟨96,-4⟩ ⟨0,0⟩ 2))
private theorem c_52 : checkTwoVarTree true (589824) (753664) (65536) (32768) (360448) (802816) (32768) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨17,23⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨18,23⟩ ⟨118,-2⟩ ⟨0,0⟩ 1)) (.leaf ⟨17,24⟩ ⟨136,0⟩ ⟨0,0⟩ 1)) (.splitY2 (.splitX2 (.leaf ⟨17,23⟩ ⟨128,-8⟩ ⟨15,-4⟩ 2) (.leaf ⟨18,23⟩ ⟨136,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨8,11⟩ ⟨72,0⟩ ⟨0,0⟩ 2)))
private theorem c_53 : checkTwoVarTree true (557056) (753664) (32768) (32768) (344064) (835584) (16384) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) (.leaf ⟨18,23⟩ ⟨120,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨17,24⟩ ⟨136,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨9,24⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨18,23⟩ ⟨124,-2⟩ ⟨13,-4⟩ 2)) (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_54 : checkTwoVarTree true (557056) (753664) (32768) (32768) (376832) (835584) (16384) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitX3 t_53 t_54
private theorem c_55 : checkTwoVarTree true (557056) (753664) (32768) (32768) (360448) (835584) (32768) (16384) t_55 = true := combine_splitX3 (by decide) c_53 c_54
private def t_56 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨19,23⟩ ⟨116,0⟩ ⟨0,0⟩ 2) (.leaf ⟨19,23⟩ ⟨120,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨19,24⟩ ⟨136,0⟩ ⟨0,0⟩ 2))
private theorem c_56 : checkTwoVarTree true (622592) (753664) (32768) (32768) (360448) (835584) (32768) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitX2 t_55 t_56
private theorem c_57 : checkTwoVarTree true (589824) (753664) (65536) (32768) (360448) (835584) (32768) (16384) t_57 = true := combine_splitX2 (by decide) c_55 c_56
private def t_58 : TwoVarTree := .splitY3 t_52 t_57
private theorem c_58 : checkTwoVarTree true (589824) (753664) (65536) (32768) (360448) (819200) (32768) (32768) t_58 = true := combine_splitY3 (by decide) c_52 c_57
private def t_59 : TwoVarTree := .splitX3 t_51 t_58
private theorem c_59 : checkTwoVarTree true (589824) (753664) (65536) (32768) (327680) (819200) (65536) (32768) t_59 = true := combine_splitX3 (by decide) c_51 c_58
private def t_60 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨8,11⟩ ⟨86,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨8,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨8,11⟩ ⟨80,-8⟩ ⟨0,0⟩ 2))) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨8,11⟩ ⟨108,0⟩ ⟨0,0⟩ 3))) .skip))
private theorem c_60 : checkTwoVarTree true (540672) (729088) (16384) (8192) (294912) (884736) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨8,11⟩ ⟨88,-4⟩ ⟨0,0⟩ 2) (.leaf ⟨9,12⟩ ⟨72,-4⟩ ⟨23,-9⟩ 4)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨8,11⟩ ⟨116,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨8,11⟩ ⟨110,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.splitY3 (.leaf ⟨8,11⟩ ⟨66,0⟩ ⟨31,-9⟩ 4) .skip))))
private theorem c_61 : checkTwoVarTree true (540672) (745472) (16384) (8192) (294912) (884736) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitY2 t_60 t_61
private theorem c_62 : checkTwoVarTree true (540672) (737280) (16384) (16384) (294912) (884736) (32768) (32768) t_62 = true := combine_splitY2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := (.splitY3 (.leaf ⟨8,11⟩ ⟨80,4⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨8,11⟩ ⟨100,0⟩ ⟨0,0⟩ 2) (.leaf ⟨9,11⟩ ⟨86,-2⟩ ⟨14,-6⟩ 5)) (.splitX2 (.splitY3 (.leaf ⟨9,12⟩ ⟨84,0⟩ ⟨16,-5⟩ 3) .skip) (.leaf ⟨10,12⟩ ⟨96,-2⟩ ⟨14,-5⟩ 4))))
private theorem c_63 : checkTwoVarTree true (573440) (729088) (16384) (8192) (294912) (884736) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitY3 (.leaf ⟨8,11⟩ ⟨80,-4⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨10,12⟩ ⟨104,-2⟩ ⟨14,-5⟩ 4) (.splitX2 (.leaf ⟨9,12⟩ ⟨98,0⟩ ⟨16,-5⟩ 3) (.leaf ⟨5,7⟩ ⟨46,0⟩ ⟨15,-5⟩ 4))))
private theorem c_64 : checkTwoVarTree true (573440) (745472) (16384) (8192) (294912) (884736) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitY2 t_63 t_64
private theorem c_65 : checkTwoVarTree true (573440) (737280) (16384) (16384) (294912) (884736) (32768) (32768) t_65 = true := combine_splitY2 (by decide) c_63 c_64
private def t_66 : TwoVarTree := .splitX2 t_62 t_65
private theorem c_66 : checkTwoVarTree true (557056) (737280) (32768) (16384) (294912) (884736) (32768) (32768) t_66 = true := combine_splitX2 (by decide) c_62 c_65
private def t_67 : TwoVarTree := (.splitX3 (.leaf ⟨8,11⟩ ⟨94,0⟩ ⟨0,0⟩ 2) (.leaf ⟨8,11⟩ ⟨92,-4⟩ ⟨0,0⟩ 2))
private theorem c_67 : checkTwoVarTree true (540672) (770048) (16384) (16384) (294912) (868352) (32768) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨9,12⟩ ⟨118,0⟩ ⟨14,-5⟩ 3) (.leaf ⟨9,12⟩ ⟨112,0⟩ ⟨14,-5⟩ 3)) (.leaf ⟨8,11⟩ ⟨120,0⟩ ⟨0,0⟩ 2))
private theorem c_68 : checkTwoVarTree true (540672) (770048) (16384) (16384) (278528) (901120) (16384) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨9,12⟩ ⟨66,-2⟩ ⟨47,-16⟩ 3) (.leaf ⟨3,12⟩ ⟨27,9⟩ ⟨64,4⟩ 5)) (.splitX3 (.splitY3 (.leaf ⟨8,13⟩ ⟨58,0⟩ ⟨63,-18⟩ 4) (.leaf ⟨6,8⟩ ⟨60,0⟩ ⟨27,-8⟩ 4)) (.splitY3 (.leaf ⟨5,25⟩ ⟨62,21⟩ ⟨134,2⟩ 4) (.leaf ⟨16,19⟩ ⟨100,-2⟩ ⟨113,-36⟩ 7))))
private theorem c_69 : checkTwoVarTree true (540672) (770048) (16384) (16384) (311296) (901120) (16384) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitX3 t_68 t_69
private theorem c_70 : checkTwoVarTree true (540672) (770048) (16384) (16384) (294912) (901120) (32768) (16384) t_70 = true := combine_splitX3 (by decide) c_68 c_69
private def t_71 : TwoVarTree := .splitY3 t_67 t_70
private theorem c_71 : checkTwoVarTree true (540672) (770048) (16384) (16384) (294912) (884736) (32768) (32768) t_71 = true := combine_splitY3 (by decide) c_67 c_70
private def t_72 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨8,11⟩ ⟨84,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨9,11⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.leaf ⟨9,11⟩ ⟨112,0⟩ ⟨0,0⟩ 2))) (.leaf ⟨9,11⟩ ⟨112,-8⟩ ⟨0,0⟩ 3))
private theorem c_72 : checkTwoVarTree true (573440) (770048) (16384) (16384) (294912) (884736) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitX2 t_71 t_72
private theorem c_73 : checkTwoVarTree true (557056) (770048) (32768) (16384) (294912) (884736) (32768) (32768) t_73 = true := combine_splitX2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitY2 t_66 t_73
private theorem c_74 : checkTwoVarTree true (557056) (753664) (32768) (32768) (294912) (884736) (32768) (32768) t_74 = true := combine_splitY2 (by decide) c_66 c_73
private def t_75 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨7,24⟩ ⟨27,8⟩ ⟨112,8⟩ 6) (.leaf ⟨2,6⟩ ⟨0,0⟩ ⟨35,0⟩ 6)) (.leaf ⟨18,23⟩ ⟨148,-12⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨8,11⟩ ⟨84,0⟩ ⟨0,0⟩ 2) (.leaf ⟨8,11⟩ ⟨76,0⟩ ⟨0,0⟩ 1)))
private theorem c_75 : checkTwoVarTree true (557056) (753664) (32768) (32768) (344064) (860160) (16384) (8192) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨7,24⟩ ⟨4,0⟩ ⟨112,-10⟩ 4) (.leaf ⟨8,27⟩ ⟨60,16⟩ ⟨110,-1⟩ 4)) (.splitY3 (.leaf ⟨7,24⟩ ⟨15,4⟩ ⟨128,4⟩ 3) .skip)) (.splitX3 (.leaf ⟨18,26⟩ ⟨86,0⟩ ⟨91,-28⟩ 3) (.leaf ⟨16,19⟩ ⟨46,0⟩ ⟨97,-29⟩ 5))) (.splitX2 (.leaf ⟨8,11⟩ ⟨96,0⟩ ⟨0,0⟩ 4) (.leaf ⟨9,11⟩ ⟨92,0⟩ ⟨0,0⟩ 2)))
private theorem c_76 : checkTwoVarTree true (557056) (753664) (32768) (32768) (344064) (876544) (16384) (8192) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitY3 t_75 t_76
private theorem c_77 : checkTwoVarTree true (557056) (753664) (32768) (32768) (344064) (868352) (16384) (16384) t_77 = true := combine_splitY3 (by decide) c_75 c_76
private def t_78 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 5) (.leafQ3 3)) (.splitX3 (.leaf ⟨7,24⟩ ⟨0,0⟩ ⟨128,10⟩ 4) (.leafQ3 4))) (.leafQ3 4))
private theorem c_78 : checkTwoVarTree true (557056) (753664) (32768) (32768) (376832) (860160) (16384) (8192) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨16,19⟩ ⟨46,0⟩ ⟨97,-28⟩ 3) (.leafQ3 8))) (.splitX2 (.leafQ3 3) (.leafQ3 4)))
private theorem c_79 : checkTwoVarTree true (557056) (753664) (32768) (32768) (376832) (876544) (16384) (8192) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitY3 t_78 t_79
private theorem c_80 : checkTwoVarTree true (557056) (753664) (32768) (32768) (376832) (868352) (16384) (16384) t_80 = true := combine_splitY3 (by decide) c_78 c_79
private def t_81 : TwoVarTree := .splitX3 t_77 t_80
private theorem c_81 : checkTwoVarTree true (557056) (753664) (32768) (32768) (360448) (868352) (32768) (16384) t_81 = true := combine_splitX3 (by decide) c_77 c_80
private def t_82 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨20,25⟩ ⟨152,-8⟩ ⟨54,-19⟩ 4) (.splitY3 (.leaf ⟨5,24⟩ ⟨41,20⟩ ⟨104,16⟩ 4) (.leaf ⟨4,24⟩ ⟨53,25⟩ ⟨96,16⟩ 5)))) (.splitX2 (.splitX3 (.leaf ⟨3,28⟩ ⟨34,17⟩ ⟨168,32⟩ 5) (.leafQ3 3)) (.leaf ⟨9,11⟩ ⟨102,0⟩ ⟨0,0⟩ 3)))
private theorem c_82 : checkTwoVarTree true (557056) (753664) (32768) (32768) (344064) (892928) (16384) (8192) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨3,20⟩ ⟨39,18⟩ ⟨116,20⟩ 3) .skip) .skip) (.splitX3 (.leaf ⟨9,19⟩ ⟨52,8⟩ ⟨108,-15⟩ 7) (.leaf ⟨13,19⟩ ⟨52,2⟩ ⟨121,-29⟩ 4))))
private theorem c_83 : checkTwoVarTree true (557056) (753664) (32768) (32768) (344064) (909312) (16384) (8192) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitY3 t_82 t_83
private theorem c_84 : checkTwoVarTree true (557056) (753664) (32768) (32768) (344064) (901120) (16384) (16384) t_84 = true := combine_splitY3 (by decide) c_82 c_83
private def t_85 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨6,25⟩ ⟨11,4⟩ ⟨134,8⟩ 4) .skip) .skip)) (.splitX2 (.leafQ3 3) (.leafQ3 7))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leafQ3 4) (.leafQ3 2)))))
private theorem c_85 : checkTwoVarTree true (557056) (753664) (32768) (32768) (376832) (901120) (16384) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitX3 t_84 t_85
private theorem c_86 : checkTwoVarTree true (557056) (753664) (32768) (32768) (360448) (901120) (32768) (16384) t_86 = true := combine_splitX3 (by decide) c_84 c_85
private def t_87 : TwoVarTree := .splitY3 t_81 t_86
private theorem c_87 : checkTwoVarTree true (557056) (753664) (32768) (32768) (360448) (884736) (32768) (32768) t_87 = true := combine_splitY3 (by decide) c_81 c_86
private def t_88 : TwoVarTree := .splitX3 t_74 t_87
private theorem c_88 : checkTwoVarTree true (557056) (753664) (32768) (32768) (327680) (884736) (65536) (32768) t_88 = true := combine_splitX3 (by decide) c_74 c_87
private def t_89 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨9,11⟩ ⟨76,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨9,11⟩ ⟨94,0⟩ ⟨0,0⟩ 2) (.leaf ⟨10,12⟩ ⟨88,-2⟩ ⟨14,-5⟩ 3))) (.splitY3 (.leaf ⟨9,11⟩ ⟨80,0⟩ ⟨0,0⟩ 1) (.leaf ⟨9,11⟩ ⟨100,0⟩ ⟨0,0⟩ 3))) (.splitY2 (.leaf ⟨9,11⟩ ⟨84,0⟩ ⟨0,0⟩ 2) (.leaf ⟨9,11⟩ ⟨88,0⟩ ⟨0,0⟩ 2)))
private theorem c_89 : checkTwoVarTree true (622592) (737280) (32768) (16384) (294912) (884736) (32768) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := (.splitX3 (.leaf ⟨9,11⟩ ⟨76,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨19,22⟩ ⟨128,0⟩ ⟨15,-5⟩ 2) (.leaf ⟨9,11⟩ ⟨78,0⟩ ⟨0,0⟩ 3)))
private theorem c_90 : checkTwoVarTree true (606208) (737280) (16384) (16384) (360448) (868352) (32768) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨6,8⟩ ⟨32,0⟩ ⟨27,-9⟩ 6) .skip) (.leaf ⟨6,7⟩ ⟨44,0⟩ ⟨15,-5⟩ 4)) (.leaf ⟨9,11⟩ ⟨96,-2⟩ ⟨0,0⟩ 4)) (.splitY3 (.splitX3 (.leaf ⟨17,23⟩ ⟨62,4⟩ ⟨108,-24⟩ 4) (.splitY3 (.leaf ⟨7,24⟩ ⟨11,4⟩ ⟨128,8⟩ 4) (.leaf ⟨7,25⟩ ⟨15,6⟩ ⟨136,8⟩ 4))) (.splitX3 (.splitY3 (.leaf ⟨3,16⟩ ⟨31,17⟩ ⟨68,14⟩ 4) .skip) (.splitY3 (.leaf ⟨6,25⟩ ⟨23,8⟩ ⟨132,4⟩ 4) .skip))))
private theorem c_91 : checkTwoVarTree true (606208) (737280) (16384) (16384) (360448) (901120) (32768) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitY3 t_90 t_91
private theorem c_92 : checkTwoVarTree true (606208) (737280) (16384) (16384) (360448) (884736) (32768) (32768) t_92 = true := combine_splitY3 (by decide) c_90 c_91
private def t_93 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨9,11⟩ ⟨70,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨9,11⟩ ⟨86,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨9,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨21,24⟩ ⟨134,0⟩ ⟨54,-19⟩ 2)))) (.splitY3 (.leaf ⟨9,11⟩ ⟨72,0⟩ ⟨0,0⟩ 1) (.leaf ⟨9,11⟩ ⟨92,0⟩ ⟨0,0⟩ 4)))
private theorem c_93 : checkTwoVarTree true (638976) (737280) (16384) (16384) (360448) (884736) (32768) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitX2 t_92 t_93
private theorem c_94 : checkTwoVarTree true (622592) (737280) (32768) (16384) (360448) (884736) (32768) (32768) t_94 = true := combine_splitX2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .splitX3 t_89 t_94
private theorem c_95 : checkTwoVarTree true (622592) (737280) (32768) (16384) (327680) (884736) (65536) (32768) t_95 = true := combine_splitX3 (by decide) c_89 c_94
private def t_96 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨9,11⟩ ⟨100,0⟩ ⟨0,0⟩ 2) (.leaf ⟨9,11⟩ ⟨102,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨9,11⟩ ⟨92,0⟩ ⟨0,0⟩ 2))
private theorem c_96 : checkTwoVarTree true (622592) (770048) (32768) (16384) (294912) (884736) (32768) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := (.splitX3 (.leaf ⟨9,11⟩ ⟨78,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨9,11⟩ ⟨72,0⟩ ⟨0,0⟩ 2) (.leaf ⟨9,11⟩ ⟨80,0⟩ ⟨0,0⟩ 4)))
private theorem c_97 : checkTwoVarTree true (622592) (770048) (32768) (16384) (360448) (868352) (32768) (16384) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitY3 (.splitX2 (.leaf ⟨9,11⟩ ⟨92,0⟩ ⟨0,0⟩ 2) (.leaf ⟨9,11⟩ ⟨84,0⟩ ⟨0,0⟩ 1)) (.splitX2 (.leaf ⟨9,11⟩ ⟨104,0⟩ ⟨0,0⟩ 2) (.leaf ⟨9,11⟩ ⟨96,0⟩ ⟨0,0⟩ 1)))
private theorem c_98 : checkTwoVarTree true (622592) (770048) (32768) (16384) (344064) (901120) (16384) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitY3 (.splitX2 (.leaf ⟨9,11⟩ ⟨94,0⟩ ⟨0,0⟩ 2) (.leaf ⟨9,11⟩ ⟨86,0⟩ ⟨0,0⟩ 1)) (.splitX2 (.splitX3 (.leaf ⟨4,9⟩ ⟨25,8⟩ ⟨46,0⟩ 3) (.leafQ3 3)) (.leaf ⟨9,11⟩ ⟨96,0⟩ ⟨0,0⟩ 2)))
private theorem c_99 : checkTwoVarTree true (622592) (770048) (32768) (16384) (376832) (901120) (16384) (16384) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitX3 t_98 t_99
private theorem c_100 : checkTwoVarTree true (622592) (770048) (32768) (16384) (360448) (901120) (32768) (16384) t_100 = true := combine_splitX3 (by decide) c_98 c_99
private def t_101 : TwoVarTree := .splitY3 t_97 t_100
private theorem c_101 : checkTwoVarTree true (622592) (770048) (32768) (16384) (360448) (884736) (32768) (32768) t_101 = true := combine_splitY3 (by decide) c_97 c_100
private def t_102 : TwoVarTree := .splitX3 t_96 t_101
private theorem c_102 : checkTwoVarTree true (622592) (770048) (32768) (16384) (327680) (884736) (65536) (32768) t_102 = true := combine_splitX3 (by decide) c_96 c_101
private def t_103 : TwoVarTree := .splitY2 t_95 t_102
private theorem c_103 : checkTwoVarTree true (622592) (753664) (32768) (32768) (327680) (884736) (65536) (32768) t_103 = true := combine_splitY2 (by decide) c_95 c_102
private def t_104 : TwoVarTree := .splitX2 t_88 t_103
private theorem c_104 : checkTwoVarTree true (589824) (753664) (65536) (32768) (327680) (884736) (65536) (32768) t_104 = true := combine_splitX2 (by decide) c_88 c_103
private def t_105 : TwoVarTree := .splitY3 t_59 t_104
private theorem c_105 : checkTwoVarTree true (589824) (753664) (65536) (32768) (327680) (851968) (65536) (65536) t_105 = true := combine_splitY3 (by decide) c_59 c_104
private def t_106 : TwoVarTree := .splitY2 t_50 t_105
private theorem c_106 : checkTwoVarTree true (589824) (720896) (65536) (65536) (327680) (851968) (65536) (65536) t_106 = true := combine_splitY2 (by decide) c_50 c_105
private def t_107 : TwoVarTree := (.splitX3 (.leaf ⟨38,45⟩ ⟨146,10⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨21,28⟩ ⟨100,12⟩ ⟨0,0⟩ 2) (.leaf ⟨11,11⟩ ⟨40,0⟩ ⟨0,0⟩ 1)))
private theorem c_107 : checkTwoVarTree true (688128) (671744) (32768) (16384) (327680) (819200) (65536) (32768) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨21,20⟩ ⟨112,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨21,20⟩ ⟨124,-4⟩ ⟨13,-8⟩ 3) (.leaf ⟨23,22⟩ ⟨140,0⟩ ⟨14,-7⟩ 3))) (.splitY3 (.leaf ⟨21,23⟩ ⟨120,0⟩ ⟨0,0⟩ 1) (.leaf ⟨5,5⟩ ⟨36,-1⟩ ⟨0,0⟩ 3))) (.leaf ⟨11,11⟩ ⟨69,0⟩ ⟨0,0⟩ 8))
private theorem c_108 : checkTwoVarTree true (688128) (671744) (32768) (16384) (294912) (884736) (32768) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := (.splitY3 (.leaf ⟨21,28⟩ ⟨136,16⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨11,11⟩ ⟨72,0⟩ ⟨7,-3⟩ 3) (.leaf ⟨21,22⟩ ⟨128,0⟩ ⟨16,-7⟩ 2)) (.splitX2 .skip (.leaf ⟨6,5⟩ ⟨32,0⟩ ⟨7,-3⟩ 5))))
private theorem c_109 : checkTwoVarTree true (671744) (663552) (16384) (8192) (360448) (884736) (32768) (32768) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := (.splitY3 (.leaf ⟨21,23⟩ ⟨126,2⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨5,6⟩ ⟨32,0⟩ ⟨7,-3⟩ 3) (.leaf ⟨6,6⟩ ⟨36,0⟩ ⟨7,-3⟩ 2)) (.splitX2 (.leaf ⟨22,23⟩ ⟨136,0⟩ ⟨29,-11⟩ 3) (.leaf ⟨23,22⟩ ⟨132,0⟩ ⟨29,-12⟩ 3))))
private theorem c_110 : checkTwoVarTree true (671744) (679936) (16384) (8192) (360448) (884736) (32768) (32768) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := .splitY2 t_109 t_110
private theorem c_111 : checkTwoVarTree true (671744) (671744) (16384) (16384) (360448) (884736) (32768) (32768) t_111 = true := combine_splitY2 (by decide) c_109 c_110
private def t_112 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨11,12⟩ ⟨56,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨11,10⟩ ⟨68,-2⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨23,22⟩ ⟨118,0⟩ ⟨29,-13⟩ 3) (.leaf ⟨24,22⟩ ⟨116,0⟩ ⟨29,-13⟩ 2)))) (.splitY3 (.leaf ⟨22,25⟩ ⟨120,2⟩ ⟨0,0⟩ 1) (.leaf ⟨5,5⟩ ⟨36,0⟩ ⟨0,0⟩ 4)))
private theorem c_112 : checkTwoVarTree true (704512) (671744) (16384) (16384) (360448) (884736) (32768) (32768) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := .splitX2 t_111 t_112
private theorem c_113 : checkTwoVarTree true (688128) (671744) (32768) (16384) (360448) (884736) (32768) (32768) t_113 = true := combine_splitX2 (by decide) c_111 c_112
private def t_114 : TwoVarTree := .splitX3 t_108 t_113
private theorem c_114 : checkTwoVarTree true (688128) (671744) (32768) (16384) (327680) (884736) (65536) (32768) t_114 = true := combine_splitX3 (by decide) c_108 c_113
private def t_115 : TwoVarTree := .splitY3 t_107 t_114
private theorem c_115 : checkTwoVarTree true (688128) (671744) (32768) (16384) (327680) (851968) (65536) (65536) t_115 = true := combine_splitY3 (by decide) c_107 c_114
private def t_116 : TwoVarTree := (.splitX3 (.leaf ⟨21,22⟩ ⟨84,-2⟩ ⟨0,0⟩ 1) (.leaf ⟨21,25⟩ ⟨96,2⟩ ⟨0,0⟩ 2))
private theorem c_116 : checkTwoVarTree true (688128) (704512) (32768) (16384) (327680) (819200) (65536) (32768) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨5,5⟩ ⟨36,-1⟩ ⟨0,0⟩ 2) (.leaf ⟨5,5⟩ ⟨38,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨5,5⟩ ⟨34,0⟩ ⟨0,0⟩ 2))
private theorem c_117 : checkTwoVarTree true (688128) (704512) (32768) (16384) (294912) (884736) (32768) (32768) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨21,21⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨5,5⟩ ⟨38,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨22,23⟩ ⟨142,0⟩ ⟨29,-11⟩ 2) (.leaf ⟨5,5⟩ ⟨38,0⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨21,22⟩ ⟨134,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨5,5⟩ ⟨39,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,1⟩ ⟨8,0⟩ ⟨0,0⟩ 2))))
private theorem c_118 : checkTwoVarTree true (671744) (704512) (16384) (16384) (360448) (884736) (32768) (32768) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := (.splitY2 (.leaf ⟨5,5⟩ ⟨34,0⟩ ⟨0,0⟩ 4) (.leaf ⟨5,5⟩ ⟨36,0⟩ ⟨0,0⟩ 2))
private theorem c_119 : checkTwoVarTree true (704512) (704512) (16384) (16384) (360448) (884736) (32768) (32768) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := .splitX2 t_118 t_119
private theorem c_120 : checkTwoVarTree true (688128) (704512) (32768) (16384) (360448) (884736) (32768) (32768) t_120 = true := combine_splitX2 (by decide) c_118 c_119
private def t_121 : TwoVarTree := .splitX3 t_117 t_120
private theorem c_121 : checkTwoVarTree true (688128) (704512) (32768) (16384) (327680) (884736) (65536) (32768) t_121 = true := combine_splitX3 (by decide) c_117 c_120
private def t_122 : TwoVarTree := .splitY3 t_116 t_121
private theorem c_122 : checkTwoVarTree true (688128) (704512) (32768) (16384) (327680) (851968) (65536) (65536) t_122 = true := combine_splitY3 (by decide) c_116 c_121
private def t_123 : TwoVarTree := .splitY2 t_115 t_122
private theorem c_123 : checkTwoVarTree true (688128) (688128) (32768) (32768) (327680) (851968) (65536) (65536) t_123 = true := combine_splitY2 (by decide) c_115 c_122
private def t_124 : TwoVarTree := (.splitY3 (.leaf ⟨42,41⟩ ⟨136,4⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨23,22⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨6,5⟩ ⟨29,0⟩ ⟨0,0⟩ 1)) (.splitX2 (.splitY2 (.leaf ⟨23,20⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨23,21⟩ ⟨134,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨6,5⟩ ⟨30,0⟩ ⟨0,0⟩ 2))))
private theorem c_124 : checkTwoVarTree true (753664) (671744) (32768) (16384) (327680) (851968) (65536) (65536) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := (.splitY3 (.leaf ⟨23,21⟩ ⟨82,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨23,21⟩ ⟨136,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨11,10⟩ ⟨68,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 1))))
private theorem c_125 : checkTwoVarTree true (753664) (704512) (32768) (16384) (327680) (851968) (65536) (65536) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := .splitY2 t_124 t_125
private theorem c_126 : checkTwoVarTree true (753664) (688128) (32768) (32768) (327680) (851968) (65536) (65536) t_126 = true := combine_splitY2 (by decide) c_124 c_125
private def t_127 : TwoVarTree := .splitX2 t_123 t_126
private theorem c_127 : checkTwoVarTree true (720896) (688128) (65536) (32768) (327680) (851968) (65536) (65536) t_127 = true := combine_splitX2 (by decide) c_123 c_126
private def t_128 : TwoVarTree := (.splitY3 (.leaf ⟨21,22⟩ ⟨106,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨10,11⟩ ⟨84,0⟩ ⟨0,0⟩ 2) (.leaf ⟨10,11⟩ ⟨76,0⟩ ⟨0,0⟩ 1)) (.splitX2 (.splitY2 (.leaf ⟨10,11⟩ ⟨84,0⟩ ⟨0,0⟩ 3) (.leaf ⟨10,11⟩ ⟨86,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨10,11⟩ ⟨80,0⟩ ⟨0,0⟩ 2))))
private theorem c_128 : checkTwoVarTree true (688128) (737280) (32768) (16384) (327680) (851968) (65536) (65536) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := (.splitY3 (.leaf ⟨21,23⟩ ⟨120,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨10,11⟩ ⟨88,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨10,11⟩ ⟨92,0⟩ ⟨0,0⟩ 2) (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 1))))
private theorem c_129 : checkTwoVarTree true (688128) (770048) (32768) (16384) (327680) (851968) (65536) (65536) t_129 = true := by decide +kernel
private def t_130 : TwoVarTree := .splitY2 t_128 t_129
private theorem c_130 : checkTwoVarTree true (688128) (753664) (32768) (32768) (327680) (851968) (65536) (65536) t_130 = true := combine_splitY2 (by decide) c_128 c_129
private def t_131 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨11,11⟩ ⟨144,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨11,11⟩ ⟨192,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 3)))
private theorem c_131 : checkTwoVarTree true (753664) (753664) (32768) (32768) (327680) (851968) (65536) (65536) t_131 = true := by decide +kernel
private def t_132 : TwoVarTree := .splitX2 t_130 t_131
private theorem c_132 : checkTwoVarTree true (720896) (753664) (65536) (32768) (327680) (851968) (65536) (65536) t_132 = true := combine_splitX2 (by decide) c_130 c_131
private def t_133 : TwoVarTree := .splitY2 t_127 t_132
private theorem c_133 : checkTwoVarTree true (720896) (720896) (65536) (65536) (327680) (851968) (65536) (65536) t_133 = true := combine_splitY2 (by decide) c_127 c_132
private def t_134 : TwoVarTree := .splitX2 t_106 t_133
private theorem c_134 : checkTwoVarTree true (655360) (720896) (131072) (65536) (327680) (851968) (65536) (65536) t_134 = true := combine_splitX2 (by decide) c_106 c_133

def s3_tree_355 : TwoVarTree := t_134
theorem s3_cert_355 : checkTwoVarTree true (655360) (720896) (131072) (65536) (327680) (851968) (65536) (65536) s3_tree_355 = true := c_134

end DualSmale
