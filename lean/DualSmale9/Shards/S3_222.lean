import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (589824) (589824) (65536) (65536) (-983040) (327680) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨96,30⟩ ⟨133,-134⟩ ⟨0,0⟩ 3))) .skip))))))
private theorem c_1 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-1015808) (294912) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨136,4⟩ ⟨81,-97⟩ ⟨0,0⟩ 6) .skip) (.splitY3 (.leaf ⟨128,0⟩ ⟨81,-99⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.leaf ⟨124,12⟩ ⟨97,-99⟩ ⟨0,0⟩ 2))))) (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨126,-6⟩ ⟨65,-105⟩ ⟨0,0⟩ 2)) .skip)) (.splitY2 (.splitY3 (.leaf ⟨65,99⟩ ⟨128,8⟩ ⟨0,0⟩ 4) (.leaf ⟨32,0⟩ ⟨20,-25⟩ ⟨0,0⟩ 6)) (.leaf ⟨128,0⟩ ⟨79,-101⟩ ⟨0,0⟩ 4)))))
private theorem c_2 : checkTwoVarTree true (720896) (557056) (65536) (32768) (-950272) (294912) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX3 .skip (.leaf ⟨60,111⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨112,4⟩ ⟨69,-113⟩ ⟨0,0⟩ 3))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨52,105⟩ ⟨144,2⟩ ⟨0,0⟩ 5))))))
private theorem c_3 : checkTwoVarTree true (688128) (622592) (32768) (32768) (-950272) (294912) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨65,99⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨112,-8⟩ ⟨71,-106⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨128,0⟩ ⟨70,-107⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.leaf ⟨112,8⟩ ⟨88,-107⟩ ⟨0,0⟩ 3)))) (.splitY2 (.leaf ⟨128,0⟩ ⟨78,-101⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨77,-102⟩ ⟨0,0⟩ 3)))
private theorem c_4 : checkTwoVarTree true (753664) (606208) (32768) (16384) (-950272) (294912) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨63,110⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨110,12⟩ ⟨93,-124⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨128,0⟩ ⟨68,-109⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨28,79⟩ ⟨128,20⟩ ⟨0,0⟩ 3)) (.leaf ⟨96,-4⟩ ⟨77,-139⟩ ⟨0,0⟩ 3)))) (.splitY2 (.leaf ⟨96,16⟩ ⟨108,-119⟩ ⟨0,0⟩ 5) (.leaf ⟨24,55⟩ ⟨112,14⟩ ⟨0,0⟩ 4)))
private theorem c_5 : checkTwoVarTree true (753664) (638976) (32768) (16384) (-950272) (294912) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (753664) (622592) (32768) (32768) (-950272) (294912) (32768) (32768) t_6 = true := combine_splitY2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitX2 t_3 t_6
private theorem c_7 : checkTwoVarTree true (720896) (622592) (65536) (32768) (-950272) (294912) (32768) (32768) t_7 = true := combine_splitX2 (by decide) c_3 c_6
private def t_8 : TwoVarTree := .splitY2 t_2 t_7
private theorem c_8 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-950272) (294912) (32768) (32768) t_8 = true := combine_splitY2 (by decide) c_2 c_7
private def t_9 : TwoVarTree := .splitX3 t_1 t_8
private theorem c_9 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-983040) (294912) (65536) (32768) t_9 = true := combine_splitX3 (by decide) c_1 c_8
private def t_10 : TwoVarTree := (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨12,19⟩ ⟨32,2⟩ ⟨0,0⟩ 3)) .skip))))))
private theorem c_10 : checkTwoVarTree true (720896) (557056) (65536) (32768) (-983040) (360448) (65536) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨64,0⟩ ⟨31,-56⟩ ⟨0,0⟩ 3))))) .skip))
private theorem c_11 : checkTwoVarTree true (688128) (622592) (32768) (32768) (-983040) (360448) (65536) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨112,14⟩ ⟨95,-107⟩ ⟨0,0⟩ 6)) .skip)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨48,10⟩ ⟨59,-51⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨96,10⟩ ⟨103,-117⟩ ⟨0,0⟩ 5))) (.splitY3 (.splitX3 .skip (.leaf ⟨96,-2⟩ ⟨99,-134⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨32,2⟩ ⟨34,-45⟩ ⟨0,0⟩ 3))))))
private theorem c_12 : checkTwoVarTree true (753664) (606208) (32768) (16384) (-983040) (360448) (65536) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .skip
private theorem c_13 : checkTwoVarTree true (753664) (638976) (32768) (16384) (-1015808) (360448) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨50,75⟩ ⟨128,-4⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨36,75⟩ ⟨128,12⟩ ⟨0,0⟩ 3)))) (.splitY3 (.splitX3 .skip (.leaf ⟨96,-2⟩ ⟨77,-140⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.leaf ⟨36,81⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))
private theorem c_14 : checkTwoVarTree true (737280) (638976) (16384) (16384) (-950272) (360448) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨80,-8⟩ ⟨55,-139⟩ ⟨0,0⟩ 3)) (.leaf ⟨80,-8⟩ ⟨82,-135⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨80,0⟩ ⟨83,-134⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨96,-20⟩ ⟨43,-173⟩ ⟨0,0⟩ 3) (.leaf ⟨80,-20⟩ ⟨33,-172⟩ ⟨0,0⟩ 3)) (.leaf ⟨80,0⟩ ⟨107,-152⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 .skip (.leaf ⟨25,27⟩ ⟨144,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨17,29⟩ ⟨78,0⟩ ⟨0,0⟩ 3))))
private theorem c_15 : checkTwoVarTree true (770048) (638976) (16384) (16384) (-950272) (360448) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX2 t_14 t_15
private theorem c_16 : checkTwoVarTree true (753664) (638976) (32768) (16384) (-950272) (360448) (32768) (32768) t_16 = true := combine_splitX2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitX3 t_13 t_16
private theorem c_17 : checkTwoVarTree true (753664) (638976) (32768) (16384) (-983040) (360448) (65536) (32768) t_17 = true := combine_splitX3 (by decide) c_13 c_16
private def t_18 : TwoVarTree := .splitY2 t_12 t_17
private theorem c_18 : checkTwoVarTree true (753664) (622592) (32768) (32768) (-983040) (360448) (65536) (32768) t_18 = true := combine_splitY2 (by decide) c_12 c_17
private def t_19 : TwoVarTree := .splitX2 t_11 t_18
private theorem c_19 : checkTwoVarTree true (720896) (622592) (65536) (32768) (-983040) (360448) (65536) (32768) t_19 = true := combine_splitX2 (by decide) c_11 c_18
private def t_20 : TwoVarTree := .splitY2 t_10 t_19
private theorem c_20 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-983040) (360448) (65536) (32768) t_20 = true := combine_splitY2 (by decide) c_10 c_19
private def t_21 : TwoVarTree := .splitY3 t_9 t_20
private theorem c_21 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-983040) (327680) (65536) (65536) t_21 = true := combine_splitY3 (by decide) c_9 c_20
private def t_22 : TwoVarTree := .splitX2 t_0 t_21
private theorem c_22 : checkTwoVarTree true (655360) (589824) (131072) (65536) (-983040) (327680) (65536) (65536) t_22 = true := combine_splitX2 (by decide) c_0 c_21
private def t_23 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨11,18⟩ ⟨120,-8⟩ ⟨1,0⟩ 3)) .skip) (.leaf ⟨13,60⟩ ⟨128,4⟩ ⟨0,0⟩ 5))))))) .skip)))
private theorem c_23 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-1015808) (294912) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 (.leaf ⟨128,0⟩ ⟨42,-121⟩ ⟨0,0⟩ 5) (.leaf ⟨112,6⟩ ⟨56,-121⟩ ⟨0,0⟩ 5))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨56,111⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))))))
private theorem c_24 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-950272) (294912) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitX3 .skip (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨62,12⟩ ⟨28,-63⟩ ⟨0,0⟩ 4)))) (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨15,83⟩ ⟨178,24⟩ ⟨0,1⟩ 3) (.leaf ⟨7,110⟩ ⟨128,4⟩ ⟨0,0⟩ 3))) (.splitY2 (.leaf ⟨64,0⟩ ⟨10,-63⟩ ⟨0,0⟩ 3) (.leaf ⟨37,82⟩ ⟨218,2⟩ ⟨0,1⟩ 3)))))
private theorem c_25 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-950272) (278528) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨13,114⟩ ⟨128,0⟩ ⟨0,0⟩ 6))) (.splitY2 (.splitX2 .skip (.leaf ⟨29,100⟩ ⟨128,-24⟩ ⟨0,0⟩ 6)) (.splitX2 (.leaf ⟨112,14⟩ ⟨46,-143⟩ ⟨0,0⟩ 7) (.leaf ⟨12,26⟩ ⟨126,0⟩ ⟨1,0⟩ 8))))))
private theorem c_26 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-950272) (311296) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitY3 t_25 t_26
private theorem c_27 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-950272) (294912) (32768) (32768) t_27 = true := combine_splitY3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨31,-124⟩ ⟨0,0⟩ 5)) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨29,-125⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨33,79⟩ ⟨218,32⟩ ⟨0,1⟩ 3)) (.leaf ⟨112,8⟩ ⟨63,-138⟩ ⟨0,0⟩ 3)) (.leaf ⟨39,82⟩ ⟨218,8⟩ ⟨0,1⟩ 5)))
private theorem c_28 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-950272) (278528) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨3,42⟩ ⟨64,12⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨13,21⟩ ⟨120,0⟩ ⟨1,0⟩ 3))))) (.leaf ⟨96,-8⟩ ⟨36,-141⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨16,72⟩ ⟨212,32⟩ ⟨0,1⟩ 3) (.leaf ⟨29,80⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨37,82⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨39,66⟩ ⟨132,-22⟩ ⟨0,0⟩ 3)))
private theorem c_29 : checkTwoVarTree true (606208) (770048) (16384) (16384) (-950272) (278528) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨4,21⟩ ⟨32,0⟩ ⟨0,0⟩ 4) (.leaf ⟨12,29⟩ ⟨56,-8⟩ ⟨0,0⟩ 3)) (.leaf ⟨16,65⟩ ⟨130,16⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨24,61⟩ ⟨128,-4⟩ ⟨0,0⟩ 4) (.leaf ⟨17,19⟩ ⟨160,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨16,26⟩ ⟨200,24⟩ ⟨1,0⟩ 3)))
private theorem c_30 : checkTwoVarTree true (638976) (770048) (16384) (16384) (-950272) (278528) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitX2 t_29 t_30
private theorem c_31 : checkTwoVarTree true (622592) (770048) (32768) (16384) (-950272) (278528) (32768) (16384) t_31 = true := combine_splitX2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := .splitY2 t_28 t_31
private theorem c_32 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-950272) (278528) (32768) (16384) t_32 = true := combine_splitY2 (by decide) c_28 c_31
private def t_33 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,81⟩ ⟨128,34⟩ ⟨0,0⟩ 3)))) .skip))
private theorem c_33 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-966656) (311296) (16384) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨24,61⟩ ⟨218,18⟩ ⟨0,1⟩ 3))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨12,22⟩ ⟨136,0⟩ ⟨1,0⟩ 4))))) (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨7,42⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨-1,68⟩ ⟨112,40⟩ ⟨0,0⟩ 4) (.leaf ⟨14,23⟩ ⟨140,-8⟩ ⟨1,0⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨16,21⟩ ⟨144,-16⟩ ⟨1,0⟩ 4) (.leaf ⟨14,18⟩ ⟨144,-8⟩ ⟨1,0⟩ 3)) (.leaf ⟨14,17⟩ ⟨158,-2⟩ ⟨1,0⟩ 5))))
private theorem c_34 : checkTwoVarTree true (622592) (770048) (32768) (16384) (-966656) (311296) (16384) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitY2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-966656) (311296) (16384) (16384) t_35 = true := combine_splitY2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 .skip (.leaf ⟨112,4⟩ ⟨41,-124⟩ ⟨0,0⟩ 4)) (.leaf ⟨8,61⟩ ⟨64,0⟩ ⟨0,0⟩ 6)) (.splitY2 (.leaf ⟨128,0⟩ ⟨39,-122⟩ ⟨0,0⟩ 3) (.leaf ⟨21,86⟩ ⟨144,8⟩ ⟨0,0⟩ 5)))
private theorem c_36 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-933888) (311296) (16384) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨36,79⟩ ⟨218,2⟩ ⟨0,1⟩ 3) (.leaf ⟨20,29⟩ ⟨160,-16⟩ ⟨1,0⟩ 4)) (.leaf ⟨23,73⟩ ⟨128,-24⟩ ⟨0,0⟩ 5)) (.splitY2 (.leaf ⟨24,61⟩ ⟨130,-10⟩ ⟨0,0⟩ 4) (.leaf ⟨19,25⟩ ⟨208,12⟩ ⟨1,0⟩ 3)))
private theorem c_37 : checkTwoVarTree true (622592) (770048) (32768) (16384) (-933888) (311296) (16384) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-933888) (311296) (16384) (16384) t_38 = true := combine_splitY2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitX3 t_35 t_38
private theorem c_39 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-950272) (311296) (32768) (16384) t_39 = true := combine_splitX3 (by decide) c_35 c_38
private def t_40 : TwoVarTree := .splitY3 t_32 t_39
private theorem c_40 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-950272) (294912) (32768) (32768) t_40 = true := combine_splitY3 (by decide) c_32 c_39
private def t_41 : TwoVarTree := .splitX2 t_27 t_40
private theorem c_41 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-950272) (294912) (32768) (32768) t_41 = true := combine_splitX2 (by decide) c_27 c_40
private def t_42 : TwoVarTree := .splitY2 t_24 t_41
private theorem c_42 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-950272) (294912) (32768) (32768) t_42 = true := combine_splitY2 (by decide) c_24 c_41
private def t_43 : TwoVarTree := .splitX3 t_23 t_42
private theorem c_43 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-983040) (294912) (65536) (32768) t_43 = true := combine_splitX3 (by decide) c_23 c_42
private def t_44 : TwoVarTree := .skip
private theorem c_44 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-1015808) (360448) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨39,79⟩ ⟨218,22⟩ ⟨0,1⟩ 3)))))) .skip))
private theorem c_45 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-950272) (360448) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨8,63⟩ ⟨192,52⟩ ⟨0,1⟩ 3)))))) .skip)
private theorem c_46 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-950272) (360448) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨13,23⟩ ⟨140,-10⟩ ⟨1,0⟩ 5))) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨14,19⟩ ⟨138,-10⟩ ⟨1,0⟩ 4) .skip) (.leaf ⟨11,17⟩ ⟨132,0⟩ ⟨1,0⟩ 6)) (.splitY2 (.leaf ⟨12,19⟩ ⟨142,0⟩ ⟨1,0⟩ 4) (.leaf ⟨12,19⟩ ⟨158,0⟩ ⟨1,0⟩ 3))))))
private theorem c_47 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-966656) (344064) (16384) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨30,69⟩ ⟨204,20⟩ ⟨0,1⟩ 4))) (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨42,69⟩ ⟨206,-2⟩ ⟨0,1⟩ 3)) (.leaf ⟨96,0⟩ ⟨52,-137⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨5,41⟩ ⟨64,10⟩ ⟨0,0⟩ 5) (.leaf ⟨18,25⟩ ⟨142,0⟩ ⟨1,0⟩ 4))))
private theorem c_48 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-933888) (344064) (16384) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨12,25⟩ ⟨126,-4⟩ ⟨1,0⟩ 5)) (.leaf ⟨9,86⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨12,29⟩ ⟨150,-4⟩ ⟨1,0⟩ 4) (.leaf ⟨16,23⟩ ⟨164,-4⟩ ⟨1,0⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨17,23⟩ ⟨160,0⟩ ⟨1,0⟩ 4) (.leaf ⟨17,27⟩ ⟨188,8⟩ ⟨1,0⟩ 3)) (.leaf ⟨15,28⟩ ⟨204,12⟩ ⟨1,0⟩ 4)))
private theorem c_49 : checkTwoVarTree true (622592) (770048) (32768) (16384) (-933888) (344064) (16384) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY2 t_48 t_49
private theorem c_50 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-933888) (344064) (16384) (16384) t_50 = true := combine_splitY2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitX3 t_47 t_50
private theorem c_51 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-950272) (344064) (32768) (16384) t_51 = true := combine_splitX3 (by decide) c_47 c_50
private def t_52 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 (.leaf ⟨12,19⟩ ⟨156,-4⟩ ⟨1,0⟩ 3) (.leaf ⟨12,17⟩ ⟨162,0⟩ ⟨1,0⟩ 2))))))
private theorem c_52 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-966656) (376832) (16384) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨33,71⟩ ⟨214,0⟩ ⟨0,1⟩ 3)) (.splitX2 (.splitY2 .skip (.leaf ⟨13,30⟩ ⟨146,-8⟩ ⟨1,0⟩ 6)) (.leaf ⟨16,28⟩ ⟨152,-8⟩ ⟨1,0⟩ 6))))
private theorem c_53 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-933888) (376832) (16384) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨14,20⟩ ⟨136,-4⟩ ⟨1,0⟩ 5))) (.splitX2 (.splitY2 (.leaf ⟨11,22⟩ ⟨128,-4⟩ ⟨1,0⟩ 4) (.leaf ⟨11,19⟩ ⟨134,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨10,21⟩ ⟨142,8⟩ ⟨1,0⟩ 5))) (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨14,23⟩ ⟨150,-2⟩ ⟨1,0⟩ 4) (.leaf ⟨10,21⟩ ⟨144,14⟩ ⟨1,0⟩ 4)) (.leaf ⟨10,27⟩ ⟨168,18⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4)))
private theorem c_54 : checkTwoVarTree true (622592) (770048) (32768) (16384) (-933888) (376832) (16384) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY2 t_53 t_54
private theorem c_55 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-933888) (376832) (16384) (16384) t_55 = true := combine_splitY2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitX3 t_52 t_55
private theorem c_56 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-950272) (376832) (32768) (16384) t_56 = true := combine_splitX3 (by decide) c_52 c_55
private def t_57 : TwoVarTree := .splitY3 t_51 t_56
private theorem c_57 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-950272) (360448) (32768) (32768) t_57 = true := combine_splitY3 (by decide) c_51 c_56
private def t_58 : TwoVarTree := .splitX2 t_46 t_57
private theorem c_58 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-950272) (360448) (32768) (32768) t_58 = true := combine_splitX2 (by decide) c_46 c_57
private def t_59 : TwoVarTree := .splitY2 t_45 t_58
private theorem c_59 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-950272) (360448) (32768) (32768) t_59 = true := combine_splitY2 (by decide) c_45 c_58
private def t_60 : TwoVarTree := .splitX3 t_44 t_59
private theorem c_60 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-983040) (360448) (65536) (32768) t_60 = true := combine_splitX3 (by decide) c_44 c_59
private def t_61 : TwoVarTree := .splitY3 t_43 t_60
private theorem c_61 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-983040) (327680) (65536) (65536) t_61 = true := combine_splitY3 (by decide) c_43 c_60
private def t_62 : TwoVarTree := .skip
private theorem c_62 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-1015808) (294912) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨47,120⟩ ⟨128,4⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨27,50⟩ ⟨64,-8⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨11,28⟩ ⟨32,0⟩ ⟨0,0⟩ 4))))
private theorem c_63 : checkTwoVarTree true (671744) (671744) (16384) (16384) (-950272) (294912) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨112,-2⟩ ⟨69,-130⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨64,73⟩ ⟨128,-32⟩ ⟨0,0⟩ 4))) (.splitY3 (.splitX3 (.leaf ⟨64,0⟩ ⟨29,-57⟩ ⟨0,0⟩ 5) (.leaf ⟨48,8⟩ ⟨45,-57⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 .skip (.leaf ⟨40,-4⟩ ⟨23,-56⟩ ⟨0,0⟩ 5)) (.leaf ⟨48,10⟩ ⟨49,-57⟩ ⟨0,0⟩ 3))))
private theorem c_64 : checkTwoVarTree true (704512) (671744) (16384) (16384) (-950272) (294912) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX2 t_63 t_64
private theorem c_65 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-950272) (294912) (32768) (32768) t_65 = true := combine_splitX2 (by decide) c_63 c_64
private def t_66 : TwoVarTree := .splitX3 t_62 t_65
private theorem c_66 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-983040) (294912) (65536) (32768) t_66 = true := combine_splitX3 (by decide) c_62 c_65
private def t_67 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨37,55⟩ ⟨116,-24⟩ ⟨0,0⟩ 5))) .skip)))
private theorem c_67 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-1015808) (294912) (32768) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨57,81⟩ ⟨128,-38⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨48,0⟩ ⟨27,-59⟩ ⟨0,0⟩ 6))) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨16,83⟩ ⟨128,20⟩ ⟨0,0⟩ 4)) (.leaf ⟨96,0⟩ ⟨64,-135⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨21,91⟩ ⟨152,12⟩ ⟨0,0⟩ 6))) (.leaf ⟨8,73⟩ ⟨112,40⟩ ⟨0,0⟩ 5))))
private theorem c_68 : checkTwoVarTree true (671744) (704512) (16384) (16384) (-950272) (294912) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨37,81⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨26,79⟩ ⟨128,10⟩ ⟨0,0⟩ 3)) (.leaf ⟨17,65⟩ ⟨112,20⟩ ⟨0,0⟩ 3)) (.leaf ⟨96,10⟩ ⟨91,-147⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨32,4⟩ ⟨32,-49⟩ ⟨0,0⟩ 8) (.splitX3 (.splitX2 (.leaf ⟨27,69⟩ ⟨128,8⟩ ⟨0,0⟩ 4) (.leaf ⟨19,25⟩ ⟨122,-2⟩ ⟨1,0⟩ 5)) (.leaf ⟨18,37⟩ ⟨166,30⟩ ⟨1,0⟩ 6))))
private theorem c_69 : checkTwoVarTree true (704512) (704512) (16384) (16384) (-950272) (294912) (32768) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitX2 t_68 t_69
private theorem c_70 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-950272) (294912) (32768) (32768) t_70 = true := combine_splitX2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := .splitX3 t_67 t_70
private theorem c_71 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-983040) (294912) (65536) (32768) t_71 = true := combine_splitX3 (by decide) c_67 c_70
private def t_72 : TwoVarTree := .splitY2 t_66 t_71
private theorem c_72 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-983040) (294912) (65536) (32768) t_72 = true := combine_splitY2 (by decide) c_66 c_71
private def t_73 : TwoVarTree := .skip
private theorem c_73 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-1015808) (360448) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨40,61⟩ ⟨128,-24⟩ ⟨0,0⟩ 4))) (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨21,56⟩ ⟨112,-6⟩ ⟨0,0⟩ 3) .skip)) (.leaf ⟨11,32⟩ ⟨68,2⟩ ⟨0,0⟩ 5)))))
private theorem c_74 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-966656) (344064) (16384) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 (.leaf ⟨128,0⟩ ⟨61,-113⟩ ⟨0,0⟩ 2) (.leaf ⟨96,4⟩ ⟨77,-129⟩ ⟨0,0⟩ 7))) (.splitX2 (.splitY2 (.splitX2 .skip (.leaf ⟨17,40⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨96,2⟩ ⟨64,-135⟩ ⟨0,0⟩ 5) (.leaf ⟨21,32⟩ ⟨148,0⟩ ⟨1,0⟩ 6))) (.splitY2 (.leaf ⟨39,56⟩ ⟨120,-30⟩ ⟨0,0⟩ 4) (.leaf ⟨27,61⟩ ⟨144,12⟩ ⟨0,0⟩ 3))))
private theorem c_75 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-933888) (344064) (16384) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitX3 t_74 t_75
private theorem c_76 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-950272) (344064) (32768) (16384) t_76 = true := combine_splitX3 (by decide) c_74 c_75
private def t_77 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨22,57⟩ ⟨128,-6⟩ ⟨0,0⟩ 6))))) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨96,2⟩ ⟨79,-143⟩ ⟨0,0⟩ 3)))) (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨21,86⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨29,65⟩ ⟨120,6⟩ ⟨0,0⟩ 4) (.leaf ⟨23,37⟩ ⟨176,-2⟩ ⟨1,0⟩ 3)) (.leaf ⟨22,59⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))))
private theorem c_77 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-950272) (376832) (32768) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitY3 t_76 t_77
private theorem c_78 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-950272) (360448) (32768) (32768) t_78 = true := combine_splitY3 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitX3 t_73 t_78
private theorem c_79 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-983040) (360448) (65536) (32768) t_79 = true := combine_splitX3 (by decide) c_73 c_78
private def t_80 : TwoVarTree := .splitY3 t_72 t_79
private theorem c_80 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-983040) (327680) (65536) (65536) t_80 = true := combine_splitY3 (by decide) c_72 c_79
private def t_81 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨96,22⟩ ⟨113,-140⟩ ⟨0,0⟩ 3))) .skip)) (.splitY2 (.splitY3 (.leaf ⟨80,12⟩ ⟨95,-136⟩ ⟨0,0⟩ 8) (.leaf ⟨28,59⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨25,49⟩ ⟨132,4⟩ ⟨0,0⟩ 4)))
private theorem c_81 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-1015808) (294912) (32768) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨96,-8⟩ ⟨73,-141⟩ ⟨0,0⟩ 7) (.leaf ⟨30,85⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.splitY3 (.leaf ⟨48,4⟩ ⟨51,-71⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨35,60⟩ ⟨128,-6⟩ ⟨0,0⟩ 6) (.leaf ⟨30,41⟩ ⟨176,16⟩ ⟨1,0⟩ 3)))) (.splitY2 (.leaf ⟨15,28⟩ ⟨70,2⟩ ⟨0,0⟩ 3) (.leaf ⟨13,25⟩ ⟨72,10⟩ ⟨0,0⟩ 3)))
private theorem c_82 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-950272) (294912) (32768) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitX3 t_81 t_82
private theorem c_83 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-983040) (294912) (65536) (32768) t_83 = true := combine_splitX3 (by decide) c_81 c_82
private def t_84 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.leaf ⟨25,41⟩ ⟨136,6⟩ ⟨0,0⟩ 6)))
private theorem c_84 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-1015808) (360448) (32768) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨36,57⟩ ⟨124,-18⟩ ⟨0,0⟩ 3))) (.leaf ⟨39,56⟩ ⟨128,-6⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨96,8⟩ ⟨95,-141⟩ ⟨0,0⟩ 3) (.leaf ⟨23,36⟩ ⟨154,14⟩ ⟨1,0⟩ 3))))
private theorem c_85 : checkTwoVarTree true (737280) (663552) (16384) (8192) (-950272) (360448) (32768) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨32,29⟩ ⟨152,-40⟩ ⟨1,0⟩ 3)) (.leaf ⟨21,52⟩ ⟨112,2⟩ ⟨0,0⟩ 3)) (.leaf ⟨25,38⟩ ⟨168,16⟩ ⟨1,0⟩ 4)) (.splitX3 (.splitX2 .skip (.leaf ⟨19,26⟩ ⟨136,0⟩ ⟨1,0⟩ 7)) (.leaf ⟨18,35⟩ ⟨84,2⟩ ⟨0,0⟩ 4)))
private theorem c_86 : checkTwoVarTree true (737280) (679936) (16384) (8192) (-950272) (360448) (32768) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitY2 t_85 t_86
private theorem c_87 : checkTwoVarTree true (737280) (671744) (16384) (16384) (-950272) (360448) (32768) (32768) t_87 = true := combine_splitY2 (by decide) c_85 c_86
private def t_88 : TwoVarTree := (.splitY2 (.leaf ⟨29,59⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨26,33⟩ ⟨118,-10⟩ ⟨0,0⟩ 6))
private theorem c_88 : checkTwoVarTree true (770048) (671744) (16384) (16384) (-950272) (360448) (32768) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitX2 t_87 t_88
private theorem c_89 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-950272) (360448) (32768) (32768) t_89 = true := combine_splitX2 (by decide) c_87 c_88
private def t_90 : TwoVarTree := .splitX3 t_84 t_89
private theorem c_90 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-983040) (360448) (65536) (32768) t_90 = true := combine_splitX3 (by decide) c_84 c_89
private def t_91 : TwoVarTree := .splitY3 t_83 t_90
private theorem c_91 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-983040) (327680) (65536) (65536) t_91 = true := combine_splitY3 (by decide) c_83 c_90
private def t_92 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨29,71⟩ ⟨136,4⟩ ⟨0,0⟩ 3) (.leaf ⟨10,55⟩ ⟨112,32⟩ ⟨0,0⟩ 3))) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨20,23⟩ ⟨124,-8⟩ ⟨1,0⟩ 4)))) (.leaf ⟨29,59⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨24,43⟩ ⟨136,4⟩ ⟨0,0⟩ 3) (.leaf ⟨16,18⟩ ⟨184,2⟩ ⟨1,0⟩ 6)))
private theorem c_92 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-1015808) (294912) (32768) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨31,64⟩ ⟨144,0⟩ ⟨0,0⟩ 5) (.leaf ⟨9,18⟩ ⟨48,-2⟩ ⟨0,0⟩ 4)) (.leaf ⟨24,37⟩ ⟨134,-10⟩ ⟨0,0⟩ 3))
private theorem c_93 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-950272) (294912) (32768) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitX3 t_92 t_93
private theorem c_94 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-983040) (294912) (65536) (32768) t_94 = true := combine_splitX3 (by decide) c_92 c_93
private def t_95 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨17,52⟩ ⟨136,12⟩ ⟨0,0⟩ 6)) .skip)) (.leaf ⟨23,37⟩ ⟨128,0⟩ ⟨0,0⟩ 5))
private theorem c_95 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-1015808) (360448) (32768) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨28,32⟩ ⟨168,-32⟩ ⟨1,0⟩ 3) (.leaf ⟨21,28⟩ ⟨154,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨23,37⟩ ⟨196,32⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨20,26⟩ ⟨144,-8⟩ ⟨1,0⟩ 4) (.leaf ⟨20,24⟩ ⟨166,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨22,35⟩ ⟨202,24⟩ ⟨1,0⟩ 4)))
private theorem c_96 : checkTwoVarTree true (737280) (696320) (16384) (8192) (-950272) (360448) (32768) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨9,22⟩ ⟨60,2⟩ ⟨0,0⟩ 5) (.leaf ⟨18,33⟩ ⟨212,64⟩ ⟨1,0⟩ 3)) (.splitX3 (.leaf ⟨9,26⟩ ⟨72,2⟩ ⟨0,0⟩ 6) (.leaf ⟨15,32⟩ ⟨208,60⟩ ⟨1,0⟩ 4)))
private theorem c_97 : checkTwoVarTree true (737280) (712704) (16384) (8192) (-950272) (360448) (32768) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := .splitY2 t_96 t_97
private theorem c_98 : checkTwoVarTree true (737280) (704512) (16384) (16384) (-950272) (360448) (32768) (32768) t_98 = true := combine_splitY2 (by decide) c_96 c_97
private def t_99 : TwoVarTree := (.leaf ⟨8,37⟩ ⟨120,28⟩ ⟨0,0⟩ 8)
private theorem c_99 : checkTwoVarTree true (770048) (704512) (16384) (16384) (-950272) (360448) (32768) (32768) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitX2 t_98 t_99
private theorem c_100 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-950272) (360448) (32768) (32768) t_100 = true := combine_splitX2 (by decide) c_98 c_99
private def t_101 : TwoVarTree := .splitX3 t_95 t_100
private theorem c_101 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-983040) (360448) (65536) (32768) t_101 = true := combine_splitX3 (by decide) c_95 c_100
private def t_102 : TwoVarTree := .splitY3 t_94 t_101
private theorem c_102 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-983040) (327680) (65536) (65536) t_102 = true := combine_splitY3 (by decide) c_94 c_101
private def t_103 : TwoVarTree := .splitY2 t_91 t_102
private theorem c_103 : checkTwoVarTree true (753664) (688128) (32768) (32768) (-983040) (327680) (65536) (65536) t_103 = true := combine_splitY2 (by decide) c_91 c_102
private def t_104 : TwoVarTree := .splitX2 t_80 t_103
private theorem c_104 : checkTwoVarTree true (720896) (688128) (65536) (32768) (-983040) (327680) (65536) (65536) t_104 = true := combine_splitX2 (by decide) c_80 c_103
private def t_105 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨13,31⟩ ⟨64,-4⟩ ⟨0,0⟩ 4)))) .skip)) (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨29,59⟩ ⟨128,-8⟩ ⟨0,0⟩ 4)) (.leaf ⟨19,60⟩ ⟨134,8⟩ ⟨0,0⟩ 3))) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨19,45⟩ ⟨112,0⟩ ⟨0,0⟩ 3)))) (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨15,56⟩ ⟨120,10⟩ ⟨0,0⟩ 4) (.leaf ⟨25,23⟩ ⟨180,-36⟩ ⟨1,0⟩ 3))) (.splitX3 .skip (.splitX2 (.leaf ⟨15,48⟩ ⟨112,8⟩ ⟨0,0⟩ 4) (.leaf ⟨15,17⟩ ⟨148,0⟩ ⟨1,0⟩ 3))))))
private theorem c_105 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-1015808) (294912) (32768) (32768) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨96,-4⟩ ⟨61,-136⟩ ⟨0,0⟩ 8) (.leaf ⟨96,2⟩ ⟨77,-150⟩ ⟨0,0⟩ 3)) (.leaf ⟨27,34⟩ ⟨166,0⟩ ⟨1,0⟩ 4)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨39,77⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨15,34⟩ ⟨66,0⟩ ⟨0,0⟩ 8)) (.leaf ⟨15,36⟩ ⟨70,0⟩ ⟨0,0⟩ 3)))
private theorem c_106 : checkTwoVarTree true (671744) (729088) (16384) (8192) (-950272) (294912) (32768) (32768) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨26,25⟩ ⟨146,-32⟩ ⟨1,0⟩ 4) (.leaf ⟨18,24⟩ ⟨132,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨21,35⟩ ⟨196,16⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨13,40⟩ ⟨72,7⟩ ⟨0,0⟩ 4) (.leaf ⟨25,25⟩ ⟨160,-40⟩ ⟨1,0⟩ 3)) (.leaf ⟨16,23⟩ ⟨132,0⟩ ⟨1,0⟩ 5)) (.leaf ⟨19,34⟩ ⟨190,16⟩ ⟨1,0⟩ 3)))
private theorem c_107 : checkTwoVarTree true (671744) (745472) (16384) (8192) (-950272) (294912) (32768) (32768) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := .splitY2 t_106 t_107
private theorem c_108 : checkTwoVarTree true (671744) (737280) (16384) (16384) (-950272) (294912) (32768) (32768) t_108 = true := combine_splitY2 (by decide) c_106 c_107
private def t_109 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨21,57⟩ ⟨128,16⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨9,31⟩ ⟨64,0⟩ ⟨0,0⟩ 5) (.leaf ⟨18,30⟩ ⟨196,32⟩ ⟨1,0⟩ 3))) (.splitY3 (.leaf ⟨18,30⟩ ⟨174,16⟩ ⟨1,0⟩ 7) (.leaf ⟨21,32⟩ ⟨204,0⟩ ⟨1,0⟩ 7)))
private theorem c_109 : checkTwoVarTree true (704512) (737280) (16384) (16384) (-950272) (294912) (32768) (32768) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitX2 t_108 t_109
private theorem c_110 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-950272) (294912) (32768) (32768) t_110 = true := combine_splitX2 (by decide) c_108 c_109
private def t_111 : TwoVarTree := .splitX3 t_105 t_110
private theorem c_111 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-983040) (294912) (65536) (32768) t_111 = true := combine_splitX3 (by decide) c_105 c_110
private def t_112 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨17,19⟩ ⟨176,-8⟩ ⟨1,0⟩ 3))) .skip)))
private theorem c_112 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-1015808) (360448) (32768) (32768) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.splitX2 .skip (.leaf ⟨26,55⟩ ⟨218,52⟩ ⟨0,1⟩ 3)) .skip) (.splitX2 (.leaf ⟨19,27⟩ ⟨138,0⟩ ⟨1,0⟩ 4) (.leaf ⟨18,30⟩ ⟨162,8⟩ ⟨1,0⟩ 3))) (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨19,26⟩ ⟨134,-6⟩ ⟨1,0⟩ 3) (.leaf ⟨18,29⟩ ⟨152,-8⟩ ⟨1,0⟩ 3)) (.leaf ⟨26,29⟩ ⟨190,-28⟩ ⟨1,0⟩ 3))))
private theorem c_113 : checkTwoVarTree true (671744) (729088) (16384) (8192) (-950272) (360448) (32768) (32768) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨22,23⟩ ⟨154,-40⟩ ⟨1,0⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨16,26⟩ ⟨140,-8⟩ ⟨1,0⟩ 3) (.leaf ⟨13,21⟩ ⟨124,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨15,23⟩ ⟨142,-4⟩ ⟨1,0⟩ 3))) (.leaf ⟨16,28⟩ ⟨170,16⟩ ⟨1,0⟩ 5)) (.splitX3 (.splitX2 .skip (.leaf ⟨13,22⟩ ⟨138,0⟩ ⟨1,0⟩ 5)) (.splitX2 (.leaf ⟨18,24⟩ ⟨164,-2⟩ ⟨1,0⟩ 3) (.leaf ⟨18,26⟩ ⟨190,8⟩ ⟨1,0⟩ 3))))
private theorem c_114 : checkTwoVarTree true (671744) (745472) (16384) (8192) (-950272) (360448) (32768) (32768) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := .splitY2 t_113 t_114
private theorem c_115 : checkTwoVarTree true (671744) (737280) (16384) (16384) (-950272) (360448) (32768) (32768) t_115 = true := combine_splitY2 (by decide) c_113 c_114
private def t_116 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨15,58⟩ ⟨120,12⟩ ⟨0,0⟩ 4) (.leaf ⟨16,24⟩ ⟨142,-2⟩ ⟨1,0⟩ 3)) (.leaf ⟨19,20⟩ ⟨162,0⟩ ⟨1,0⟩ 5)) (.leaf ⟨20,33⟩ ⟨206,26⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨11,22⟩ ⟨136,8⟩ ⟨1,0⟩ 3)) (.leaf ⟨12,23⟩ ⟨152,16⟩ ⟨1,0⟩ 4)) (.leaf ⟨22,27⟩ ⟨212,8⟩ ⟨1,0⟩ 4)))
private theorem c_116 : checkTwoVarTree true (704512) (729088) (16384) (8192) (-950272) (360448) (32768) (32768) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨23,22⟩ ⟨188,-28⟩ ⟨1,0⟩ 3) (.leaf ⟨13,27⟩ ⟨176,16⟩ ⟨1,0⟩ 3)) (.leaf ⟨11,22⟩ ⟨214,48⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨17,23⟩ ⟨180,-8⟩ ⟨1,0⟩ 3) (.leaf ⟨11,22⟩ ⟨172,24⟩ ⟨1,0⟩ 3)) (.leaf ⟨15,30⟩ ⟨218,40⟩ ⟨1,0⟩ 3)))
private theorem c_117 : checkTwoVarTree true (704512) (745472) (16384) (8192) (-950272) (360448) (32768) (32768) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := .splitY2 t_116 t_117
private theorem c_118 : checkTwoVarTree true (704512) (737280) (16384) (16384) (-950272) (360448) (32768) (32768) t_118 = true := combine_splitY2 (by decide) c_116 c_117
private def t_119 : TwoVarTree := .splitX2 t_115 t_118
private theorem c_119 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-950272) (360448) (32768) (32768) t_119 = true := combine_splitX2 (by decide) c_115 c_118
private def t_120 : TwoVarTree := .splitX3 t_112 t_119
private theorem c_120 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-983040) (360448) (65536) (32768) t_120 = true := combine_splitX3 (by decide) c_112 c_119
private def t_121 : TwoVarTree := .splitY3 t_111 t_120
private theorem c_121 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-983040) (327680) (65536) (65536) t_121 = true := combine_splitY3 (by decide) c_111 c_120
private def t_122 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨19,55⟩ ⟨218,54⟩ ⟨0,1⟩ 2) (.leaf ⟨12,29⟩ ⟨66,-4⟩ ⟨0,0⟩ 4))) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨10,22⟩ ⟨128,0⟩ ⟨1,0⟩ 4)))) (.splitY3 (.splitX3 .skip (.leaf ⟨19,62⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.splitX3 .skip (.splitX2 (.leaf ⟨17,45⟩ ⟨112,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨13,22⟩ ⟨186,0⟩ ⟨1,0⟩ 3)))))
private theorem c_122 : checkTwoVarTree true (671744) (770048) (16384) (16384) (-1015808) (294912) (32768) (32768) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨19,37⟩ ⟨108,-10⟩ ⟨0,0⟩ 4)) (.leaf ⟨18,45⟩ ⟨136,2⟩ ⟨0,0⟩ 6)) (.leaf ⟨17,40⟩ ⟨142,0⟩ ⟨0,0⟩ 4))
private theorem c_123 : checkTwoVarTree true (704512) (770048) (16384) (16384) (-1015808) (294912) (32768) (32768) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := .splitX2 t_122 t_123
private theorem c_124 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-1015808) (294912) (32768) (32768) t_124 = true := combine_splitX2 (by decide) c_122 c_123
private def t_125 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨8,61⟩ ⟨128,34⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨23,60⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨15,31⟩ ⟨218,48⟩ ⟨1,0⟩ 3))) (.splitY3 (.leaf ⟨15,40⟩ ⟨112,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨13,39⟩ ⟨108,0⟩ ⟨0,0⟩ 6))) (.leaf ⟨19,39⟩ ⟨128,0⟩ ⟨0,0⟩ 7))
private theorem c_125 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-950272) (294912) (32768) (32768) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := .splitX3 t_124 t_125
private theorem c_126 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-983040) (294912) (65536) (32768) t_126 = true := combine_splitX3 (by decide) c_124 c_125
private def t_127 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨9,19⟩ ⟨176,16⟩ ⟨1,0⟩ 3))) .skip)) (.splitY2 (.splitY3 (.leaf ⟨13,23⟩ ⟨194,0⟩ ⟨1,0⟩ 5) (.leaf ⟨9,13⟩ ⟨166,16⟩ ⟨1,0⟩ 6)) (.leaf ⟨9,15⟩ ⟨206,36⟩ ⟨1,0⟩ 5)))
private theorem c_127 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-1015808) (360448) (32768) (32768) t_127 = true := by decide +kernel
private def t_128 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨12,23⟩ ⟨136,0⟩ ⟨1,0⟩ 7) (.leaf ⟨15,20⟩ ⟨160,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨15,28⟩ ⟨218,38⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨13,21⟩ ⟨154,-4⟩ ⟨1,0⟩ 5) (.leaf ⟨15,20⟩ ⟨184,-4⟩ ⟨1,0⟩ 3)) (.leaf ⟨11,25⟩ ⟨212,32⟩ ⟨1,0⟩ 7)))
private theorem c_128 : checkTwoVarTree true (671744) (761856) (16384) (8192) (-950272) (360448) (32768) (32768) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨11,21⟩ ⟨172,12⟩ ⟨1,0⟩ 4) (.leaf ⟨9,19⟩ ⟨194,24⟩ ⟨1,0⟩ 3)) (.leaf ⟨16,25⟩ ⟨218,34⟩ ⟨1,0⟩ 2)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3) (.leaf ⟨9,21⟩ ⟨196,64⟩ ⟨1,0⟩ 3)))
private theorem c_129 : checkTwoVarTree true (671744) (778240) (16384) (8192) (-950272) (360448) (32768) (32768) t_129 = true := by decide +kernel
private def t_130 : TwoVarTree := .splitY2 t_128 t_129
private theorem c_130 : checkTwoVarTree true (671744) (770048) (16384) (16384) (-950272) (360448) (32768) (32768) t_130 = true := combine_splitY2 (by decide) c_128 c_129
private def t_131 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨19,37⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨9,23⟩ ⟨194,40⟩ ⟨1,0⟩ 6)) (.leaf ⟨9,19⟩ ⟨218,64⟩ ⟨1,0⟩ 7))
private theorem c_131 : checkTwoVarTree true (704512) (770048) (16384) (16384) (-950272) (360448) (32768) (32768) t_131 = true := by decide +kernel
private def t_132 : TwoVarTree := .splitX2 t_130 t_131
private theorem c_132 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-950272) (360448) (32768) (32768) t_132 = true := combine_splitX2 (by decide) c_130 c_131
private def t_133 : TwoVarTree := .splitX3 t_127 t_132
private theorem c_133 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-983040) (360448) (65536) (32768) t_133 = true := combine_splitX3 (by decide) c_127 c_132
private def t_134 : TwoVarTree := .splitY3 t_126 t_133
private theorem c_134 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-983040) (327680) (65536) (65536) t_134 = true := combine_splitY3 (by decide) c_126 c_133
private def t_135 : TwoVarTree := .splitY2 t_121 t_134
private theorem c_135 : checkTwoVarTree true (688128) (753664) (32768) (32768) (-983040) (327680) (65536) (65536) t_135 = true := combine_splitY2 (by decide) c_121 c_134
private def t_136 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨8,19⟩ ⟨56,0⟩ ⟨0,0⟩ 5) (.leaf ⟨8,37⟩ ⟨114,18⟩ ⟨0,0⟩ 3)) (.leaf ⟨16,21⟩ ⟨118,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨10,37⟩ ⟨112,16⟩ ⟨0,0⟩ 4) (.leaf ⟨17,21⟩ ⟨126,0⟩ ⟨0,0⟩ 3)))
private theorem c_136 : checkTwoVarTree true (753664) (737280) (32768) (16384) (-983040) (294912) (65536) (32768) t_136 = true := by decide +kernel
private def t_137 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨16,39⟩ ⟨132,4⟩ ⟨0,0⟩ 5) (.leaf ⟨14,19⟩ ⟨212,16⟩ ⟨1,0⟩ 4)) (.leaf ⟨10,19⟩ ⟨218,68⟩ ⟨1,0⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨17,39⟩ ⟨136,8⟩ ⟨0,0⟩ 6) (.leaf ⟨12,25⟩ ⟨210,54⟩ ⟨1,0⟩ 5)) (.leaf ⟨16,21⟩ ⟨134,0⟩ ⟨0,0⟩ 3)))
private theorem c_137 : checkTwoVarTree true (753664) (737280) (32768) (16384) (-983040) (360448) (65536) (32768) t_137 = true := by decide +kernel
private def t_138 : TwoVarTree := .splitY3 t_136 t_137
private theorem c_138 : checkTwoVarTree true (753664) (737280) (32768) (16384) (-983040) (327680) (65536) (65536) t_138 = true := combine_splitY3 (by decide) c_136 c_137
private def t_139 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨13,22⟩ ⟨108,0⟩ ⟨0,0⟩ 4) .skip) (.splitX2 (.leaf ⟨13,23⟩ ⟨112,-6⟩ ⟨0,0⟩ 3) .skip)) (.splitX3 (.splitX2 (.leaf ⟨13,23⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip) (.splitX2 (.leaf ⟨13,23⟩ ⟨126,0⟩ ⟨0,0⟩ 4) .skip)))
private theorem c_139 : checkTwoVarTree true (753664) (770048) (32768) (16384) (-983040) (327680) (65536) (65536) t_139 = true := by decide +kernel
private def t_140 : TwoVarTree := .splitY2 t_138 t_139
private theorem c_140 : checkTwoVarTree true (753664) (753664) (32768) (32768) (-983040) (327680) (65536) (65536) t_140 = true := combine_splitY2 (by decide) c_138 c_139
private def t_141 : TwoVarTree := .splitX2 t_135 t_140
private theorem c_141 : checkTwoVarTree true (720896) (753664) (65536) (32768) (-983040) (327680) (65536) (65536) t_141 = true := combine_splitX2 (by decide) c_135 c_140
private def t_142 : TwoVarTree := .splitY2 t_104 t_141
private theorem c_142 : checkTwoVarTree true (720896) (720896) (65536) (65536) (-983040) (327680) (65536) (65536) t_142 = true := combine_splitY2 (by decide) c_104 c_141
private def t_143 : TwoVarTree := .splitX2 t_61 t_142
private theorem c_143 : checkTwoVarTree true (655360) (720896) (131072) (65536) (-983040) (327680) (65536) (65536) t_143 = true := combine_splitX2 (by decide) c_61 c_142
private def t_144 : TwoVarTree := .splitY2 t_22 t_143
private theorem c_144 : checkTwoVarTree true (655360) (655360) (131072) (131072) (-983040) (327680) (65536) (65536) t_144 = true := combine_splitY2 (by decide) c_22 c_143

def s3_tree_222 : TwoVarTree := t_144
theorem s3_cert_222 : checkTwoVarTree true (655360) (655360) (131072) (131072) (-983040) (327680) (65536) (65536) s3_tree_222 = true := c_144

end DualSmale
