import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨9,-128⟩ ⟨0,0⟩ 3)))) (.splitX2 (.splitY2 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨1,-128⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨48,-1⟩ ⟨-4,-89⟩ ⟨0,0⟩ 4))) (.splitY2 (.splitX3 .skip (.leaf ⟨-11,88⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨-9,58⟩ ⟨184,16⟩ ⟨1,-1⟩ 4) (.leaf ⟨-7,26⟩ ⟨136,28⟩ ⟨1,-1⟩ 3)) (.leaf ⟨80,16⟩ ⟨31,-172⟩ ⟨0,0⟩ 4)))))
private theorem c_0 : checkTwoVarTree true (294912) (819200) (32768) (32768) (-622592) (671744) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨7,60⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY2 .skip (.leaf ⟨-9,60⟩ ⟨136,0⟩ ⟨0,0⟩ 3)))))))
private theorem c_1 : checkTwoVarTree true (294912) (819200) (32768) (32768) (-622592) (704512) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY3 t_0 t_1
private theorem c_2 : checkTwoVarTree true (294912) (819200) (32768) (32768) (-622592) (688128) (32768) (32768) t_2 = true := combine_splitY3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨15,-127⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitX3 .skip (.leaf ⟨64,0⟩ ⟨-5,-64⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 .skip (.leaf ⟨-5,84⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨96,-24⟩ ⟨-36,-175⟩ ⟨0,0⟩ 5))))
private theorem c_3 : checkTwoVarTree true (360448) (802816) (32768) (16384) (-622592) (671744) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨96,-16⟩ ⟨-43,-162⟩ ⟨0,0⟩ 6)) (.leaf ⟨2,38⟩ ⟨72,-3⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨-2,23⟩ ⟨140,8⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,4⟩ ⟨218,8⟩ ⟨0,-3⟩ 3)) (.leaf ⟨3,9⟩ ⟨218,-16⟩ ⟨0,-3⟩ 2)))
private theorem c_4 : checkTwoVarTree true (344064) (835584) (16384) (16384) (-622592) (671744) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-7,42⟩ ⟨138,16⟩ ⟨0,-1⟩ 5) (.leaf ⟨1,5⟩ ⟨154,24⟩ ⟨-1,-5⟩ 4)) (.leaf ⟨6,16⟩ ⟨218,-20⟩ ⟨1,-3⟩ 2)) (.splitX3 (.leaf ⟨1,4⟩ ⟨218,30⟩ ⟨-1,-5⟩ 3) (.leaf ⟨0,1⟩ ⟨96,32⟩ ⟨0,-1⟩ 3)))
private theorem c_5 : checkTwoVarTree true (376832) (835584) (16384) (16384) (-622592) (671744) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (360448) (835584) (32768) (16384) (-622592) (671744) (32768) (16384) t_6 = true := combine_splitX2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitY2 t_3 t_6
private theorem c_7 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-622592) (671744) (32768) (16384) t_7 = true := combine_splitY2 (by decide) c_3 c_6
private def t_8 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨2,11⟩ ⟨154,12⟩ ⟨2,-3⟩ 3)))) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨-4,85⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))) (.splitX2 (.splitY2 (.splitX2 .skip (.leaf ⟨-11,37⟩ ⟨150,32⟩ ⟨1,-1⟩ 4)) (.splitX2 (.leaf ⟨-1,60⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,2⟩ ⟨218,28⟩ ⟨-1,-4⟩ 5))) (.splitY2 (.leaf ⟨1,16⟩ ⟨218,16⟩ ⟨2,-3⟩ 3) (.leaf ⟨1,7⟩ ⟨110,-6⟩ ⟨1,-1⟩ 4)))))
private theorem c_8 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-622592) (704512) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY3 t_7 t_8
private theorem c_9 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-622592) (688128) (32768) (32768) t_9 = true := combine_splitY3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitX2 t_2 t_9
private theorem c_10 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-622592) (688128) (32768) (32768) t_10 = true := combine_splitX2 (by decide) c_2 c_9
private def t_11 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨5,88⟩ ⟨132,0⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨40,0⟩ ⟨5,-64⟩ ⟨0,0⟩ 4)))))
private theorem c_11 : checkTwoVarTree true (294912) (802816) (32768) (16384) (-557056) (688128) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨48,0⟩ ⟨1,-80⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨48,8⟩ ⟨9,-80⟩ ⟨0,0⟩ 4)) (.leaf ⟨48,0⟩ ⟨1,-86⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨80,0⟩ ⟨1,-174⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨64,0⟩ ⟨1,-64⟩ ⟨0,0⟩ 5) (.leaf ⟨1,64⟩ ⟨150,0⟩ ⟨0,0⟩ 3))))
private theorem c_12 : checkTwoVarTree true (278528) (835584) (16384) (16384) (-557056) (688128) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨8,79⟩ ⟨156,-8⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨-5,44⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨80,0⟩ ⟨9,-170⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨2,9⟩ ⟨180,0⟩ ⟨1,-2⟩ 4) (.splitX3 (.leaf ⟨80,-16⟩ ⟨-49,-181⟩ ⟨0,0⟩ 7) (.leaf ⟨2,9⟩ ⟨214,-8⟩ ⟨0,-3⟩ 3))))
private theorem c_13 : checkTwoVarTree true (311296) (835584) (16384) (16384) (-557056) (688128) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (294912) (835584) (32768) (16384) (-557056) (688128) (32768) (32768) t_14 = true := combine_splitX2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitY2 t_11 t_14
private theorem c_15 : checkTwoVarTree true (294912) (819200) (32768) (32768) (-557056) (688128) (32768) (32768) t_15 = true := combine_splitY2 (by decide) c_11 c_14
private def t_16 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨16,111⟩ ⟨152,0⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨11,67⟩ ⟨160,-8⟩ ⟨1,-1⟩ 7))) (.splitY3 (.leaf ⟨96,0⟩ ⟨19,-163⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨128,0⟩ ⟨-19,-127⟩ ⟨0,0⟩ 4) (.leaf ⟨4,38⟩ ⟨70,-1⟩ ⟨0,0⟩ 3))))
private theorem c_16 : checkTwoVarTree true (344064) (802816) (16384) (16384) (-557056) (688128) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨96,0⟩ ⟨23,-158⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨64,0⟩ ⟨-5,-64⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,45⟩ ⟨80,12⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨80,0⟩ ⟨25,-164⟩ ⟨0,0⟩ 3) (.leaf ⟨-5,92⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_17 : checkTwoVarTree true (376832) (802816) (16384) (16384) (-557056) (688128) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX2 t_16 t_17
private theorem c_18 : checkTwoVarTree true (360448) (802816) (32768) (16384) (-557056) (688128) (32768) (32768) t_18 = true := combine_splitX2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨5,17⟩ ⟨192,-32⟩ ⟨1,-2⟩ 4) (.splitX3 (.leaf ⟨64,0⟩ ⟨-10,-63⟩ ⟨0,0⟩ 3) (.leaf ⟨5,17⟩ ⟨212,-24⟩ ⟨1,-4⟩ 2))) (.leaf ⟨3,65⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨5,12⟩ ⟨218,-24⟩ ⟨0,-3⟩ 4) (.leaf ⟨7,40⟩ ⟨118,-24⟩ ⟨0,0⟩ 4)))
private theorem c_19 : checkTwoVarTree true (360448) (835584) (32768) (16384) (-557056) (688128) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-557056) (688128) (32768) (32768) t_20 = true := combine_splitY2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitX2 t_15 t_20
private theorem c_21 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-557056) (688128) (32768) (32768) t_21 = true := combine_splitX2 (by decide) c_15 c_20
private def t_22 : TwoVarTree := .splitX3 t_10 t_21
private theorem c_22 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-589824) (688128) (65536) (32768) t_22 = true := combine_splitX3 (by decide) c_10 c_21
private def t_23 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,4⟩ ⟨214,-12⟩ ⟨0,-5⟩ 6) (.leaf ⟨36,1⟩ ⟨-3,-87⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨-3,60⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨-1,12⟩ ⟨216,32⟩ ⟨3,-3⟩ 3)))) (.splitY3 (.leaf ⟨0,5⟩ ⟨154,22⟩ ⟨1,-3⟩ 3) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-1,7⟩ ⟨154,26⟩ ⟨2,-3⟩ 2))) (.leaf ⟨-3,20⟩ ⟨182,0⟩ ⟨1,-2⟩ 4))))
private theorem c_23 : checkTwoVarTree true (278528) (868352) (16384) (16384) (-622592) (688128) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,4⟩ ⟨154,50⟩ ⟨1,-2⟩ 3) (.leaf ⟨-2,23⟩ ⟨180,24⟩ ⟨2,-1⟩ 3)) (.leaf ⟨0,6⟩ ⟨208,12⟩ ⟨1,-2⟩ 3)) (.splitX3 (.splitY3 (.splitX2 .skip (.leaf ⟨-1,6⟩ ⟨152,54⟩ ⟨1,-2⟩ 3)) .skip) (.splitX2 (.leaf ⟨1,23⟩ ⟨188,-8⟩ ⟨1,-2⟩ 3) (.leaf ⟨2,16⟩ ⟨184,-12⟩ ⟨1,-2⟩ 3))))
private theorem c_24 : checkTwoVarTree true (311296) (860160) (16384) (8192) (-622592) (688128) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY3 (.leaf ⟨-1,8⟩ ⟨212,64⟩ ⟨1,-2⟩ 4) (.splitX3 (.leaf ⟨-2,13⟩ ⟨218,8⟩ ⟨1,-4⟩ 3) (.leaf ⟨-1,4⟩ ⟨218,56⟩ ⟨1,-3⟩ 3)))
private theorem c_25 : checkTwoVarTree true (311296) (876544) (16384) (8192) (-622592) (688128) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY2 t_24 t_25
private theorem c_26 : checkTwoVarTree true (311296) (868352) (16384) (16384) (-622592) (688128) (32768) (32768) t_26 = true := combine_splitY2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitX2 t_23 t_26
private theorem c_27 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-622592) (688128) (32768) (32768) t_27 = true := combine_splitX2 (by decide) c_23 c_26
private def t_28 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,65⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨-1,41⟩ ⟨142,-14⟩ ⟨0,0⟩ 5)) (.splitY2 (.leaf ⟨1,4⟩ ⟨109,0⟩ ⟨0,-2⟩ 3) (.leaf ⟨0,1⟩ ⟨216,-72⟩ ⟨-1,-2⟩ 5)))
private theorem c_28 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-557056) (688128) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX3 t_27 t_28
private theorem c_29 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-589824) (688128) (65536) (32768) t_29 = true := combine_splitX3 (by decide) c_27 c_28
private def t_30 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,2⟩ ⟨218,28⟩ ⟨1,-4⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨218,-38⟩ ⟨0,-5⟩ 3) (.leaf ⟨1,3⟩ ⟨218,-4⟩ ⟨1,-3⟩ 2)) (.leaf ⟨2,4⟩ ⟨218,-16⟩ ⟨1,-4⟩ 2))) (.leaf ⟨1,3⟩ ⟨154,24⟩ ⟨1,-3⟩ 3))
private theorem c_30 : checkTwoVarTree true (278528) (901120) (16384) (16384) (-622592) (688128) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,2⟩ ⟨218,36⟩ ⟨1,-2⟩ 3) (.splitX3 (.leaf ⟨0,2⟩ ⟨154,56⟩ ⟨1,-3⟩ 3) (.leaf ⟨1,4⟩ ⟨214,8⟩ ⟨1,-2⟩ 2))) (.leaf ⟨1,2⟩ ⟨218,22⟩ ⟨1,-2⟩ 4))
private theorem c_31 : checkTwoVarTree true (311296) (901120) (16384) (16384) (-622592) (688128) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (294912) (901120) (32768) (16384) (-622592) (688128) (32768) (32768) t_32 = true := combine_splitX2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitX2 (.leaf ⟨3,25⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨0,0⟩ ⟨144,-24⟩ ⟨0,-1⟩ 4))
private theorem c_33 : checkTwoVarTree true (294912) (901120) (32768) (16384) (-557056) (688128) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX3 t_32 t_33
private theorem c_34 : checkTwoVarTree true (294912) (901120) (32768) (16384) (-589824) (688128) (65536) (32768) t_34 = true := combine_splitX3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitY2 t_29 t_34
private theorem c_35 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-589824) (688128) (65536) (32768) t_35 = true := combine_splitY2 (by decide) c_29 c_34
private def t_36 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,4⟩ ⟨218,32⟩ ⟨0,-3⟩ 5) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨-2,21⟩ ⟨138,0⟩ ⟨1,-1⟩ 2)) (.leaf ⟨0,3⟩ ⟨218,52⟩ ⟨0,-4⟩ 4)) (.leaf ⟨0,2⟩ ⟨218,40⟩ ⟨-1,-5⟩ 4))) (.splitY3 (.leaf ⟨0,1⟩ ⟨218,16⟩ ⟨0,-2⟩ 4) (.leaf ⟨0,3⟩ ⟨218,56⟩ ⟨0,-4⟩ 4)))
private theorem c_36 : checkTwoVarTree true (344064) (868352) (16384) (16384) (-622592) (688128) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨3,12⟩ ⟨218,2⟩ ⟨1,-3⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,6⟩ ⟨186,44⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,3⟩ ⟨154,8⟩ ⟨-1,-4⟩ 2)) (.leaf ⟨1,5⟩ ⟨218,36⟩ ⟨1,-3⟩ 2))) (.leaf ⟨0,5⟩ ⟨218,56⟩ ⟨1,-3⟩ 3))
private theorem c_37 : checkTwoVarTree true (376832) (868352) (16384) (16384) (-622592) (688128) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-622592) (688128) (32768) (32768) t_38 = true := combine_splitX2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨212,-48⟩ ⟨-1,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨130,-24⟩ ⟨0,-1⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨150,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨184,-32⟩ ⟨0,-1⟩ 2)))
private theorem c_39 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-557056) (688128) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitX3 t_38 t_39
private theorem c_40 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-589824) (688128) (65536) (32768) t_40 = true := combine_splitX3 (by decide) c_38 c_39
private def t_41 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨64,-2⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,2⟩ ⟨218,28⟩ ⟨0,-3⟩ 3)) (.leaf ⟨0,4⟩ ⟨138,34⟩ ⟨1,-2⟩ 2)) (.splitY2 (.leaf ⟨2,5⟩ ⟨218,24⟩ ⟨1,-2⟩ 2) (.leaf ⟨0,1⟩ ⟨196,16⟩ ⟨0,-1⟩ 2))) (.splitX2 (.leaf ⟨0,0⟩ ⟨192,-56⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-72⟩ ⟨0,-1⟩ 2)))
private theorem c_41 : checkTwoVarTree true (360448) (901120) (32768) (16384) (-589824) (688128) (65536) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY2 t_40 t_41
private theorem c_42 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-589824) (688128) (65536) (32768) t_42 = true := combine_splitY2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitX2 t_35 t_42
private theorem c_43 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-589824) (688128) (65536) (32768) t_43 = true := combine_splitX2 (by decide) c_35 c_42
private def t_44 : TwoVarTree := .splitY2 t_22 t_43
private theorem c_44 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-589824) (688128) (65536) (32768) t_44 = true := combine_splitY2 (by decide) c_22 c_43
private def t_45 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨0,4⟩ ⟨154,46⟩ ⟨1,-2⟩ 6)) .skip)))) .skip))
private theorem c_45 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-622592) (753664) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨2,6⟩ ⟨218,-48⟩ ⟨2,-5⟩ 2)) (.leaf ⟨-1,4⟩ ⟨218,58⟩ ⟨1,-4⟩ 3))) (.splitY2 (.splitY3 (.leaf ⟨0,3⟩ ⟨154,18⟩ ⟨1,-3⟩ 3) .skip) (.leaf ⟨1,7⟩ ⟨204,-64⟩ ⟨1,-3⟩ 4))))
private theorem c_46 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-638976) (737280) (16384) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨0,3⟩ ⟨74,16⟩ ⟨1,-1⟩ 2))) .skip) (.splitY2 .skip (.splitX2 (.leaf ⟨-1,10⟩ ⟨188,-6⟩ ⟨2,-3⟩ 3) (.leaf ⟨-3,30⟩ ⟨158,-12⟩ ⟨1,-1⟩ 4)))) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨0,10⟩ ⟨194,0⟩ ⟨3,-5⟩ 2) (.leaf ⟨-1,6⟩ ⟨204,24⟩ ⟨2,-3⟩ 2)) (.leaf ⟨-1,3⟩ ⟨148,8⟩ ⟨1,-2⟩ 4)) (.splitY2 (.leaf ⟨1,2⟩ ⟨218,32⟩ ⟨1,-4⟩ 3) (.leaf ⟨0,2⟩ ⟨218,40⟩ ⟨1,-4⟩ 2))))
private theorem c_47 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-606208) (737280) (16384) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitX3 t_46 t_47
private theorem c_48 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-622592) (737280) (32768) (16384) t_48 = true := combine_splitX3 (by decide) c_46 c_47
private def t_49 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨-2,7⟩ ⟨218,76⟩ ⟨5,-5⟩ 2)) .skip) (.splitY2 (.splitY3 (.leaf ⟨0,4⟩ ⟨218,-16⟩ ⟨1,-4⟩ 5) .skip) (.leaf ⟨1,2⟩ ⟨218,0⟩ ⟨1,-4⟩ 4)))))
private theorem c_49 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-622592) (770048) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY3 t_48 t_49
private theorem c_50 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-622592) (753664) (32768) (32768) t_50 = true := combine_splitY3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨218,20⟩ ⟨1,-3⟩ 4)) .skip) (.splitY2 (.splitY3 (.leaf ⟨-1,11⟩ ⟨218,16⟩ ⟨2,-3⟩ 3) .skip) (.leaf ⟨0,7⟩ ⟨218,44⟩ ⟨2,-3⟩ 3))) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,18⟩ ⟨110,-6⟩ ⟨1,-1⟩ 8) (.leaf ⟨1,5⟩ ⟨152,0⟩ ⟨1,-2⟩ 3)) (.leaf ⟨1,4⟩ ⟨218,24⟩ ⟨1,-4⟩ 2)) (.leaf ⟨2,4⟩ ⟨154,24⟩ ⟨1,-3⟩ 4)))
private theorem c_51 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-622592) (737280) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨1,2⟩ ⟨154,28⟩ ⟨0,-3⟩ 3) (.leaf ⟨1,2⟩ ⟨218,24⟩ ⟨0,-4⟩ 2)) (.leaf ⟨1,1⟩ ⟨218,16⟩ ⟨0,-3⟩ 5)) (.leaf ⟨2,5⟩ ⟨218,-16⟩ ⟨1,-3⟩ 4))
private theorem c_52 : checkTwoVarTree true (360448) (901120) (32768) (16384) (-622592) (737280) (32768) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitY2 t_51 t_52
private theorem c_53 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-622592) (737280) (32768) (16384) t_53 = true := combine_splitY2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨202,24⟩ ⟨1,-3⟩ 5)) .skip) (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨154,20⟩ ⟨1,-3⟩ 2) .skip) (.leaf ⟨1,3⟩ ⟨218,16⟩ ⟨0,-4⟩ 2)))) (.splitY2 (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨154,4⟩ ⟨1,-2⟩ 3)) .skip)) (.splitX2 (.leaf ⟨0,3⟩ ⟨178,12⟩ ⟨0,-4⟩ 4) (.leaf ⟨1,2⟩ ⟨154,4⟩ ⟨1,-3⟩ 3))))
private theorem c_54 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-622592) (770048) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY3 t_53 t_54
private theorem c_55 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-622592) (753664) (32768) (32768) t_55 = true := combine_splitY3 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitX2 t_50 t_55
private theorem c_56 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-622592) (753664) (32768) (32768) t_56 = true := combine_splitX2 (by decide) c_50 c_55
private def t_57 : TwoVarTree := .splitY2 t_45 t_56
private theorem c_57 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-622592) (753664) (32768) (32768) t_57 = true := combine_splitY2 (by decide) c_45 c_56
private def t_58 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-3,30⟩ ⟨64,0⟩ ⟨0,0⟩ 3)))))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨-7,56⟩ ⟨218,10⟩ ⟨7,-8⟩ 3) (.leaf ⟨2,8⟩ ⟨218,10⟩ ⟨2,-5⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨-13,87⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-3,26⟩ ⟨152,12⟩ ⟨1,-2⟩ 4)) (.leaf ⟨-3,22⟩ ⟨218,28⟩ ⟨4,-4⟩ 4))))) .skip)
private theorem c_58 : checkTwoVarTree true (294912) (819200) (32768) (32768) (-557056) (753664) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitX2 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨-10,57⟩ ⟨216,46⟩ ⟨8,-7⟩ 2)))) (.splitY2 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨1,84⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitX3 .skip (.splitX2 (.leaf ⟨80,0⟩ ⟨-6,-159⟩ ⟨0,0⟩ 5) (.leaf ⟨68,0⟩ ⟨12,-218⟩ ⟨-9,-6⟩ 2)))))
private theorem c_59 : checkTwoVarTree true (360448) (802816) (32768) (16384) (-557056) (737280) (32768) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨80,0⟩ ⟨-17,-170⟩ ⟨0,0⟩ 4) (.leaf ⟨2,9⟩ ⟨154,-6⟩ ⟨1,-3⟩ 2))) (.splitX3 (.leaf ⟨1,6⟩ ⟨154,8⟩ ⟨1,-3⟩ 3) (.leaf ⟨2,8⟩ ⟨218,8⟩ ⟨1,-4⟩ 2))) (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨8,59⟩ ⟨218,-4⟩ ⟨8,-11⟩ 4) (.leaf ⟨1,10⟩ ⟨218,6⟩ ⟨1,-3⟩ 3)) (.leaf ⟨3,11⟩ ⟨216,-24⟩ ⟨1,-3⟩ 4)) (.leaf ⟨0,10⟩ ⟨218,36⟩ ⟨1,-4⟩ 3)))
private theorem c_60 : checkTwoVarTree true (360448) (835584) (32768) (16384) (-557056) (737280) (32768) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitY2 t_59 t_60
private theorem c_61 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-557056) (737280) (32768) (16384) t_61 = true := combine_splitY2 (by decide) c_59 c_60
private def t_62 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨-1,9⟩ ⟨218,34⟩ ⟨2,-3⟩ 5)) .skip))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,21⟩ ⟨218,16⟩ ⟨5,-5⟩ 2)) (.leaf ⟨-1,6⟩ ⟨154,32⟩ ⟨1,-3⟩ 3))) (.splitY2 (.splitX2 .skip (.leaf ⟨2,8⟩ ⟨218,36⟩ ⟨1,-5⟩ 2)) (.splitX2 (.leaf ⟨2,8⟩ ⟨196,0⟩ ⟨2,-3⟩ 3) (.leaf ⟨2,4⟩ ⟨218,36⟩ ⟨1,-3⟩ 3))))))
private theorem c_62 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-557056) (770048) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY3 t_61 t_62
private theorem c_63 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-557056) (753664) (32768) (32768) t_63 = true := combine_splitY3 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitX2 t_58 t_63
private theorem c_64 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-557056) (753664) (32768) (32768) t_64 = true := combine_splitX2 (by decide) c_58 c_63
private def t_65 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-3,44⟩ ⟨218,8⟩ ⟨9,-10⟩ 4) (.splitY2 .skip (.leaf ⟨1,6⟩ ⟨196,-30⟩ ⟨1,-4⟩ 2))) (.leaf ⟨3,6⟩ ⟨214,-40⟩ ⟨1,-5⟩ 5)) (.splitX3 (.splitX2 (.leaf ⟨-1,10⟩ ⟨204,16⟩ ⟨3,-4⟩ 2) (.leaf ⟨0,9⟩ ⟨140,4⟩ ⟨1,-2⟩ 3)) (.leaf ⟨0,8⟩ ⟨172,16⟩ ⟨2,-3⟩ 3)))
private theorem c_65 : checkTwoVarTree true (278528) (868352) (16384) (16384) (-557056) (737280) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨1,30⟩ ⟨218,8⟩ ⟨6,-7⟩ 8) (.leaf ⟨-1,8⟩ ⟨212,40⟩ ⟨2,-3⟩ 3)) (.leaf ⟨1,2⟩ ⟨218,20⟩ ⟨0,-4⟩ 3))
private theorem c_66 : checkTwoVarTree true (311296) (868352) (16384) (16384) (-557056) (737280) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitX2 t_65 t_66
private theorem c_67 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-557056) (737280) (32768) (16384) t_67 = true := combine_splitX2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨-5,18⟩ ⟨218,22⟩ ⟨5,-6⟩ 3) (.leaf ⟨-5,21⟩ ⟨218,22⟩ ⟨5,-6⟩ 2)))) (.splitX2 (.splitY2 .skip (.leaf ⟨3,6⟩ ⟨218,-46⟩ ⟨1,-7⟩ 4)) (.splitY2 (.splitX2 (.leaf ⟨0,5⟩ ⟨148,-10⟩ ⟨0,-3⟩ 3) (.leaf ⟨-1,24⟩ ⟨218,-20⟩ ⟨4,-6⟩ 2)) (.leaf ⟨0,8⟩ ⟨218,28⟩ ⟨3,-5⟩ 3))))
private theorem c_68 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-557056) (770048) (32768) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitY3 t_67 t_68
private theorem c_69 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-557056) (753664) (32768) (32768) t_69 = true := combine_splitY3 (by decide) c_67 c_68
private def t_70 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,4⟩ ⟨218,16⟩ ⟨1,-5⟩ 3) (.splitX3 (.leaf ⟨0,4⟩ ⟨218,12⟩ ⟨2,-5⟩ 5) (.leaf ⟨0,3⟩ ⟨214,4⟩ ⟨1,-4⟩ 3))) (.splitY3 (.leaf ⟨0,1⟩ ⟨80,-16⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨0,4⟩ ⟨218,8⟩ ⟨2,-5⟩ 3) (.leaf ⟨1,2⟩ ⟨218,-46⟩ ⟨1,-5⟩ 2))))
private theorem c_70 : checkTwoVarTree true (278528) (901120) (16384) (16384) (-557056) (753664) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨218,0⟩ ⟨1,-3⟩ 4) (.leaf ⟨-2,5⟩ ⟨218,52⟩ ⟨2,-5⟩ 3)) (.leaf ⟨0,8⟩ ⟨218,8⟩ ⟨2,-5⟩ 4))
private theorem c_71 : checkTwoVarTree true (311296) (901120) (16384) (16384) (-557056) (753664) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitX2 t_70 t_71
private theorem c_72 : checkTwoVarTree true (294912) (901120) (32768) (16384) (-557056) (753664) (32768) (32768) t_72 = true := combine_splitX2 (by decide) c_70 c_71
private def t_73 : TwoVarTree := .splitY2 t_69 t_72
private theorem c_73 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-557056) (753664) (32768) (32768) t_73 = true := combine_splitY2 (by decide) c_69 c_72
private def t_74 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,4⟩ ⟨154,40⟩ ⟨1,-3⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨-1,17⟩ ⟨172,-16⟩ ⟨2,-4⟩ 2)) (.splitX2 (.leaf ⟨1,16⟩ ⟨180,0⟩ ⟨3,-3⟩ 3) (.leaf ⟨-1,6⟩ ⟨212,60⟩ ⟨2,-3⟩ 2)))) (.splitY3 (.leaf ⟨1,5⟩ ⟨216,16⟩ ⟨1,-3⟩ 3) (.leaf ⟨-1,8⟩ ⟨218,32⟩ ⟨1,-4⟩ 5)))
private theorem c_74 : checkTwoVarTree true (344064) (868352) (16384) (16384) (-557056) (753664) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨4,9⟩ ⟨218,-18⟩ ⟨1,-4⟩ 2) (.splitX3 (.leaf ⟨-1,4⟩ ⟨154,56⟩ ⟨1,-3⟩ 3) (.leaf ⟨2,3⟩ ⟨218,12⟩ ⟨1,-3⟩ 3))) (.leaf ⟨2,5⟩ ⟨218,32⟩ ⟨1,-4⟩ 3))
private theorem c_75 : checkTwoVarTree true (376832) (868352) (16384) (16384) (-557056) (753664) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitX2 t_74 t_75
private theorem c_76 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-557056) (753664) (32768) (32768) t_76 = true := combine_splitX2 (by decide) c_74 c_75
private def t_77 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨112,-24⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨1,4⟩ ⟨214,-2⟩ ⟨2,-3⟩ 3) (.leaf ⟨1,2⟩ ⟨216,-32⟩ ⟨1,-3⟩ 2))) (.leaf ⟨1,2⟩ ⟨218,8⟩ ⟨1,-3⟩ 3)) (.splitY2 (.leaf ⟨1,3⟩ ⟨208,16⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,1⟩ ⟨144,-8⟩ ⟨0,-1⟩ 3)))
private theorem c_77 : checkTwoVarTree true (360448) (901120) (32768) (16384) (-557056) (753664) (32768) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitY2 t_76 t_77
private theorem c_78 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-557056) (753664) (32768) (32768) t_78 = true := combine_splitY2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitX2 t_73 t_78
private theorem c_79 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-557056) (753664) (32768) (32768) t_79 = true := combine_splitX2 (by decide) c_73 c_78
private def t_80 : TwoVarTree := .splitY2 t_64 t_79
private theorem c_80 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-557056) (753664) (32768) (32768) t_80 = true := combine_splitY2 (by decide) c_64 c_79
private def t_81 : TwoVarTree := .splitX3 t_57 t_80
private theorem c_81 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-589824) (753664) (65536) (32768) t_81 = true := combine_splitX3 (by decide) c_57 c_80
private def t_82 : TwoVarTree := .splitY3 t_44 t_81
private theorem c_82 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-589824) (720896) (65536) (65536) t_82 = true := combine_splitY3 (by decide) c_44 c_81

def s3_tree_253 : TwoVarTree := t_82
theorem s3_cert_253 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-589824) (720896) (65536) (65536) s3_tree_253 = true := c_82

end DualSmale
