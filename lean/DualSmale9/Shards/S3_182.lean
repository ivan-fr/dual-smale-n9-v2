import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 (.splitX2 .skip .skip) (.splitX2 (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) .skip) .skip) (.splitY3 (.splitX3 (.leaf ⟨192,-16⟩ ⟨7,-3⟩ ⟨0,0⟩ 4) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) .skip))) (.splitX3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) .skip)) (.splitY2 .skip (.splitX2 .skip .skip)))))) (.splitY2 (.splitX2 .skip .skip) (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip .skip)) .skip) .skip)))) .skip))
private theorem c_0 : checkTwoVarTree true (786432) (131072) (262144) (131072) (655360) (917504) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨73,117⟩ ⟨0,0⟩ ⟨112,2⟩ 2) .skip) .skip))) .skip) .skip))) .skip) .skip)
private theorem c_1 : checkTwoVarTree true (655360) (393216) (131072) (131072) (655360) (851968) (131072) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨200,-16⟩ ⟨0,0⟩ ⟨7,-12⟩ 4))) (.splitX2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨104,0⟩ ⟨0,0⟩ ⟨7,-12⟩ 3) (.splitY2 .skip (.leaf ⟨160,-16⟩ ⟨0,0⟩ ⟨23,-44⟩ 5)))))) (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 (.leaf ⟨200,-16⟩ ⟨0,0⟩ ⟨7,-10⟩ 4) .skip) .skip)))) .skip)
private theorem c_2 : checkTwoVarTree true (851968) (327680) (65536) (65536) (589824) (851968) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.leaf ⟨176,0⟩ ⟨11,-4⟩ ⟨0,0⟩ 3) (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨14,-5⟩ ⟨0,0⟩ 6)) (.splitY2 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.leaf ⟨6,3⟩ ⟨192,4⟩ ⟨0,0⟩ 3))))
private theorem c_3 : checkTwoVarTree true (983040) (327680) (65536) (65536) (557056) (819200) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨15,-5⟩ ⟨0,0⟩ 3) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)))
private theorem c_4 : checkTwoVarTree true (983040) (294912) (65536) (32768) (622592) (819200) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨5,-6⟩ 3)) (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) (.splitX2 (.leaf ⟨176,-8⟩ ⟨0,0⟩ ⟨15,-23⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)))))
private theorem c_5 : checkTwoVarTree true (950272) (360448) (32768) (32768) (622592) (819200) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip) (.splitX2 (.leaf ⟨12,5⟩ ⟨176,0⟩ ⟨0,0⟩ 2) .skip))
private theorem c_6 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (622592) (819200) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (983040) (360448) (65536) (32768) (622592) (819200) (32768) (32768) t_7 = true := combine_splitX2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitY2 t_4 t_7
private theorem c_8 : checkTwoVarTree true (983040) (327680) (65536) (65536) (622592) (819200) (32768) (32768) t_8 = true := combine_splitY2 (by decide) c_4 c_7
private def t_9 : TwoVarTree := .splitX3 t_3 t_8
private theorem c_9 : checkTwoVarTree true (983040) (327680) (65536) (65536) (589824) (819200) (65536) (32768) t_9 = true := combine_splitX3 (by decide) c_3 c_8
private def t_10 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨8,-13⟩ 4) (.splitX3 (.splitY2 .skip (.leaf ⟨128,-16⟩ ⟨0,0⟩ ⟨11,-25⟩ 2)) .skip)) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)))
private theorem c_10 : checkTwoVarTree true (983040) (294912) (65536) (32768) (557056) (884736) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨112,-16⟩ ⟨0,0⟩ ⟨3,-6⟩ 7) (.splitX2 (.leaf ⟨128,-12⟩ ⟨14,-7⟩ ⟨12,-24⟩ 4) (.leaf ⟨176,0⟩ ⟨26,-11⟩ ⟨0,0⟩ 3))) (.splitY2 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨3,-6⟩ 4) (.splitX2 (.leaf ⟨176,-16⟩ ⟨0,0⟩ ⟨23,-42⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨7,-11⟩ 6))))
private theorem c_11 : checkTwoVarTree true (950272) (360448) (32768) (32768) (557056) (868352) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨3,-6⟩ 6) (.splitX2 (.leaf ⟨136,-8⟩ ⟨12,-6⟩ ⟨21,-42⟩ 4) (.leaf ⟨64,-4⟩ ⟨6,-3⟩ ⟨6,-12⟩ 3))) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨11,-21⟩ 5))
private theorem c_12 : checkTwoVarTree true (950272) (360448) (32768) (32768) (557056) (901120) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitY3 t_11 t_12
private theorem c_13 : checkTwoVarTree true (950272) (360448) (32768) (32768) (557056) (884736) (32768) (32768) t_13 = true := combine_splitY3 (by decide) c_11 c_12
private def t_14 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.leaf ⟨12,5⟩ ⟨176,0⟩ ⟨0,0⟩ 2) .skip))
private theorem c_14 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (557056) (884736) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (983040) (360448) (65536) (32768) (557056) (884736) (32768) (32768) t_15 = true := combine_splitX2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitY2 t_10 t_15
private theorem c_16 : checkTwoVarTree true (983040) (327680) (65536) (65536) (557056) (884736) (32768) (32768) t_16 = true := combine_splitY2 (by decide) c_10 c_15
private def t_17 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨128,0⟩ ⟨15,-5⟩ ⟨0,0⟩ 6) .skip) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip))) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨25,-42⟩ 3) .skip) .skip) (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip) .skip) (.splitX2 (.leaf ⟨14,5⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip))))
private theorem c_17 : checkTwoVarTree true (983040) (327680) (65536) (65536) (622592) (884736) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX3 t_16 t_17
private theorem c_18 : checkTwoVarTree true (983040) (327680) (65536) (65536) (589824) (884736) (65536) (32768) t_18 = true := combine_splitX3 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitY3 t_9 t_18
private theorem c_19 : checkTwoVarTree true (983040) (327680) (65536) (65536) (589824) (851968) (65536) (65536) t_19 = true := combine_splitY3 (by decide) c_9 c_18
private def t_20 : TwoVarTree := .splitX2 t_2 t_19
private theorem c_20 : checkTwoVarTree true (917504) (327680) (131072) (65536) (589824) (851968) (65536) (65536) t_20 = true := combine_splitX2 (by decide) c_2 c_19
private def t_21 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨138,-16⟩ ⟨0,0⟩ ⟨22,-47⟩ 2) (.leaf ⟨112,175⟩ ⟨0,0⟩ ⟨96,0⟩ 7)) .skip)
private theorem c_21 : checkTwoVarTree true (819200) (425984) (32768) (32768) (557056) (819200) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨112,-4⟩ ⟨12,-7⟩ ⟨0,0⟩ 2) (.leaf ⟨134,-8⟩ ⟨0,0⟩ ⟨14,-25⟩ 4)) (.splitX3 (.splitY2 (.leaf ⟨138,-16⟩ ⟨0,0⟩ ⟨22,-45⟩ 3) (.splitX2 (.leaf ⟨76,-4⟩ ⟨36,-23⟩ ⟨5,-10⟩ 3) (.leaf ⟨78,-4⟩ ⟨36,-21⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitX2 .skip (.leaf ⟨64,-4⟩ ⟨0,0⟩ ⟨12,-21⟩ 3)) (.splitX2 (.splitY3 (.leaf ⟨144,-16⟩ ⟨0,0⟩ ⟨39,-70⟩ 2) .skip) (.leaf ⟨115,56⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))))
private theorem c_22 : checkTwoVarTree true (884736) (425984) (32768) (32768) (557056) (819200) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (851968) (425984) (65536) (32768) (557056) (819200) (32768) (32768) t_23 = true := combine_splitX2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨80,-6⟩ ⟨0,0⟩ ⟨19,-38⟩ 2) (.leaf ⟨45,77⟩ ⟨0,0⟩ ⟨64,0⟩ 3)) (.splitY3 (.leaf ⟨97,141⟩ ⟨0,0⟩ ⟨112,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨59,-105⟩ 4)))
private theorem c_24 : checkTwoVarTree true (819200) (491520) (32768) (32768) (557056) (802816) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨67,149⟩ ⟨13,9⟩ ⟨112,16⟩ 3) .skip)) (.splitX2 (.splitY3 (.leaf ⟨136,-24⟩ ⟨12,-10⟩ ⟨56,-131⟩ 4) .skip) (.splitY3 (.leaf ⟨71,112⟩ ⟨0,0⟩ ⟨128,0⟩ 7) (.leaf ⟨64,-16⟩ ⟨11,-10⟩ ⟨19,-61⟩ 8)))) (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨68,103⟩ ⟨0,0⟩ ⟨128,0⟩ 3))) .skip))
private theorem c_25 : checkTwoVarTree true (819200) (491520) (32768) (32768) (557056) (835584) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (819200) (491520) (32768) (32768) (557056) (819200) (32768) (32768) t_26 = true := combine_splitY3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨72,-6⟩ ⟨35,-23⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨128,-8⟩ ⟨13,-8⟩ ⟨39,-71⟩ 4) (.splitY3 (.leaf ⟨95,137⟩ ⟨0,0⟩ ⟨112,0⟩ 2) (.splitX3 (.leaf ⟨154,-16⟩ ⟨0,0⟩ ⟨57,-107⟩ 2) .skip)))) (.splitY3 (.leaf ⟨84,51⟩ ⟨64,2⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨56,39⟩ ⟨64,4⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨162,-16⟩ ⟨0,0⟩ ⟨60,-107⟩ 2) (.leaf ⟨79,44⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))))
private theorem c_27 : checkTwoVarTree true (868352) (475136) (16384) (16384) (557056) (819200) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.leaf ⟨113,60⟩ ⟨128,0⟩ ⟨0,0⟩ 6)
private theorem c_28 : checkTwoVarTree true (901120) (475136) (16384) (16384) (557056) (819200) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX2 t_27 t_28
private theorem c_29 : checkTwoVarTree true (884736) (475136) (32768) (16384) (557056) (819200) (32768) (32768) t_29 = true := combine_splitX2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨152,-18⟩ ⟨86,-69⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨136,-16⟩ ⟨111,-85⟩ ⟨0,0⟩ 2) (.leaf ⟨79,46⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨136,81⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨95,67⟩ ⟨128,8⟩ ⟨0,0⟩ 2) (.leaf ⟨79,47⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨128,-20⟩ ⟨59,-47⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨101,-79⟩ ⟨0,0⟩ 6)))
private theorem c_30 : checkTwoVarTree true (884736) (507904) (32768) (16384) (557056) (819200) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitY2 t_29 t_30
private theorem c_31 : checkTwoVarTree true (884736) (491520) (32768) (32768) (557056) (819200) (32768) (32768) t_31 = true := combine_splitY2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := .splitX2 t_26 t_31
private theorem c_32 : checkTwoVarTree true (851968) (491520) (65536) (32768) (557056) (819200) (32768) (32768) t_32 = true := combine_splitX2 (by decide) c_26 c_31
private def t_33 : TwoVarTree := .splitY2 t_23 t_32
private theorem c_33 : checkTwoVarTree true (851968) (458752) (65536) (65536) (557056) (819200) (32768) (32768) t_33 = true := combine_splitY2 (by decide) c_23 c_32
private def t_34 : TwoVarTree := .skip
private theorem c_34 : checkTwoVarTree true (819200) (425984) (32768) (32768) (622592) (819200) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨116,-8⟩ ⟨0,0⟩ ⟨15,-24⟩ 4) (.splitX2 (.leaf ⟨88,-8⟩ ⟨0,0⟩ ⟨21,-34⟩ 3) (.leaf ⟨156,-8⟩ ⟨0,0⟩ ⟨27,-41⟩ 3))) (.splitY2 (.splitX2 .skip (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨7,-10⟩ 2)) (.splitX2 .skip (.splitY3 (.leaf ⟨176,-8⟩ ⟨0,0⟩ ⟨29,-39⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨37,-66⟩ 2)))))
private theorem c_35 : checkTwoVarTree true (884736) (425984) (32768) (32768) (622592) (802816) (32768) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨42,-67⟩ 4)) (.splitX2 .skip (.splitY3 (.leaf ⟨80,-12⟩ ⟨0,0⟩ ⟨17,-34⟩ 5) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨16,-33⟩ 5)))) .skip)
private theorem c_36 : checkTwoVarTree true (884736) (425984) (32768) (32768) (622592) (835584) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitY3 t_35 t_36
private theorem c_37 : checkTwoVarTree true (884736) (425984) (32768) (32768) (622592) (819200) (32768) (32768) t_37 = true := combine_splitY3 (by decide) c_35 c_36
private def t_38 : TwoVarTree := .splitX2 t_34 t_37
private theorem c_38 : checkTwoVarTree true (851968) (425984) (65536) (32768) (622592) (819200) (32768) (32768) t_38 = true := combine_splitX2 (by decide) c_34 c_37
private def t_39 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨32,-51⟩ 3) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨144,-16⟩ ⟨0,0⟩ ⟨69,-117⟩ 3)))) .skip)
private theorem c_39 : checkTwoVarTree true (819200) (491520) (32768) (32768) (622592) (802816) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨168,-16⟩ ⟨0,0⟩ ⟨41,-68⟩ 2) (.leaf ⟨72,139⟩ ⟨0,0⟩ ⟨96,14⟩ 3)) (.leaf ⟨173,92⟩ ⟨96,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨111,65⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨16,9⟩ ⟨12,0⟩ ⟨0,0⟩ 3)))
private theorem c_40 : checkTwoVarTree true (884736) (491520) (32768) (32768) (606208) (802816) (16384) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨19,-33⟩ 3) (.splitX2 (.leaf ⟨20,25⟩ ⟨0,0⟩ ⟨32,0⟩ 2) (.leaf ⟨116,-16⟩ ⟨58,-43⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX2 .skip (.leaf ⟨65,110⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitX2 (.leaf ⟨74,105⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨112,63⟩ ⟨128,0⟩ ⟨0,0⟩ 2))))
private theorem c_41 : checkTwoVarTree true (884736) (491520) (32768) (32768) (638976) (802816) (16384) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX3 t_40 t_41
private theorem c_42 : checkTwoVarTree true (884736) (491520) (32768) (32768) (622592) (802816) (32768) (16384) t_42 = true := combine_splitX3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitX2 t_39 t_42
private theorem c_43 : checkTwoVarTree true (851968) (491520) (65536) (32768) (622592) (802816) (32768) (16384) t_43 = true := combine_splitX2 (by decide) c_39 c_42
private def t_44 : TwoVarTree := .skip
private theorem c_44 : checkTwoVarTree true (819200) (491520) (32768) (32768) (622592) (835584) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨67,109⟩ ⟨0,0⟩ ⟨128,0⟩ 3) .skip) (.splitY3 (.leaf ⟨113,60⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨33,55⟩ ⟨0,0⟩ ⟨64,0⟩ 5))) (.splitY3 (.splitX2 (.splitX3 (.leaf ⟨124,-16⟩ ⟨0,0⟩ ⟨51,-99⟩ 2) (.leaf ⟨80,-16⟩ ⟨0,0⟩ ⟨33,-71⟩ 2)) (.leaf ⟨152,-8⟩ ⟨119,-76⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitX3 (.leaf ⟨55,82⟩ ⟨0,0⟩ ⟨108,0⟩ 2) .skip) (.leaf ⟨41,23⟩ ⟨64,0⟩ ⟨0,0⟩ 2))))
private theorem c_45 : checkTwoVarTree true (884736) (491520) (32768) (32768) (606208) (835584) (16384) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨71,106⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.leaf ⟨69,102⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨112,-16⟩ ⟨0,0⟩ ⟨64,-119⟩ 2) .skip))))
private theorem c_46 : checkTwoVarTree true (884736) (491520) (32768) (32768) (638976) (835584) (16384) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX3 t_45 t_46
private theorem c_47 : checkTwoVarTree true (884736) (491520) (32768) (32768) (622592) (835584) (32768) (16384) t_47 = true := combine_splitX3 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .splitX2 t_44 t_47
private theorem c_48 : checkTwoVarTree true (851968) (491520) (65536) (32768) (622592) (835584) (32768) (16384) t_48 = true := combine_splitX2 (by decide) c_44 c_47
private def t_49 : TwoVarTree := .splitY3 t_43 t_48
private theorem c_49 : checkTwoVarTree true (851968) (491520) (65536) (32768) (622592) (819200) (32768) (32768) t_49 = true := combine_splitY3 (by decide) c_43 c_48
private def t_50 : TwoVarTree := .splitY2 t_38 t_49
private theorem c_50 : checkTwoVarTree true (851968) (458752) (65536) (65536) (622592) (819200) (32768) (32768) t_50 = true := combine_splitY2 (by decide) c_38 c_49
private def t_51 : TwoVarTree := .splitX3 t_33 t_50
private theorem c_51 : checkTwoVarTree true (851968) (458752) (65536) (65536) (589824) (819200) (65536) (32768) t_51 = true := combine_splitX3 (by decide) c_33 c_50
private def t_52 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨56,-4⟩ ⟨0,0⟩ ⟨11,-22⟩ 4) .skip) (.splitX2 .skip (.leaf ⟨144,-8⟩ ⟨105,-60⟩ ⟨0,0⟩ 3)))) (.splitX2 .skip (.splitY3 (.leaf ⟨156,-8⟩ ⟨109,-62⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨128,-16⟩ ⟨20,-16⟩ ⟨24,-71⟩ 4) (.leaf ⟨191,96⟩ ⟨54,0⟩ ⟨106,-69⟩ 3))))) (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 (.leaf ⟨128,-24⟩ ⟨11,-8⟩ ⟨28,-69⟩ 2) .skip) .skip)))) .skip))
private theorem c_52 : checkTwoVarTree true (851968) (425984) (65536) (32768) (557056) (884736) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 .skip (.leaf ⟨114,-24⟩ ⟨24,-22⟩ ⟨43,-123⟩ 4)) .skip) .skip))) .skip) .skip)
private theorem c_53 : checkTwoVarTree true (819200) (491520) (32768) (32768) (557056) (884736) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨147,83⟩ ⟨72,0⟩ ⟨95,-53⟩ 6) .skip) (.splitY2 (.leaf ⟨82,43⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨41,22⟩ ⟨64,0⟩ ⟨0,0⟩ 4))) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨30,64⟩ ⟨13,9⟩ ⟨64,4⟩ 4) (.leaf ⟨79,46⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.leaf ⟨42,24⟩ ⟨43,0⟩ ⟨48,-26⟩ 5) (.leaf ⟨144,-20⟩ ⟨48,-43⟩ ⟨59,-137⟩ 5))) (.leaf ⟨49,28⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_54 : checkTwoVarTree true (884736) (491520) (32768) (32768) (540672) (868352) (16384) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨82,43⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨64,-8⟩ ⟨10,-7⟩ ⟨24,-49⟩ 5) (.leaf ⟨37,55⟩ ⟨0,0⟩ ⟨64,0⟩ 5)))) (.splitY3 (.splitX2 (.splitX3 (.leaf ⟨128,-16⟩ ⟨25,-20⟩ ⟨55,-119⟩ 3) (.leaf ⟨23,49⟩ ⟨0,0⟩ ⟨64,0⟩ 4)) (.leaf ⟨41,23⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.splitX2 .skip (.leaf ⟨95,53⟩ ⟨44,0⟩ ⟨84,-44⟩ 4))))
private theorem c_55 : checkTwoVarTree true (884736) (491520) (32768) (32768) (573440) (868352) (16384) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitX3 t_54 t_55
private theorem c_56 : checkTwoVarTree true (884736) (491520) (32768) (32768) (557056) (868352) (32768) (16384) t_56 = true := combine_splitX3 (by decide) c_54 c_55
private def t_57 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨138,43⟩ ⟨70,-12⟩ ⟨75,-65⟩ 4) .skip) (.leaf ⟨49,27⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨79,48⟩ ⟨68,0⟩ ⟨81,-43⟩ 6) .skip) .skip) (.leaf ⟨49,28⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 (.leaf ⟨95,54⟩ ⟨54,0⟩ ⟨83,-44⟩ 2) .skip) .skip))))
private theorem c_57 : checkTwoVarTree true (884736) (491520) (32768) (32768) (557056) (901120) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitY3 t_56 t_57
private theorem c_58 : checkTwoVarTree true (884736) (491520) (32768) (32768) (557056) (884736) (32768) (32768) t_58 = true := combine_splitY3 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitX2 t_53 t_58
private theorem c_59 : checkTwoVarTree true (851968) (491520) (65536) (32768) (557056) (884736) (32768) (32768) t_59 = true := combine_splitX2 (by decide) c_53 c_58
private def t_60 : TwoVarTree := .splitY2 t_52 t_59
private theorem c_60 : checkTwoVarTree true (851968) (458752) (65536) (65536) (557056) (884736) (32768) (32768) t_60 = true := combine_splitY2 (by decide) c_52 c_59
private def t_61 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨55,-116⟩ 4) (.splitX2 .skip (.leaf ⟨112,-16⟩ ⟨0,0⟩ ⟨60,-113⟩ 3))) .skip) .skip))) .skip)
private theorem c_61 : checkTwoVarTree true (851968) (458752) (65536) (65536) (622592) (884736) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitX3 t_60 t_61
private theorem c_62 : checkTwoVarTree true (851968) (458752) (65536) (65536) (589824) (884736) (65536) (32768) t_62 = true := combine_splitX3 (by decide) c_60 c_61
private def t_63 : TwoVarTree := .splitY3 t_51 t_62
private theorem c_63 : checkTwoVarTree true (851968) (458752) (65536) (65536) (589824) (851968) (65536) (65536) t_63 = true := combine_splitY3 (by decide) c_51 c_62
private def t_64 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨117,51⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨7,3⟩ ⟨64,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨116,55⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨7,3⟩ ⟨112,0⟩ ⟨0,0⟩ 2)))
private theorem c_64 : checkTwoVarTree true (950272) (425984) (32768) (32768) (557056) (819200) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitY3 (.splitX2 (.splitX3 (.leaf ⟨40,0⟩ ⟨2,-1⟩ ⟨0,0⟩ 2) (.leaf ⟨64,0⟩ ⟨13,-6⟩ ⟨0,0⟩ 3)) (.leaf ⟨64,0⟩ ⟨59,-25⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨27,-41⟩ 2) (.leaf ⟨7,3⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨176,-4⟩ ⟨24,-11⟩ ⟨65,-87⟩ 2) (.splitX2 .skip (.splitX3 (.leaf ⟨7,3⟩ ⟨64,0⟩ ⟨0,0⟩ 2) .skip)))))
private theorem c_65 : checkTwoVarTree true (950272) (409600) (32768) (16384) (622592) (819200) (32768) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨116,55⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨67,-40⟩ ⟨0,0⟩ 4)) (.leaf ⟨7,3⟩ ⟨112,0⟩ ⟨0,0⟩ 4))
private theorem c_66 : checkTwoVarTree true (950272) (442368) (32768) (16384) (622592) (819200) (32768) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY2 t_65 t_66
private theorem c_67 : checkTwoVarTree true (950272) (425984) (32768) (32768) (622592) (819200) (32768) (32768) t_67 = true := combine_splitY2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .splitX3 t_64 t_67
private theorem c_68 : checkTwoVarTree true (950272) (425984) (32768) (32768) (589824) (819200) (65536) (32768) t_68 = true := combine_splitX3 (by decide) c_64 c_67
private def t_69 : TwoVarTree := (.splitY3 (.splitX2 (.leaf ⟨117,51⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨7,3⟩ ⟨64,0⟩ ⟨0,0⟩ 6)) (.splitX3 (.splitX2 (.leaf ⟨192,-40⟩ ⟨61,-45⟩ ⟨29,-89⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨26,-19⟩ 4)) (.leaf ⟨100,43⟩ ⟨38,0⟩ ⟨46,-31⟩ 3)))
private theorem c_69 : checkTwoVarTree true (950272) (409600) (32768) (16384) (557056) (884736) (32768) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨116,55⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitY2 (.leaf ⟨58,27⟩ ⟨16,0⟩ ⟨26,-18⟩ 5) (.leaf ⟨98,47⟩ ⟨44,0⟩ ⟨47,-31⟩ 3)) (.splitY3 (.leaf ⟨116,55⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip))) (.leaf ⟨7,3⟩ ⟨112,0⟩ ⟨0,0⟩ 3))
private theorem c_70 : checkTwoVarTree true (950272) (442368) (32768) (16384) (557056) (884736) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitY2 t_69 t_70
private theorem c_71 : checkTwoVarTree true (950272) (425984) (32768) (32768) (557056) (884736) (32768) (32768) t_71 = true := combine_splitY2 (by decide) c_69 c_70
private def t_72 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨33,-68⟩ 3) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨9,-17⟩ 5)) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨144,-20⟩ ⟨0,0⟩ ⟨33,-66⟩ 2) (.leaf ⟨35,47⟩ ⟨0,0⟩ ⟨64,0⟩ 5)) .skip) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨13,-8⟩ 2))) .skip) .skip)
private theorem c_72 : checkTwoVarTree true (950272) (425984) (32768) (32768) (622592) (884736) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitX3 t_71 t_72
private theorem c_73 : checkTwoVarTree true (950272) (425984) (32768) (32768) (589824) (884736) (65536) (32768) t_73 = true := combine_splitX3 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitY3 t_68 t_73
private theorem c_74 : checkTwoVarTree true (950272) (425984) (32768) (32768) (589824) (851968) (65536) (65536) t_74 = true := combine_splitY3 (by decide) c_68 c_73
private def t_75 : TwoVarTree := .skip
private theorem c_75 : checkTwoVarTree true (1015808) (425984) (32768) (32768) (589824) (851968) (65536) (65536) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitX2 t_74 t_75
private theorem c_76 : checkTwoVarTree true (983040) (425984) (65536) (32768) (589824) (851968) (65536) (65536) t_76 = true := combine_splitX2 (by decide) c_74 c_75
private def t_77 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨57,29⟩ ⟨64,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨57,29⟩ ⟨64,0⟩ ⟨0,0⟩ 3) .skip)) (.splitX3 (.splitX2 (.leaf ⟨85,43⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip) (.splitY3 (.splitX3 (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨57,29⟩ ⟨64,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨114,-59⟩ 3)) .skip) .skip) .skip) .skip)))
private theorem c_77 : checkTwoVarTree true (950272) (475136) (32768) (16384) (589824) (851968) (65536) (65536) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨13,7⟩ ⟨176,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.splitY2 (.leaf ⟨14,7⟩ ⟨144,0⟩ ⟨0,0⟩ 3) .skip) .skip)) (.splitX3 (.splitX2 (.leaf ⟨13,7⟩ ⟨160,0⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-7⟩ 2) .skip) .skip) .skip)))
private theorem c_78 : checkTwoVarTree true (950272) (507904) (32768) (16384) (589824) (851968) (65536) (65536) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitY2 t_77 t_78
private theorem c_79 : checkTwoVarTree true (950272) (491520) (32768) (32768) (589824) (851968) (65536) (65536) t_79 = true := combine_splitY2 (by decide) c_77 c_78
private def t_80 : TwoVarTree := .skip
private theorem c_80 : checkTwoVarTree true (1015808) (491520) (32768) (32768) (589824) (851968) (65536) (65536) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitX2 t_79 t_80
private theorem c_81 : checkTwoVarTree true (983040) (491520) (65536) (32768) (589824) (851968) (65536) (65536) t_81 = true := combine_splitX2 (by decide) c_79 c_80
private def t_82 : TwoVarTree := .splitY2 t_76 t_81
private theorem c_82 : checkTwoVarTree true (983040) (458752) (65536) (65536) (589824) (851968) (65536) (65536) t_82 = true := combine_splitY2 (by decide) c_76 c_81
private def t_83 : TwoVarTree := .splitX2 t_63 t_82
private theorem c_83 : checkTwoVarTree true (917504) (458752) (131072) (65536) (589824) (851968) (65536) (65536) t_83 = true := combine_splitX2 (by decide) c_63 c_82
private def t_84 : TwoVarTree := .splitY2 t_20 t_83
private theorem c_84 : checkTwoVarTree true (917504) (393216) (131072) (131072) (589824) (851968) (65536) (65536) t_84 = true := combine_splitY2 (by decide) c_20 c_83
private def t_85 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip))) (.splitX2 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨5,-6⟩ 2) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨85,-96⟩ 3) .skip)) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨111,-63⟩ 3) .skip)) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨13,-7⟩ 4) .skip)))) .skip) .skip))
private theorem c_85 : checkTwoVarTree true (917504) (327680) (131072) (65536) (720896) (819200) (65536) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨70,107⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) .skip) .skip)) (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨83,98⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨30,-45⟩ 4)) (.leaf ⟨112,-16⟩ ⟨0,0⟩ ⟨69,-108⟩ 4)) (.splitY3 (.splitY2 .skip (.leafQ3 4)) .skip)))) .skip) .skip)
private theorem c_86 : checkTwoVarTree true (851968) (458752) (65536) (65536) (720896) (819200) (65536) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨80,0⟩ ⟨0,0⟩ ⟨4,-5⟩ 3) (.leaf ⟨104,-16⟩ ⟨0,0⟩ ⟨65,-109⟩ 3)) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨7,3⟩ ⟨64,0⟩ ⟨0,0⟩ 2))) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨72,-8⟩ ⟨0,0⟩ ⟨7,-11⟩ 4) (.leaf ⟨144,-16⟩ ⟨0,0⟩ ⟨15,-21⟩ 4)) (.leaf ⟨96,-16⟩ ⟨0,0⟩ ⟨71,-122⟩ 2)) (.leaf ⟨7,3⟩ ⟨112,0⟩ ⟨0,0⟩ 2)))
private theorem c_87 : checkTwoVarTree true (950272) (425984) (32768) (32768) (671744) (802816) (16384) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨115,-56⟩ 2) .skip)) (.splitX2 (.leaf ⟨10,11⟩ ⟨0,0⟩ ⟨160,0⟩ 5) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 2))) .skip)
private theorem c_88 : checkTwoVarTree true (950272) (425984) (32768) (32768) (704512) (802816) (16384) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitX3 t_87 t_88
private theorem c_89 : checkTwoVarTree true (950272) (425984) (32768) (32768) (688128) (802816) (32768) (16384) t_89 = true := combine_splitX3 (by decide) c_87 c_88
private def t_90 : TwoVarTree := .skip
private theorem c_90 : checkTwoVarTree true (1015808) (425984) (32768) (32768) (688128) (802816) (32768) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitX2 t_89 t_90
private theorem c_91 : checkTwoVarTree true (983040) (425984) (65536) (32768) (688128) (802816) (32768) (16384) t_91 = true := combine_splitX2 (by decide) c_89 c_90
private def t_92 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨57,29⟩ ⟨64,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨13,7⟩ ⟨160,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨64,0⟩ ⟨40,-19⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨7,3⟩ ⟨112,0⟩ 4)) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨7,-3⟩ 2) .skip))) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.splitX2 (.leafQ3 3) .skip)) .skip)) .skip)
private theorem c_92 : checkTwoVarTree true (983040) (491520) (65536) (32768) (688128) (802816) (32768) (16384) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitY2 t_91 t_92
private theorem c_93 : checkTwoVarTree true (983040) (458752) (65536) (65536) (688128) (802816) (32768) (16384) t_93 = true := combine_splitY2 (by decide) c_91 c_92
private def t_94 : TwoVarTree := .skip
private theorem c_94 : checkTwoVarTree true (983040) (458752) (65536) (65536) (688128) (835584) (32768) (16384) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitY3 t_93 t_94
private theorem c_95 : checkTwoVarTree true (983040) (458752) (65536) (65536) (688128) (819200) (32768) (32768) t_95 = true := combine_splitY3 (by decide) c_93 c_94
private def t_96 : TwoVarTree := .skip
private theorem c_96 : checkTwoVarTree true (983040) (458752) (65536) (65536) (753664) (819200) (32768) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitX3 t_95 t_96
private theorem c_97 : checkTwoVarTree true (983040) (458752) (65536) (65536) (720896) (819200) (65536) (32768) t_97 = true := combine_splitX3 (by decide) c_95 c_96
private def t_98 : TwoVarTree := .splitX2 t_86 t_97
private theorem c_98 : checkTwoVarTree true (917504) (458752) (131072) (65536) (720896) (819200) (65536) (32768) t_98 = true := combine_splitX2 (by decide) c_86 c_97
private def t_99 : TwoVarTree := .splitY2 t_85 t_98
private theorem c_99 : checkTwoVarTree true (917504) (393216) (131072) (131072) (720896) (819200) (65536) (32768) t_99 = true := combine_splitY2 (by decide) c_85 c_98
private def t_100 : TwoVarTree := .skip
private theorem c_100 : checkTwoVarTree true (917504) (393216) (131072) (131072) (720896) (884736) (65536) (32768) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitY3 t_99 t_100
private theorem c_101 : checkTwoVarTree true (917504) (393216) (131072) (131072) (720896) (851968) (65536) (65536) t_101 = true := combine_splitY3 (by decide) c_99 c_100
private def t_102 : TwoVarTree := .splitX3 t_84 t_101
private theorem c_102 : checkTwoVarTree true (917504) (393216) (131072) (131072) (655360) (851968) (131072) (65536) t_102 = true := combine_splitX3 (by decide) c_84 c_101
private def t_103 : TwoVarTree := .splitX2 t_1 t_102
private theorem c_103 : checkTwoVarTree true (786432) (393216) (262144) (131072) (655360) (851968) (131072) (65536) t_103 = true := combine_splitX2 (by decide) c_1 c_102
private def t_104 : TwoVarTree := .skip
private theorem c_104 : checkTwoVarTree true (786432) (393216) (262144) (131072) (655360) (983040) (131072) (65536) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitY3 t_103 t_104
private theorem c_105 : checkTwoVarTree true (786432) (393216) (262144) (131072) (655360) (917504) (131072) (131072) t_105 = true := combine_splitY3 (by decide) c_103 c_104
private def t_106 : TwoVarTree := .splitY2 t_0 t_105
private theorem c_106 : checkTwoVarTree true (786432) (262144) (262144) (262144) (655360) (917504) (131072) (131072) t_106 = true := combine_splitY2 (by decide) c_0 c_105
private def t_107 : TwoVarTree := .skip
private theorem c_107 : checkTwoVarTree true (786432) (262144) (262144) (262144) (917504) (917504) (131072) (131072) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := .splitX3 t_106 t_107
private theorem c_108 : checkTwoVarTree true (786432) (262144) (262144) (262144) (786432) (917504) (262144) (131072) t_108 = true := combine_splitX3 (by decide) c_106 c_107

def s3_tree_182 : TwoVarTree := t_108
theorem s3_cert_182 : checkTwoVarTree true (786432) (262144) (262144) (262144) (786432) (917504) (262144) (131072) s3_tree_182 = true := c_108

end DualSmale
