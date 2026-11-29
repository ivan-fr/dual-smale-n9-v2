import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨16,0⟩ ⟨-1,-16⟩ ⟨0,0⟩ 2))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨5,41⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,12⟩ ⟨86,-4⟩ ⟨0,0⟩ 6)) (.leaf ⟨64,0⟩ ⟨-5,-64⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨128,0⟩ ⟨-13,-127⟩ ⟨0,0⟩ 2) (.leaf ⟨38,0⟩ ⟨21,-204⟩ ⟨0,0⟩ 3))))
private theorem c_0 : checkTwoVarTree true (294912) (819200) (32768) (32768) (-196608) (819200) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨7,39⟩ ⟨128,-16⟩ ⟨0,0⟩ 4) (.leaf ⟨7,40⟩ ⟨152,-8⟩ ⟨0,0⟩ 3))) (.leaf ⟨7,41⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨64,0⟩ ⟨3,-64⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_1 : checkTwoVarTree true (360448) (802816) (32768) (16384) (-196608) (819200) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨32,0⟩ ⟨-1,-32⟩ ⟨0,0⟩ 3) (.leaf ⟨1,3⟩ ⟨32,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨128,0⟩ ⟨3,-128⟩ ⟨0,0⟩ 4))
private theorem c_2 : checkTwoVarTree true (360448) (835584) (32768) (16384) (-196608) (819200) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-196608) (819200) (65536) (32768) t_3 = true := combine_splitY2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitX2 t_0 t_3
private theorem c_4 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-196608) (819200) (65536) (32768) t_4 = true := combine_splitX2 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨2,39⟩ ⟨146,-16⟩ ⟨0,0⟩ 8))) (.splitX2 (.splitY2 .skip (.leaf ⟨-8,39⟩ ⟨148,20⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,39⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))))
private theorem c_5 : checkTwoVarTree true (294912) (802816) (32768) (16384) (-229376) (868352) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-11,40⟩ ⟨170,32⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨3,40⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨3,38⟩ ⟨160,-32⟩ ⟨0,0⟩ 5))) (.splitX3 (.splitX2 (.leaf ⟨1,23⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨3,23⟩ ⟨136,-8⟩ ⟨0,0⟩ 4)) (.leaf ⟨2,23⟩ ⟨128,0⟩ ⟨0,0⟩ 6)))
private theorem c_6 : checkTwoVarTree true (278528) (835584) (16384) (16384) (-229376) (868352) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨-9,39⟩ ⟨154,24⟩ ⟨0,0⟩ 4) (.leaf ⟨2,11⟩ ⟨54,-6⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨1,20⟩ ⟨92,0⟩ ⟨0,0⟩ 3) (.leaf ⟨5,23⟩ ⟨126,-16⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨4,23⟩ ⟨124,-4⟩ ⟨0,0⟩ 4) (.leaf ⟨5,23⟩ ⟨142,-6⟩ ⟨0,0⟩ 4))) (.splitX3 (.leaf ⟨4,23⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.leaf ⟨2,11⟩ ⟨92,-4⟩ ⟨0,0⟩ 5)))
private theorem c_7 : checkTwoVarTree true (311296) (835584) (16384) (16384) (-229376) (868352) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (294912) (835584) (32768) (16384) (-229376) (868352) (32768) (16384) t_8 = true := combine_splitX2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .splitY2 t_5 t_8
private theorem c_9 : checkTwoVarTree true (294912) (819200) (32768) (32768) (-229376) (868352) (32768) (16384) t_9 = true := combine_splitY2 (by decide) c_5 c_8
private def t_10 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨2,11⟩ ⟨84,-8⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 .skip (.leaf ⟨-7,22⟩ ⟨148,52⟩ ⟨0,0⟩ 4)))))))
private theorem c_10 : checkTwoVarTree true (294912) (819200) (32768) (32768) (-229376) (901120) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (294912) (819200) (32768) (32768) (-229376) (884736) (32768) (32768) t_11 = true := combine_splitY3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨4,19⟩ ⟨66,-16⟩ ⟨0,0⟩ 3)))) (.splitX3 (.splitX2 (.leaf ⟨5,39⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.leaf ⟨7,39⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨5,40⟩ ⟨164,-32⟩ ⟨0,0⟩ 6) (.leaf ⟨2,11⟩ ⟨78,0⟩ ⟨1,-4⟩ 7))))
private theorem c_12 : checkTwoVarTree true (344064) (802816) (16384) (16384) (-229376) (868352) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨3,6⟩ ⟨68,-18⟩ ⟨-1,-2⟩ 6)) (.leaf ⟨4,39⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨5,19⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨7,38⟩ ⟨164,-16⟩ ⟨0,0⟩ 4))) (.splitX3 (.splitX2 (.leaf ⟨5,22⟩ ⟨168,-16⟩ ⟨1,-6⟩ 4) (.leaf ⟨0,0⟩ ⟨68,-8⟩ ⟨-1,-2⟩ 4)) (.splitX2 (.leaf ⟨5,22⟩ ⟨120,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨2,6⟩ ⟨88,0⟩ ⟨0,-3⟩ 3))))
private theorem c_13 : checkTwoVarTree true (376832) (802816) (16384) (16384) (-229376) (868352) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (360448) (802816) (32768) (16384) (-229376) (868352) (32768) (16384) t_14 = true := combine_splitX2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨3,11⟩ ⟨68,-8⟩ ⟨0,0⟩ 3) .skip))))))
private theorem c_15 : checkTwoVarTree true (360448) (802816) (32768) (16384) (-229376) (901120) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY3 t_14 t_15
private theorem c_16 : checkTwoVarTree true (360448) (802816) (32768) (16384) (-229376) (884736) (32768) (32768) t_16 = true := combine_splitY3 (by decide) c_14 c_15
private def t_17 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨3,12⟩ ⟨144,-16⟩ ⟨-1,-5⟩ 5) (.leaf ⟨4,23⟩ ⟨140,-6⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,23⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨4,23⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))))
private theorem c_17 : checkTwoVarTree true (344064) (827392) (16384) (8192) (-229376) (884736) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitX3 (.leaf ⟨3,11⟩ ⟨108,0⟩ ⟨0,0⟩ 6) (.leaf ⟨1,4⟩ ⟨48,0⟩ ⟨0,0⟩ 3))
private theorem c_18 : checkTwoVarTree true (344064) (843776) (16384) (8192) (-229376) (868352) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨2,23⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨0,2⟩ ⟨124,4⟩ ⟨-1,-5⟩ 3) .skip) (.leaf ⟨2,11⟩ ⟨124,0⟩ ⟨2,-6⟩ 4))) (.splitX2 (.splitY2 (.leaf ⟨2,23⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,17⟩ ⟨190,8⟩ ⟨1,-7⟩ 3)) (.splitY2 (.leaf ⟨4,23⟩ ⟨160,-20⟩ ⟨0,0⟩ 3) (.leaf ⟨2,11⟩ ⟨134,2⟩ ⟨2,-7⟩ 3))))
private theorem c_19 : checkTwoVarTree true (344064) (843776) (16384) (8192) (-229376) (901120) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY3 t_18 t_19
private theorem c_20 : checkTwoVarTree true (344064) (843776) (16384) (8192) (-229376) (884736) (32768) (32768) t_20 = true := combine_splitY3 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitY2 t_17 t_20
private theorem c_21 : checkTwoVarTree true (344064) (835584) (16384) (16384) (-229376) (884736) (32768) (32768) t_21 = true := combine_splitY2 (by decide) c_17 c_20
private def t_22 : TwoVarTree := (.splitX3 (.leaf ⟨5,23⟩ ⟨164,-14⟩ ⟨0,0⟩ 5) (.leaf ⟨5,16⟩ ⟨176,-36⟩ ⟨0,-3⟩ 3))
private theorem c_22 : checkTwoVarTree true (376832) (827392) (16384) (8192) (-229376) (868352) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨132,-16⟩ ⟨-2,-5⟩ 2) .skip)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨152,-16⟩ ⟨-2,-5⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨150,0⟩ ⟨-2,-5⟩ 3))) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨5,23⟩ ⟨144,-24⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨5,23⟩ ⟨144,-24⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨3,11⟩ ⟨76,0⟩ ⟨0,0⟩ 5) (.leaf ⟨3,11⟩ ⟨160,0⟩ ⟨1,-7⟩ 3))))
private theorem c_23 : checkTwoVarTree true (376832) (827392) (16384) (8192) (-229376) (901120) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY3 t_22 t_23
private theorem c_24 : checkTwoVarTree true (376832) (827392) (16384) (8192) (-229376) (884736) (32768) (32768) t_24 = true := combine_splitY3 (by decide) c_22 c_23
private def t_25 : TwoVarTree := (.splitY3 (.leaf ⟨3,12⟩ ⟨160,-8⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨2,11⟩ ⟨154,0⟩ ⟨1,-6⟩ 6) (.leaf ⟨0,0⟩ ⟨158,-16⟩ ⟨-2,-5⟩ 3)) (.splitX2 (.leaf ⟨2,11⟩ ⟨132,-16⟩ ⟨1,-7⟩ 4) (.leaf ⟨0,2⟩ ⟨166,52⟩ ⟨1,-7⟩ 3))))
private theorem c_25 : checkTwoVarTree true (376832) (843776) (16384) (8192) (-229376) (884736) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY2 t_24 t_25
private theorem c_26 : checkTwoVarTree true (376832) (835584) (16384) (16384) (-229376) (884736) (32768) (32768) t_26 = true := combine_splitY2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitX2 t_21 t_26
private theorem c_27 : checkTwoVarTree true (360448) (835584) (32768) (16384) (-229376) (884736) (32768) (32768) t_27 = true := combine_splitX2 (by decide) c_21 c_26
private def t_28 : TwoVarTree := .splitY2 t_16 t_27
private theorem c_28 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-229376) (884736) (32768) (32768) t_28 = true := combine_splitY2 (by decide) c_16 c_27
private def t_29 : TwoVarTree := .splitX2 t_11 t_28
private theorem c_29 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-229376) (884736) (32768) (32768) t_29 = true := combine_splitX2 (by decide) c_11 c_28
private def t_30 : TwoVarTree := (.splitY3 (.splitX2 .skip (.splitY2 .skip (.splitX3 (.splitX2 (.leaf ⟨-8,39⟩ ⟨156,24⟩ ⟨0,0⟩ 6) (.leaf ⟨2,12⟩ ⟨55,-8⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨5,22⟩ ⟨104,-20⟩ ⟨0,0⟩ 4) (.leaf ⟨2,23⟩ ⟨124,0⟩ ⟨0,0⟩ 3))))) .skip)
private theorem c_30 : checkTwoVarTree true (294912) (802816) (32768) (16384) (-163840) (884736) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨2,23⟩ ⟨112,-16⟩ ⟨0,0⟩ 4) (.leaf ⟨3,23⟩ ⟨126,-10⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨2,23⟩ ⟨136,-10⟩ ⟨0,0⟩ 3) (.leaf ⟨4,23⟩ ⟨142,-24⟩ ⟨0,0⟩ 3))) .skip)
private theorem c_31 : checkTwoVarTree true (278528) (827392) (16384) (8192) (-163840) (884736) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,11⟩ ⟨94,-2⟩ ⟨0,0⟩ 6) (.leaf ⟨1,12⟩ ⟨132,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,23⟩ ⟨152,-20⟩ ⟨0,0⟩ 4))) (.splitX2 (.splitY2 .skip (.leaf ⟨2,23⟩ ⟨160,-32⟩ ⟨0,0⟩ 4)) (.splitY2 .skip (.leaf ⟨2,11⟩ ⟨88,-10⟩ ⟨0,0⟩ 3)))))
private theorem c_32 : checkTwoVarTree true (278528) (843776) (16384) (8192) (-163840) (884736) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (278528) (835584) (16384) (16384) (-163840) (884736) (32768) (32768) t_33 = true := combine_splitY2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨5,23⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨5,23⟩ ⟨162,-32⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨5,23⟩ ⟨156,-18⟩ ⟨0,0⟩ 5)))))
private theorem c_34 : checkTwoVarTree true (311296) (827392) (16384) (8192) (-163840) (884736) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY3 (.leaf ⟨1,6⟩ ⟨62,-6⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨2,11⟩ ⟨82,-8⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨-7,23⟩ ⟨152,56⟩ ⟨0,0⟩ 4) (.leaf ⟨2,11⟩ ⟨90,-8⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨-4,11⟩ ⟨75,32⟩ ⟨0,0⟩ 3) (.leaf ⟨2,11⟩ ⟨92,-16⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,11⟩ ⟨108,-4⟩ ⟨0,0⟩ 5))))
private theorem c_35 : checkTwoVarTree true (311296) (843776) (16384) (8192) (-163840) (884736) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitY2 t_34 t_35
private theorem c_36 : checkTwoVarTree true (311296) (835584) (16384) (16384) (-163840) (884736) (32768) (32768) t_36 = true := combine_splitY2 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .splitX2 t_33 t_36
private theorem c_37 : checkTwoVarTree true (294912) (835584) (32768) (16384) (-163840) (884736) (32768) (32768) t_37 = true := combine_splitX2 (by decide) c_33 c_36
private def t_38 : TwoVarTree := .splitY2 t_30 t_37
private theorem c_38 : checkTwoVarTree true (294912) (819200) (32768) (32768) (-163840) (884736) (32768) (32768) t_38 = true := combine_splitY2 (by decide) c_30 c_37
private def t_39 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨8,39⟩ ⟨152,-18⟩ ⟨0,0⟩ 4)) (.splitX2 .skip (.leaf ⟨9,39⟩ ⟨172,-24⟩ ⟨0,0⟩ 3))) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨3,22⟩ ⟨112,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨4,23⟩ ⟨128,-12⟩ ⟨0,0⟩ 3)) (.leaf ⟨4,23⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨5,23⟩ ⟨144,-32⟩ ⟨0,0⟩ 3) .skip))))))
private theorem c_39 : checkTwoVarTree true (344064) (802816) (16384) (16384) (-163840) (884736) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨10,39⟩ ⟨172,-24⟩ ⟨0,0⟩ 3) (.leaf ⟨7,22⟩ ⟨120,-8⟩ ⟨0,0⟩ 3)) (.leaf ⟨64,0⟩ ⟨5,-64⟩ ⟨0,0⟩ 4)) .skip)
private theorem c_40 : checkTwoVarTree true (376832) (794624) (16384) (8192) (-163840) (884736) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY3 (.leaf ⟨6,23⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨5,23⟩ ⟨144,-16⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 (.splitY3 (.leaf ⟨7,22⟩ ⟨136,-20⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨3,11⟩ ⟨68,-8⟩ ⟨0,0⟩ 4))) (.splitX2 (.splitY2 .skip (.leaf ⟨3,11⟩ ⟨66,-12⟩ ⟨0,0⟩ 4)) (.leaf ⟨7,22⟩ ⟨128,0⟩ ⟨0,0⟩ 6))))
private theorem c_41 : checkTwoVarTree true (376832) (811008) (16384) (8192) (-163840) (884736) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY2 t_40 t_41
private theorem c_42 : checkTwoVarTree true (376832) (802816) (16384) (16384) (-163840) (884736) (32768) (32768) t_42 = true := combine_splitY2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitX2 t_39 t_42
private theorem c_43 : checkTwoVarTree true (360448) (802816) (32768) (16384) (-163840) (884736) (32768) (32768) t_43 = true := combine_splitX2 (by decide) c_39 c_42
private def t_44 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨3,11⟩ ⟨92,-16⟩ ⟨0,0⟩ 4) (.leaf ⟨3,11⟩ ⟨122,-6⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨3,23⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨4,23⟩ ⟨160,-12⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨4,23⟩ ⟨152,-24⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨3,23⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨3,23⟩ ⟨168,-16⟩ ⟨0,0⟩ 3)) (.leaf ⟨4,23⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_44 : checkTwoVarTree true (344064) (827392) (16384) (8192) (-163840) (884736) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY3 (.leaf ⟨3,12⟩ ⟨184,-16⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,11⟩ ⟨86,2⟩ ⟨0,0⟩ 3) (.leaf ⟨3,11⟩ ⟨120,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨2,11⟩ ⟨112,-2⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨3,11⟩ ⟨118,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨3,12⟩ ⟨146,-16⟩ ⟨0,0⟩ 3))))
private theorem c_45 : checkTwoVarTree true (344064) (843776) (16384) (8192) (-163840) (884736) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY2 t_44 t_45
private theorem c_46 : checkTwoVarTree true (344064) (835584) (16384) (16384) (-163840) (884736) (32768) (32768) t_46 = true := combine_splitY2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨3,12⟩ ⟨152,-8⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨5,23⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨3,15⟩ ⟨164,-4⟩ ⟨1,-5⟩ 4)) (.splitX2 (.leaf ⟨3,11⟩ ⟨88,-16⟩ ⟨0,0⟩ 4) (.leaf ⟨3,11⟩ ⟨108,-4⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨0,1⟩ ⟨38,8⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨3,12⟩ ⟨144,-14⟩ ⟨0,0⟩ 6) (.leaf ⟨3,12⟩ ⟨184,-30⟩ ⟨0,0⟩ 4))))
private theorem c_47 : checkTwoVarTree true (376832) (835584) (16384) (16384) (-163840) (884736) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitX2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (360448) (835584) (32768) (16384) (-163840) (884736) (32768) (32768) t_48 = true := combine_splitX2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitY2 t_43 t_48
private theorem c_49 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-163840) (884736) (32768) (32768) t_49 = true := combine_splitY2 (by decide) c_43 c_48
private def t_50 : TwoVarTree := .splitX2 t_38 t_49
private theorem c_50 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-163840) (884736) (32768) (32768) t_50 = true := combine_splitX2 (by decide) c_38 c_49
private def t_51 : TwoVarTree := .splitX3 t_29 t_50
private theorem c_51 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-196608) (884736) (65536) (32768) t_51 = true := combine_splitX3 (by decide) c_29 c_50
private def t_52 : TwoVarTree := .splitY3 t_4 t_51
private theorem c_52 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-196608) (851968) (65536) (65536) t_52 = true := combine_splitY3 (by decide) c_4 c_51
private def t_53 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨-3,-128⟩ ⟨0,0⟩ 3) (.leaf ⟨6,23⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) .skip))) (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨128,0⟩ ⟨1,-128⟩ ⟨0,0⟩ 4) .skip)))))
private theorem c_53 : checkTwoVarTree true (294912) (802816) (32768) (16384) (-65536) (851968) (65536) (65536) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitX3 (.leaf ⟨112,-6⟩ ⟨-3,-137⟩ ⟨0,0⟩ 5) (.leaf ⟨72,0⟩ ⟨-1,-32⟩ ⟨0,0⟩ 2))
private theorem c_54 : checkTwoVarTree true (294912) (835584) (32768) (16384) (-65536) (819200) (65536) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨3,23⟩ ⟨158,-24⟩ ⟨0,0⟩ 7) (.leaf ⟨3,24⟩ ⟨204,-16⟩ ⟨0,0⟩ 4)) .skip) (.splitY3 (.leaf ⟨3,12⟩ ⟨172,-24⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,11⟩ ⟨96,-10⟩ ⟨0,0⟩ 3)) (.leaf ⟨2,11⟩ ⟨88,-18⟩ ⟨0,0⟩ 8)) (.splitX2 (.splitY2 (.leaf ⟨1,11⟩ ⟨88,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨1,11⟩ ⟨112,-14⟩ ⟨0,0⟩ 3)) (.leaf ⟨2,11⟩ ⟨108,-12⟩ ⟨0,0⟩ 4)))))
private theorem c_55 : checkTwoVarTree true (278528) (835584) (16384) (16384) (-98304) (884736) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨3,11⟩ ⟨108,-4⟩ ⟨0,0⟩ 4) (.leaf ⟨3,11⟩ ⟨120,-16⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨-7,22⟩ ⟨144,56⟩ ⟨0,0⟩ 4)) (.splitY2 .skip (.leaf ⟨3,11⟩ ⟨86,-12⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitY2 .skip (.leaf ⟨2,11⟩ ⟨86,-8⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨-6,23⟩ ⟨160,56⟩ ⟨0,0⟩ 4) (.leaf ⟨3,11⟩ ⟨100,-12⟩ ⟨0,0⟩ 3)))))
private theorem c_56 : checkTwoVarTree true (311296) (827392) (16384) (8192) (-98304) (884736) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitY3 (.leaf ⟨1,6⟩ ⟨124,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨2,11⟩ ⟨100,-12⟩ ⟨0,0⟩ 4) (.leaf ⟨3,11⟩ ⟨126,-2⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨2,11⟩ ⟨120,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨3,12⟩ ⟨150,-16⟩ ⟨0,0⟩ 3))))
private theorem c_57 : checkTwoVarTree true (311296) (843776) (16384) (8192) (-98304) (884736) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitY2 t_56 t_57
private theorem c_58 : checkTwoVarTree true (311296) (835584) (16384) (16384) (-98304) (884736) (32768) (32768) t_58 = true := combine_splitY2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitX2 t_55 t_58
private theorem c_59 : checkTwoVarTree true (294912) (835584) (32768) (16384) (-98304) (884736) (32768) (32768) t_59 = true := combine_splitX2 (by decide) c_55 c_58
private def t_60 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨-7,-128⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨2,11⟩ ⟨92,-4⟩ ⟨0,0⟩ 4))) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨2,11⟩ ⟨96,-16⟩ ⟨0,0⟩ 3))))) (.splitY3 (.leaf ⟨3,8⟩ ⟨200,-24⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨1,11⟩ ⟨112,-16⟩ ⟨0,0⟩ 5) (.leaf ⟨1,6⟩ ⟨68,-8⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨1,6⟩ ⟨76,-6⟩ ⟨0,0⟩ 4) (.leaf ⟨1,6⟩ ⟨80,-6⟩ ⟨0,0⟩ 3)))))
private theorem c_60 : checkTwoVarTree true (278528) (835584) (16384) (16384) (-32768) (884736) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY3 (.leaf ⟨3,12⟩ ⟨176,-16⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨2,11⟩ ⟨96,-10⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨3,11⟩ ⟨90,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨3,11⟩ ⟨112,-14⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitY2 .skip (.leaf ⟨2,11⟩ ⟨112,-4⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,11⟩ ⟨116,-12⟩ ⟨0,0⟩ 5))))
private theorem c_61 : checkTwoVarTree true (311296) (827392) (16384) (8192) (-32768) (884736) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY3 (.leaf ⟨5,6⟩ ⟨184,-68⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨3,12⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨3,12⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_62 : checkTwoVarTree true (311296) (843776) (16384) (8192) (-32768) (884736) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY2 t_61 t_62
private theorem c_63 : checkTwoVarTree true (311296) (835584) (16384) (16384) (-32768) (884736) (32768) (32768) t_63 = true := combine_splitY2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitX2 t_60 t_63
private theorem c_64 : checkTwoVarTree true (294912) (835584) (32768) (16384) (-32768) (884736) (32768) (32768) t_64 = true := combine_splitX2 (by decide) c_60 c_63
private def t_65 : TwoVarTree := .splitX3 t_59 t_64
private theorem c_65 : checkTwoVarTree true (294912) (835584) (32768) (16384) (-65536) (884736) (65536) (32768) t_65 = true := combine_splitX3 (by decide) c_59 c_64
private def t_66 : TwoVarTree := .splitY3 t_54 t_65
private theorem c_66 : checkTwoVarTree true (294912) (835584) (32768) (16384) (-65536) (851968) (65536) (65536) t_66 = true := combine_splitY3 (by decide) c_54 c_65
private def t_67 : TwoVarTree := .splitY2 t_53 t_66
private theorem c_67 : checkTwoVarTree true (294912) (819200) (32768) (32768) (-65536) (851968) (65536) (65536) t_67 = true := combine_splitY2 (by decide) c_53 c_66
private def t_68 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_68 : checkTwoVarTree true (360448) (802816) (32768) (16384) (-65536) (819200) (65536) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,5⟩ ⟨16,0⟩ ⟨0,0⟩ 4) (.leaf ⟨64,0⟩ ⟨3,-64⟩ ⟨0,0⟩ 2)) .skip) (.splitY3 (.leaf ⟨5,23⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨5,23⟩ ⟨144,-12⟩ ⟨0,0⟩ 4))) (.splitX2 (.splitY2 .skip (.leaf ⟨4,23⟩ ⟨144,-24⟩ ⟨0,0⟩ 5)) (.leaf ⟨5,23⟩ ⟨128,0⟩ ⟨0,0⟩ 7)))))
private theorem c_69 : checkTwoVarTree true (344064) (802816) (16384) (16384) (-98304) (884736) (32768) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨12,-127⟩ ⟨0,0⟩ 6) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨7,22⟩ ⟨128,0⟩ ⟨0,0⟩ 5))) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨7,22⟩ ⟨146,-16⟩ ⟨0,0⟩ 4))))) (.splitY3 (.leaf ⟨3,11⟩ ⟨124,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨3,11⟩ ⟨64,0⟩ ⟨0,0⟩ 8) (.leaf ⟨3,27⟩ ⟨192,8⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨6,23⟩ ⟨160,-32⟩ ⟨0,0⟩ 6) (.leaf ⟨3,11⟩ ⟨96,-2⟩ ⟨0,0⟩ 3)))))
private theorem c_70 : checkTwoVarTree true (376832) (802816) (16384) (16384) (-98304) (884736) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitX2 t_69 t_70
private theorem c_71 : checkTwoVarTree true (360448) (802816) (32768) (16384) (-98304) (884736) (32768) (32768) t_71 = true := combine_splitX2 (by decide) c_69 c_70
private def t_72 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨9,-128⟩ ⟨0,0⟩ 4) .skip) (.splitY3 (.leaf ⟨128,0⟩ ⟨7,-128⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨4,23⟩ ⟨168,-16⟩ ⟨0,0⟩ 4)) (.leaf ⟨5,23⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY2 .skip (.leaf ⟨4,23⟩ ⟨192,-12⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨6,23⟩ ⟨164,-32⟩ ⟨0,0⟩ 4) (.leaf ⟨3,11⟩ ⟨104,-8⟩ ⟨0,0⟩ 3))))))
private theorem c_72 : checkTwoVarTree true (344064) (802816) (16384) (16384) (-32768) (884736) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitY3 (.leaf ⟨7,23⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨3,11⟩ ⟨68,-8⟩ ⟨0,0⟩ 4)) (.leaf ⟨7,22⟩ ⟨128,0⟩ ⟨0,0⟩ 8)) (.splitX2 (.splitY2 .skip (.leaf ⟨7,22⟩ ⟨152,-24⟩ ⟨0,0⟩ 4)) (.leaf ⟨4,11⟩ ⟨64,0⟩ ⟨0,0⟩ 4))))
private theorem c_73 : checkTwoVarTree true (376832) (794624) (16384) (8192) (-32768) (884736) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitY3 (.leaf ⟨3,9⟩ ⟨160,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨3,11⟩ ⟨94,-2⟩ ⟨0,0⟩ 4) (.leaf ⟨3,11⟩ ⟨108,-4⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨3,11⟩ ⟨104,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨4,11⟩ ⟨128,-8⟩ ⟨0,0⟩ 3))))
private theorem c_74 : checkTwoVarTree true (376832) (811008) (16384) (8192) (-32768) (884736) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitY2 t_73 t_74
private theorem c_75 : checkTwoVarTree true (376832) (802816) (16384) (16384) (-32768) (884736) (32768) (32768) t_75 = true := combine_splitY2 (by decide) c_73 c_74
private def t_76 : TwoVarTree := .splitX2 t_72 t_75
private theorem c_76 : checkTwoVarTree true (360448) (802816) (32768) (16384) (-32768) (884736) (32768) (32768) t_76 = true := combine_splitX2 (by decide) c_72 c_75
private def t_77 : TwoVarTree := .splitX3 t_71 t_76
private theorem c_77 : checkTwoVarTree true (360448) (802816) (32768) (16384) (-65536) (884736) (65536) (32768) t_77 = true := combine_splitX3 (by decide) c_71 c_76
private def t_78 : TwoVarTree := .splitY3 t_68 t_77
private theorem c_78 : checkTwoVarTree true (360448) (802816) (32768) (16384) (-65536) (851968) (65536) (65536) t_78 = true := combine_splitY3 (by decide) c_68 c_77
private def t_79 : TwoVarTree := (.splitX3 (.leaf ⟨64,0⟩ ⟨3,-64⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨9,-128⟩ ⟨0,0⟩ 1))
private theorem c_79 : checkTwoVarTree true (360448) (835584) (32768) (16384) (-65536) (819200) (65536) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨3,11⟩ ⟨160,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨3,23⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨2,11⟩ ⟨96,-4⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨2,11⟩ ⟨104,0⟩ ⟨0,0⟩ 5) (.leaf ⟨2,11⟩ ⟨112,-8⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨3,4⟩ ⟨176,-40⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨3,12⟩ ⟨160,-16⟩ ⟨0,0⟩ 7) (.leaf ⟨3,12⟩ ⟨194,-16⟩ ⟨0,0⟩ 4))))
private theorem c_80 : checkTwoVarTree true (344064) (835584) (16384) (16384) (-98304) (884736) (32768) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨2,3⟩ ⟨88,-18⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨3,11⟩ ⟨112,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨3,11⟩ ⟨128,-8⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,11⟩ ⟨144,-8⟩ ⟨0,0⟩ 6))) (.leaf ⟨3,12⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_81 : checkTwoVarTree true (376832) (835584) (16384) (16384) (-98304) (884736) (32768) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX2 t_80 t_81
private theorem c_82 : checkTwoVarTree true (360448) (835584) (32768) (16384) (-98304) (884736) (32768) (32768) t_82 = true := combine_splitX2 (by decide) c_80 c_81
private def t_83 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨2,5⟩ ⟨100,-8⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨3,11⟩ ⟨124,0⟩ ⟨0,0⟩ 4) (.leaf ⟨2,11⟩ ⟨132,-12⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨3,11⟩ ⟨136,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨3,12⟩ ⟨176,-8⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨5,8⟩ ⟨192,-52⟩ ⟨0,0⟩ 2) (.leaf ⟨3,12⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_83 : checkTwoVarTree true (344064) (835584) (16384) (16384) (-32768) (884736) (32768) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨6,9⟩ ⟨200,-32⟩ ⟨0,0⟩ 2) (.leaf ⟨3,12⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,1⟩ ⟨44,-12⟩ ⟨0,0⟩ 4))
private theorem c_84 : checkTwoVarTree true (376832) (835584) (16384) (16384) (-32768) (884736) (32768) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitX2 t_83 t_84
private theorem c_85 : checkTwoVarTree true (360448) (835584) (32768) (16384) (-32768) (884736) (32768) (32768) t_85 = true := combine_splitX2 (by decide) c_83 c_84
private def t_86 : TwoVarTree := .splitX3 t_82 t_85
private theorem c_86 : checkTwoVarTree true (360448) (835584) (32768) (16384) (-65536) (884736) (65536) (32768) t_86 = true := combine_splitX3 (by decide) c_82 c_85
private def t_87 : TwoVarTree := .splitY3 t_79 t_86
private theorem c_87 : checkTwoVarTree true (360448) (835584) (32768) (16384) (-65536) (851968) (65536) (65536) t_87 = true := combine_splitY3 (by decide) c_79 c_86
private def t_88 : TwoVarTree := .splitY2 t_78 t_87
private theorem c_88 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-65536) (851968) (65536) (65536) t_88 = true := combine_splitY2 (by decide) c_78 c_87
private def t_89 : TwoVarTree := .splitX2 t_67 t_88
private theorem c_89 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-65536) (851968) (65536) (65536) t_89 = true := combine_splitX2 (by decide) c_67 c_88
private def t_90 : TwoVarTree := .splitX3 t_52 t_89
private theorem c_90 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-131072) (851968) (131072) (65536) t_90 = true := combine_splitX3 (by decide) c_52 c_89
private def t_91 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,6⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,4⟩ ⟨200,-52⟩ ⟨0,0⟩ 5)) (.leaf ⟨128,0⟩ ⟨-12,-127⟩ ⟨0,0⟩ 3))
private theorem c_91 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-196608) (819200) (65536) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,12⟩ ⟨102,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨1,12⟩ ⟨112,-4⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,6⟩ ⟨69,-8⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-10,21⟩ ⟨148,60⟩ ⟨0,0⟩ 5))) (.splitX2 (.splitY2 .skip (.leaf ⟨1,11⟩ ⟨88,-12⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨-9,21⟩ ⟨144,56⟩ ⟨0,0⟩ 4) (.leaf ⟨1,11⟩ ⟨88,-16⟩ ⟨0,0⟩ 3)))))
private theorem c_92 : checkTwoVarTree true (278528) (860160) (16384) (8192) (-229376) (884736) (32768) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitY3 (.leaf ⟨1,6⟩ ⟨89,-16⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,11⟩ ⟨96,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,6⟩ ⟨65,-9⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨1,6⟩ ⟨72,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨1,12⟩ ⟨160,0⟩ ⟨0,0⟩ 3))))
private theorem c_93 : checkTwoVarTree true (278528) (876544) (16384) (8192) (-229376) (884736) (32768) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitY2 t_92 t_93
private theorem c_94 : checkTwoVarTree true (278528) (868352) (16384) (16384) (-229376) (884736) (32768) (32768) t_94 = true := combine_splitY2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := (.splitY3 (.leaf ⟨1,6⟩ ⟨68,-2⟩ ⟨0,0⟩ 6) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨2,11⟩ ⟨134,0⟩ ⟨2,-9⟩ 3) .skip) (.splitY3 (.leaf ⟨1,6⟩ ⟨64,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.leaf ⟨-4,11⟩ ⟨76,30⟩ ⟨0,0⟩ 4) (.leaf ⟨2,11⟩ ⟨140,8⟩ ⟨2,-5⟩ 4))) (.splitX2 (.splitY2 (.leaf ⟨2,11⟩ ⟨90,-4⟩ ⟨0,0⟩ 4) (.leaf ⟨1,6⟩ ⟨58,-4⟩ ⟨0,0⟩ 3)) (.leaf ⟨2,11⟩ ⟨112,0⟩ ⟨0,0⟩ 4))))
private theorem c_95 : checkTwoVarTree true (311296) (860160) (16384) (8192) (-229376) (884736) (32768) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := (.splitY3 (.leaf ⟨1,6⟩ ⟨150,-16⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨1,6⟩ ⟨72,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,6⟩ ⟨70,-8⟩ ⟨0,0⟩ 3)) (.leaf ⟨-4,11⟩ ⟨156,72⟩ ⟨0,0⟩ 4)))
private theorem c_96 : checkTwoVarTree true (311296) (876544) (16384) (8192) (-229376) (884736) (32768) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitY2 t_95 t_96
private theorem c_97 : checkTwoVarTree true (311296) (868352) (16384) (16384) (-229376) (884736) (32768) (32768) t_97 = true := combine_splitY2 (by decide) c_95 c_96
private def t_98 : TwoVarTree := .splitX2 t_94 t_97
private theorem c_98 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-229376) (884736) (32768) (32768) t_98 = true := combine_splitX2 (by decide) c_94 c_97
private def t_99 : TwoVarTree := (.splitY3 (.leaf ⟨3,12⟩ ⟨188,-32⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,11⟩ ⟨86,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,11⟩ ⟨102,-6⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨1,12⟩ ⟨130,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨1,12⟩ ⟨140,-2⟩ ⟨0,0⟩ 3))))
private theorem c_99 : checkTwoVarTree true (278528) (860160) (16384) (8192) (-163840) (884736) (32768) (32768) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := (.splitY3 (.leaf ⟨1,2⟩ ⟨124,-16⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨-2,6⟩ ⟨89,28⟩ ⟨0,0⟩ 5) (.leaf ⟨0,4⟩ ⟨75,-2⟩ ⟨0,0⟩ 3)))
private theorem c_100 : checkTwoVarTree true (278528) (876544) (16384) (8192) (-163840) (884736) (32768) (32768) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitY2 t_99 t_100
private theorem c_101 : checkTwoVarTree true (278528) (868352) (16384) (16384) (-163840) (884736) (32768) (32768) t_101 = true := combine_splitY2 (by decide) c_99 c_100
private def t_102 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,3⟩ ⟨82,-16⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨1,6⟩ ⟨60,-7⟩ ⟨0,0⟩ 3) (.leaf ⟨1,6⟩ ⟨71,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,6⟩ ⟨80,-6⟩ ⟨0,0⟩ 5))) (.splitY3 (.leaf ⟨0,1⟩ ⟨184,72⟩ ⟨0,0⟩ 2) (.leaf ⟨1,6⟩ ⟨120,-24⟩ ⟨0,0⟩ 4)))
private theorem c_102 : checkTwoVarTree true (311296) (868352) (16384) (16384) (-163840) (884736) (32768) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitX2 t_101 t_102
private theorem c_103 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-163840) (884736) (32768) (32768) t_103 = true := combine_splitX2 (by decide) c_101 c_102
private def t_104 : TwoVarTree := .splitX3 t_98 t_103
private theorem c_104 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-196608) (884736) (65536) (32768) t_104 = true := combine_splitX3 (by decide) c_98 c_103
private def t_105 : TwoVarTree := .splitY3 t_91 t_104
private theorem c_105 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-196608) (851968) (65536) (65536) t_105 = true := combine_splitY3 (by decide) c_91 c_104
private def t_106 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨200,-68⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,3⟩ ⟨200,-40⟩ ⟨0,0⟩ 3))
private theorem c_106 : checkTwoVarTree true (294912) (901120) (32768) (16384) (-196608) (819200) (65536) (32768) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨43,11⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨-1,3⟩ ⟨46,16⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,5⟩ ⟨105,25⟩ ⟨0,0⟩ 3))) (.leaf ⟨0,2⟩ ⟨55,6⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,4⟩ ⟨83,-8⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨47,18⟩ ⟨0,0⟩ 3)))
private theorem c_107 : checkTwoVarTree true (294912) (901120) (32768) (16384) (-229376) (884736) (32768) (32768) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,4⟩ ⟨105,22⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨25,9⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨-1,4⟩ ⟨204,72⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,3⟩ ⟨208,60⟩ ⟨0,0⟩ 2)))
private theorem c_108 : checkTwoVarTree true (294912) (901120) (32768) (16384) (-163840) (884736) (32768) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitX3 t_107 t_108
private theorem c_109 : checkTwoVarTree true (294912) (901120) (32768) (16384) (-196608) (884736) (65536) (32768) t_109 = true := combine_splitX3 (by decide) c_107 c_108
private def t_110 : TwoVarTree := .splitY3 t_106 t_109
private theorem c_110 : checkTwoVarTree true (294912) (901120) (32768) (16384) (-196608) (851968) (65536) (65536) t_110 = true := combine_splitY3 (by decide) c_106 c_109
private def t_111 : TwoVarTree := .splitY2 t_105 t_110
private theorem c_111 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-196608) (851968) (65536) (65536) t_111 = true := combine_splitY2 (by decide) c_105 c_110
private def t_112 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨3,4⟩ ⟨200,-68⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨176,84⟩ ⟨0,0⟩ 2)) (.leaf ⟨5,14⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_112 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-196608) (819200) (65536) (32768) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨3,12⟩ ⟨176,-30⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨1,11⟩ ⟨190,18⟩ ⟨1,-7⟩ 6) (.leaf ⟨0,4⟩ ⟨190,40⟩ ⟨0,-7⟩ 3)) (.splitX2 (.leaf ⟨3,12⟩ ⟨142,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨-3,12⟩ ⟨144,64⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨3,4⟩ ⟨200,-72⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨-2,6⟩ ⟨83,36⟩ ⟨0,0⟩ 4) (.leaf ⟨0,2⟩ ⟨39,3⟩ ⟨0,0⟩ 3))))
private theorem c_113 : checkTwoVarTree true (344064) (868352) (16384) (16384) (-229376) (884736) (32768) (32768) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨40,-16⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨1,6⟩ ⟨64,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,6⟩ ⟨106,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨0,1⟩ ⟨19,1⟩ ⟨0,0⟩ 5))
private theorem c_114 : checkTwoVarTree true (376832) (868352) (16384) (16384) (-229376) (884736) (32768) (32768) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := .splitX2 t_113 t_114
private theorem c_115 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-229376) (884736) (32768) (32768) t_115 = true := combine_splitX2 (by decide) c_113 c_114
private def t_116 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨64,6⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨-3,12⟩ ⟨164,64⟩ ⟨0,0⟩ 4) (.leaf ⟨0,4⟩ ⟨73,8⟩ ⟨0,0⟩ 3))) (.leaf ⟨-1,8⟩ ⟨196,76⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨0,2⟩ ⟨40,7⟩ ⟨0,0⟩ 5) (.leaf ⟨1,3⟩ ⟨204,72⟩ ⟨0,0⟩ 3)))
private theorem c_116 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-163840) (884736) (32768) (32768) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := .splitX3 t_115 t_116
private theorem c_117 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-196608) (884736) (65536) (32768) t_117 = true := combine_splitX3 (by decide) c_115 c_116
private def t_118 : TwoVarTree := .splitY3 t_112 t_117
private theorem c_118 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-196608) (851968) (65536) (65536) t_118 = true := combine_splitY3 (by decide) c_112 c_117
private def t_119 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨2,3⟩ ⟨212,-56⟩ ⟨0,0⟩ 2) (.leaf ⟨3,4⟩ ⟨200,-68⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨-1,4⟩ ⟨97,42⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨208,76⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,1⟩ ⟨200,84⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-1,3⟩ ⟨208,76⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨208,68⟩ ⟨0,0⟩ 2))))
private theorem c_119 : checkTwoVarTree true (360448) (901120) (32768) (16384) (-196608) (851968) (65536) (65536) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := .splitY2 t_118 t_119
private theorem c_120 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-196608) (851968) (65536) (65536) t_120 = true := combine_splitY2 (by decide) c_118 c_119
private def t_121 : TwoVarTree := .splitX2 t_111 t_120
private theorem c_121 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-196608) (851968) (65536) (65536) t_121 = true := combine_splitX2 (by decide) c_111 c_120
private def t_122 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨-9,-128⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨0,1⟩ ⟨15,2⟩ ⟨0,0⟩ 2) (.leaf ⟨2,7⟩ ⟨112,-4⟩ ⟨0,0⟩ 2)))
private theorem c_122 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-65536) (819200) (65536) (32768) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨38,4⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨-2,6⟩ ⟨97,32⟩ ⟨0,0⟩ 5))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,4⟩ ⟨109,22⟩ ⟨0,0⟩ 4))) (.splitY2 (.splitY3 (.leaf ⟨-1,4⟩ ⟨176,84⟩ ⟨0,0⟩ 2) (.leaf ⟨1,6⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,2⟩ ⟨124,-16⟩ ⟨0,0⟩ 4)))
private theorem c_123 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-98304) (884736) (32768) (32768) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨2,3⟩ ⟨136,-28⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,2⟩ ⟨41,3⟩ ⟨0,0⟩ 4) (.leaf ⟨0,3⟩ ⟨81,8⟩ ⟨0,0⟩ 4))) (.leaf ⟨3,4⟩ ⟨200,-72⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨32,3⟩ ⟨0,0⟩ 4)) (.leaf ⟨-1,3⟩ ⟨176,84⟩ ⟨0,0⟩ 3)))
private theorem c_124 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-32768) (884736) (32768) (32768) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := .splitX3 t_123 t_124
private theorem c_125 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-65536) (884736) (65536) (32768) t_125 = true := combine_splitX3 (by decide) c_123 c_124
private def t_126 : TwoVarTree := .splitY3 t_122 t_125
private theorem c_126 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-65536) (851968) (65536) (65536) t_126 = true := combine_splitY3 (by decide) c_122 c_125
private def t_127 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨3,7⟩ ⟨200,-40⟩ ⟨0,0⟩ 2) (.leaf ⟨4,7⟩ ⟨184,-48⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨200,56⟩ ⟨0,0⟩ 6) (.leaf ⟨0,1⟩ ⟨200,72⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨6,-3⟩ 6) (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨3,-1⟩ 3))))
private theorem c_127 : checkTwoVarTree true (294912) (901120) (32768) (16384) (-65536) (851968) (65536) (65536) t_127 = true := by decide +kernel
private def t_128 : TwoVarTree := .splitY2 t_126 t_127
private theorem c_128 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-65536) (851968) (65536) (65536) t_128 = true := combine_splitY2 (by decide) c_126 c_127
private def t_129 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨5,6⟩ ⟨176,-56⟩ ⟨0,0⟩ 2) (.leaf ⟨5,10⟩ ⟨176,-16⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨3,8⟩ ⟨186,-28⟩ ⟨0,0⟩ 5) (.leaf ⟨0,1⟩ ⟨200,68⟩ ⟨0,0⟩ 3)) (.leaf ⟨-2,15⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitX2 (.splitY2 (.leaf ⟨3,4⟩ ⟨176,-40⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨176,84⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,3⟩ ⟨176,84⟩ ⟨0,0⟩ 3))))
private theorem c_129 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-65536) (851968) (65536) (65536) t_129 = true := by decide +kernel
private def t_130 : TwoVarTree := (.splitY3 (.leaf ⟨5,6⟩ ⟨176,-60⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨208,52⟩ ⟨0,0⟩ 2) (.leaf ⟨0,1⟩ ⟨192,84⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨5,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨1,-1⟩ 2))))
private theorem c_130 : checkTwoVarTree true (360448) (901120) (32768) (16384) (-65536) (851968) (65536) (65536) t_130 = true := by decide +kernel
private def t_131 : TwoVarTree := .splitY2 t_129 t_130
private theorem c_131 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-65536) (851968) (65536) (65536) t_131 = true := combine_splitY2 (by decide) c_129 c_130
private def t_132 : TwoVarTree := .splitX2 t_128 t_131
private theorem c_132 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-65536) (851968) (65536) (65536) t_132 = true := combine_splitX2 (by decide) c_128 c_131
private def t_133 : TwoVarTree := .splitX3 t_121 t_132
private theorem c_133 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-131072) (851968) (131072) (65536) t_133 = true := combine_splitX3 (by decide) c_121 c_132
private def t_134 : TwoVarTree := .splitY2 t_90 t_133
private theorem c_134 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-131072) (851968) (131072) (65536) t_134 = true := combine_splitY2 (by decide) c_90 c_133

def s3_tree_294 : TwoVarTree := t_134
theorem s3_cert_294 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-131072) (851968) (131072) (65536) s3_tree_294 = true := c_134

end DualSmale
