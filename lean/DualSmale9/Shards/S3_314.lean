import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.leaf ⟨2,3⟩ ⟨44,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨6,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨4,3⟩ ⟨192,-68⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨1,1⟩ ⟨46,-14⟩ ⟨0,0⟩ 3) (.leaf ⟨5,4⟩ ⟨176,-56⟩ ⟨0,0⟩ 2))))
private theorem c_0 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-196608) (851968) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.leaf ⟨4,5⟩ ⟨200,-4⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨3,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 3)))
private theorem c_1 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-196608) (851968) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY2 t_0 t_1
private theorem c_2 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-196608) (851968) (65536) (65536) t_2 = true := combine_splitY2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨9,12⟩ ⟨176,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨4,3⟩ ⟨192,-68⟩ ⟨0,0⟩ 3) (.leaf ⟨7,8⟩ ⟨200,0⟩ ⟨0,0⟩ 2))) (.leaf ⟨5,4⟩ ⟨176,-56⟩ ⟨0,0⟩ 3))
private theorem c_3 : checkTwoVarTree true (622592) (819200) (32768) (32768) (-196608) (851968) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-196608) (851968) (65536) (65536) t_4 = true := combine_splitX2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨2,3⟩ ⟨32,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨3,4⟩ ⟨100,-10⟩ ⟨0,0⟩ 2) (.leaf ⟨9,10⟩ ⟨204,-16⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨2,3⟩ ⟨48,0⟩ ⟨0,0⟩ 2) (.leaf ⟨9,12⟩ ⟨176,0⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨8,13⟩ ⟨192,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨5,3⟩ ⟨176,-56⟩ ⟨0,0⟩ 2) (.leaf ⟨5,7⟩ ⟨200,-12⟩ ⟨0,0⟩ 2))))
private theorem c_5 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-65536) (851968) (65536) (65536) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY2 (.leaf ⟨9,12⟩ ⟨160,0⟩ ⟨0,0⟩ 5) (.leaf ⟨9,12⟩ ⟨200,0⟩ ⟨0,0⟩ 2))
private theorem c_6 : checkTwoVarTree true (622592) (819200) (32768) (32768) (-65536) (851968) (65536) (65536) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-65536) (851968) (65536) (65536) t_7 = true := combine_splitX2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitX3 t_4 t_7
private theorem c_8 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-131072) (851968) (131072) (65536) t_8 = true := combine_splitX3 (by decide) c_4 c_7
private def t_9 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨3,3⟩ ⟨166,-14⟩ ⟨1,-3⟩ 5) (.leaf ⟨0,0⟩ ⟨184,0⟩ ⟨1,-3⟩ 4)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨128,0⟩ ⟨1,-3⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-3⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨2,3⟩ ⟨176,0⟩ ⟨2,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨142,-32⟩ ⟨1,-5⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨92,0⟩ ⟨1,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨160,-2⟩ ⟨1,-3⟩ 3)))))
private theorem c_9 : checkTwoVarTree true (540672) (802816) (16384) (16384) (-229376) (950272) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨176,-84⟩ ⟨0,-3⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨3,3⟩ ⟨156,-20⟩ ⟨1,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨32,-16⟩ ⟨0,-1⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨176,-56⟩ ⟨0,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨176,-84⟩ ⟨0,-3⟩ 2)))) (.splitY3 (.leaf ⟨4,3⟩ ⟨192,-68⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨160,-40⟩ ⟨1,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨176,-84⟩ ⟨0,-3⟩ 3))))
private theorem c_10 : checkTwoVarTree true (573440) (802816) (16384) (16384) (-229376) (950272) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-229376) (950272) (32768) (32768) t_11 = true := combine_splitX2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨5,11⟩ ⟨212,0⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨168,-34⟩ ⟨-1,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨108,0⟩ ⟨1,-3⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨124,8⟩ ⟨1,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨168,0⟩ ⟨1,-4⟩ 3)))) (.splitY3 (.leaf ⟨5,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-4⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-4⟩ 5))))
private theorem c_12 : checkTwoVarTree true (540672) (802816) (16384) (16384) (-163840) (950272) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨4,3⟩ ⟨192,-68⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨152,16⟩ ⟨2,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨112,-2⟩ ⟨1,-2⟩ 4))) (.leaf ⟨1,2⟩ ⟨64,2⟩ ⟨0,0⟩ 4))
private theorem c_13 : checkTwoVarTree true (573440) (802816) (16384) (16384) (-163840) (950272) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-163840) (950272) (32768) (32768) t_14 = true := combine_splitX2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitX3 t_11 t_14
private theorem c_15 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-196608) (950272) (65536) (32768) t_15 = true := combine_splitX3 (by decide) c_11 c_14
private def t_16 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨3,4⟩ ⟨200,2⟩ ⟨2,-4⟩ 3)))) (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨3,2⟩ ⟨176,-18⟩ ⟨1,-3⟩ 3))))) .skip) (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨88,-31⟩ ⟨0,-2⟩ 4))) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨120,-2⟩ ⟨1,-3⟩ 5) (.leaf ⟨0,0⟩ ⟨136,16⟩ ⟨2,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-4⟩ 5)) .skip))))
private theorem c_16 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-196608) (1015808) (65536) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY3 t_15 t_16
private theorem c_17 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-196608) (983040) (65536) (65536) t_17 = true := combine_splitY3 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨64,-1⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨160,-14⟩ ⟨1,-3⟩ 6) (.leaf ⟨0,0⟩ ⟨120,8⟩ ⟨1,-2⟩ 4))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,-2⟩ ⟨1,-2⟩ 5))) (.splitY2 (.leaf ⟨0,0⟩ ⟨176,-84⟩ ⟨0,-3⟩ 6) (.leaf ⟨4,3⟩ ⟨200,-60⟩ ⟨0,0⟩ 3)))
private theorem c_18 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-229376) (950272) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,2⟩ ⟨68,6⟩ ⟨0,0⟩ 5)) (.leaf ⟨3,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 3)) (.leaf ⟨4,3⟩ ⟨200,-68⟩ ⟨0,0⟩ 3))
private theorem c_19 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-163840) (950272) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX3 t_18 t_19
private theorem c_20 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-196608) (950272) (65536) (32768) t_20 = true := combine_splitX3 (by decide) c_18 c_19
private def t_21 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨1,-3⟩ 3))) .skip) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨176,-16⟩ ⟨2,-5⟩ 2)) (.splitX2 (.leaf ⟨0,0⟩ ⟨44,-10⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨1,-3⟩ 3))) .skip))
private theorem c_21 : checkTwoVarTree true (540672) (835584) (16384) (16384) (-229376) (1015808) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨4,3⟩ ⟨180,-50⟩ ⟨1,-5⟩ 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨176,-2⟩ ⟨1,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨144,-32⟩ ⟨1,-3⟩ 2))) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨144,-40⟩ ⟨1,-3⟩ 5) (.leaf ⟨0,0⟩ ⟨152,-48⟩ ⟨1,-3⟩ 3)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,-56⟩ ⟨1,-3⟩ 5))))
private theorem c_22 : checkTwoVarTree true (573440) (835584) (16384) (16384) (-229376) (1015808) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-229376) (1015808) (32768) (32768) t_23 = true := combine_splitX2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨160,-8⟩ ⟨1,-4⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨134,8⟩ ⟨1,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨136,-14⟩ ⟨1,-4⟩ 3))) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨76,-17⟩ ⟨0,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨208,20⟩ ⟨3,-6⟩ 5)) .skip))
private theorem c_24 : checkTwoVarTree true (540672) (835584) (16384) (16384) (-163840) (1015808) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨160,12⟩ ⟨2,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨160,-48⟩ ⟨1,-4⟩ 4)) .skip) (.splitY3 (.leaf ⟨4,3⟩ ⟨192,-60⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-4⟩ 5)))
private theorem c_25 : checkTwoVarTree true (573440) (835584) (16384) (16384) (-163840) (1015808) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX2 t_24 t_25
private theorem c_26 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-163840) (1015808) (32768) (32768) t_26 = true := combine_splitX2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitX3 t_23 t_26
private theorem c_27 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-196608) (1015808) (65536) (32768) t_27 = true := combine_splitX3 (by decide) c_23 c_26
private def t_28 : TwoVarTree := .splitY3 t_20 t_27
private theorem c_28 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-196608) (983040) (65536) (65536) t_28 = true := combine_splitY3 (by decide) c_20 c_27
private def t_29 : TwoVarTree := .splitY2 t_17 t_28
private theorem c_29 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-196608) (983040) (65536) (65536) t_29 = true := combine_splitY2 (by decide) c_17 c_28
private def t_30 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨6,3⟩ ⟨192,-68⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨176,-84⟩ ⟨0,-3⟩ 4)) (.leaf ⟨0,0⟩ ⟨144,-32⟩ ⟨1,-2⟩ 4)) (.leaf ⟨3,5⟩ ⟨176,56⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨6,3⟩ ⟨192,-68⟩ ⟨0,0⟩ 5) (.leaf ⟨5,3⟩ ⟨184,-68⟩ ⟨0,0⟩ 2)))
private theorem c_30 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-196608) (950272) (65536) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,2⟩ ⟨112,0⟩ ⟨1,-2⟩ 6) (.leaf ⟨1,2⟩ ⟨112,0⟩ ⟨1,-2⟩ 4)) .skip) (.splitY3 (.leaf ⟨3,2⟩ ⟨200,-68⟩ ⟨0,-3⟩ 5) .skip)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨60,5⟩ ⟨1,-1⟩ 3) (.leaf ⟨3,5⟩ ⟨200,24⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨1,2⟩ ⟨144,32⟩ ⟨0,0⟩ 6))) (.leaf ⟨3,3⟩ ⟨200,8⟩ ⟨0,0⟩ 3)))
private theorem c_31 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-229376) (1015808) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨144,12⟩ ⟨2,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨128,-4⟩ ⟨2,-3⟩ 2)) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,-2⟩ 4)) .skip) (.splitY3 (.leaf ⟨1,1⟩ ⟨64,-1⟩ ⟨0,0⟩ 6) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨112,-16⟩ ⟨2,-3⟩ 3)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨144,-4⟩ ⟨3,-4⟩ 2)))))
private theorem c_32 : checkTwoVarTree true (606208) (802816) (16384) (16384) (-163840) (1015808) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨3,5⟩ ⟨184,44⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨200,-12⟩ ⟨4,-5⟩ 5) (.leaf ⟨0,0⟩ ⟨192,-20⟩ ⟨4,-7⟩ 3))) (.leaf ⟨3,5⟩ ⟨200,24⟩ ⟨0,0⟩ 3))
private theorem c_33 : checkTwoVarTree true (638976) (802816) (16384) (16384) (-163840) (1015808) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX2 t_32 t_33
private theorem c_34 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-163840) (1015808) (32768) (32768) t_34 = true := combine_splitX2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitX3 t_31 t_34
private theorem c_35 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-196608) (1015808) (65536) (32768) t_35 = true := combine_splitX3 (by decide) c_31 c_34
private def t_36 : TwoVarTree := .splitY3 t_30 t_35
private theorem c_36 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-196608) (983040) (65536) (65536) t_36 = true := combine_splitY3 (by decide) c_30 c_35
private def t_37 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨4,3⟩ ⟨196,-68⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨4,3⟩ ⟨200,-68⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)))
private theorem c_37 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-196608) (950272) (65536) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨112,16⟩ ⟨1,-1⟩ 5) (.splitX3 (.leaf ⟨0,0⟩ ⟨48,0⟩ ⟨1,-1⟩ 6) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,-1⟩ 4))) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨4,-5⟩ 4)) (.leaf ⟨3,3⟩ ⟨200,-8⟩ ⟨0,0⟩ 3))
private theorem c_38 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-229376) (1015808) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨4,3⟩ ⟨196,-68⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨184,-16⟩ ⟨4,-7⟩ 6)) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨192,0⟩ ⟨5,-7⟩ 3))) (.leaf ⟨0,0⟩ ⟨204,36⟩ ⟨4,-3⟩ 5))
private theorem c_39 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-163840) (1015808) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitX3 t_38 t_39
private theorem c_40 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-196608) (1015808) (65536) (32768) t_40 = true := combine_splitX3 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .splitY3 t_37 t_40
private theorem c_41 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-196608) (983040) (65536) (65536) t_41 = true := combine_splitY3 (by decide) c_37 c_40
private def t_42 : TwoVarTree := .splitY2 t_36 t_41
private theorem c_42 : checkTwoVarTree true (622592) (819200) (32768) (32768) (-196608) (983040) (65536) (65536) t_42 = true := combine_splitY2 (by decide) c_36 c_41
private def t_43 : TwoVarTree := .splitX2 t_29 t_42
private theorem c_43 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-196608) (983040) (65536) (65536) t_43 = true := combine_splitX2 (by decide) c_29 c_42
private def t_44 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨5,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨144,4⟩ ⟨1,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨160,-16⟩ ⟨1,-5⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨156,0⟩ ⟨1,-6⟩ 4) (.leaf ⟨2,4⟩ ⟨85,8⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨5,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨1,2⟩ ⟨70,-2⟩ ⟨0,0⟩ 5) (.leaf ⟨5,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 4))))
private theorem c_44 : checkTwoVarTree true (540672) (802816) (16384) (16384) (-98304) (950272) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨8,7⟩ ⟨200,-56⟩ ⟨0,0⟩ 2) (.leaf ⟨6,5⟩ ⟨200,-24⟩ ⟨0,0⟩ 4)) (.leaf ⟨4,3⟩ ⟨192,-68⟩ ⟨0,0⟩ 3))
private theorem c_45 : checkTwoVarTree true (573440) (802816) (16384) (16384) (-98304) (950272) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitX2 t_44 t_45
private theorem c_46 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-98304) (950272) (32768) (32768) t_46 = true := combine_splitX2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨3,2⟩ ⟨88,-34⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨5,11⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨5,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨5,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 8)) (.splitY2 (.leaf ⟨10,7⟩ ⟨204,-60⟩ ⟨0,0⟩ 3) (.leaf ⟨6,3⟩ ⟨192,-68⟩ ⟨0,0⟩ 2)))
private theorem c_47 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-32768) (950272) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitX3 t_46 t_47
private theorem c_48 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-65536) (950272) (65536) (32768) t_48 = true := combine_splitX3 (by decide) c_46 c_47
private def t_49 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨156,0⟩ ⟨1,-5⟩ 5)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨164,-8⟩ ⟨1,-6⟩ 5))) .skip)) (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨168,-64⟩ ⟨0,-5⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-6⟩ 5) (.leaf ⟨0,0⟩ ⟨200,32⟩ ⟨3,-5⟩ 3))) .skip) (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨63,-4⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,2⟩ ⟨64,3⟩ ⟨0,0⟩ 7)) .skip)))
private theorem c_49 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-98304) (1015808) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 .skip (.splitX3 (.splitX2 .skip (.leaf ⟨1,4⟩ ⟨78,18⟩ ⟨0,0⟩ 4)) (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨59,-2⟩ ⟨0,0⟩ 4)))) .skip) (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨212,-24⟩ ⟨1,-7⟩ 3)) (.leaf ⟨2,2⟩ ⟨61,-5⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨6,8⟩ ⟨214,-4⟩ ⟨2,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨184,-58⟩ ⟨1,-5⟩ 3))) .skip) (.splitY3 (.splitX3 (.leaf ⟨4,3⟩ ⟨192,-68⟩ ⟨0,0⟩ 4) (.leaf ⟨6,3⟩ ⟨192,-68⟩ ⟨0,0⟩ 3)) .skip)))
private theorem c_50 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-32768) (1015808) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitX3 t_49 t_50
private theorem c_51 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-65536) (1015808) (65536) (32768) t_51 = true := combine_splitX3 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitY3 t_48 t_51
private theorem c_52 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-65536) (983040) (65536) (65536) t_52 = true := combine_splitY3 (by decide) c_48 c_51
private def t_53 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨5,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 3) (.leaf ⟨3,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 2)) (.leaf ⟨4,3⟩ ⟨200,-68⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨5,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 3) (.leaf ⟨4,3⟩ ⟨200,-68⟩ ⟨0,0⟩ 2)))
private theorem c_53 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-65536) (950272) (65536) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨156,0⟩ ⟨1,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨184,-24⟩ ⟨1,-5⟩ 3)) (.splitX2 (.leaf ⟨2,2⟩ ⟨204,-8⟩ ⟨1,-6⟩ 4) (.leaf ⟨1,1⟩ ⟨64,-1⟩ ⟨0,0⟩ 3))) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨88,-28⟩ ⟨0,-1⟩ 4) (.leaf ⟨2,4⟩ ⟨148,20⟩ ⟨3,-3⟩ 4)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨184,-32⟩ ⟨1,-6⟩ 4)))))
private theorem c_54 : checkTwoVarTree true (540672) (835584) (16384) (16384) (-98304) (1015808) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨208,42⟩ ⟨5,-6⟩ 3) (.leaf ⟨4,3⟩ ⟨192,-68⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-5⟩ 7) (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨65,3⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨148,4⟩ ⟨3,-3⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨200,30⟩ ⟨5,-6⟩ 4) (.leaf ⟨0,0⟩ ⟨154,-6⟩ ⟨3,-5⟩ 6))))
private theorem c_55 : checkTwoVarTree true (573440) (835584) (16384) (16384) (-98304) (1015808) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitX2 t_54 t_55
private theorem c_56 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-98304) (1015808) (32768) (32768) t_56 = true := combine_splitX2 (by decide) c_54 c_55
private def t_57 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨57,6⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨1,5⟩ ⟨176,60⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) .skip) (.splitY3 (.splitX3 (.leaf ⟨2,8⟩ ⟨214,38⟩ ⟨7,-6⟩ 4) (.leaf ⟨0,0⟩ ⟨212,48⟩ ⟨7,-6⟩ 4)) (.splitX3 (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨66,1⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.leaf ⟨2,6⟩ ⟨200,48⟩ ⟨5,-6⟩ 4)))))
private theorem c_57 : checkTwoVarTree true (540672) (835584) (16384) (16384) (-32768) (1015808) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨3,-3⟩ 5) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨160,-40⟩ ⟨1,-3⟩ 3)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨136,-28⟩ ⟨3,-3⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨148,-6⟩ ⟨3,-5⟩ 7) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨46,-2⟩ ⟨1,-1⟩ 3)))))
private theorem c_58 : checkTwoVarTree true (573440) (835584) (16384) (16384) (-32768) (1015808) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX2 t_57 t_58
private theorem c_59 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-32768) (1015808) (32768) (32768) t_59 = true := combine_splitX2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := .splitX3 t_56 t_59
private theorem c_60 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-65536) (1015808) (65536) (32768) t_60 = true := combine_splitX3 (by decide) c_56 c_59
private def t_61 : TwoVarTree := .splitY3 t_53 t_60
private theorem c_61 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-65536) (983040) (65536) (65536) t_61 = true := combine_splitY3 (by decide) c_53 c_60
private def t_62 : TwoVarTree := .splitY2 t_52 t_61
private theorem c_62 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-65536) (983040) (65536) (65536) t_62 = true := combine_splitY2 (by decide) c_52 c_61
private def t_63 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨6,3⟩ ⟨192,-68⟩ ⟨0,0⟩ 3) (.leaf ⟨7,7⟩ ⟨200,-24⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨6,3⟩ ⟨192,-68⟩ ⟨0,0⟩ 2) (.leaf ⟨11,7⟩ ⟨184,-48⟩ ⟨0,0⟩ 2)))
private theorem c_63 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-65536) (950272) (65536) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨3,7⟩ ⟨176,48⟩ ⟨0,0⟩ 7) .skip) (.splitY3 (.leaf ⟨6,3⟩ ⟨192,-68⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨144,-48⟩ ⟨1,-6⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))))
private theorem c_64 : checkTwoVarTree true (606208) (802816) (16384) (16384) (-98304) (1015808) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨7,3⟩ ⟨184,-68⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,-16⟩ ⟨2,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨188,12⟩ ⟨5,-6⟩ 4))) (.leaf ⟨5,3⟩ ⟨184,-68⟩ ⟨0,0⟩ 3))
private theorem c_65 : checkTwoVarTree true (638976) (802816) (16384) (16384) (-98304) (1015808) (32768) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitX2 t_64 t_65
private theorem c_66 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-98304) (1015808) (32768) (32768) t_66 = true := combine_splitX2 (by decide) c_64 c_65
private def t_67 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨7,7⟩ ⟨200,-24⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨168,-62⟩ ⟨1,-5⟩ 4)))) (.splitY3 (.leaf ⟨6,3⟩ ⟨192,-68⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨64,3⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨168,-68⟩ ⟨1,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))))
private theorem c_67 : checkTwoVarTree true (606208) (802816) (16384) (16384) (-32768) (1015808) (32768) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨7,7⟩ ⟨200,-24⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨184,12⟩ ⟨5,-6⟩ 5) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨192,-12⟩ ⟨5,-6⟩ 2)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨184,-8⟩ ⟨5,-6⟩ 5)))
private theorem c_68 : checkTwoVarTree true (638976) (802816) (16384) (16384) (-32768) (1015808) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitX2 t_67 t_68
private theorem c_69 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-32768) (1015808) (32768) (32768) t_69 = true := combine_splitX2 (by decide) c_67 c_68
private def t_70 : TwoVarTree := .splitX3 t_66 t_69
private theorem c_70 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-65536) (1015808) (65536) (32768) t_70 = true := combine_splitX3 (by decide) c_66 c_69
private def t_71 : TwoVarTree := .splitY3 t_63 t_70
private theorem c_71 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-65536) (983040) (65536) (65536) t_71 = true := combine_splitY3 (by decide) c_63 c_70
private def t_72 : TwoVarTree := (.splitX3 (.leaf ⟨4,3⟩ ⟨200,-68⟩ ⟨0,0⟩ 3) (.leaf ⟨4,3⟩ ⟨200,-68⟩ ⟨0,0⟩ 3))
private theorem c_72 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-65536) (950272) (65536) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨184,16⟩ ⟨5,-6⟩ 3) (.leaf ⟨0,0⟩ ⟨184,12⟩ ⟨5,-6⟩ 4))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨184,0⟩ ⟨5,-6⟩ 3))) (.splitY2 (.leaf ⟨5,3⟩ ⟨184,-68⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)))
private theorem c_73 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-98304) (1015808) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨138,-14⟩ ⟨3,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨136,-12⟩ ⟨3,-3⟩ 4))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨120,-20⟩ ⟨3,-3⟩ 4))) (.splitY2 (.leaf ⟨0,0⟩ ⟨136,-16⟩ ⟨3,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))
private theorem c_74 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-32768) (1015808) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitX3 t_73 t_74
private theorem c_75 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-65536) (1015808) (65536) (32768) t_75 = true := combine_splitX3 (by decide) c_73 c_74
private def t_76 : TwoVarTree := .splitY3 t_72 t_75
private theorem c_76 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-65536) (983040) (65536) (65536) t_76 = true := combine_splitY3 (by decide) c_72 c_75
private def t_77 : TwoVarTree := .splitY2 t_71 t_76
private theorem c_77 : checkTwoVarTree true (622592) (819200) (32768) (32768) (-65536) (983040) (65536) (65536) t_77 = true := combine_splitY2 (by decide) c_71 c_76
private def t_78 : TwoVarTree := .splitX2 t_62 t_77
private theorem c_78 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-65536) (983040) (65536) (65536) t_78 = true := combine_splitX2 (by decide) c_62 c_77
private def t_79 : TwoVarTree := .splitX3 t_43 t_78
private theorem c_79 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-131072) (983040) (131072) (65536) t_79 = true := combine_splitX3 (by decide) c_43 c_78
private def t_80 : TwoVarTree := .splitY3 t_8 t_79
private theorem c_80 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-131072) (917504) (131072) (131072) t_80 = true := combine_splitY3 (by decide) c_8 c_79
private def t_81 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨2,3⟩ ⟨200,-40⟩ ⟨0,0⟩ 1) (.leaf ⟨3,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 2)) (.leaf ⟨4,3⟩ ⟨200,-60⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨2,3⟩ ⟨200,-40⟩ ⟨0,0⟩ 2) (.leaf ⟨2,3⟩ ⟨200,-40⟩ ⟨0,0⟩ 2)) (.leaf ⟨3,4⟩ ⟨204,-12⟩ ⟨0,0⟩ 2)))
private theorem c_81 : checkTwoVarTree true (589824) (884736) (65536) (32768) (-131072) (851968) (131072) (65536) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨4,3⟩ ⟨200,-68⟩ ⟨0,0⟩ 4) (.leaf ⟨4,3⟩ ⟨200,-60⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨4,3⟩ ⟨200,-72⟩ ⟨0,0⟩ 3) (.leaf ⟨4,3⟩ ⟨200,-60⟩ ⟨0,0⟩ 2)))
private theorem c_82 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-196608) (950272) (65536) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨88,-33⟩ ⟨0,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨176,16⟩ ⟨2,-3⟩ 2)) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨1,-2⟩ 3)) .skip) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-5⟩ 5)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨208,20⟩ ⟨4,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨184,-24⟩ ⟨4,-7⟩ 3)) (.leaf ⟨0,0⟩ ⟨194,-8⟩ ⟨4,-5⟩ 3)))
private theorem c_83 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-229376) (1015808) (32768) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨200,18⟩ ⟨3,-5⟩ 6) (.splitX3 (.leaf ⟨0,0⟩ ⟨160,-58⟩ ⟨1,-6⟩ 4) (.leaf ⟨0,0⟩ ⟨156,-46⟩ ⟨1,-5⟩ 6))) (.splitY3 (.leaf ⟨0,0⟩ ⟨204,36⟩ ⟨5,-6⟩ 3) (.leaf ⟨0,0⟩ ⟨200,20⟩ ⟨5,-6⟩ 4))) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨192,12⟩ ⟨5,-6⟩ 4)) (.leaf ⟨0,0⟩ ⟨200,14⟩ ⟨5,-7⟩ 4)))
private theorem c_84 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-163840) (1015808) (32768) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitX3 t_83 t_84
private theorem c_85 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-196608) (1015808) (65536) (32768) t_85 = true := combine_splitX3 (by decide) c_83 c_84
private def t_86 : TwoVarTree := .splitY3 t_82 t_85
private theorem c_86 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-196608) (983040) (65536) (65536) t_86 = true := combine_splitY3 (by decide) c_82 c_85
private def t_87 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨2,1⟩ ⟨200,-72⟩ ⟨0,0⟩ 3) (.leaf ⟨4,3⟩ ⟨200,-72⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨200,12⟩ ⟨5,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨204,36⟩ ⟨4,-3⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨200,20⟩ ⟨5,-6⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨192,-8⟩ ⟨5,-6⟩ 4))))
private theorem c_87 : checkTwoVarTree true (557056) (901120) (32768) (16384) (-196608) (983040) (65536) (65536) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitY2 t_86 t_87
private theorem c_88 : checkTwoVarTree true (557056) (884736) (32768) (32768) (-196608) (983040) (65536) (65536) t_88 = true := combine_splitY2 (by decide) c_86 c_87
private def t_89 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨4,3⟩ ⟨204,-60⟩ ⟨0,0⟩ 3) (.leaf ⟨4,3⟩ ⟨200,-68⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨4,-5⟩ 4) .skip) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) .skip) .skip))) .skip)
private theorem c_89 : checkTwoVarTree true (622592) (884736) (32768) (32768) (-196608) (983040) (65536) (65536) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitX2 t_88 t_89
private theorem c_90 : checkTwoVarTree true (589824) (884736) (65536) (32768) (-196608) (983040) (65536) (65536) t_90 = true := combine_splitX2 (by decide) c_88 c_89
private def t_91 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨3,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨3,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)))
private theorem c_91 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-65536) (950272) (65536) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨154,14⟩ ⟨3,-3⟩ 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-8⟩ 5) (.splitX2 (.leaf ⟨0,0⟩ ⟨144,-24⟩ ⟨1,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨50,2⟩ ⟨1,-1⟩ 5)))
private theorem c_92 : checkTwoVarTree true (540672) (868352) (16384) (16384) (-98304) (1015808) (32768) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨148,-8⟩ ⟨3,-3⟩ 4)) (.leaf ⟨0,0⟩ ⟨140,-8⟩ ⟨3,-3⟩ 4))
private theorem c_93 : checkTwoVarTree true (573440) (868352) (16384) (16384) (-98304) (1015808) (32768) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitX2 t_92 t_93
private theorem c_94 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-98304) (1015808) (32768) (32768) t_94 = true := combine_splitX2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨204,32⟩ ⟨7,-4⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨2,4⟩ ⟨200,22⟩ ⟨3,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨204,36⟩ ⟨7,-6⟩ 7)))
private theorem c_95 : checkTwoVarTree true (540672) (868352) (16384) (16384) (-32768) (1015808) (32768) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨140,-36⟩ ⟨3,-3⟩ 5)) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)))
private theorem c_96 : checkTwoVarTree true (573440) (868352) (16384) (16384) (-32768) (1015808) (32768) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitX2 t_95 t_96
private theorem c_97 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-32768) (1015808) (32768) (32768) t_97 = true := combine_splitX2 (by decide) c_95 c_96
private def t_98 : TwoVarTree := .splitX3 t_94 t_97
private theorem c_98 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-65536) (1015808) (65536) (32768) t_98 = true := combine_splitX3 (by decide) c_94 c_97
private def t_99 : TwoVarTree := .splitY3 t_91 t_98
private theorem c_99 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-65536) (983040) (65536) (65536) t_99 = true := combine_splitY3 (by decide) c_91 c_98
private def t_100 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨3,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨204,-4⟩ ⟨5,-4⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨144,-4⟩ ⟨3,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨136,-28⟩ ⟨3,-3⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨204,28⟩ ⟨3,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨200,24⟩ ⟨3,-2⟩ 2))))
private theorem c_100 : checkTwoVarTree true (557056) (901120) (32768) (16384) (-65536) (983040) (65536) (65536) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitY2 t_99 t_100
private theorem c_101 : checkTwoVarTree true (557056) (884736) (32768) (32768) (-65536) (983040) (65536) (65536) t_101 = true := combine_splitY2 (by decide) c_99 c_100
private def t_102 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨4,3⟩ ⟨200,-68⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) .skip) .skip) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨136,-28⟩ ⟨3,-3⟩ 3) .skip) .skip))) .skip)
private theorem c_102 : checkTwoVarTree true (622592) (884736) (32768) (32768) (-65536) (983040) (65536) (65536) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitX2 t_101 t_102
private theorem c_103 : checkTwoVarTree true (589824) (884736) (65536) (32768) (-65536) (983040) (65536) (65536) t_103 = true := combine_splitX2 (by decide) c_101 c_102
private def t_104 : TwoVarTree := .splitX3 t_90 t_103
private theorem c_104 : checkTwoVarTree true (589824) (884736) (65536) (32768) (-131072) (983040) (131072) (65536) t_104 = true := combine_splitX3 (by decide) c_90 c_103
private def t_105 : TwoVarTree := .splitY3 t_81 t_104
private theorem c_105 : checkTwoVarTree true (589824) (884736) (65536) (32768) (-131072) (917504) (131072) (131072) t_105 = true := combine_splitY3 (by decide) c_81 c_104
private def t_106 : TwoVarTree := .splitY2 t_80 t_105
private theorem c_106 : checkTwoVarTree true (589824) (851968) (65536) (65536) (-131072) (917504) (131072) (131072) t_106 = true := combine_splitY2 (by decide) c_80 c_105
private def t_107 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨5,6⟩ ⟨136,0⟩ ⟨0,0⟩ 2) .skip) .skip) (.splitX2 (.leaf ⟨5,6⟩ ⟨136,0⟩ ⟨0,0⟩ 2) .skip))
private theorem c_107 : checkTwoVarTree true (720896) (819200) (65536) (32768) (-131072) (851968) (131072) (65536) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨5,3⟩ ⟨184,-68⟩ ⟨0,0⟩ 3) (.leaf ⟨5,3⟩ ⟨184,-68⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨3,3⟩ ⟨200,24⟩ ⟨0,0⟩ 3) (.leaf ⟨2,3⟩ ⟨200,8⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨3,3⟩ ⟨200,8⟩ ⟨0,0⟩ 3) (.leaf ⟨4,3⟩ ⟨200,-24⟩ ⟨0,0⟩ 2)))) .skip) .skip)
private theorem c_108 : checkTwoVarTree true (720896) (819200) (65536) (32768) (-196608) (983040) (65536) (65536) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨5,3⟩ ⟨184,-68⟩ ⟨0,0⟩ 2) (.leaf ⟨6,7⟩ ⟨200,-8⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨5,3⟩ ⟨184,-68⟩ ⟨0,0⟩ 3) (.leaf ⟨5,3⟩ ⟨184,-68⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨5,3⟩ ⟨184,-68⟩ ⟨0,0⟩ 3) (.leaf ⟨5,3⟩ ⟨184,-68⟩ ⟨0,0⟩ 2)))) .skip) .skip)
private theorem c_109 : checkTwoVarTree true (720896) (819200) (65536) (32768) (-65536) (983040) (65536) (65536) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitX3 t_108 t_109
private theorem c_110 : checkTwoVarTree true (720896) (819200) (65536) (32768) (-131072) (983040) (131072) (65536) t_110 = true := combine_splitX3 (by decide) c_108 c_109
private def t_111 : TwoVarTree := .splitY3 t_107 t_110
private theorem c_111 : checkTwoVarTree true (720896) (819200) (65536) (32768) (-131072) (917504) (131072) (131072) t_111 = true := combine_splitY3 (by decide) c_107 c_110
private def t_112 : TwoVarTree := .skip
private theorem c_112 : checkTwoVarTree true (720896) (884736) (65536) (32768) (-131072) (917504) (131072) (131072) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := .splitY2 t_111 t_112
private theorem c_113 : checkTwoVarTree true (720896) (851968) (65536) (65536) (-131072) (917504) (131072) (131072) t_113 = true := combine_splitY2 (by decide) c_111 c_112
private def t_114 : TwoVarTree := .splitX2 t_106 t_113
private theorem c_114 : checkTwoVarTree true (655360) (851968) (131072) (65536) (-131072) (917504) (131072) (131072) t_114 = true := combine_splitX2 (by decide) c_106 c_113

def s3_tree_314 : TwoVarTree := t_114
theorem s3_cert_314 : checkTwoVarTree true (655360) (851968) (131072) (65536) (-131072) (917504) (131072) (131072) s3_tree_314 = true := c_114

end DualSmale
