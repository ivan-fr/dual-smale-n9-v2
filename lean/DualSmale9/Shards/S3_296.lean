import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨0,2⟩ ⟨144,36⟩ ⟨1,-7⟩ 3) .skip))))))) .skip))
private theorem c_0 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-229376) (950272) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,6⟩ ⟨68,-8⟩ ⟨0,0⟩ 4))))))
private theorem c_1 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-229376) (933888) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-5,11⟩ ⟨130,34⟩ ⟨0,0⟩ 5))) (.splitX2 (.splitY2 .skip (.leaf ⟨-4,11⟩ ⟨144,32⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨1,12⟩ ⟨142,-16⟩ ⟨0,0⟩ 5) (.leaf ⟨-5,11⟩ ⟨162,50⟩ ⟨0,0⟩ 3)))) (.splitX3 (.splitX2 (.leaf ⟨-4,11⟩ ⟨160,32⟩ ⟨0,0⟩ 5) (.leaf ⟨0,1⟩ ⟨17,-1⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨0,4⟩ ⟨72,-7⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨25,5⟩ ⟨0,0⟩ 3))))
private theorem c_2 : checkTwoVarTree true (278528) (901120) (16384) (16384) (-229376) (933888) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨-5,11⟩ ⟨136,42⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨1,6⟩ ⟨76,0⟩ ⟨0,0⟩ 5) (.leaf ⟨2,4⟩ ⟨204,12⟩ ⟨-2,-5⟩ 3))) (.splitX2 (.leaf ⟨-5,11⟩ ⟨152,56⟩ ⟨0,0⟩ 4) (.leaf ⟨-4,11⟩ ⟨164,52⟩ ⟨0,0⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨0,4⟩ ⟨77,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨0,2⟩ ⟨40,-3⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨31,2⟩ ⟨0,0⟩ 3)))
private theorem c_3 : checkTwoVarTree true (311296) (901120) (16384) (16384) (-229376) (933888) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (294912) (901120) (32768) (16384) (-229376) (933888) (32768) (16384) t_4 = true := combine_splitX2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitY2 t_1 t_4
private theorem c_5 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-229376) (933888) (32768) (16384) t_5 = true := combine_splitY2 (by decide) c_1 c_4
private def t_6 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,8⟩ ⟨198,-24⟩ ⟨-1,-4⟩ 4)))))))
private theorem c_6 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-229376) (966656) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY3 t_5 t_6
private theorem c_7 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-229376) (950272) (32768) (32768) t_7 = true := combine_splitY3 (by decide) c_5 c_6
private def t_8 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨-3,12⟩ ⟨136,40⟩ ⟨0,0⟩ 3) .skip)))) (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨176,84⟩ ⟨2,-9⟩ 2) .skip)) (.splitY2 (.splitY3 (.leaf ⟨0,2⟩ ⟨160,44⟩ ⟨1,-7⟩ 2) .skip) (.leaf ⟨0,0⟩ ⟨180,76⟩ ⟨1,-9⟩ 3))) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨-4,11⟩ ⟨132,50⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨-4,11⟩ ⟨136,64⟩ ⟨0,0⟩ 3)) (.leaf ⟨-3,12⟩ ⟨144,32⟩ ⟨0,0⟩ 5))))
private theorem c_8 : checkTwoVarTree true (344064) (868352) (16384) (16384) (-229376) (933888) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨-1,-6⟩ 2) .skip)) (.splitY2 (.leaf ⟨0,0⟩ ⟨130,-8⟩ ⟨-2,-5⟩ 5) (.leaf ⟨0,0⟩ ⟨136,-16⟩ ⟨-2,-5⟩ 3))) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨152,-12⟩ ⟨-2,-7⟩ 3) .skip) (.leaf ⟨1,6⟩ ⟨64,-6⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨72,0⟩ ⟨-1,-3⟩ 5) (.leaf ⟨0,0⟩ ⟨144,48⟩ ⟨1,-7⟩ 3))))
private theorem c_9 : checkTwoVarTree true (376832) (860160) (16384) (8192) (-229376) (933888) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨146,8⟩ ⟨-1,-6⟩ 4) (.leaf ⟨0,0⟩ ⟨148,40⟩ ⟨1,-6⟩ 3)) (.splitX2 (.leaf ⟨-4,11⟩ ⟨160,72⟩ ⟨0,0⟩ 3) (.leaf ⟨0,4⟩ ⟨69,6⟩ ⟨0,0⟩ 3)))
private theorem c_10 : checkTwoVarTree true (376832) (876544) (16384) (8192) (-229376) (933888) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (376832) (868352) (16384) (16384) (-229376) (933888) (32768) (16384) t_11 = true := combine_splitY2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitX2 t_8 t_11
private theorem c_12 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-229376) (933888) (32768) (16384) t_12 = true := combine_splitX2 (by decide) c_8 c_11
private def t_13 : TwoVarTree := .skip
private theorem c_13 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-229376) (966656) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY3 t_12 t_13
private theorem c_14 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-229376) (950272) (32768) (32768) t_14 = true := combine_splitY3 (by decide) c_12 c_13
private def t_15 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-2,6⟩ ⟨166,72⟩ ⟨2,-5⟩ 4) (.leaf ⟨0,2⟩ ⟨192,62⟩ ⟨1,-7⟩ 3)) (.leaf ⟨0,4⟩ ⟨72,1⟩ ⟨0,0⟩ 6)) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨0,4⟩ ⟨194,76⟩ ⟨3,-7⟩ 2) .skip)))))
private theorem c_15 : checkTwoVarTree true (344064) (892928) (16384) (8192) (-229376) (950272) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY3 (.leaf ⟨0,2⟩ ⟨55,6⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨200,8⟩ ⟨-2,-7⟩ 4)) (.splitY2 (.leaf ⟨0,2⟩ ⟨180,82⟩ ⟨2,-9⟩ 4) (.leaf ⟨0,2⟩ ⟨192,84⟩ ⟨2,-7⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨0,2⟩ ⟨32,1⟩ ⟨0,0⟩ 4) (.leaf ⟨0,2⟩ ⟨39,-1⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,3⟩ ⟨107,39⟩ ⟨2,-4⟩ 4))))
private theorem c_16 : checkTwoVarTree true (344064) (909312) (16384) (8192) (-229376) (950272) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (344064) (901120) (16384) (16384) (-229376) (950272) (32768) (32768) t_17 = true := combine_splitY2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨152,10⟩ ⟨0,-5⟩ 4) (.leaf ⟨0,2⟩ ⟨60,7⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨152,0⟩ ⟨-1,-6⟩ 3))) (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨124,48⟩ ⟨1,-6⟩ 4)) (.leaf ⟨0,0⟩ ⟨142,64⟩ ⟨2,-7⟩ 6))))
private theorem c_18 : checkTwoVarTree true (376832) (892928) (16384) (8192) (-229376) (950272) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨200,42⟩ ⟨1,-8⟩ 3) (.leaf ⟨0,2⟩ ⟨218,20⟩ ⟨1,-8⟩ 3)) (.leaf ⟨0,2⟩ ⟨55,7⟩ ⟨0,0⟩ 7)))
private theorem c_19 : checkTwoVarTree true (376832) (909312) (16384) (8192) (-229376) (950272) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (376832) (901120) (16384) (16384) (-229376) (950272) (32768) (32768) t_20 = true := combine_splitY2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitX2 t_17 t_20
private theorem c_21 : checkTwoVarTree true (360448) (901120) (32768) (16384) (-229376) (950272) (32768) (32768) t_21 = true := combine_splitX2 (by decide) c_17 c_20
private def t_22 : TwoVarTree := .splitY2 t_14 t_21
private theorem c_22 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-229376) (950272) (32768) (32768) t_22 = true := combine_splitY2 (by decide) c_14 c_21
private def t_23 : TwoVarTree := .splitX2 t_7 t_22
private theorem c_23 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-229376) (950272) (32768) (32768) t_23 = true := combine_splitX2 (by decide) c_7 c_22
private def t_24 : TwoVarTree := .splitY2 t_0 t_23
private theorem c_24 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-229376) (950272) (32768) (32768) t_24 = true := combine_splitY2 (by decide) c_0 c_23
private def t_25 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,11⟩ ⟨106,-12⟩ ⟨0,0⟩ 5)))))) (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨2,11⟩ ⟨112,0⟩ ⟨0,0⟩ 5)) (.splitY2 (.splitY3 (.leaf ⟨3,11⟩ ⟨124,-16⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨3,11⟩ ⟨122,-16⟩ ⟨0,0⟩ 3))))))) .skip))
private theorem c_25 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-163840) (950272) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitY2 .skip (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,12⟩ ⟨140,-8⟩ ⟨0,0⟩ 5))) (.splitX2 (.splitY2 .skip (.leaf ⟨1,12⟩ ⟨156,-16⟩ ⟨0,0⟩ 4)) (.splitY2 .skip (.leaf ⟨-5,11⟩ ⟨150,64⟩ ⟨0,0⟩ 3)))))
private theorem c_26 : checkTwoVarTree true (278528) (868352) (16384) (16384) (-163840) (933888) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,6⟩ ⟨64,0⟩ ⟨0,0⟩ 5)))) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨-4,11⟩ ⟨128,38⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨1,6⟩ ⟨71,0⟩ ⟨0,0⟩ 5) (.leaf ⟨-4,11⟩ ⟨144,64⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨1,6⟩ ⟨70,-9⟩ ⟨0,0⟩ 4) (.leaf ⟨-4,11⟩ ⟨160,64⟩ ⟨0,0⟩ 3)) (.leaf ⟨-4,11⟩ ⟨152,64⟩ ⟨0,0⟩ 4))))
private theorem c_27 : checkTwoVarTree true (311296) (868352) (16384) (16384) (-163840) (933888) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-163840) (933888) (32768) (16384) t_28 = true := combine_splitX2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-4,11⟩ ⟨162,48⟩ ⟨0,0⟩ 5) (.leaf ⟨0,1⟩ ⟨17,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨0,2⟩ ⟨35,-1⟩ ⟨0,0⟩ 3) (.leaf ⟨0,4⟩ ⟨81,-4⟩ ⟨0,0⟩ 3))) (.splitX3 (.leaf ⟨0,1⟩ ⟨29,3⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨44,14⟩ ⟨0,0⟩ 3)))
private theorem c_29 : checkTwoVarTree true (278528) (901120) (16384) (16384) (-163840) (933888) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨18,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,2⟩ ⟨39,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,3⟩ ⟨78,30⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨52,18⟩ ⟨0,0⟩ 3))
private theorem c_30 : checkTwoVarTree true (311296) (901120) (16384) (16384) (-163840) (933888) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitX2 t_29 t_30
private theorem c_31 : checkTwoVarTree true (294912) (901120) (32768) (16384) (-163840) (933888) (32768) (16384) t_31 = true := combine_splitX2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := .splitY2 t_28 t_31
private theorem c_32 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-163840) (933888) (32768) (16384) t_32 = true := combine_splitY2 (by decide) c_28 c_31
private def t_33 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨55,2⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,4⟩ ⟨77,-3⟩ ⟨0,0⟩ 5))))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨51,5⟩ ⟨0,0⟩ 3)))) (.splitY2 .skip (.splitX2 (.leaf ⟨-1,8⟩ ⟨192,44⟩ ⟨0,0⟩ 4) (.leaf ⟨0,2⟩ ⟨55,4⟩ ⟨0,0⟩ 3))))))
private theorem c_33 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-163840) (966656) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY3 t_32 t_33
private theorem c_34 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-163840) (950272) (32768) (32768) t_34 = true := combine_splitY3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨-3,11⟩ ⟨130,42⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.splitY3 (.leaf ⟨3,12⟩ ⟨148,-16⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨1,6⟩ ⟨76,2⟩ ⟨0,0⟩ 4))) (.splitX2 (.splitY2 .skip (.leaf ⟨-3,11⟩ ⟨128,56⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,6⟩ ⟨64,0⟩ ⟨0,0⟩ 7)))
private theorem c_35 : checkTwoVarTree true (344064) (860160) (16384) (8192) (-163840) (933888) (32768) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-2,6⟩ ⟨76,25⟩ ⟨0,0⟩ 4) (.leaf ⟨-3,12⟩ ⟨176,48⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-2,6⟩ ⟨93,38⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨19,2⟩ ⟨0,0⟩ 3)))
private theorem c_36 : checkTwoVarTree true (344064) (876544) (16384) (8192) (-163840) (933888) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitY2 t_35 t_36
private theorem c_37 : checkTwoVarTree true (344064) (868352) (16384) (16384) (-163840) (933888) (32768) (16384) t_37 = true := combine_splitY2 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨2,11⟩ ⟨118,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,6⟩ ⟨80,-2⟩ ⟨0,0⟩ 3)) (.leaf ⟨-3,11⟩ ⟨134,56⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨1,6⟩ ⟨84,-4⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,4⟩ ⟨60,24⟩ ⟨0,0⟩ 3))) (.splitX3 (.leaf ⟨0,1⟩ ⟨21,2⟩ ⟨0,0⟩ 5) (.leaf ⟨0,1⟩ ⟨29,4⟩ ⟨0,0⟩ 3)))
private theorem c_38 : checkTwoVarTree true (376832) (868352) (16384) (16384) (-163840) (933888) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitX2 t_37 t_38
private theorem c_39 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-163840) (933888) (32768) (16384) t_39 = true := combine_splitX2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-1,3⟩ ⟨41,10⟩ ⟨0,0⟩ 4))) (.splitX2 (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨32,1⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨-1,3⟩ ⟨40,16⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,3⟩ ⟨51,16⟩ ⟨0,0⟩ 3))))))
private theorem c_40 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-163840) (966656) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY3 t_39 t_40
private theorem c_41 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-163840) (950272) (32768) (32768) t_41 = true := combine_splitY3 (by decide) c_39 c_40
private def t_42 : TwoVarTree := (.splitY3 (.leaf ⟨0,2⟩ ⟨55,6⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨32,3⟩ ⟨0,0⟩ 4)) (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨35,1⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨18,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,2⟩ ⟨37,1⟩ ⟨0,0⟩ 5))))
private theorem c_42 : checkTwoVarTree true (344064) (892928) (16384) (8192) (-163840) (950272) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY3 (.leaf ⟨0,1⟩ ⟨200,84⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨47,7⟩ ⟨0,0⟩ 3) (.leaf ⟨0,2⟩ ⟨55,6⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨32,3⟩ ⟨0,0⟩ 4)))
private theorem c_43 : checkTwoVarTree true (344064) (909312) (16384) (8192) (-163840) (950272) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitY2 t_42 t_43
private theorem c_44 : checkTwoVarTree true (344064) (901120) (16384) (16384) (-163840) (950272) (32768) (32768) t_44 = true := combine_splitY2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨-1,3⟩ ⟨212,72⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨18,0⟩ ⟨0,0⟩ 7) (.leaf ⟨0,2⟩ ⟨55,6⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨1,6⟩ ⟨160,44⟩ ⟨0,0⟩ 3) (.leaf ⟨1,5⟩ ⟨160,32⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,5⟩ ⟨204,40⟩ ⟨0,0⟩ 5)))
private theorem c_45 : checkTwoVarTree true (376832) (901120) (16384) (16384) (-163840) (950272) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitX2 t_44 t_45
private theorem c_46 : checkTwoVarTree true (360448) (901120) (32768) (16384) (-163840) (950272) (32768) (32768) t_46 = true := combine_splitX2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitY2 t_41 t_46
private theorem c_47 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-163840) (950272) (32768) (32768) t_47 = true := combine_splitY2 (by decide) c_41 c_46
private def t_48 : TwoVarTree := .splitX2 t_34 t_47
private theorem c_48 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-163840) (950272) (32768) (32768) t_48 = true := combine_splitX2 (by decide) c_34 c_47
private def t_49 : TwoVarTree := .splitY2 t_25 t_48
private theorem c_49 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-163840) (950272) (32768) (32768) t_49 = true := combine_splitY2 (by decide) c_25 c_48
private def t_50 : TwoVarTree := .splitX3 t_24 t_49
private theorem c_50 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-196608) (950272) (65536) (32768) t_50 = true := combine_splitX3 (by decide) c_24 c_49
private def t_51 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨55,8⟩ ⟨0,0⟩ 3)))))) (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨55,6⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,2⟩ ⟨55,8⟩ ⟨0,0⟩ 5)))))) .skip))))
private theorem c_51 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-196608) (1015808) (65536) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitY3 t_50 t_51
private theorem c_52 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-196608) (983040) (65536) (65536) t_52 = true := combine_splitY3 (by decide) c_50 c_51
private def t_53 : TwoVarTree := (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-4⟩ 4))))))
private theorem c_53 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-229376) (933888) (32768) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY2 .skip (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨106,0⟩ ⟨0,-5⟩ 3))) (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨108,32⟩ ⟨1,-6⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨58,4⟩ ⟨0,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨144,8⟩ ⟨0,-7⟩ 3)))))
private theorem c_54 : checkTwoVarTree true (409600) (835584) (16384) (16384) (-229376) (933888) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨92,-24⟩ ⟨-1,-3⟩ 6) (.leaf ⟨0,0⟩ ⟨126,-8⟩ ⟨-1,-3⟩ 3))) (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨124,-2⟩ ⟨-1,-4⟩ 3)) (.leaf ⟨0,0⟩ ⟨152,0⟩ ⟨-1,-4⟩ 4))) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨140,-16⟩ ⟨-1,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨114,16⟩ ⟨1,-4⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨160,0⟩ ⟨0,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨100,16⟩ ⟨1,-4⟩ 3))))
private theorem c_55 : checkTwoVarTree true (442368) (835584) (16384) (16384) (-229376) (933888) (32768) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitX2 t_54 t_55
private theorem c_56 : checkTwoVarTree true (425984) (835584) (32768) (16384) (-229376) (933888) (32768) (16384) t_56 = true := combine_splitX2 (by decide) c_54 c_55
private def t_57 : TwoVarTree := .splitY2 t_53 t_56
private theorem c_57 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-229376) (933888) (32768) (16384) t_57 = true := combine_splitY2 (by decide) c_53 c_56
private def t_58 : TwoVarTree := .skip
private theorem c_58 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-229376) (966656) (32768) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitY3 t_57 t_58
private theorem c_59 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-229376) (950272) (32768) (32768) t_59 = true := combine_splitY3 (by decide) c_57 c_58
private def t_60 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,11⟩ ⟨160,0⟩ ⟨1,-5⟩ 3))) (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨3,11⟩ ⟨114,-8⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 (.leaf ⟨4,11⟩ ⟨142,-16⟩ ⟨1,-7⟩ 7) (.leaf ⟨2,4⟩ ⟨138,32⟩ ⟨1,-6⟩ 3))))))
private theorem c_60 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-163840) (933888) (32768) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨2,11⟩ ⟨194,0⟩ ⟨1,-9⟩ 5))) (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨4,11⟩ ⟨124,-16⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.splitY3 (.leaf ⟨4,11⟩ ⟨120,-16⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨2,8⟩ ⟨202,30⟩ ⟨1,-10⟩ 4))))
private theorem c_61 : checkTwoVarTree true (409600) (827392) (16384) (8192) (-163840) (933888) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,4⟩ ⟨142,32⟩ ⟨1,-6⟩ 2) .skip) (.leaf ⟨3,11⟩ ⟨126,-4⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,4⟩ ⟨144,32⟩ ⟨1,-6⟩ 4)) (.splitX2 (.leaf ⟨3,11⟩ ⟨136,0⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,6⟩ ⟨76,28⟩ ⟨0,0⟩ 3)))
private theorem c_62 : checkTwoVarTree true (409600) (843776) (16384) (8192) (-163840) (933888) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY2 t_61 t_62
private theorem c_63 : checkTwoVarTree true (409600) (835584) (16384) (16384) (-163840) (933888) (32768) (16384) t_63 = true := combine_splitY2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨122,0⟩ ⟨-1,-5⟩ 5) (.leaf ⟨0,0⟩ ⟨140,0⟩ ⟨-1,-5⟩ 3)) (.leaf ⟨0,0⟩ ⟨132,32⟩ ⟨1,-5⟩ 4)) (.splitX2 (.leaf ⟨3,11⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.leaf ⟨3,11⟩ ⟨144,-8⟩ ⟨0,0⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨100,7⟩ ⟨0,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨194,-26⟩ ⟨-1,-4⟩ 2)) (.leaf ⟨-1,6⟩ ⟨110,50⟩ ⟨0,0⟩ 4)))
private theorem c_64 : checkTwoVarTree true (442368) (835584) (16384) (16384) (-163840) (933888) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX2 t_63 t_64
private theorem c_65 : checkTwoVarTree true (425984) (835584) (32768) (16384) (-163840) (933888) (32768) (16384) t_65 = true := combine_splitX2 (by decide) c_63 c_64
private def t_66 : TwoVarTree := .splitY2 t_60 t_65
private theorem c_66 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-163840) (933888) (32768) (16384) t_66 = true := combine_splitY2 (by decide) c_60 c_65
private def t_67 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨-1,-5⟩ 3)))))) (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨3,12⟩ ⟨128,0⟩ ⟨0,0⟩ 7)) (.splitY2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨-1,-3⟩ 6) (.leaf ⟨0,2⟩ ⟨86,42⟩ ⟨1,-3⟩ 3)))))))
private theorem c_67 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-163840) (966656) (32768) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY3 t_66 t_67
private theorem c_68 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-163840) (950272) (32768) (32768) t_68 = true := combine_splitY3 (by decide) c_66 c_67
private def t_69 : TwoVarTree := .splitX3 t_59 t_68
private theorem c_69 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-196608) (950272) (65536) (32768) t_69 = true := combine_splitX3 (by decide) c_59 c_68
private def t_70 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨200,-32⟩ ⟨-1,-6⟩ 3)))) (.splitX3 (.splitX2 (.leaf ⟨2,4⟩ ⟨158,-10⟩ ⟨1,-7⟩ 5) (.leaf ⟨4,11⟩ ⟨200,-38⟩ ⟨0,-4⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨184,8⟩ ⟨1,-8⟩ 6) (.leaf ⟨2,3⟩ ⟨158,-22⟩ ⟨0,-5⟩ 3))))
private theorem c_70 : checkTwoVarTree true (475136) (802816) (16384) (16384) (-229376) (933888) (32768) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨2,4⟩ ⟨166,22⟩ ⟨2,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨32,-10⟩ ⟨0,-1⟩ 6)) (.splitX2 (.leaf ⟨0,0⟩ ⟨152,-16⟩ ⟨-1,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨130,16⟩ ⟨1,-3⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨140,-16⟩ ⟨0,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨160,-38⟩ ⟨0,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨32,0⟩ ⟨0,-1⟩ 3)))
private theorem c_71 : checkTwoVarTree true (507904) (802816) (16384) (16384) (-229376) (933888) (32768) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitX2 t_70 t_71
private theorem c_72 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-229376) (933888) (32768) (16384) t_72 = true := combine_splitX2 (by decide) c_70 c_71
private def t_73 : TwoVarTree := (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨124,-10⟩ ⟨0,-3⟩ 4)))))
private theorem c_73 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-229376) (966656) (32768) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitY3 t_72 t_73
private theorem c_74 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-229376) (950272) (32768) (32768) t_74 = true := combine_splitY3 (by decide) c_72 c_73
private def t_75 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨4,11⟩ ⟨184,-16⟩ ⟨1,-6⟩ 2) .skip)) (.splitY2 (.leaf ⟨0,0⟩ ⟨112,-8⟩ ⟨-1,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨0,-5⟩ 3))) (.splitX2 (.splitY2 .skip (.leaf ⟨4,11⟩ ⟨152,-16⟩ ⟨1,-7⟩ 4)) (.splitY2 (.leaf ⟨5,11⟩ ⟨196,-26⟩ ⟨0,-6⟩ 3) (.leaf ⟨0,0⟩ ⟨74,0⟩ ⟨0,-3⟩ 3)))) .skip)
private theorem c_75 : checkTwoVarTree true (475136) (794624) (16384) (8192) (-163840) (950272) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨124,0⟩ ⟨0,-5⟩ 5) (.leaf ⟨0,0⟩ ⟨130,-14⟩ ⟨0,-5⟩ 3)) (.splitX2 (.leaf ⟨2,4⟩ ⟨140,16⟩ ⟨1,-6⟩ 4) (.leaf ⟨0,0⟩ ⟨104,0⟩ ⟨0,-3⟩ 3))) .skip)
private theorem c_76 : checkTwoVarTree true (475136) (811008) (16384) (8192) (-163840) (950272) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitY2 t_75 t_76
private theorem c_77 : checkTwoVarTree true (475136) (802816) (16384) (16384) (-163840) (950272) (32768) (32768) t_77 = true := combine_splitY2 (by decide) c_75 c_76
private def t_78 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨152,-16⟩ ⟨-1,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨124,16⟩ ⟨1,-3⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨144,32⟩ ⟨1,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨176,16⟩ ⟨1,-4⟩ 3))) .skip) (.splitY3 (.leaf ⟨5,11⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨160,-16⟩ ⟨-1,-3⟩ 4)) (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨92,0⟩ ⟨0,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨136,16⟩ ⟨1,-4⟩ 4)))))
private theorem c_78 : checkTwoVarTree true (507904) (802816) (16384) (16384) (-163840) (950272) (32768) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitX2 t_77 t_78
private theorem c_79 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-163840) (950272) (32768) (32768) t_79 = true := combine_splitX2 (by decide) c_77 c_78
private def t_80 : TwoVarTree := .splitX3 t_74 t_79
private theorem c_80 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-196608) (950272) (65536) (32768) t_80 = true := combine_splitX3 (by decide) c_74 c_79
private def t_81 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨152,-16⟩ ⟨-1,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨44,-4⟩ ⟨0,-1⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨112,16⟩ ⟨1,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨44,-4⟩ ⟨0,-1⟩ 2))) .skip)
private theorem c_81 : checkTwoVarTree true (475136) (827392) (16384) (8192) (-229376) (950272) (32768) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨164,4⟩ ⟨1,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨196,-8⟩ ⟨1,-5⟩ 3)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨128,8⟩ ⟨1,-4⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨140,-16⟩ ⟨-1,-4⟩ 5) (.leaf ⟨0,0⟩ ⟨126,16⟩ ⟨1,-4⟩ 3))))
private theorem c_82 : checkTwoVarTree true (475136) (843776) (16384) (8192) (-229376) (950272) (32768) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitY2 t_81 t_82
private theorem c_83 : checkTwoVarTree true (475136) (835584) (16384) (16384) (-229376) (950272) (32768) (32768) t_83 = true := combine_splitY2 (by decide) c_81 c_82
private def t_84 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨32,0⟩ ⟨0,-1⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨2,3⟩ ⟨200,-24⟩ ⟨1,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨128,8⟩ ⟨2,-5⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨33,-4⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨44,-8⟩ ⟨0,-1⟩ 3))))
private theorem c_84 : checkTwoVarTree true (507904) (827392) (16384) (8192) (-229376) (950272) (32768) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨90,-36⟩ ⟨0,-1⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨36,-8⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨92,-27⟩ ⟨0,-2⟩ 2)) (.leaf ⟨0,0⟩ ⟨88,-21⟩ ⟨0,-2⟩ 5)))
private theorem c_85 : checkTwoVarTree true (507904) (843776) (16384) (8192) (-229376) (950272) (32768) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitY2 t_84 t_85
private theorem c_86 : checkTwoVarTree true (507904) (835584) (16384) (16384) (-229376) (950272) (32768) (32768) t_86 = true := combine_splitY2 (by decide) c_84 c_85
private def t_87 : TwoVarTree := .splitX2 t_83 t_86
private theorem c_87 : checkTwoVarTree true (491520) (835584) (32768) (16384) (-229376) (950272) (32768) (32768) t_87 = true := combine_splitX2 (by decide) c_83 c_86
private def t_88 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-5⟩ 4) (.leaf ⟨0,2⟩ ⟨36,9⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨128,16⟩ ⟨1,-5⟩ 3))) (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨118,22⟩ ⟨1,-6⟩ 6)) (.splitY2 (.leaf ⟨0,0⟩ ⟨124,16⟩ ⟨1,-6⟩ 4) (.leaf ⟨0,0⟩ ⟨140,16⟩ ⟨1,-6⟩ 3)))))
private theorem c_88 : checkTwoVarTree true (475136) (827392) (16384) (8192) (-163840) (950272) (32768) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitY3 (.leaf ⟨0,1⟩ ⟨64,3⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨124,20⟩ ⟨1,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨136,8⟩ ⟨1,-5⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨138,18⟩ ⟨1,-6⟩ 4) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨1,-7⟩ 3))))
private theorem c_89 : checkTwoVarTree true (475136) (843776) (16384) (8192) (-163840) (950272) (32768) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitY2 t_88 t_89
private theorem c_90 : checkTwoVarTree true (475136) (835584) (16384) (16384) (-163840) (950272) (32768) (32768) t_90 = true := combine_splitY2 (by decide) c_88 c_89
private def t_91 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨70,6⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-5⟩ 7) (.splitX2 (.leaf ⟨0,0⟩ ⟨44,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨140,-32⟩ ⟨0,-3⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨180,-52⟩ ⟨0,-5⟩ 4) (.leaf ⟨1,2⟩ ⟨72,6⟩ ⟨0,0⟩ 3))))
private theorem c_91 : checkTwoVarTree true (507904) (835584) (16384) (16384) (-163840) (950272) (32768) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitX2 t_90 t_91
private theorem c_92 : checkTwoVarTree true (491520) (835584) (32768) (16384) (-163840) (950272) (32768) (32768) t_92 = true := combine_splitX2 (by decide) c_90 c_91
private def t_93 : TwoVarTree := .splitX3 t_87 t_92
private theorem c_93 : checkTwoVarTree true (491520) (835584) (32768) (16384) (-196608) (950272) (65536) (32768) t_93 = true := combine_splitX3 (by decide) c_87 c_92
private def t_94 : TwoVarTree := .splitY2 t_80 t_93
private theorem c_94 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-196608) (950272) (65536) (32768) t_94 = true := combine_splitY2 (by decide) c_80 c_93
private def t_95 : TwoVarTree := .splitX2 t_69 t_94
private theorem c_95 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-196608) (950272) (65536) (32768) t_95 = true := combine_splitX2 (by decide) c_69 c_94
private def t_96 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨170,-16⟩ ⟨-2,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-5⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨144,32⟩ ⟨1,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨160,0⟩ ⟨0,-7⟩ 3))) .skip)
private theorem c_96 : checkTwoVarTree true (409600) (860160) (16384) (8192) (-229376) (950272) (32768) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨166,18⟩ ⟨1,-6⟩ 4) (.leaf ⟨0,3⟩ ⟨70,12⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨120,16⟩ ⟨1,-6⟩ 5)) (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨164,-16⟩ ⟨-2,-7⟩ 3)) (.leaf ⟨0,0⟩ ⟨132,20⟩ ⟨1,-7⟩ 4))))
private theorem c_97 : checkTwoVarTree true (409600) (876544) (16384) (8192) (-229376) (950272) (32768) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := .splitY2 t_96 t_97
private theorem c_98 : checkTwoVarTree true (409600) (868352) (16384) (16384) (-229376) (950272) (32768) (32768) t_98 = true := combine_splitY2 (by decide) c_96 c_97
private def t_99 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨120,-8⟩ ⟨0,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨212,-20⟩ ⟨0,-5⟩ 3)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨156,-16⟩ ⟨-1,-4⟩ 3))) (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨0,-7⟩ 3)) (.leaf ⟨0,0⟩ ⟨172,-16⟩ ⟨-1,-5⟩ 3))))
private theorem c_99 : checkTwoVarTree true (442368) (860160) (16384) (8192) (-229376) (950272) (32768) (32768) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨212,-32⟩ ⟨0,-3⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨86,0⟩ ⟨0,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨112,-8⟩ ⟨0,-3⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨164,16⟩ ⟨1,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨208,-20⟩ ⟨0,-5⟩ 3))))
private theorem c_100 : checkTwoVarTree true (442368) (876544) (16384) (8192) (-229376) (950272) (32768) (32768) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitY2 t_99 t_100
private theorem c_101 : checkTwoVarTree true (442368) (868352) (16384) (16384) (-229376) (950272) (32768) (32768) t_101 = true := combine_splitY2 (by decide) c_99 c_100
private def t_102 : TwoVarTree := .splitX2 t_98 t_101
private theorem c_102 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-229376) (950272) (32768) (32768) t_102 = true := combine_splitX2 (by decide) c_98 c_101
private def t_103 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨-3,12⟩ ⟨184,72⟩ ⟨0,0⟩ 7) (.leaf ⟨0,1⟩ ⟨21,3⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨136,32⟩ ⟨1,-8⟩ 7))) (.splitX2 (.splitY2 .skip (.leaf ⟨-3,12⟩ ⟨148,60⟩ ⟨0,0⟩ 8)) (.splitY2 (.splitY3 (.leaf ⟨-3,12⟩ ⟨176,64⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨0,1⟩ ⟨15,3⟩ ⟨0,0⟩ 3)))))
private theorem c_103 : checkTwoVarTree true (409600) (860160) (16384) (8192) (-163840) (950272) (32768) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := (.splitY3 (.leaf ⟨1,4⟩ ⟨200,60⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨-3,12⟩ ⟨154,52⟩ ⟨0,0⟩ 5) (.leaf ⟨0,4⟩ ⟨66,7⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨160,40⟩ ⟨2,-9⟩ 4)) (.splitX2 (.leaf ⟨0,2⟩ ⟨34,1⟩ ⟨0,0⟩ 4) (.leaf ⟨0,4⟩ ⟨83,8⟩ ⟨0,0⟩ 3))))
private theorem c_104 : checkTwoVarTree true (409600) (876544) (16384) (8192) (-163840) (950272) (32768) (32768) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitY2 t_103 t_104
private theorem c_105 : checkTwoVarTree true (409600) (868352) (16384) (16384) (-163840) (950272) (32768) (32768) t_105 = true := combine_splitY2 (by decide) c_103 c_104
private def t_106 : TwoVarTree := (.splitY3 (.leaf ⟨0,5⟩ ⟨160,84⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨160,36⟩ ⟨1,-8⟩ 4) (.leaf ⟨0,0⟩ ⟨176,34⟩ ⟨1,-8⟩ 3)) (.leaf ⟨2,2⟩ ⟨212,-2⟩ ⟨0,-7⟩ 3)) (.splitX2 (.leaf ⟨-1,6⟩ ⟨94,48⟩ ⟨0,0⟩ 5) (.leaf ⟨0,2⟩ ⟨40,9⟩ ⟨0,0⟩ 3))))
private theorem c_106 : checkTwoVarTree true (442368) (860160) (16384) (8192) (-163840) (950272) (32768) (32768) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := (.splitY3 (.leaf ⟨2,1⟩ ⟨208,-68⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨2,4⟩ ⟨214,0⟩ ⟨1,-5⟩ 5) (.leaf ⟨0,1⟩ ⟨35,4⟩ ⟨0,0⟩ 3)))
private theorem c_107 : checkTwoVarTree true (442368) (876544) (16384) (8192) (-163840) (950272) (32768) (32768) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := .splitY2 t_106 t_107
private theorem c_108 : checkTwoVarTree true (442368) (868352) (16384) (16384) (-163840) (950272) (32768) (32768) t_108 = true := combine_splitY2 (by decide) c_106 c_107
private def t_109 : TwoVarTree := .splitX2 t_105 t_108
private theorem c_109 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-163840) (950272) (32768) (32768) t_109 = true := combine_splitX2 (by decide) c_105 c_108
private def t_110 : TwoVarTree := .splitX3 t_102 t_109
private theorem c_110 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-196608) (950272) (65536) (32768) t_110 = true := combine_splitX3 (by decide) c_102 c_109
private def t_111 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨136,24⟩ ⟨1,-6⟩ 3) (.leaf ⟨0,0⟩ ⟨152,16⟩ ⟨1,-6⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨152,48⟩ ⟨2,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨74,3⟩ ⟨0,-2⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨186,8⟩ ⟨1,-6⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3))))
private theorem c_111 : checkTwoVarTree true (409600) (901120) (16384) (16384) (-229376) (950272) (32768) (32768) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,-16⟩ ⟨0,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨104,-19⟩ ⟨0,-2⟩ 3))) (.leaf ⟨0,0⟩ ⟨208,-32⟩ ⟨0,-3⟩ 4))
private theorem c_112 : checkTwoVarTree true (442368) (901120) (16384) (16384) (-229376) (950272) (32768) (32768) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := .splitX2 t_111 t_112
private theorem c_113 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-229376) (950272) (32768) (32768) t_113 = true := combine_splitX2 (by decide) c_111 c_112
private def t_114 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨0,1⟩ ⟨30,3⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨0,1⟩ ⟨200,12⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨0,1⟩ ⟨64,3⟩ ⟨0,0⟩ 4) (.leaf ⟨2,1⟩ ⟨212,-72⟩ ⟨0,0⟩ 2)))
private theorem c_114 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-163840) (950272) (32768) (32768) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := .splitX3 t_113 t_114
private theorem c_115 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-196608) (950272) (65536) (32768) t_115 = true := combine_splitX3 (by decide) c_113 c_114
private def t_116 : TwoVarTree := .splitY2 t_110 t_115
private theorem c_116 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-196608) (950272) (65536) (32768) t_116 = true := combine_splitY2 (by decide) c_110 c_115
private def t_117 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨148,2⟩ ⟨1,-3⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨132,16⟩ ⟨1,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨140,0⟩ ⟨1,-4⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨168,16⟩ ⟨1,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨1,-5⟩ 2)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨0,0⟩ ⟨112,-32⟩ ⟨0,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨212,26⟩ ⟨3,-7⟩ 3))))
private theorem c_117 : checkTwoVarTree true (475136) (868352) (16384) (16384) (-229376) (950272) (32768) (32768) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨32,0⟩ ⟨0,-1⟩ 4)) (.leaf ⟨0,0⟩ ⟨90,-35⟩ ⟨0,-1⟩ 4))
private theorem c_118 : checkTwoVarTree true (507904) (868352) (16384) (16384) (-229376) (950272) (32768) (32768) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := .splitX2 t_117 t_118
private theorem c_119 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-229376) (950272) (32768) (32768) t_119 = true := combine_splitX2 (by decide) c_117 c_118
private def t_120 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨2,1⟩ ⟨204,-68⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨192,-6⟩ ⟨1,-6⟩ 5) (.leaf ⟨1,1⟩ ⟨64,-1⟩ ⟨0,0⟩ 4))) (.leaf ⟨0,0⟩ ⟨144,-62⟩ ⟨-1,-1⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨112,-34⟩ ⟨0,-1⟩ 5) (.leaf ⟨3,3⟩ ⟨208,-68⟩ ⟨0,0⟩ 2)))
private theorem c_120 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-163840) (950272) (32768) (32768) t_120 = true := by decide +kernel
private def t_121 : TwoVarTree := .splitX3 t_119 t_120
private theorem c_121 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-196608) (950272) (65536) (32768) t_121 = true := combine_splitX3 (by decide) c_119 c_120
private def t_122 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨150,6⟩ ⟨1,-3⟩ 7) (.leaf ⟨1,1⟩ ⟨212,-68⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,1⟩ ⟨212,-60⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨2,1⟩ ⟨212,-68⟩ ⟨0,0⟩ 3) (.leaf ⟨3,3⟩ ⟨212,-60⟩ ⟨0,0⟩ 2)))
private theorem c_122 : checkTwoVarTree true (491520) (901120) (32768) (16384) (-196608) (950272) (65536) (32768) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := .splitY2 t_121 t_122
private theorem c_123 : checkTwoVarTree true (491520) (884736) (32768) (32768) (-196608) (950272) (65536) (32768) t_123 = true := combine_splitY2 (by decide) c_121 c_122
private def t_124 : TwoVarTree := .splitX2 t_116 t_123
private theorem c_124 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-196608) (950272) (65536) (32768) t_124 = true := combine_splitX2 (by decide) c_116 c_123
private def t_125 : TwoVarTree := .splitY2 t_95 t_124
private theorem c_125 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-196608) (950272) (65536) (32768) t_125 = true := combine_splitY2 (by decide) c_95 c_124
private def t_126 : TwoVarTree := (.splitX3 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨176,-24⟩ ⟨0,-5⟩ 4)) (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨128,4⟩ ⟨1,-6⟩ 3)) (.leaf ⟨0,0⟩ ⟨40,-4⟩ ⟨0,-1⟩ 4)))))) .skip)))
private theorem c_126 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-196608) (1015808) (65536) (32768) t_126 = true := by decide +kernel
private def t_127 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitX2 .skip (.splitY2 .skip (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨208,24⟩ ⟨1,-9⟩ 3))) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,4⟩ ⟨202,40⟩ ⟨2,-7⟩ 3)))))) .skip))
private theorem c_127 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-196608) (1015808) (65536) (32768) t_127 = true := by decide +kernel
private def t_128 : TwoVarTree := (.splitY2 .skip (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨130,16⟩ ⟨1,-6⟩ 4)) (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨79,2⟩ ⟨0,-4⟩ 3)) (.leaf ⟨0,0⟩ ⟨138,32⟩ ⟨2,-7⟩ 3))) .skip))
private theorem c_128 : checkTwoVarTree true (409600) (901120) (16384) (16384) (-229376) (1015808) (32768) (32768) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨120,0⟩ ⟨1,-6⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨138,16⟩ ⟨1,-7⟩ 6) (.leaf ⟨0,0⟩ ⟨39,-5⟩ ⟨0,-2⟩ 3))) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨130,2⟩ ⟨1,-6⟩ 3) (.leaf ⟨0,0⟩ ⟨37,-5⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨200,-6⟩ ⟨1,-8⟩ 5)) .skip))
private theorem c_129 : checkTwoVarTree true (442368) (901120) (16384) (16384) (-229376) (1015808) (32768) (32768) t_129 = true := by decide +kernel
private def t_130 : TwoVarTree := .splitX2 t_128 t_129
private theorem c_130 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-229376) (1015808) (32768) (32768) t_130 = true := combine_splitX2 (by decide) c_128 c_129
private def t_131 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨144,36⟩ ⟨2,-9⟩ 4))) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-2,4⟩ ⟨146,82⟩ ⟨2,-3⟩ 3)))) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨72,9⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨29,3⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨0,1⟩ ⟨32,2⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) .skip))
private theorem c_131 : checkTwoVarTree true (409600) (901120) (16384) (16384) (-163840) (1015808) (32768) (32768) t_131 = true := by decide +kernel
private def t_132 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨160,32⟩ ⟨2,-9⟩ 5) (.leaf ⟨0,0⟩ ⟨71,-2⟩ ⟨0,-2⟩ 3)) (.splitX2 (.leaf ⟨0,4⟩ ⟨204,66⟩ ⟨3,-7⟩ 3) (.leaf ⟨0,4⟩ ⟨166,50⟩ ⟨2,-3⟩ 3))) .skip) (.splitY3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 7) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨2,4⟩ ⟨218,12⟩ ⟨4,-7⟩ 3)))))
private theorem c_132 : checkTwoVarTree true (442368) (901120) (16384) (16384) (-163840) (1015808) (32768) (32768) t_132 = true := by decide +kernel
private def t_133 : TwoVarTree := .splitX2 t_131 t_132
private theorem c_133 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-163840) (1015808) (32768) (32768) t_133 = true := combine_splitX2 (by decide) c_131 c_132
private def t_134 : TwoVarTree := .splitX3 t_130 t_133
private theorem c_134 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-196608) (1015808) (65536) (32768) t_134 = true := combine_splitX3 (by decide) c_130 c_133
private def t_135 : TwoVarTree := .splitY2 t_127 t_134
private theorem c_135 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-196608) (1015808) (65536) (32768) t_135 = true := combine_splitY2 (by decide) c_127 c_134
private def t_136 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨120,4⟩ ⟨1,-4⟩ 6)) (.splitX2 (.leaf ⟨0,0⟩ ⟨152,-32⟩ ⟨-1,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨1,-5⟩ 3))) .skip)) (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨184,0⟩ ⟨1,-4⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨106,2⟩ ⟨1,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨176,-46⟩ ⟨0,-5⟩ 3))) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨132,-16⟩ ⟨1,-4⟩ 6) (.leaf ⟨0,0⟩ ⟨184,-26⟩ ⟨1,-5⟩ 4)) .skip)))
private theorem c_136 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-229376) (1015808) (32768) (32768) t_136 = true := by decide +kernel
private def t_137 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,16⟩ ⟨1,-5⟩ 5)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨130,8⟩ ⟨1,-6⟩ 5))) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨136,42⟩ ⟨2,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨192,0⟩ ⟨1,-6⟩ 3)) (.splitX2 (.leaf ⟨2,4⟩ ⟨212,-2⟩ ⟨1,-7⟩ 3) (.leaf ⟨0,2⟩ ⟨70,9⟩ ⟨0,0⟩ 3))) .skip))
private theorem c_137 : checkTwoVarTree true (475136) (868352) (16384) (16384) (-163840) (1015808) (32768) (32768) t_137 = true := by decide +kernel
private def t_138 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨132,0⟩ ⟨1,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨192,-24⟩ ⟨1,-6⟩ 2)) (.splitX2 (.leaf ⟨0,0⟩ ⟨37,-4⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-32⟩ ⟨1,-7⟩ 2))) .skip) (.splitY3 (.leaf ⟨0,1⟩ ⟨64,1⟩ ⟨0,0⟩ 7) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨192,-28⟩ ⟨2,-7⟩ 2)))))
private theorem c_138 : checkTwoVarTree true (507904) (868352) (16384) (16384) (-163840) (1015808) (32768) (32768) t_138 = true := by decide +kernel
private def t_139 : TwoVarTree := .splitX2 t_137 t_138
private theorem c_139 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-163840) (1015808) (32768) (32768) t_139 = true := combine_splitX2 (by decide) c_137 c_138
private def t_140 : TwoVarTree := .splitX3 t_136 t_139
private theorem c_140 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-196608) (1015808) (65536) (32768) t_140 = true := combine_splitX3 (by decide) c_136 c_139
private def t_141 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨104,-16⟩ ⟨0,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨172,0⟩ ⟨1,-4⟩ 2)) (.leaf ⟨0,0⟩ ⟨192,-44⟩ ⟨0,-5⟩ 5)) .skip) (.splitY3 (.leaf ⟨0,0⟩ ⟨69,-7⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨148,-56⟩ ⟨1,-5⟩ 5))) (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-5⟩ 7) (.leaf ⟨0,0⟩ ⟨200,24⟩ ⟨5,-6⟩ 4)))
private theorem c_141 : checkTwoVarTree true (491520) (901120) (32768) (16384) (-229376) (1015808) (32768) (32768) t_141 = true := by decide +kernel
private def t_142 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨184,-34⟩ ⟨0,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨184,-24⟩ ⟨1,-4⟩ 3)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨2,-7⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨154,30⟩ ⟨3,-3⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨188,-36⟩ ⟨2,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨154,4⟩ ⟨3,-5⟩ 3))))
private theorem c_142 : checkTwoVarTree true (475136) (901120) (16384) (16384) (-163840) (1015808) (32768) (32768) t_142 = true := by decide +kernel
private def t_143 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,2⟩ ⟨154,20⟩ ⟨3,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨154,-4⟩ ⟨3,-5⟩ 7)) (.leaf ⟨0,0⟩ ⟨152,12⟩ ⟨3,-3⟩ 4))
private theorem c_143 : checkTwoVarTree true (507904) (901120) (16384) (16384) (-163840) (1015808) (32768) (32768) t_143 = true := by decide +kernel
private def t_144 : TwoVarTree := .splitX2 t_142 t_143
private theorem c_144 : checkTwoVarTree true (491520) (901120) (32768) (16384) (-163840) (1015808) (32768) (32768) t_144 = true := combine_splitX2 (by decide) c_142 c_143
private def t_145 : TwoVarTree := .splitX3 t_141 t_144
private theorem c_145 : checkTwoVarTree true (491520) (901120) (32768) (16384) (-196608) (1015808) (65536) (32768) t_145 = true := combine_splitX3 (by decide) c_141 c_144
private def t_146 : TwoVarTree := .splitY2 t_140 t_145
private theorem c_146 : checkTwoVarTree true (491520) (884736) (32768) (32768) (-196608) (1015808) (65536) (32768) t_146 = true := combine_splitY2 (by decide) c_140 c_145
private def t_147 : TwoVarTree := .splitX2 t_135 t_146
private theorem c_147 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-196608) (1015808) (65536) (32768) t_147 = true := combine_splitX2 (by decide) c_135 c_146
private def t_148 : TwoVarTree := .splitY2 t_126 t_147
private theorem c_148 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-196608) (1015808) (65536) (32768) t_148 = true := combine_splitY2 (by decide) c_126 c_147
private def t_149 : TwoVarTree := .splitY3 t_125 t_148
private theorem c_149 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-196608) (983040) (65536) (65536) t_149 = true := combine_splitY3 (by decide) c_125 c_148
private def t_150 : TwoVarTree := .splitX2 t_52 t_149
private theorem c_150 : checkTwoVarTree true (393216) (851968) (131072) (65536) (-196608) (983040) (65536) (65536) t_150 = true := combine_splitX2 (by decide) c_52 c_149

def s3_tree_296 : TwoVarTree := t_150
theorem s3_cert_296 : checkTwoVarTree true (393216) (851968) (131072) (65536) (-196608) (983040) (65536) (65536) s3_tree_296 = true := c_150

end DualSmale
