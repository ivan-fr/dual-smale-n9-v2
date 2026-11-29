import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-884736) (557056) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-819200) (557056) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨122,48⟩ ⟨1,-4⟩ 5)))) .skip)))
private theorem c_2 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-835584) (540672) (16384) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .skip
private theorem c_3 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-802816) (540672) (16384) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨-4,63⟩ ⟨128,0⟩ ⟨0,0⟩ 5))) .skip) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨188,48⟩ ⟨0,-8⟩ 7) .skip) (.leaf ⟨1,1⟩ ⟨200,28⟩ ⟨-1,-8⟩ 6)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨184,40⟩ ⟨-1,-9⟩ 6)) (.splitX3 .skip (.leaf ⟨-3,39⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-9⟩ 5) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨176,24⟩ ⟨-2,-9⟩ 5))))))
private theorem c_4 : checkTwoVarTree true (278528) (901120) (16384) (16384) (-802816) (540672) (16384) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,60⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨1,61⟩ ⟨142,-14⟩ ⟨0,0⟩ 6)) (.splitY2 (.splitY3 (.leaf ⟨3,31⟩ ⟨76,-4⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨3,18⟩ ⟨124,-48⟩ ⟨0,-1⟩ 3))) (.leaf ⟨1,19⟩ ⟨140,-36⟩ ⟨0,-1⟩ 6))
private theorem c_5 : checkTwoVarTree true (311296) (901120) (16384) (16384) (-802816) (540672) (16384) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (294912) (901120) (32768) (16384) (-802816) (540672) (16384) (16384) t_6 = true := combine_splitX2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitY2 t_3 t_6
private theorem c_7 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-802816) (540672) (16384) (16384) t_7 = true := combine_splitY2 (by decide) c_3 c_6
private def t_8 : TwoVarTree := .splitX3 t_2 t_7
private theorem c_8 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-819200) (540672) (32768) (16384) t_8 = true := combine_splitX3 (by decide) c_2 c_7
private def t_9 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨-3,13⟩ ⟨174,14⟩ ⟨1,-1⟩ 4))) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨0,3⟩ ⟨72,-4⟩ ⟨0,-1⟩ 3) (.splitY2 (.leaf ⟨0,1⟩ ⟨108,50⟩ ⟨1,-4⟩ 4) (.leaf ⟨1,20⟩ ⟨64,-6⟩ ⟨0,0⟩ 3)))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨158,50⟩ ⟨2,-9⟩ 3))))))))
private theorem c_9 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-819200) (573440) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY3 t_8 t_9
private theorem c_10 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-819200) (557056) (32768) (32768) t_10 = true := combine_splitY3 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .skip
private theorem c_11 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-835584) (540672) (16384) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨5,13⟩ ⟨112,-86⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,21⟩ ⟨130,-34⟩ ⟨0,-1⟩ 3))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨-1,10⟩ ⟨33,1⟩ ⟨0,0⟩ 5)))))
private theorem c_12 : checkTwoVarTree true (344064) (901120) (16384) (16384) (-835584) (540672) (16384) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨4,5⟩ ⟨96,-50⟩ ⟨0,-1⟩ 2)) .skip) (.splitY2 (.splitY3 (.leaf ⟨1,3⟩ ⟨93,-12⟩ ⟨0,-2⟩ 4) .skip) (.leaf ⟨1,31⟩ ⟨150,-36⟩ ⟨0,-1⟩ 4))) (.splitX2 (.leaf ⟨3,7⟩ ⟨106,-56⟩ ⟨0,-1⟩ 3) (.splitY2 (.leaf ⟨0,33⟩ ⟨170,-26⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,20⟩ ⟨72,0⟩ ⟨0,0⟩ 4))))
private theorem c_13 : checkTwoVarTree true (376832) (901120) (16384) (16384) (-835584) (540672) (16384) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (360448) (901120) (32768) (16384) (-835584) (540672) (16384) (16384) t_14 = true := combine_splitX2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitY2 t_11 t_14
private theorem c_15 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-835584) (540672) (16384) (16384) t_15 = true := combine_splitY2 (by decide) c_11 c_14
private def t_16 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨-9,60⟩ ⟨130,0⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 (.leaf ⟨-2,41⟩ ⟨128,-18⟩ ⟨0,-1⟩ 5) (.leaf ⟨-5,60⟩ ⟨128,-16⟩ ⟨0,0⟩ 6))))
private theorem c_16 : checkTwoVarTree true (344064) (868352) (16384) (16384) (-802816) (540672) (16384) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨2,5⟩ ⟨64,-16⟩ ⟨0,-1⟩ 3) .skip)) (.splitY2 (.leaf ⟨-9,25⟩ ⟨134,40⟩ ⟨1,0⟩ 3) (.splitY3 (.leaf ⟨3,8⟩ ⟨168,-16⟩ ⟨0,-4⟩ 4) .skip))) (.splitX2 (.splitY2 (.leaf ⟨3,59⟩ ⟨124,-14⟩ ⟨0,0⟩ 6) (.leaf ⟨1,31⟩ ⟨72,-8⟩ ⟨0,0⟩ 4)) (.leaf ⟨7,62⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_17 : checkTwoVarTree true (376832) (868352) (16384) (16384) (-802816) (540672) (16384) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX2 t_16 t_17
private theorem c_18 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-802816) (540672) (16384) (16384) t_18 = true := combine_splitX2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-5,31⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,22⟩ ⟨124,-14⟩ ⟨0,-1⟩ 3)) (.splitX2 (.leaf ⟨0,3⟩ ⟨218,86⟩ ⟨1,-4⟩ 3) (.leaf ⟨2,3⟩ ⟨130,-84⟩ ⟨0,-1⟩ 2))) (.splitY2 (.splitX2 (.leaf ⟨2,21⟩ ⟨142,-34⟩ ⟨0,-1⟩ 3) (.leaf ⟨3,40⟩ ⟨124,-4⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,8⟩ ⟨144,-20⟩ ⟨0,-1⟩ 3)))
private theorem c_19 : checkTwoVarTree true (360448) (901120) (32768) (16384) (-802816) (540672) (16384) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-802816) (540672) (16384) (16384) t_20 = true := combine_splitY2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitX3 t_15 t_20
private theorem c_21 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-819200) (540672) (32768) (16384) t_21 = true := combine_splitX3 (by decide) c_15 c_20
private def t_22 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,20⟩ ⟨124,-46⟩ ⟨0,-1⟩ 5) (.splitY2 (.leaf ⟨1,3⟩ ⟨72,-16⟩ ⟨0,-1⟩ 3) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨110,-36⟩ ⟨0,-1⟩ 2))))) .skip)))
private theorem c_22 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-835584) (573440) (16384) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-4,37⟩ ⟨154,-20⟩ ⟨0,-1⟩ 3)))) .skip))
private theorem c_23 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-802816) (573440) (16384) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨5,39⟩ ⟨126,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨-3,21⟩ ⟨112,-10⟩ ⟨0,-1⟩ 4)) .skip) (.splitX2 (.splitY2 (.leaf ⟨5,14⟩ ⟨116,-76⟩ ⟨0,-1⟩ 3) (.splitY3 (.leaf ⟨4,41⟩ ⟨144,-14⟩ ⟨0,0⟩ 3) (.leaf ⟨5,40⟩ ⟨142,-12⟩ ⟨0,0⟩ 7))) (.splitY2 (.leaf ⟨0,13⟩ ⟨114,-28⟩ ⟨0,-1⟩ 3) (.leaf ⟨-2,20⟩ ⟨74,7⟩ ⟨0,0⟩ 4))))
private theorem c_24 : checkTwoVarTree true (344064) (901120) (16384) (16384) (-802816) (573440) (16384) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,3⟩ ⟨86,-24⟩ ⟨0,-1⟩ 4) (.splitY2 (.leaf ⟨0,3⟩ ⟨218,90⟩ ⟨3,-3⟩ 2) (.leaf ⟨3,39⟩ ⟨124,-4⟩ ⟨0,0⟩ 5))) (.splitX2 (.leaf ⟨-1,40⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨-6,41⟩ ⟨152,12⟩ ⟨0,0⟩ 4)))
private theorem c_25 : checkTwoVarTree true (376832) (901120) (16384) (16384) (-802816) (573440) (16384) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX2 t_24 t_25
private theorem c_26 : checkTwoVarTree true (360448) (901120) (32768) (16384) (-802816) (573440) (16384) (16384) t_26 = true := combine_splitX2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitY2 t_23 t_26
private theorem c_27 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-802816) (573440) (16384) (16384) t_27 = true := combine_splitY2 (by decide) c_23 c_26
private def t_28 : TwoVarTree := .splitX3 t_22 t_27
private theorem c_28 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-819200) (573440) (32768) (16384) t_28 = true := combine_splitX3 (by decide) c_22 c_27
private def t_29 : TwoVarTree := .splitY3 t_21 t_28
private theorem c_29 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-819200) (557056) (32768) (32768) t_29 = true := combine_splitY3 (by decide) c_21 c_28
private def t_30 : TwoVarTree := .splitX2 t_10 t_29
private theorem c_30 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-819200) (557056) (32768) (32768) t_30 = true := combine_splitX2 (by decide) c_10 c_29
private def t_31 : TwoVarTree := .splitY2 t_1 t_30
private theorem c_31 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-819200) (557056) (32768) (32768) t_31 = true := combine_splitY2 (by decide) c_1 c_30
private def t_32 : TwoVarTree := .splitX3 t_0 t_31
private theorem c_32 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-851968) (557056) (65536) (32768) t_32 = true := combine_splitX3 (by decide) c_0 c_31
private def t_33 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨3,6⟩ ⟨112,-66⟩ ⟨0,-1⟩ 3))) .skip) (.splitY3 (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨168,10⟩ ⟨-1,-8⟩ 5)))) (.splitX2 (.splitY2 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨172,44⟩ ⟨0,-8⟩ 5)) (.leaf ⟨-1,40⟩ ⟨144,-20⟩ ⟨0,0⟩ 5)) (.splitY2 (.leaf ⟨-14,39⟩ ⟨136,48⟩ ⟨0,0⟩ 5) (.leaf ⟨1,1⟩ ⟨110,-40⟩ ⟨0,-1⟩ 2)))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,3⟩ ⟨112,-44⟩ ⟨0,-1⟩ 2)))))))) .skip))))
private theorem c_33 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-851968) (622592) (65536) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY3 t_32 t_33
private theorem c_34 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-851968) (589824) (65536) (65536) t_34 = true := combine_splitY3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨5,8⟩ ⟨152,-16⟩ ⟨1,-2⟩ 4)))) .skip)))) .skip))
private theorem c_35 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-884736) (557056) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,6⟩ ⟨184,-24⟩ ⟨0,-4⟩ 4)) (.leaf ⟨1,3⟩ ⟨80,-28⟩ ⟨0,-1⟩ 3))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨3,11⟩ ⟨118,-54⟩ ⟨0,-1⟩ 5)))) (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨1,2⟩ ⟨184,0⟩ ⟨1,-2⟩ 5) .skip) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨190,14⟩ ⟨1,-4⟩ 3)) .skip) (.splitY3 (.leaf ⟨0,2⟩ ⟨70,12⟩ ⟨1,-1⟩ 2) (.leaf ⟨0,1⟩ ⟨154,6⟩ ⟨1,-4⟩ 6)))) (.leaf ⟨-1,6⟩ ⟨160,48⟩ ⟨1,0⟩ 4)))))
private theorem c_36 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-884736) (540672) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-1,4⟩ ⟨142,58⟩ ⟨1,0⟩ 4)))))
private theorem c_37 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-884736) (573440) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY3 t_36 t_37
private theorem c_38 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-884736) (557056) (32768) (32768) t_38 = true := combine_splitY3 (by decide) c_36 c_37
private def t_39 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨2,3⟩ ⟨122,4⟩ ⟨1,-1⟩ 6))) .skip) (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨2,5⟩ ⟨130,0⟩ ⟨1,-2⟩ 5)) (.leaf ⟨3,8⟩ ⟨160,30⟩ ⟨1,0⟩ 3))) .skip) (.splitY3 (.splitX3 (.leaf ⟨2,3⟩ ⟨148,-4⟩ ⟨1,-1⟩ 4) (.leaf ⟨2,5⟩ ⟨176,16⟩ ⟨1,-1⟩ 7)) (.splitX3 .skip (.leaf ⟨1,2⟩ ⟨166,16⟩ ⟨1,-1⟩ 6)))))
private theorem c_39 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-884736) (557056) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨2,7⟩ ⟨168,22⟩ ⟨1,0⟩ 4)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨98,20⟩ ⟨1,-1⟩ 2) (.leaf ⟨2,7⟩ ⟨154,12⟩ ⟨1,0⟩ 2)))) (.leaf ⟨3,7⟩ ⟨180,-12⟩ ⟨1,0⟩ 4)) (.splitY2 (.leaf ⟨2,7⟩ ⟨196,44⟩ ⟨1,0⟩ 4) (.leaf ⟨0,1⟩ ⟨214,52⟩ ⟨1,-1⟩ 3)))
private theorem c_40 : checkTwoVarTree true (491520) (901120) (32768) (16384) (-884736) (557056) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY2 t_39 t_40
private theorem c_41 : checkTwoVarTree true (491520) (884736) (32768) (32768) (-884736) (557056) (32768) (32768) t_41 = true := combine_splitY2 (by decide) c_39 c_40
private def t_42 : TwoVarTree := .splitX2 t_38 t_41
private theorem c_42 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-884736) (557056) (32768) (32768) t_42 = true := combine_splitX2 (by decide) c_38 c_41
private def t_43 : TwoVarTree := .splitY2 t_35 t_42
private theorem c_43 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-884736) (557056) (32768) (32768) t_43 = true := combine_splitY2 (by decide) c_35 c_42
private def t_44 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨3,13⟩ ⟨218,58⟩ ⟨2,-1⟩ 3) .skip)) (.splitY2 (.splitY3 (.leaf ⟨-15,70⟩ ⟨126,16⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨0,11⟩ ⟨122,32⟩ ⟨1,0⟩ 2)))) (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨3,9⟩ ⟨132,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,19⟩ ⟨136,24⟩ ⟨1,0⟩ 4)) (.splitX2 (.leaf ⟨1,18⟩ ⟨140,2⟩ ⟨1,0⟩ 3) (.leaf ⟨1,3⟩ ⟨142,14⟩ ⟨1,-2⟩ 5)))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨-4,61⟩ ⟨144,26⟩ ⟨0,0⟩ 4)))) .skip)))))
private theorem c_44 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-819200) (557056) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨5,23⟩ ⟨160,-14⟩ ⟨1,0⟩ 3))) .skip))
private theorem c_45 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-835584) (540672) (16384) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨2,7⟩ ⟨218,36⟩ ⟨2,-3⟩ 4)) (.splitY2 (.leaf ⟨1,2⟩ ⟨130,0⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,1⟩ ⟨180,0⟩ ⟨1,-2⟩ 3)))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨188,0⟩ ⟨1,-2⟩ 4)))))
private theorem c_46 : checkTwoVarTree true (475136) (835584) (16384) (16384) (-835584) (540672) (16384) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨5,24⟩ ⟨160,-30⟩ ⟨1,0⟩ 4) (.splitY2 (.splitY3 (.leaf ⟨-15,59⟩ ⟨128,56⟩ ⟨0,0⟩ 5) .skip) (.splitY3 (.leaf ⟨2,5⟩ ⟨154,0⟩ ⟨1,-2⟩ 3) (.leaf ⟨2,3⟩ ⟨142,0⟩ ⟨1,-2⟩ 5)))) (.leaf ⟨2,11⟩ ⟨154,46⟩ ⟨1,0⟩ 4))
private theorem c_47 : checkTwoVarTree true (507904) (835584) (16384) (16384) (-835584) (540672) (16384) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitX2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (491520) (835584) (32768) (16384) (-835584) (540672) (16384) (16384) t_48 = true := combine_splitX2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitY2 t_45 t_48
private theorem c_49 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-835584) (540672) (16384) (16384) t_49 = true := combine_splitY2 (by decide) c_45 c_48
private def t_50 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨4,19⟩ ⟨126,0⟩ ⟨1,0⟩ 4) (.splitY2 (.leaf ⟨5,18⟩ ⟨132,4⟩ ⟨1,0⟩ 2) (.leaf ⟨3,24⟩ ⟨160,-2⟩ ⟨1,0⟩ 2)))) (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨17,82⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,23⟩ ⟨156,36⟩ ⟨1,0⟩ 3)) (.splitX2 (.leaf ⟨9,21⟩ ⟨160,-24⟩ ⟨1,0⟩ 3) (.leaf ⟨14,59⟩ ⟨128,-24⟩ ⟨0,0⟩ 4))))
private theorem c_50 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-802816) (540672) (16384) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨5,8⟩ ⟨188,-24⟩ ⟨1,-2⟩ 4) (.leaf ⟨5,9⟩ ⟨184,0⟩ ⟨1,-2⟩ 4)) (.leaf ⟨2,61⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨3,5⟩ ⟨190,16⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,3⟩ ⟨194,32⟩ ⟨1,-2⟩ 4))) (.splitY2 (.leaf ⟨3,11⟩ ⟨154,58⟩ ⟨1,0⟩ 3) (.leaf ⟨0,4⟩ ⟨188,64⟩ ⟨1,-1⟩ 3)))
private theorem c_51 : checkTwoVarTree true (491520) (835584) (32768) (16384) (-802816) (540672) (16384) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitY2 t_50 t_51
private theorem c_52 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-802816) (540672) (16384) (16384) t_52 = true := combine_splitY2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := .splitX3 t_49 t_52
private theorem c_53 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-819200) (540672) (32768) (16384) t_53 = true := combine_splitX3 (by decide) c_49 c_52
private def t_54 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨156,0⟩ ⟨1,-2⟩ 3)) (.leaf ⟨1,13⟩ ⟨168,28⟩ ⟨1,0⟩ 2))) (.splitX3 .skip (.leaf ⟨5,13⟩ ⟨186,30⟩ ⟨2,-1⟩ 4)))))
private theorem c_54 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-835584) (573440) (16384) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.leaf ⟨10,16⟩ ⟨198,8⟩ ⟨2,-1⟩ 3)))
private theorem c_55 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-802816) (573440) (16384) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,5⟩ ⟨158,0⟩ ⟨1,-2⟩ 4))) (.splitX2 (.splitY2 (.leaf ⟨1,2⟩ ⟨168,0⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,3⟩ ⟨166,16⟩ ⟨1,-2⟩ 4)) (.leaf ⟨3,13⟩ ⟨188,0⟩ ⟨1,-1⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨5,11⟩ ⟨170,-4⟩ ⟨1,-1⟩ 4) (.leaf ⟨7,13⟩ ⟨168,-12⟩ ⟨1,0⟩ 2)) (.splitX2 (.leaf ⟨3,5⟩ ⟨192,24⟩ ⟨1,-2⟩ 4) (.leaf ⟨2,6⟩ ⟨206,32⟩ ⟨1,-2⟩ 3))))
private theorem c_56 : checkTwoVarTree true (491520) (835584) (32768) (16384) (-802816) (573440) (16384) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitY2 t_55 t_56
private theorem c_57 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-802816) (573440) (16384) (16384) t_57 = true := combine_splitY2 (by decide) c_55 c_56
private def t_58 : TwoVarTree := .splitX3 t_54 t_57
private theorem c_58 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-819200) (573440) (32768) (16384) t_58 = true := combine_splitX3 (by decide) c_54 c_57
private def t_59 : TwoVarTree := .splitY3 t_53 t_58
private theorem c_59 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-819200) (557056) (32768) (32768) t_59 = true := combine_splitY3 (by decide) c_53 c_58
private def t_60 : TwoVarTree := .splitX2 t_44 t_59
private theorem c_60 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-819200) (557056) (32768) (32768) t_60 = true := combine_splitX2 (by decide) c_44 c_59
private def t_61 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨0,2⟩ ⟨216,78⟩ ⟨3,-4⟩ 4) .skip) (.splitY2 (.leaf ⟨3,10⟩ ⟨218,50⟩ ⟨2,-1⟩ 3) (.leaf ⟨1,2⟩ ⟨174,16⟩ ⟨1,-2⟩ 3)))) (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨1,12⟩ ⟨218,62⟩ ⟨2,-1⟩ 3) (.leaf ⟨1,2⟩ ⟨154,24⟩ ⟨1,-3⟩ 4)) (.leaf ⟨-2,61⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨3,36⟩ ⟨166,-38⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,3⟩ ⟨218,48⟩ ⟨1,-3⟩ 4))))
private theorem c_61 : checkTwoVarTree true (409600) (868352) (16384) (16384) (-819200) (540672) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨4,13⟩ ⟨218,30⟩ ⟨2,-1⟩ 7) (.leaf ⟨2,11⟩ ⟨154,32⟩ ⟨1,0⟩ 3)) (.splitX3 (.leaf ⟨1,5⟩ ⟨132,56⟩ ⟨1,0⟩ 7) (.leaf ⟨1,1⟩ ⟨74,-6⟩ ⟨0,-1⟩ 6)))
private theorem c_62 : checkTwoVarTree true (442368) (868352) (16384) (16384) (-819200) (540672) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitX2 t_61 t_62
private theorem c_63 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-819200) (540672) (32768) (16384) t_63 = true := combine_splitX2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨3,3⟩ ⟨94,-78⟩ ⟨0,-1⟩ 3) (.splitY2 (.leaf ⟨0,1⟩ ⟨140,26⟩ ⟨1,-3⟩ 4) (.leaf ⟨1,4⟩ ⟨196,-16⟩ ⟨0,-4⟩ 3))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-3⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨-11,41⟩ ⟨144,32⟩ ⟨0,0⟩ 5) (.leaf ⟨4,5⟩ ⟨144,-84⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,1⟩ ⟨132,0⟩ ⟨0,-1⟩ 3)))
private theorem c_64 : checkTwoVarTree true (409600) (901120) (16384) (16384) (-819200) (540672) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨0,3⟩ ⟨208,40⟩ ⟨1,-2⟩ 5) (.leaf ⟨0,0⟩ ⟨60,0⟩ ⟨0,-1⟩ 3)) (.splitX3 (.leaf ⟨0,1⟩ ⟨98,-8⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨166,0⟩ ⟨0,-1⟩ 2)))
private theorem c_65 : checkTwoVarTree true (442368) (901120) (16384) (16384) (-819200) (540672) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitX2 t_64 t_65
private theorem c_66 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-819200) (540672) (32768) (16384) t_66 = true := combine_splitX2 (by decide) c_64 c_65
private def t_67 : TwoVarTree := .splitY2 t_63 t_66
private theorem c_67 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-819200) (540672) (32768) (16384) t_67 = true := combine_splitY2 (by decide) c_63 c_66
private def t_68 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,7⟩ ⟨140,26⟩ ⟨1,0⟩ 3))) .skip)) (.splitX2 (.splitY2 (.splitY3 (.splitX2 .skip (.leaf ⟨2,2⟩ ⟨174,-32⟩ ⟨0,-3⟩ 4)) .skip) (.leaf ⟨1,3⟩ ⟨218,90⟩ ⟨3,-3⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨1,2⟩ ⟨138,36⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,3⟩ ⟨154,42⟩ ⟨1,-1⟩ 3)) (.splitX2 (.leaf ⟨0,2⟩ ⟨70,-4⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨202,52⟩ ⟨1,-4⟩ 4)))))
private theorem c_68 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-835584) (573440) (16384) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨1,4⟩ ⟨134,32⟩ ⟨1,-1⟩ 3) .skip))) (.splitX2 (.leaf ⟨0,4⟩ ⟨218,70⟩ ⟨2,-3⟩ 3) (.leaf ⟨1,1⟩ ⟨74,-16⟩ ⟨0,-1⟩ 6))) (.splitY2 (.splitX2 (.leaf ⟨2,5⟩ ⟨162,16⟩ ⟨1,-2⟩ 6) (.leaf ⟨3,21⟩ ⟨162,-8⟩ ⟨1,0⟩ 3)) (.splitX2 (.leaf ⟨1,7⟩ ⟨140,44⟩ ⟨1,0⟩ 2) (.leaf ⟨-1,5⟩ ⟨212,52⟩ ⟨1,-2⟩ 3))))
private theorem c_69 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-802816) (573440) (16384) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,6⟩ ⟨218,90⟩ ⟨2,-1⟩ 2) (.leaf ⟨3,7⟩ ⟨160,-64⟩ ⟨0,-1⟩ 3)) (.splitY2 (.leaf ⟨0,1⟩ ⟨90,0⟩ ⟨0,-1⟩ 7) (.leaf ⟨0,1⟩ ⟨86,16⟩ ⟨0,-1⟩ 3)))
private theorem c_70 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-802816) (573440) (16384) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitY2 t_69 t_70
private theorem c_71 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-802816) (573440) (16384) (16384) t_71 = true := combine_splitY2 (by decide) c_69 c_70
private def t_72 : TwoVarTree := .splitX3 t_68 t_71
private theorem c_72 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-819200) (573440) (32768) (16384) t_72 = true := combine_splitX3 (by decide) c_68 c_71
private def t_73 : TwoVarTree := .splitY3 t_67 t_72
private theorem c_73 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-819200) (557056) (32768) (32768) t_73 = true := combine_splitY3 (by decide) c_67 c_72
private def t_74 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨2,3⟩ ⟨154,4⟩ ⟨1,-2⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-2⟩ 6)) (.leaf ⟨0,8⟩ ⟨188,72⟩ ⟨1,-1⟩ 3)) (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨5,2⟩ ⟨80,-80⟩ ⟨0,-1⟩ 3) .skip) (.leaf ⟨1,2⟩ ⟨160,16⟩ ⟨1,-2⟩ 6))) (.splitX2 (.leaf ⟨4,3⟩ ⟨96,-48⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,3⟩ ⟨174,48⟩ ⟨1,-2⟩ 4))))
private theorem c_74 : checkTwoVarTree true (475136) (860160) (16384) (8192) (-819200) (557056) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨4,9⟩ ⟨184,14⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨78,0⟩ ⟨0,-1⟩ 4)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨136,8⟩ ⟨1,-2⟩ 3) (.splitY3 (.leaf ⟨2,5⟩ ⟨196,24⟩ ⟨1,-2⟩ 3) (.leaf ⟨2,3⟩ ⟨182,16⟩ ⟨1,-2⟩ 3))) (.leaf ⟨0,5⟩ ⟨140,74⟩ ⟨1,0⟩ 3)) (.leaf ⟨2,9⟩ ⟨196,34⟩ ⟨1,0⟩ 3)))
private theorem c_75 : checkTwoVarTree true (475136) (876544) (16384) (8192) (-819200) (557056) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitY2 t_74 t_75
private theorem c_76 : checkTwoVarTree true (475136) (868352) (16384) (16384) (-819200) (557056) (32768) (32768) t_76 = true := combine_splitY2 (by decide) c_74 c_75
private def t_77 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-2⟩ 6) (.leaf ⟨0,0⟩ ⟨212,90⟩ ⟨1,-1⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,7⟩ ⟨140,64⟩ ⟨1,0⟩ 3) (.leaf ⟨1,1⟩ ⟨160,16⟩ ⟨1,-2⟩ 4)) (.leaf ⟨0,4⟩ ⟨180,76⟩ ⟨1,-1⟩ 3))) (.leaf ⟨-1,10⟩ ⟨200,76⟩ ⟨1,0⟩ 5))
private theorem c_77 : checkTwoVarTree true (507904) (868352) (16384) (16384) (-819200) (557056) (32768) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX2 t_76 t_77
private theorem c_78 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-819200) (557056) (32768) (32768) t_78 = true := combine_splitX2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨2,9⟩ ⟨190,22⟩ ⟨1,0⟩ 5) (.splitY3 (.leaf ⟨0,1⟩ ⟨134,0⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-3⟩ 5) (.leaf ⟨0,0⟩ ⟨160,0⟩ ⟨0,-1⟩ 2)))) (.leaf ⟨3,8⟩ ⟨218,42⟩ ⟨1,0⟩ 3))
private theorem c_79 : checkTwoVarTree true (491520) (901120) (32768) (16384) (-819200) (557056) (32768) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitY2 t_78 t_79
private theorem c_80 : checkTwoVarTree true (491520) (884736) (32768) (32768) (-819200) (557056) (32768) (32768) t_80 = true := combine_splitY2 (by decide) c_78 c_79
private def t_81 : TwoVarTree := .splitX2 t_73 t_80
private theorem c_81 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-819200) (557056) (32768) (32768) t_81 = true := combine_splitX2 (by decide) c_73 c_80
private def t_82 : TwoVarTree := .splitY2 t_60 t_81
private theorem c_82 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-819200) (557056) (32768) (32768) t_82 = true := combine_splitY2 (by decide) c_60 c_81
private def t_83 : TwoVarTree := .splitX3 t_43 t_82
private theorem c_83 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-851968) (557056) (65536) (32768) t_83 = true := combine_splitX3 (by decide) c_43 c_82
private def t_84 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,3⟩ ⟨208,36⟩ ⟨1,-1⟩ 2))) .skip)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨2,3⟩ ⟨218,26⟩ ⟨1,-1⟩ 3)) .skip) (.leaf ⟨3,4⟩ ⟨218,-6⟩ ⟨1,-1⟩ 2))))))
private theorem c_84 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-884736) (622592) (32768) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,3⟩ ⟨182,22⟩ ⟨1,-3⟩ 4)))) .skip) (.splitY2 (.splitY3 (.splitX2 .skip (.leaf ⟨5,17⟩ ⟨218,32⟩ ⟨2,-1⟩ 2)) .skip) (.splitX2 (.leaf ⟨4,13⟩ ⟨218,44⟩ ⟨2,-1⟩ 2) (.leaf ⟨5,6⟩ ⟨186,0⟩ ⟨1,-1⟩ 3)))))) .skip))
private theorem c_85 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-819200) (622592) (32768) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,3⟩ ⟨218,90⟩ ⟨3,-3⟩ 4)) .skip) (.splitY2 (.splitY3 (.splitX2 .skip (.splitY2 .skip (.splitX3 .skip (.leaf ⟨1,3⟩ ⟨200,16⟩ ⟨1,-1⟩ 2)))) .skip) (.leaf ⟨1,2⟩ ⟨218,80⟩ ⟨2,-3⟩ 3))))
private theorem c_86 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-835584) (606208) (16384) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,2⟩ ⟨208,28⟩ ⟨1,-3⟩ 4) (.leaf ⟨1,3⟩ ⟨218,36⟩ ⟨1,-3⟩ 3))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨214,44⟩ ⟨1,-3⟩ 7))))) (.splitX2 (.splitY2 (.leaf ⟨0,6⟩ ⟨218,90⟩ ⟨2,-1⟩ 5) (.leaf ⟨1,2⟩ ⟨154,68⟩ ⟨1,-2⟩ 5)) (.splitY2 (.leaf ⟨1,2⟩ ⟨182,32⟩ ⟨1,-1⟩ 4) (.splitX2 (.leaf ⟨1,4⟩ ⟨206,68⟩ ⟨1,-1⟩ 2) (.leaf ⟨1,2⟩ ⟨112,-4⟩ ⟨0,-1⟩ 3)))))
private theorem c_87 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-802816) (606208) (16384) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitX3 t_86 t_87
private theorem c_88 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-819200) (606208) (32768) (16384) t_88 = true := combine_splitX3 (by decide) c_86 c_87
private def t_89 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨3,7⟩ ⟨136,-60⟩ ⟨0,-1⟩ 3))) .skip) (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨1,2⟩ ⟨208,44⟩ ⟨1,-3⟩ 4) (.leaf ⟨1,4⟩ ⟨182,16⟩ ⟨1,-1⟩ 3)) .skip) (.leaf ⟨2,3⟩ ⟨112,-50⟩ ⟨0,-1⟩ 4)))))
private theorem c_89 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-819200) (638976) (32768) (16384) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitY3 t_88 t_89
private theorem c_90 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-819200) (622592) (32768) (32768) t_90 = true := combine_splitY3 (by decide) c_88 c_89
private def t_91 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨5,6⟩ ⟨218,-40⟩ ⟨1,-1⟩ 2))))) .skip)
private theorem c_91 : checkTwoVarTree true (475136) (868352) (16384) (16384) (-835584) (606208) (16384) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨-1,38⟩ ⟨172,-12⟩ ⟨0,-1⟩ 5) .skip)) (.splitY2 (.leaf ⟨1,15⟩ ⟨218,90⟩ ⟨3,-2⟩ 2) (.leaf ⟨3,9⟩ ⟨184,-16⟩ ⟨0,-4⟩ 5))) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨2,3⟩ ⟨158,-4⟩ ⟨0,-3⟩ 3) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨204,16⟩ ⟨0,-7⟩ 6))) (.splitY3 (.leaf ⟨3,3⟩ ⟨124,-48⟩ ⟨0,-1⟩ 2) (.leaf ⟨1,37⟩ ⟨140,6⟩ ⟨0,0⟩ 6))) (.leaf ⟨5,8⟩ ⟨142,-70⟩ ⟨0,-1⟩ 3)))
private theorem c_92 : checkTwoVarTree true (475136) (868352) (16384) (16384) (-802816) (606208) (16384) (16384) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitX3 t_91 t_92
private theorem c_93 : checkTwoVarTree true (475136) (868352) (16384) (16384) (-819200) (606208) (32768) (16384) t_93 = true := combine_splitX3 (by decide) c_91 c_92
private def t_94 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨3,2⟩ ⟨116,-60⟩ ⟨0,-1⟩ 2))) (.splitY2 (.leaf ⟨5,18⟩ ⟨148,-68⟩ ⟨0,-1⟩ 3) (.leaf ⟨5,4⟩ ⟨126,-78⟩ ⟨0,-1⟩ 2)))) .skip))
private theorem c_94 : checkTwoVarTree true (475136) (868352) (16384) (16384) (-819200) (638976) (32768) (16384) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitY3 t_93 t_94
private theorem c_95 : checkTwoVarTree true (475136) (868352) (16384) (16384) (-819200) (622592) (32768) (32768) t_95 = true := combine_splitY3 (by decide) c_93 c_94
private def t_96 : TwoVarTree := (.splitY3 (.leaf ⟨2,11⟩ ⟨218,54⟩ ⟨2,-1⟩ 4) (.splitX3 .skip (.splitX2 (.leaf ⟨1,5⟩ ⟨146,24⟩ ⟨1,-1⟩ 3) (.leaf ⟨2,4⟩ ⟨154,36⟩ ⟨1,-1⟩ 3))))
private theorem c_96 : checkTwoVarTree true (507904) (860160) (16384) (8192) (-819200) (622592) (32768) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨3,3⟩ ⟨94,-50⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,1⟩ ⟨164,16⟩ ⟨1,-3⟩ 3)) (.splitX2 (.leaf ⟨4,7⟩ ⟨154,-84⟩ ⟨0,-1⟩ 2) (.leaf ⟨1,2⟩ ⟨218,0⟩ ⟨0,-3⟩ 3))) (.splitX3 .skip (.splitX2 (.leaf ⟨3,1⟩ ⟨102,-56⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,3⟩ ⟨96,-16⟩ ⟨0,-1⟩ 3))))
private theorem c_97 : checkTwoVarTree true (507904) (876544) (16384) (8192) (-819200) (622592) (32768) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := .splitY2 t_96 t_97
private theorem c_98 : checkTwoVarTree true (507904) (868352) (16384) (16384) (-819200) (622592) (32768) (32768) t_98 = true := combine_splitY2 (by decide) c_96 c_97
private def t_99 : TwoVarTree := .splitX2 t_95 t_98
private theorem c_99 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-819200) (622592) (32768) (32768) t_99 = true := combine_splitX2 (by decide) c_95 c_98
private def t_100 : TwoVarTree := (.splitY3 (.leaf ⟨2,5⟩ ⟨154,10⟩ ⟨1,-1⟩ 3) (.splitX3 .skip (.splitX2 (.leaf ⟨3,2⟩ ⟨104,-72⟩ ⟨0,-1⟩ 3) (.leaf ⟨4,3⟩ ⟨128,-76⟩ ⟨0,-1⟩ 3))))
private theorem c_100 : checkTwoVarTree true (475136) (892928) (16384) (8192) (-819200) (622592) (32768) (32768) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨2,3⟩ ⟨218,-6⟩ ⟨1,-1⟩ 2) (.leaf ⟨0,1⟩ ⟨158,14⟩ ⟨0,-3⟩ 6)) (.leaf ⟨1,2⟩ ⟨144,-8⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨200,48⟩ ⟨1,-8⟩ 4)) (.leaf ⟨0,9⟩ ⟨200,34⟩ ⟨1,0⟩ 2)) (.splitX2 (.splitY2 (.leaf ⟨2,3⟩ ⟨128,-68⟩ ⟨0,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨67,0⟩ ⟨0,-4⟩ 3)) (.leaf ⟨1,2⟩ ⟨142,-32⟩ ⟨0,-1⟩ 2))))
private theorem c_101 : checkTwoVarTree true (475136) (909312) (16384) (8192) (-819200) (622592) (32768) (32768) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitY2 t_100 t_101
private theorem c_102 : checkTwoVarTree true (475136) (901120) (16384) (16384) (-819200) (622592) (32768) (32768) t_102 = true := combine_splitY2 (by decide) c_100 c_101
private def t_103 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨2,3⟩ ⟨200,-8⟩ ⟨0,-3⟩ 5) (.leaf ⟨1,1⟩ ⟨138,0⟩ ⟨0,-3⟩ 8)) (.leaf ⟨3,4⟩ ⟨188,-40⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨194,0⟩ ⟨0,-5⟩ 4) (.leaf ⟨-3,12⟩ ⟨96,16⟩ ⟨0,-1⟩ 4)) (.splitX2 (.leaf ⟨1,1⟩ ⟨186,0⟩ ⟨0,-3⟩ 3) (.leaf ⟨3,3⟩ ⟨160,-56⟩ ⟨0,-1⟩ 2)))) (.leaf ⟨3,4⟩ ⟨190,-64⟩ ⟨0,-1⟩ 3))
private theorem c_103 : checkTwoVarTree true (507904) (901120) (16384) (16384) (-819200) (622592) (32768) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitX2 t_102 t_103
private theorem c_104 : checkTwoVarTree true (491520) (901120) (32768) (16384) (-819200) (622592) (32768) (32768) t_104 = true := combine_splitX2 (by decide) c_102 c_103
private def t_105 : TwoVarTree := .splitY2 t_99 t_104
private theorem c_105 : checkTwoVarTree true (491520) (884736) (32768) (32768) (-819200) (622592) (32768) (32768) t_105 = true := combine_splitY2 (by decide) c_99 c_104
private def t_106 : TwoVarTree := .splitX2 t_90 t_105
private theorem c_106 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-819200) (622592) (32768) (32768) t_106 = true := combine_splitX2 (by decide) c_90 c_105
private def t_107 : TwoVarTree := .splitY2 t_85 t_106
private theorem c_107 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-819200) (622592) (32768) (32768) t_107 = true := combine_splitY2 (by decide) c_85 c_106
private def t_108 : TwoVarTree := .splitX3 t_84 t_107
private theorem c_108 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-851968) (622592) (65536) (32768) t_108 = true := combine_splitX3 (by decide) c_84 c_107
private def t_109 : TwoVarTree := .splitY3 t_83 t_108
private theorem c_109 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-851968) (589824) (65536) (65536) t_109 = true := combine_splitY3 (by decide) c_83 c_108
private def t_110 : TwoVarTree := .splitX2 t_34 t_109
private theorem c_110 : checkTwoVarTree true (393216) (851968) (131072) (65536) (-851968) (589824) (65536) (65536) t_110 = true := combine_splitX2 (by decide) c_34 c_109

def s3_tree_239 : TwoVarTree := t_110
theorem s3_cert_239 : checkTwoVarTree true (393216) (851968) (131072) (65536) (-851968) (589824) (65536) (65536) s3_tree_239 = true := c_110

end DualSmale
