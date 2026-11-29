import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨30,95⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨20,61⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨1,1⟩ ⟨214,16⟩ ⟨1,-3⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-7⟩ 4) (.leaf ⟨1,3⟩ ⟨214,12⟩ ⟨1,-3⟩ 2)) (.leaf ⟨1,1⟩ ⟨218,42⟩ ⟨1,-3⟩ 2)))) (.leaf ⟨128,0⟩ ⟨17,-76⟩ ⟨0,0⟩ 2)) (.leaf ⟨23,64⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_0 : checkTwoVarTree true (147456) (925696) (16384) (8192) (-884736) (278528) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-7⟩ 3) (.leaf ⟨21,60⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨1,3⟩ ⟨208,0⟩ ⟨0,-4⟩ 3)) (.splitX3 .skip (.leaf ⟨10,31⟩ ⟨64,0⟩ ⟨0,0⟩ 4)))) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨4,11⟩ ⟨202,-52⟩ ⟨0,-3⟩ 3)) (.splitX3 .skip (.leaf ⟨24,59⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨1,3⟩ ⟨101,-23⟩ ⟨0,-2⟩ 3) (.leaf ⟨12,29⟩ ⟨64,0⟩ ⟨0,0⟩ 7))))
private theorem c_1 : checkTwoVarTree true (147456) (925696) (16384) (8192) (-901120) (311296) (16384) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.leaf ⟨23,63⟩ ⟨128,0⟩ ⟨0,0⟩ 3)
private theorem c_2 : checkTwoVarTree true (147456) (925696) (16384) (8192) (-868352) (311296) (16384) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (147456) (925696) (16384) (8192) (-884736) (311296) (32768) (16384) t_3 = true := combine_splitX3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitY3 t_0 t_3
private theorem c_4 : checkTwoVarTree true (147456) (925696) (16384) (8192) (-884736) (294912) (32768) (32768) t_4 = true := combine_splitY3 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨218,40⟩ ⟨1,-3⟩ 3) (.leaf ⟨2,9⟩ ⟨170,-30⟩ ⟨0,-3⟩ 3)) (.leaf ⟨0,1⟩ ⟨180,32⟩ ⟨0,-3⟩ 4))
private theorem c_5 : checkTwoVarTree true (147456) (942080) (16384) (8192) (-884736) (278528) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨206,30⟩ ⟨1,-3⟩ 2) (.leaf ⟨1,5⟩ ⟨200,20⟩ ⟨0,-4⟩ 3)) (.leaf ⟨1,1⟩ ⟨202,8⟩ ⟨0,-7⟩ 7)) (.leaf ⟨6,19⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,1⟩ ⟨162,-8⟩ ⟨0,-3⟩ 5)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-5⟩ 3))
private theorem c_6 : checkTwoVarTree true (147456) (942080) (16384) (8192) (-884736) (311296) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY3 t_5 t_6
private theorem c_7 : checkTwoVarTree true (147456) (942080) (16384) (8192) (-884736) (294912) (32768) (32768) t_7 = true := combine_splitY3 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitY2 t_4 t_7
private theorem c_8 : checkTwoVarTree true (147456) (933888) (16384) (16384) (-884736) (294912) (32768) (32768) t_8 = true := combine_splitY2 (by decide) c_4 c_7
private def t_9 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨33,-124⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨208,70⟩ ⟨3,-4⟩ 3) (.leaf ⟨0,3⟩ ⟨114,20⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,1⟩ ⟨52,0⟩ ⟨0,-1⟩ 8))) (.splitY3 (.leaf ⟨32,0⟩ ⟨8,-31⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨2,5⟩ ⟨202,-42⟩ ⟨0,-3⟩ 4) (.leaf ⟨0,1⟩ ⟨100,0⟩ ⟨0,-1⟩ 3))))
private theorem c_9 : checkTwoVarTree true (180224) (933888) (16384) (16384) (-884736) (294912) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-884736) (294912) (32768) (32768) t_10 = true := combine_splitX2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_11 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-819200) (294912) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX3 t_10 t_11
private theorem c_12 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-851968) (294912) (65536) (32768) t_12 = true := combine_splitX3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := (.splitX3 (.splitY3 (.splitX2 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨208,20⟩ ⟨0,-8⟩ 4) (.leaf ⟨21,61⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))) (.splitY2 .skip (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨196,0⟩ ⟨0,-5⟩ 3)))) .skip) (.leaf ⟨23,61⟩ ⟨128,0⟩ ⟨0,0⟩ 6))
private theorem c_13 : checkTwoVarTree true (147456) (925696) (16384) (8192) (-884736) (344064) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨6,19⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨216,32⟩ ⟨0,-8⟩ 4))) (.splitY3 (.leaf ⟨1,1⟩ ⟨218,24⟩ ⟨0,-8⟩ 6) (.splitX3 .skip (.leaf ⟨12,39⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))) (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨190,-4⟩ ⟨0,-5⟩ 3) (.leaf ⟨1,1⟩ ⟨158,-8⟩ ⟨0,-3⟩ 4)) (.leaf ⟨1,1⟩ ⟨204,4⟩ ⟨0,-5⟩ 3))) (.leaf ⟨7,20⟩ ⟨64,0⟩ ⟨0,0⟩ 4))
private theorem c_14 : checkTwoVarTree true (147456) (942080) (16384) (8192) (-884736) (344064) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitY2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (147456) (933888) (16384) (16384) (-884736) (344064) (32768) (16384) t_15 = true := combine_splitY2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitY2 (.splitX3 (.splitY3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨150,-28⟩ ⟨0,-3⟩ 3)) (.splitY2 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨98,22⟩ ⟨1,-3⟩ 3)) (.leaf ⟨0,1⟩ ⟨86,18⟩ ⟨1,-3⟩ 4))) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨198,58⟩ ⟨2,-3⟩ 4))) (.leaf ⟨0,3⟩ ⟨154,54⟩ ⟨1,-2⟩ 4)) (.leaf ⟨0,3⟩ ⟨130,42⟩ ⟨1,0⟩ 3))
private theorem c_16 : checkTwoVarTree true (180224) (933888) (16384) (16384) (-884736) (344064) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-884736) (344064) (32768) (16384) t_17 = true := combine_splitX2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨218,24⟩ ⟨-1,-9⟩ 5)) (.splitY2 (.leaf ⟨15,37⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,1⟩ ⟨218,18⟩ ⟨-1,-8⟩ 5))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨214,26⟩ ⟨-1,-9⟩ 4))) (.leaf ⟨1,1⟩ ⟨176,-12⟩ ⟨-1,-5⟩ 4)))))
private theorem c_18 : checkTwoVarTree true (147456) (933888) (16384) (16384) (-901120) (376832) (16384) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨218,90⟩ ⟨3,-4⟩ 2) (.leaf ⟨0,1⟩ ⟨140,52⟩ ⟨1,-4⟩ 5)))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨182,-16⟩ ⟨-1,-5⟩ 4) (.leaf ⟨0,1⟩ ⟨112,42⟩ ⟨1,-2⟩ 2)))))
private theorem c_19 : checkTwoVarTree true (180224) (933888) (16384) (16384) (-901120) (376832) (16384) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-901120) (376832) (16384) (16384) t_20 = true := combine_splitX2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨5,15⟩ ⟨32,0⟩ ⟨0,0⟩ 7) (.splitX3 .skip (.leaf ⟨21,62⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨12,37⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨12,37⟩ ⟨128,0⟩ ⟨0,0⟩ 5))) (.leaf ⟨1,1⟩ ⟨152,52⟩ ⟨1,-2⟩ 3)) (.splitX2 (.leaf ⟨13,39⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,1⟩ ⟨184,8⟩ ⟨-1,-5⟩ 6)))
private theorem c_21 : checkTwoVarTree true (147456) (933888) (16384) (16384) (-868352) (376832) (16384) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨154,54⟩ ⟨1,-2⟩ 3) (.leaf ⟨15,63⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,3⟩ ⟨198,68⟩ ⟨1,-1⟩ 3))
private theorem c_22 : checkTwoVarTree true (180224) (933888) (16384) (16384) (-868352) (376832) (16384) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-868352) (376832) (16384) (16384) t_23 = true := combine_splitX2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitX3 t_20 t_23
private theorem c_24 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-884736) (376832) (32768) (16384) t_24 = true := combine_splitX3 (by decide) c_20 c_23
private def t_25 : TwoVarTree := .splitY3 t_17 t_24
private theorem c_25 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-884736) (360448) (32768) (32768) t_25 = true := combine_splitY3 (by decide) c_17 c_24
private def t_26 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨29,-125⟩ ⟨0,0⟩ 8) (.leaf ⟨128,0⟩ ⟨35,-123⟩ ⟨0,0⟩ 2))
private theorem c_26 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-819200) (360448) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX3 t_25 t_26
private theorem c_27 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-851968) (360448) (65536) (32768) t_27 = true := combine_splitX3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitY3 t_12 t_27
private theorem c_28 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-851968) (327680) (65536) (65536) t_28 = true := combine_splitY3 (by decide) c_12 c_27
private def t_29 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨14,41⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨4,7⟩ ⟨154,-66⟩ ⟨0,-1⟩ 3)) (.leaf ⟨1,3⟩ ⟨16,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨11,22⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,1⟩ ⟨86,0⟩ ⟨0,-1⟩ 5)) (.leaf ⟨-1,6⟩ ⟨170,-16⟩ ⟨0,-1⟩ 5))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 5))
private theorem c_29 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-851968) (294912) (65536) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨16,0⟩ ⟨0,-1⟩ 4) (.splitX3 (.leaf ⟨1,1⟩ ⟨218,34⟩ ⟨0,-8⟩ 4) (.leaf ⟨0,1⟩ ⟨156,32⟩ ⟨0,-9⟩ 5))) (.leaf ⟨7,14⟩ ⟨172,-68⟩ ⟨0,-1⟩ 6)) (.leaf ⟨1,1⟩ ⟨212,-16⟩ ⟨-1,-5⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-6⟩ 3))
private theorem c_30 : checkTwoVarTree true (147456) (958464) (16384) (8192) (-884736) (344064) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨7,14⟩ ⟨166,-64⟩ ⟨0,-1⟩ 4)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨218,36⟩ ⟨-1,-9⟩ 4))) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-9⟩ 5) (.leaf ⟨1,0⟩ ⟨176,12⟩ ⟨-1,-9⟩ 4)))
private theorem c_31 : checkTwoVarTree true (139264) (958464) (8192) (8192) (-901120) (376832) (16384) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨218,8⟩ ⟨-1,-8⟩ 5) (.leaf ⟨4,7⟩ ⟨146,-66⟩ ⟨0,-1⟩ 2)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨218,12⟩ ⟨-1,-6⟩ 3))) (.splitY3 (.leaf ⟨4,9⟩ ⟨146,-58⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,1⟩ ⟨210,-2⟩ ⟨-1,-5⟩ 3)))
private theorem c_32 : checkTwoVarTree true (155648) (958464) (8192) (8192) (-901120) (376832) (16384) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (147456) (958464) (16384) (8192) (-901120) (376832) (16384) (16384) t_33 = true := combine_splitX2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.leaf ⟨8,23⟩ ⟨128,0⟩ ⟨0,0⟩ 4)
private theorem c_34 : checkTwoVarTree true (147456) (958464) (16384) (8192) (-868352) (376832) (16384) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX3 t_33 t_34
private theorem c_35 : checkTwoVarTree true (147456) (958464) (16384) (8192) (-884736) (376832) (32768) (16384) t_35 = true := combine_splitX3 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitY3 t_30 t_35
private theorem c_36 : checkTwoVarTree true (147456) (958464) (16384) (8192) (-884736) (360448) (32768) (32768) t_36 = true := combine_splitY3 (by decide) c_30 c_35
private def t_37 : TwoVarTree := (.splitY3 (.leaf ⟨8,23⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨7,23⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,1⟩ ⟨218,16⟩ ⟨-1,-6⟩ 4)) (.leaf ⟨2,4⟩ ⟨218,-90⟩ ⟨0,-1⟩ 2)))
private theorem c_37 : checkTwoVarTree true (147456) (974848) (16384) (8192) (-884736) (360448) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (147456) (966656) (16384) (16384) (-884736) (360448) (32768) (32768) t_38 = true := combine_splitY2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,3⟩ ⟨196,72⟩ ⟨1,-1⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨196,-16⟩ ⟨-1,-5⟩ 6) (.leaf ⟨0,11⟩ ⟨144,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨218,90⟩ ⟨1,-2⟩ 3))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨210,14⟩ ⟨-1,-6⟩ 5) (.leaf ⟨-1,12⟩ ⟨174,-10⟩ ⟨0,-1⟩ 4)) (.leaf ⟨0,1⟩ ⟨194,32⟩ ⟨0,-1⟩ 2)) (.leaf ⟨0,3⟩ ⟨202,84⟩ ⟨1,-1⟩ 3)))
private theorem c_39 : checkTwoVarTree true (180224) (966656) (16384) (16384) (-884736) (360448) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitX2 t_38 t_39
private theorem c_40 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-884736) (360448) (32768) (32768) t_40 = true := combine_splitX2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 3))
private theorem c_41 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-819200) (360448) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX3 t_40 t_41
private theorem c_42 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-851968) (360448) (65536) (32768) t_42 = true := combine_splitX3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitY3 t_29 t_42
private theorem c_43 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-851968) (327680) (65536) (65536) t_43 = true := combine_splitY3 (by decide) c_29 c_42
private def t_44 : TwoVarTree := .splitY2 t_28 t_43
private theorem c_44 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-851968) (327680) (65536) (65536) t_44 = true := combine_splitY2 (by decide) c_28 c_43
private def t_45 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨39,-122⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨0,3⟩ ⟨112,16⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,6⟩ ⟨84,-8⟩ ⟨0,-1⟩ 3))) (.splitY3 (.leaf ⟨0,1⟩ ⟨218,40⟩ ⟨1,-2⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨160,24⟩ ⟨1,-4⟩ 7) (.leaf ⟨0,1⟩ ⟨182,22⟩ ⟨1,-4⟩ 5)) (.leaf ⟨0,1⟩ ⟨112,0⟩ ⟨0,-1⟩ 3))))
private theorem c_45 : checkTwoVarTree true (212992) (933888) (16384) (16384) (-884736) (294912) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨164,32⟩ ⟨1,-1⟩ 4) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,3⟩ ⟨152,16⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,1⟩ ⟨158,6⟩ ⟨1,-4⟩ 5)) (.leaf ⟨0,1⟩ ⟨204,52⟩ ⟨2,-3⟩ 4)) (.leaf ⟨-2,2⟩ ⟨202,66⟩ ⟨1,-1⟩ 3))) (.leaf ⟨0,1⟩ ⟨196,48⟩ ⟨1,-1⟩ 4))
private theorem c_46 : checkTwoVarTree true (245760) (933888) (16384) (16384) (-884736) (294912) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX2 t_45 t_46
private theorem c_47 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-884736) (294912) (32768) (32768) t_47 = true := combine_splitX2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := (.leaf ⟨2,23⟩ ⟨64,0⟩ ⟨0,0⟩ 5)
private theorem c_48 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-819200) (294912) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX3 t_47 t_48
private theorem c_49 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-851968) (294912) (65536) (32768) t_49 = true := combine_splitX3 (by decide) c_47 c_48
private def t_50 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨114,22⟩ ⟨1,-3⟩ 3)) (.splitX3 .skip (.leaf ⟨19,60⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨19,59⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,3⟩ ⟨182,-4⟩ ⟨1,-2⟩ 4)) (.leaf ⟨-2,5⟩ ⟨218,50⟩ ⟨1,-3⟩ 4))
private theorem c_50 : checkTwoVarTree true (212992) (925696) (16384) (8192) (-884736) (344064) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitX3 (.splitY3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨154,16⟩ ⟨1,-2⟩ 3)) (.splitY2 .skip (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-7⟩ 3)))) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨-1,5⟩ ⟨196,20⟩ ⟨1,-3⟩ 3)))) (.splitX2 (.splitY2 (.leaf ⟨5,15⟩ ⟨32,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-7⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨15,36⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨15,36⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨16,37⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_51 : checkTwoVarTree true (212992) (925696) (16384) (8192) (-884736) (376832) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitY3 t_50 t_51
private theorem c_52 : checkTwoVarTree true (212992) (925696) (16384) (8192) (-884736) (360448) (32768) (32768) t_52 = true := combine_splitY3 (by decide) c_50 c_51
private def t_53 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨6,9⟩ ⟨118,-74⟩ ⟨0,-1⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨164,4⟩ ⟨1,-7⟩ 6) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-7⟩ 5)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-7⟩ 5))) (.leaf ⟨0,1⟩ ⟨196,16⟩ ⟨0,-3⟩ 4))
private theorem c_53 : checkTwoVarTree true (212992) (942080) (16384) (8192) (-884736) (344064) (32768) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,3⟩ ⟨212,22⟩ ⟨1,-3⟩ 3) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨168,24⟩ ⟨1,-7⟩ 4)) (.leaf ⟨1,1⟩ ⟨182,24⟩ ⟨1,-3⟩ 3)) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-7⟩ 4) (.splitX3 (.leaf ⟨14,37⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨184,36⟩ ⟨1,-8⟩ 4))))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-5⟩ 7))
private theorem c_54 : checkTwoVarTree true (212992) (942080) (16384) (8192) (-884736) (376832) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY3 t_53 t_54
private theorem c_55 : checkTwoVarTree true (212992) (942080) (16384) (8192) (-884736) (360448) (32768) (32768) t_55 = true := combine_splitY3 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitY2 t_52 t_55
private theorem c_56 : checkTwoVarTree true (212992) (933888) (16384) (16384) (-884736) (360448) (32768) (32768) t_56 = true := combine_splitY2 (by decide) c_52 c_55
private def t_57 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,3⟩ ⟨142,14⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,1⟩ ⟨118,18⟩ ⟨1,-2⟩ 4)) (.leaf ⟨-1,4⟩ ⟨202,-12⟩ ⟨0,-3⟩ 5))
private theorem c_57 : checkTwoVarTree true (245760) (925696) (16384) (8192) (-884736) (344064) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.leaf ⟨3,3⟩ ⟨80,-58⟩ ⟨0,-1⟩ 3) (.splitX3 .skip (.leaf ⟨2,3⟩ ⟨168,-24⟩ ⟨0,-3⟩ 4))) (.leaf ⟨1,1⟩ ⟨164,8⟩ ⟨1,-2⟩ 5)) (.splitX2 (.splitY2 (.leaf ⟨0,5⟩ ⟨214,-8⟩ ⟨0,-5⟩ 3) (.leaf ⟨-2,9⟩ ⟨168,48⟩ ⟨1,0⟩ 2)) (.leaf ⟨1,68⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))
private theorem c_58 : checkTwoVarTree true (245760) (925696) (16384) (8192) (-884736) (376832) (32768) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitY3 t_57 t_58
private theorem c_59 : checkTwoVarTree true (245760) (925696) (16384) (8192) (-884736) (360448) (32768) (32768) t_59 = true := combine_splitY3 (by decide) c_57 c_58
private def t_60 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,3⟩ ⟨146,44⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,1⟩ ⟨154,44⟩ ⟨1,-2⟩ 3)) (.leaf ⟨0,1⟩ ⟨214,16⟩ ⟨0,-3⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨-1,6⟩ ⟨180,32⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,3⟩ ⟨74,-16⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-5⟩ 6)))
private theorem c_60 : checkTwoVarTree true (245760) (942080) (16384) (8192) (-884736) (360448) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitY2 t_59 t_60
private theorem c_61 : checkTwoVarTree true (245760) (933888) (16384) (16384) (-884736) (360448) (32768) (32768) t_61 = true := combine_splitY2 (by decide) c_59 c_60
private def t_62 : TwoVarTree := .splitX2 t_56 t_61
private theorem c_62 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-884736) (360448) (32768) (32768) t_62 = true := combine_splitX2 (by decide) c_56 c_61
private def t_63 : TwoVarTree := (.splitX2 (.leaf ⟨-3,4⟩ ⟨218,90⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 6))
private theorem c_63 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-819200) (360448) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitX3 t_62 t_63
private theorem c_64 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-851968) (360448) (65536) (32768) t_64 = true := combine_splitX3 (by decide) c_62 c_63
private def t_65 : TwoVarTree := .splitY3 t_49 t_64
private theorem c_65 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-851968) (327680) (65536) (65536) t_65 = true := combine_splitY3 (by decide) c_49 c_64
private def t_66 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨4,15⟩ ⟨196,-48⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-1⟩ 4)) (.leaf ⟨-1,25⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 3))
private theorem c_66 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-851968) (294912) (65536) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨4,7⟩ ⟨138,-84⟩ ⟨0,-1⟩ 4) (.leaf ⟨-1,2⟩ ⟨154,74⟩ ⟨1,-1⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨-1,4⟩ ⟨204,84⟩ ⟨1,0⟩ 3) (.splitX3 (.leaf ⟨1,8⟩ ⟨120,-22⟩ ⟨0,-1⟩ 3) (.leaf ⟨-1,7⟩ ⟨188,-20⟩ ⟨0,-1⟩ 2))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-3⟩ 6))) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 2)))
private theorem c_67 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-851968) (360448) (65536) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY3 t_66 t_67
private theorem c_68 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-851968) (327680) (65536) (65536) t_68 = true := combine_splitY3 (by decide) c_66 c_67
private def t_69 : TwoVarTree := .splitY2 t_65 t_68
private theorem c_69 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-851968) (327680) (65536) (65536) t_69 = true := combine_splitY2 (by decide) c_65 c_68
private def t_70 : TwoVarTree := .splitX2 t_44 t_69
private theorem c_70 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-851968) (327680) (65536) (65536) t_70 = true := combine_splitX2 (by decide) c_44 c_69
private def t_71 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨218,-24⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨2,6⟩ ⟨210,-84⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨218,86⟩ ⟨0,-2⟩ 3)) (.splitY2 (.leaf ⟨0,1⟩ ⟨218,90⟩ ⟨1,-1⟩ 3) (.leaf ⟨-1,5⟩ ⟨218,-32⟩ ⟨0,-1⟩ 3))) (.leaf ⟨0,7⟩ ⟨64,0⟩ ⟨0,0⟩ 3)))
private theorem c_71 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-851968) (327680) (65536) (65536) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY3 (.leaf ⟨0,7⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 2)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))
private theorem c_72 : checkTwoVarTree true (163840) (1032192) (32768) (16384) (-851968) (327680) (65536) (65536) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitY2 t_71 t_72
private theorem c_73 : checkTwoVarTree true (163840) (1015808) (32768) (32768) (-851968) (327680) (65536) (65536) t_73 = true := combine_splitY2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨218,-72⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨192,16⟩ ⟨0,-1⟩ 3)) (.leaf ⟨1,14⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_74 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-851968) (327680) (65536) (65536) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitY3 (.leaf ⟨0,7⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)))
private theorem c_75 : checkTwoVarTree true (229376) (1032192) (32768) (16384) (-851968) (327680) (65536) (65536) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitY2 t_74 t_75
private theorem c_76 : checkTwoVarTree true (229376) (1015808) (32768) (32768) (-851968) (327680) (65536) (65536) t_76 = true := combine_splitY2 (by decide) c_74 c_75
private def t_77 : TwoVarTree := .splitX2 t_73 t_76
private theorem c_77 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (-851968) (327680) (65536) (65536) t_77 = true := combine_splitX2 (by decide) c_73 c_76
private def t_78 : TwoVarTree := .splitY2 t_70 t_77
private theorem c_78 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-851968) (327680) (65536) (65536) t_78 = true := combine_splitY2 (by decide) c_70 c_77

def s3_tree_204 : TwoVarTree := t_78
theorem s3_cert_204 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-851968) (327680) (65536) (65536) s3_tree_204 = true := c_78

end DualSmale
