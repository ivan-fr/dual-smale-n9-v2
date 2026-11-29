import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨184,64⟩ ⟨2,-1⟩ 4))) .skip))
private theorem c_0 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-901120) (409600) (16384) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.splitY2 (.splitX3 .skip (.leaf ⟨1,3⟩ ⟨218,26⟩ ⟨-1,-7⟩ 3)) (.leaf ⟨1,0⟩ ⟨160,10⟩ ⟨-1,-9⟩ 3)) (.leaf ⟨1,2⟩ ⟨152,-36⟩ ⟨-1,-4⟩ 3)) (.splitX2 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨1,3⟩ ⟨108,-18⟩ ⟨0,-1⟩ 2))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨218,18⟩ ⟨-2,-9⟩ 3))))) (.splitX2 (.leaf ⟨1,0⟩ ⟨182,32⟩ ⟨0,-12⟩ 4) (.leaf ⟨4,7⟩ ⟨80,-20⟩ ⟨0,-2⟩ 2)))
private theorem c_1 : checkTwoVarTree true (147456) (966656) (16384) (16384) (-901120) (409600) (16384) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.leaf ⟨1,1⟩ ⟨154,54⟩ ⟨1,-2⟩ 6) (.leaf ⟨5,10⟩ ⟨168,-76⟩ ⟨0,-1⟩ 4))
private theorem c_2 : checkTwoVarTree true (180224) (966656) (16384) (16384) (-901120) (409600) (16384) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-901120) (409600) (16384) (16384) t_3 = true := combine_splitX2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitY2 t_0 t_3
private theorem c_4 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-901120) (409600) (16384) (16384) t_4 = true := combine_splitY2 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitY3 (.splitX2 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨218,24⟩ ⟨-2,-9⟩ 5))) (.splitY2 (.splitX3 .skip (.leaf ⟨15,36⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨2,2⟩ ⟨154,-54⟩ ⟨-1,-4⟩ 2))) (.splitX2 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨12,37⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨172,80⟩ ⟨2,-1⟩ 2))))
private theorem c_5 : checkTwoVarTree true (147456) (925696) (16384) (8192) (-868352) (409600) (16384) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨6,19⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨13,39⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨6,19⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨114,72⟩ ⟨2,-5⟩ 4))
private theorem c_6 : checkTwoVarTree true (147456) (942080) (16384) (8192) (-868352) (409600) (16384) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (147456) (933888) (16384) (16384) (-868352) (409600) (16384) (16384) t_7 = true := combine_splitY2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨1,1⟩ ⟨150,50⟩ ⟨1,-2⟩ 3) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨204,66⟩ ⟨1,-5⟩ 3))) (.splitY2 (.leaf ⟨14,59⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.leaf ⟨1,3⟩ ⟨218,44⟩ ⟨1,-4⟩ 3))) (.leaf ⟨0,3⟩ ⟨184,28⟩ ⟨1,-1⟩ 4))
private theorem c_8 : checkTwoVarTree true (180224) (933888) (16384) (16384) (-868352) (409600) (16384) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-868352) (409600) (16384) (16384) t_9 = true := combine_splitX2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨7,22⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨180,90⟩ ⟨2,-9⟩ 3)) (.leaf ⟨2,7⟩ ⟨206,-84⟩ ⟨0,-1⟩ 5)) (.leaf ⟨0,1⟩ ⟨202,90⟩ ⟨1,-2⟩ 5))
private theorem c_10 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-868352) (409600) (16384) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-868352) (409600) (16384) (16384) t_11 = true := combine_splitY2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitX3 t_4 t_11
private theorem c_12 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-884736) (409600) (32768) (16384) t_12 = true := combine_splitX3 (by decide) c_4 c_11
private def t_13 : TwoVarTree := .skip
private theorem c_13 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-901120) (442368) (16384) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨35,0⟩ ⟨0,-6⟩ 4)) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨130,68⟩ ⟨0,-4⟩ 3))) (.splitY2 (.splitX3 .skip (.leaf ⟨1,9⟩ ⟨144,-14⟩ ⟨0,-1⟩ 5)) (.leaf ⟨1,8⟩ ⟨136,-12⟩ ⟨0,-1⟩ 6)))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨0,5⟩ ⟨196,20⟩ ⟨1,-1⟩ 3) (.splitY2 .skip (.leaf ⟨1,7⟩ ⟨146,-22⟩ ⟨0,-1⟩ 3))))))
private theorem c_14 : checkTwoVarTree true (147456) (966656) (16384) (16384) (-901120) (442368) (16384) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨166,36⟩ ⟨1,-1⟩ 3)) (.leaf ⟨1,0⟩ ⟨168,16⟩ ⟨1,-9⟩ 4)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨166,32⟩ ⟨1,-10⟩ 3))))
private theorem c_15 : checkTwoVarTree true (180224) (966656) (16384) (16384) (-901120) (442368) (16384) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX2 t_14 t_15
private theorem c_16 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-901120) (442368) (16384) (16384) t_16 = true := combine_splitX2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitY2 t_13 t_16
private theorem c_17 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-901120) (442368) (16384) (16384) t_17 = true := combine_splitY2 (by decide) c_13 c_16
private def t_18 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨186,74⟩ ⟨1,-4⟩ 2)) (.splitX3 .skip (.leaf ⟨0,3⟩ ⟨154,86⟩ ⟨1,-2⟩ 2))) (.leaf ⟨1,1⟩ ⟨168,66⟩ ⟨2,-1⟩ 3))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨100,60⟩ ⟨1,-3⟩ 5)))) (.splitY3 (.splitY2 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨204,64⟩ ⟨1,-8⟩ 5))) (.leaf ⟨1,1⟩ ⟨202,64⟩ ⟨1,-5⟩ 4)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨198,64⟩ ⟨1,-2⟩ 3)))))
private theorem c_18 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-868352) (442368) (16384) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨100,70⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨134,84⟩ ⟨1,-1⟩ 3)) (.splitY2 (.leaf ⟨0,1⟩ ⟨118,86⟩ ⟨1,-2⟩ 4) (.splitX2 (.leaf ⟨5,11⟩ ⟨198,-86⟩ ⟨0,-1⟩ 2) (.leaf ⟨0,4⟩ ⟨166,-32⟩ ⟨0,-1⟩ 3))))
private theorem c_19 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-868352) (442368) (16384) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-868352) (442368) (16384) (16384) t_20 = true := combine_splitY2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitX3 t_17 t_20
private theorem c_21 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-884736) (442368) (32768) (16384) t_21 = true := combine_splitX3 (by decide) c_17 c_20
private def t_22 : TwoVarTree := .splitY3 t_12 t_21
private theorem c_22 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-884736) (425984) (32768) (32768) t_22 = true := combine_splitY3 (by decide) c_12 c_21
private def t_23 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨152,32⟩ ⟨1,-8⟩ 5)) (.splitY2 (.leaf ⟨1,1⟩ ⟨204,8⟩ ⟨0,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨16,0⟩ ⟨0,-1⟩ 3))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨16,0⟩ ⟨0,-1⟩ 7)))))) (.splitY3 (.splitY2 (.splitX3 .skip (.leaf ⟨-2,5⟩ ⟨122,48⟩ ⟨1,0⟩ 3)) (.leaf ⟨-1,6⟩ ⟨132,44⟩ ⟨1,0⟩ 3)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨210,0⟩ ⟨0,-5⟩ 7)))))
private theorem c_23 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-901120) (409600) (16384) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨208,10⟩ ⟨0,-7⟩ 5) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨16,0⟩ ⟨0,-1⟩ 5))) (.leaf ⟨1,3⟩ ⟨218,18⟩ ⟨0,-5⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨216,8⟩ ⟨0,-7⟩ 5) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨16,0⟩ ⟨0,-1⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨16,0⟩ ⟨0,-1⟩ 4) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨16,0⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,1⟩ ⟨172,28⟩ ⟨0,-8⟩ 4)))))
private theorem c_24 : checkTwoVarTree true (212992) (925696) (16384) (8192) (-868352) (409600) (16384) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitX2 (.leaf ⟨13,39⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨9,21⟩ ⟨174,-84⟩ ⟨0,-1⟩ 4))
private theorem c_25 : checkTwoVarTree true (212992) (942080) (16384) (8192) (-868352) (409600) (16384) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY2 t_24 t_25
private theorem c_26 : checkTwoVarTree true (212992) (933888) (16384) (16384) (-868352) (409600) (16384) (16384) t_26 = true := combine_splitY2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨202,-8⟩ ⟨0,-5⟩ 4) (.leaf ⟨-1,2⟩ ⟨124,62⟩ ⟨1,0⟩ 2)) (.leaf ⟨0,2⟩ ⟨212,48⟩ ⟨1,-3⟩ 4)) (.leaf ⟨0,1⟩ ⟨160,16⟩ ⟨0,-3⟩ 8))
private theorem c_27 : checkTwoVarTree true (245760) (933888) (16384) (16384) (-868352) (409600) (16384) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-868352) (409600) (16384) (16384) t_28 = true := combine_splitX2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitX3 t_23 t_28
private theorem c_29 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-884736) (409600) (32768) (16384) t_29 = true := combine_splitX3 (by decide) c_23 c_28
private def t_30 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨200,44⟩ ⟨1,-4⟩ 3) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-8⟩ 5) (.leaf ⟨0,1⟩ ⟨178,22⟩ ⟨0,-8⟩ 4)) (.leaf ⟨8,15⟩ ⟨142,-72⟩ ⟨0,-1⟩ 3)) (.splitY3 (.leaf ⟨4,7⟩ ⟨136,-86⟩ ⟨0,-1⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨16,0⟩ ⟨0,-1⟩ 5) (.leaf ⟨-2,3⟩ ⟨202,90⟩ ⟨2,-2⟩ 2))))) (.leaf ⟨-2,5⟩ ⟨218,58⟩ ⟨0,-4⟩ 4))
private theorem c_30 : checkTwoVarTree true (212992) (958464) (16384) (8192) (-884736) (409600) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.leaf ⟨-2,3⟩ ⟨202,90⟩ ⟨2,-2⟩ 7)
private theorem c_31 : checkTwoVarTree true (212992) (974848) (16384) (8192) (-884736) (409600) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitY2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (212992) (966656) (16384) (16384) (-884736) (409600) (32768) (16384) t_32 = true := combine_splitY2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨5,10⟩ ⟨132,-72⟩ ⟨0,-1⟩ 3) (.splitY3 (.leaf ⟨0,1⟩ ⟨182,14⟩ ⟨0,-8⟩ 5) (.leaf ⟨0,0⟩ ⟨16,0⟩ ⟨0,-1⟩ 4))) (.splitY2 (.leaf ⟨0,23⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.leaf ⟨1,5⟩ ⟨112,-22⟩ ⟨0,-1⟩ 2))) (.leaf ⟨-1,5⟩ ⟨164,-30⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,3⟩ ⟨218,-22⟩ ⟨-1,-5⟩ 5))
private theorem c_33 : checkTwoVarTree true (245760) (966656) (16384) (16384) (-884736) (409600) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX2 t_32 t_33
private theorem c_34 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-884736) (409600) (32768) (16384) t_34 = true := combine_splitX2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitY2 t_29 t_34
private theorem c_35 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-884736) (409600) (32768) (16384) t_35 = true := combine_splitY2 (by decide) c_29 c_34
private def t_36 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨-1,6⟩ ⟨128,32⟩ ⟨1,0⟩ 3))) .skip))
private theorem c_36 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-901120) (442368) (16384) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨144,16⟩ ⟨1,-8⟩ 2)) (.leaf ⟨1,0⟩ ⟨152,0⟩ ⟨0,-8⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨212,42⟩ ⟨0,-8⟩ 5) (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨152,28⟩ ⟨0,-9⟩ 6))))) (.splitX2 (.leaf ⟨1,0⟩ ⟨148,16⟩ ⟨0,-8⟩ 4) (.splitY2 (.leaf ⟨6,15⟩ ⟨162,-76⟩ ⟨0,-1⟩ 5) (.leaf ⟨-2,3⟩ ⟨178,90⟩ ⟨2,-2⟩ 2))))
private theorem c_37 : checkTwoVarTree true (212992) (966656) (16384) (16384) (-901120) (442368) (16384) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨194,4⟩ ⟨0,-5⟩ 3) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨-1,7⟩ ⟨86,0⟩ ⟨0,-1⟩ 2)))) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨-2,5⟩ ⟨140,34⟩ ⟨1,0⟩ 2)) (.leaf ⟨0,1⟩ ⟨166,6⟩ ⟨-1,-8⟩ 4)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-9⟩ 5)))) (.splitY2 (.leaf ⟨0,5⟩ ⟨80,-14⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,3⟩ ⟨92,-22⟩ ⟨0,-1⟩ 3)))
private theorem c_38 : checkTwoVarTree true (245760) (958464) (16384) (8192) (-901120) (442368) (16384) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨-1,11⟩ ⟨138,-12⟩ ⟨0,-1⟩ 7) (.splitX3 (.leaf ⟨-1,9⟩ ⟨120,-6⟩ ⟨0,-1⟩ 8) (.leaf ⟨-1,12⟩ ⟨158,-20⟩ ⟨0,-1⟩ 4))) (.leaf ⟨-1,7⟩ ⟨132,-12⟩ ⟨0,-1⟩ 4)) (.leaf ⟨-1,8⟩ ⟨136,-18⟩ ⟨0,-1⟩ 5))
private theorem c_39 : checkTwoVarTree true (245760) (974848) (16384) (8192) (-901120) (442368) (16384) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitY2 t_38 t_39
private theorem c_40 : checkTwoVarTree true (245760) (966656) (16384) (16384) (-901120) (442368) (16384) (16384) t_40 = true := combine_splitY2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .splitX2 t_37 t_40
private theorem c_41 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-901120) (442368) (16384) (16384) t_41 = true := combine_splitX2 (by decide) c_37 c_40
private def t_42 : TwoVarTree := .splitY2 t_36 t_41
private theorem c_42 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-901120) (442368) (16384) (16384) t_42 = true := combine_splitY2 (by decide) c_36 c_41
private def t_43 : TwoVarTree := (.splitY3 (.splitX2 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨13,38⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨16,35⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-8⟩ 5)))) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨214,16⟩ ⟨-1,-8⟩ 4)))))
private theorem c_43 : checkTwoVarTree true (212992) (925696) (16384) (8192) (-868352) (442368) (16384) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,3⟩ ⟨218,38⟩ ⟨0,-6⟩ 3) (.leaf ⟨1,1⟩ ⟨200,32⟩ ⟨0,-8⟩ 4)) (.leaf ⟨1,1⟩ ⟨212,46⟩ ⟨0,-6⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨15,37⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-9⟩ 3))) (.leaf ⟨8,19⟩ ⟨162,-72⟩ ⟨0,-1⟩ 4)))
private theorem c_44 : checkTwoVarTree true (212992) (942080) (16384) (8192) (-868352) (442368) (16384) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitY2 t_43 t_44
private theorem c_45 : checkTwoVarTree true (212992) (933888) (16384) (16384) (-868352) (442368) (16384) (16384) t_45 = true := combine_splitY2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨-1,2⟩ ⟨120,58⟩ ⟨1,-2⟩ 3)) .skip) (.leaf ⟨-1,5⟩ ⟨218,90⟩ ⟨2,-2⟩ 2)) (.splitY2 (.splitY3 (.leaf ⟨1,39⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.leaf ⟨1,1⟩ ⟨194,56⟩ ⟨2,-7⟩ 6)) (.leaf ⟨1,39⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))
private theorem c_46 : checkTwoVarTree true (245760) (925696) (16384) (8192) (-868352) (442368) (16384) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,3⟩ ⟨218,6⟩ ⟨-1,-8⟩ 5) (.splitX3 .skip (.leaf ⟨-1,5⟩ ⟨104,-6⟩ ⟨0,-1⟩ 3))) (.leaf ⟨-4,7⟩ ⟨218,90⟩ ⟨2,-2⟩ 2)) (.leaf ⟨0,1⟩ ⟨148,56⟩ ⟨1,-4⟩ 6))
private theorem c_47 : checkTwoVarTree true (245760) (942080) (16384) (8192) (-868352) (442368) (16384) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitY2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (245760) (933888) (16384) (16384) (-868352) (442368) (16384) (16384) t_48 = true := combine_splitY2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitX2 t_45 t_48
private theorem c_49 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-868352) (442368) (16384) (16384) t_49 = true := combine_splitX2 (by decide) c_45 c_48
private def t_50 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨7,22⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-9⟩ 4)) (.leaf ⟨0,1⟩ ⟨200,72⟩ ⟨0,-3⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨-1,4⟩ ⟨122,-4⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,4⟩ ⟨152,-50⟩ ⟨0,-1⟩ 2)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-6⟩ 3)))
private theorem c_50 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-868352) (442368) (16384) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY2 t_49 t_50
private theorem c_51 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-868352) (442368) (16384) (16384) t_51 = true := combine_splitY2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitX3 t_42 t_51
private theorem c_52 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-884736) (442368) (32768) (16384) t_52 = true := combine_splitX3 (by decide) c_42 c_51
private def t_53 : TwoVarTree := .splitY3 t_35 t_52
private theorem c_53 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-884736) (425984) (32768) (32768) t_53 = true := combine_splitY3 (by decide) c_35 c_52
private def t_54 : TwoVarTree := .splitX2 t_22 t_53
private theorem c_54 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-884736) (425984) (32768) (32768) t_54 = true := combine_splitX2 (by decide) c_22 c_53
private def t_55 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨168,56⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,3⟩ ⟨138,60⟩ ⟨1,-2⟩ 4)) (.splitY3 (.leaf ⟨4,11⟩ ⟨64,0⟩ ⟨0,0⟩ 6) (.splitX3 (.leaf ⟨0,3⟩ ⟨186,48⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,1⟩ ⟨218,72⟩ ⟨0,-3⟩ 2))))
private theorem c_55 : checkTwoVarTree true (147456) (933888) (16384) (16384) (-819200) (425984) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,5⟩ ⟨206,36⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨71,1⟩ ⟨-1,-2⟩ 7)) (.leaf ⟨0,3⟩ ⟨168,40⟩ ⟨1,-1⟩ 4)) (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨218,90⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 2)) (.leaf ⟨-2,5⟩ ⟨218,68⟩ ⟨0,-3⟩ 5)))
private theorem c_56 : checkTwoVarTree true (180224) (933888) (16384) (16384) (-819200) (425984) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitX2 t_55 t_56
private theorem c_57 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-819200) (425984) (32768) (32768) t_57 = true := combine_splitX2 (by decide) c_55 c_56
private def t_58 : TwoVarTree := (.splitX2 (.leaf ⟨2,5⟩ ⟨216,-88⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨218,86⟩ ⟨0,-2⟩ 7))
private theorem c_58 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-819200) (425984) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitY2 t_57 t_58
private theorem c_59 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-819200) (425984) (32768) (32768) t_59 = true := combine_splitY2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨15,38⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.splitX3 (.splitX2 (.leaf ⟨13,38⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨16,37⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨218,44⟩ ⟨-1,-4⟩ 4))) (.splitY3 (.leaf ⟨0,1⟩ ⟨96,32⟩ ⟨0,-1⟩ 4) (.splitX3 (.leaf ⟨5,18⟩ ⟨200,-80⟩ ⟨0,-1⟩ 8) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-1⟩ 2))))
private theorem c_60 : checkTwoVarTree true (212992) (933888) (16384) (16384) (-819200) (425984) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY2 (.leaf ⟨0,7⟩ ⟨134,-26⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨120,12⟩ ⟨0,-1⟩ 4))
private theorem c_61 : checkTwoVarTree true (245760) (933888) (16384) (16384) (-819200) (425984) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitX2 t_60 t_61
private theorem c_62 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-819200) (425984) (32768) (32768) t_62 = true := combine_splitX2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := (.splitX2 (.leaf ⟨0,1⟩ ⟨186,32⟩ ⟨0,-1⟩ 4) (.leaf ⟨-1,1⟩ ⟨214,24⟩ ⟨0,-1⟩ 4))
private theorem c_63 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-819200) (425984) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitY2 t_62 t_63
private theorem c_64 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-819200) (425984) (32768) (32768) t_64 = true := combine_splitY2 (by decide) c_62 c_63
private def t_65 : TwoVarTree := .splitX2 t_59 t_64
private theorem c_65 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-819200) (425984) (32768) (32768) t_65 = true := combine_splitX2 (by decide) c_59 c_64
private def t_66 : TwoVarTree := .splitX3 t_54 t_65
private theorem c_66 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-851968) (425984) (65536) (32768) t_66 = true := combine_splitX3 (by decide) c_54 c_65
private def t_67 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨102,66⟩ ⟨1,-3⟩ 4))) .skip) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨118,-38⟩ ⟨0,-1⟩ 3))) .skip)))
private theorem c_67 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-901120) (475136) (16384) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨170,20⟩ ⟨0,-3⟩ 6))) .skip))
private theorem c_68 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-868352) (475136) (16384) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨200,60⟩ ⟨1,-4⟩ 2)) .skip) (.splitY3 (.leaf ⟨0,4⟩ ⟨168,22⟩ ⟨1,-1⟩ 3) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨200,52⟩ ⟨1,-2⟩ 2)))) (.splitY2 (.splitY3 (.leaf ⟨0,3⟩ ⟨106,34⟩ ⟨0,-3⟩ 3) .skip) (.leaf ⟨1,8⟩ ⟨176,-8⟩ ⟨1,-1⟩ 4))) (.leaf ⟨0,1⟩ ⟨130,76⟩ ⟨3,-4⟩ 7))
private theorem c_69 : checkTwoVarTree true (147456) (966656) (16384) (16384) (-868352) (475136) (16384) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨102,-30⟩ ⟨0,-1⟩ 2) .skip) (.splitY3 (.leaf ⟨0,1⟩ ⟨122,72⟩ ⟨1,-6⟩ 4) (.leaf ⟨1,8⟩ ⟨176,-18⟩ ⟨1,-1⟩ 4))) (.splitY2 (.leaf ⟨1,1⟩ ⟨204,58⟩ ⟨0,-9⟩ 6) (.leaf ⟨1,1⟩ ⟨154,52⟩ ⟨0,-5⟩ 4))) (.leaf ⟨5,10⟩ ⟨172,-78⟩ ⟨0,-1⟩ 4))
private theorem c_70 : checkTwoVarTree true (180224) (966656) (16384) (16384) (-868352) (475136) (16384) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitX2 t_69 t_70
private theorem c_71 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-868352) (475136) (16384) (16384) t_71 = true := combine_splitX2 (by decide) c_69 c_70
private def t_72 : TwoVarTree := .splitY2 t_68 t_71
private theorem c_72 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-868352) (475136) (16384) (16384) t_72 = true := combine_splitY2 (by decide) c_68 c_71
private def t_73 : TwoVarTree := .splitX3 t_67 t_72
private theorem c_73 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-884736) (475136) (32768) (16384) t_73 = true := combine_splitX3 (by decide) c_67 c_72
private def t_74 : TwoVarTree := .skip
private theorem c_74 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-901120) (507904) (16384) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .skip
private theorem c_75 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-868352) (507904) (16384) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨0,5⟩ ⟨210,28⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,4⟩ ⟨162,8⟩ ⟨0,-3⟩ 4))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,5⟩ ⟨218,16⟩ ⟨1,-2⟩ 3)) (.leaf ⟨0,5⟩ ⟨214,6⟩ ⟨0,-2⟩ 3)))))
private theorem c_76 : checkTwoVarTree true (147456) (966656) (16384) (16384) (-868352) (507904) (16384) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))) (.splitX2 (.splitY2 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨122,68⟩ ⟨0,-4⟩ 3)) (.leaf ⟨0,1⟩ ⟨124,72⟩ ⟨2,-4⟩ 2)) (.leaf ⟨1,0⟩ ⟨174,16⟩ ⟨-1,-12⟩ 3))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨138,86⟩ ⟨4,-4⟩ 3))))
private theorem c_77 : checkTwoVarTree true (180224) (966656) (16384) (16384) (-868352) (507904) (16384) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX2 t_76 t_77
private theorem c_78 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-868352) (507904) (16384) (16384) t_78 = true := combine_splitX2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitY2 t_75 t_78
private theorem c_79 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-868352) (507904) (16384) (16384) t_79 = true := combine_splitY2 (by decide) c_75 c_78
private def t_80 : TwoVarTree := .splitX3 t_74 t_79
private theorem c_80 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-884736) (507904) (32768) (16384) t_80 = true := combine_splitX3 (by decide) c_74 c_79
private def t_81 : TwoVarTree := .splitY3 t_73 t_80
private theorem c_81 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-884736) (491520) (32768) (32768) t_81 = true := combine_splitY3 (by decide) c_73 c_80
private def t_82 : TwoVarTree := .skip
private theorem c_82 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-901120) (475136) (16384) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨3,9⟩ ⟨154,-66⟩ ⟨0,-1⟩ 3) (.leaf ⟨-2,3⟩ ⟨178,90⟩ ⟨2,-2⟩ 2)))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨150,8⟩ ⟨-1,-9⟩ 4))))
private theorem c_83 : checkTwoVarTree true (212992) (966656) (16384) (16384) (-901120) (475136) (16384) (16384) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-9⟩ 3))) (.leaf ⟨0,3⟩ ⟨102,-28⟩ ⟨0,-1⟩ 4))) .skip) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨-1,11⟩ ⟨140,8⟩ ⟨1,0⟩ 2) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨216,-6⟩ ⟨-2,-7⟩ 3))) (.splitY3 (.leaf ⟨-1,7⟩ ⟨122,-6⟩ ⟨0,-1⟩ 4) (.splitX3 .skip (.leaf ⟨-1,12⟩ ⟨160,-16⟩ ⟨0,-1⟩ 4)))) (.leaf ⟨1,3⟩ ⟨218,-16⟩ ⟨-1,-5⟩ 4)))
private theorem c_84 : checkTwoVarTree true (245760) (966656) (16384) (16384) (-901120) (475136) (16384) (16384) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitX2 t_83 t_84
private theorem c_85 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-901120) (475136) (16384) (16384) t_85 = true := combine_splitX2 (by decide) c_83 c_84
private def t_86 : TwoVarTree := .splitY2 t_82 t_85
private theorem c_86 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-901120) (475136) (16384) (16384) t_86 = true := combine_splitY2 (by decide) c_82 c_85
private def t_87 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨142,24⟩ ⟨-1,-9⟩ 6)) (.leaf ⟨9,21⟩ ⟨172,-76⟩ ⟨0,-1⟩ 2)))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-9⟩ 5) (.leaf ⟨9,21⟩ ⟨170,-86⟩ ⟨0,-1⟩ 4)))))))
private theorem c_87 : checkTwoVarTree true (212992) (933888) (16384) (16384) (-868352) (475136) (16384) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨1,40⟩ ⟨128,0⟩ ⟨0,0⟩ 5))) .skip) (.splitX2 (.leaf ⟨-1,4⟩ ⟨218,90⟩ ⟨2,-1⟩ 3) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨186,82⟩ ⟨2,-9⟩ 4)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨2,-9⟩ 7))) (.splitY3 (.leaf ⟨0,1⟩ ⟨134,60⟩ ⟨1,-4⟩ 3) (.leaf ⟨0,1⟩ ⟨116,56⟩ ⟨1,-4⟩ 5)))))
private theorem c_88 : checkTwoVarTree true (245760) (933888) (16384) (16384) (-868352) (475136) (16384) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitX2 t_87 t_88
private theorem c_89 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-868352) (475136) (16384) (16384) t_89 = true := combine_splitX2 (by decide) c_87 c_88
private def t_90 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨218,40⟩ ⟨-1,-9⟩ 5) (.splitX3 .skip (.leaf ⟨7,14⟩ ⟨166,-86⟩ ⟨0,-1⟩ 3))) (.leaf ⟨7,14⟩ ⟨160,-88⟩ ⟨0,-1⟩ 6)) (.splitY2 (.splitY3 (.leaf ⟨9,21⟩ ⟨180,-86⟩ ⟨0,-1⟩ 4) (.splitX3 .skip (.leaf ⟨-6,11⟩ ⟨218,82⟩ ⟨2,-1⟩ 3))) (.leaf ⟨9,22⟩ ⟨128,0⟩ ⟨0,0⟩ 8)))
private theorem c_90 : checkTwoVarTree true (212992) (958464) (16384) (8192) (-868352) (475136) (16384) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨3,11⟩ ⟨170,-72⟩ ⟨0,-1⟩ 7) (.leaf ⟨0,3⟩ ⟨210,68⟩ ⟨-1,-7⟩ 4)) (.leaf ⟨-1,6⟩ ⟨144,-12⟩ ⟨0,-1⟩ 4))
private theorem c_91 : checkTwoVarTree true (212992) (974848) (16384) (8192) (-868352) (475136) (16384) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitY2 t_90 t_91
private theorem c_92 : checkTwoVarTree true (212992) (966656) (16384) (16384) (-868352) (475136) (16384) (16384) t_92 = true := combine_splitY2 (by decide) c_90 c_91
private def t_93 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨-4,7⟩ ⟨202,82⟩ ⟨1,-3⟩ 3) (.leaf ⟨0,4⟩ ⟨128,-34⟩ ⟨0,-1⟩ 3)) (.splitX2 (.leaf ⟨-1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨154,6⟩ ⟨-1,-3⟩ 3)))
private theorem c_93 : checkTwoVarTree true (245760) (966656) (16384) (16384) (-868352) (475136) (16384) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitX2 t_92 t_93
private theorem c_94 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-868352) (475136) (16384) (16384) t_94 = true := combine_splitX2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .splitY2 t_89 t_94
private theorem c_95 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-868352) (475136) (16384) (16384) t_95 = true := combine_splitY2 (by decide) c_89 c_94
private def t_96 : TwoVarTree := .splitX3 t_86 t_95
private theorem c_96 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-884736) (475136) (32768) (16384) t_96 = true := combine_splitX3 (by decide) c_86 c_95
private def t_97 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨-1,11⟩ ⟨144,-8⟩ ⟨0,-1⟩ 4)) (.leaf ⟨1,1⟩ ⟨218,8⟩ ⟨-2,-9⟩ 7)))) .skip)))
private theorem c_97 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-901120) (507904) (16384) (16384) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,25⟩ ⟨96,0⟩ ⟨0,0⟩ 3))))) .skip))
private theorem c_98 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-868352) (507904) (16384) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨1,0⟩ ⟨144,-6⟩ ⟨-1,-9⟩ 3) (.leaf ⟨0,1⟩ ⟨140,76⟩ ⟨3,-9⟩ 3)) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨136,84⟩ ⟨3,-7⟩ 6))) (.splitX2 (.leaf ⟨1,0⟩ ⟨164,0⟩ ⟨-1,-10⟩ 3) (.leaf ⟨-2,3⟩ ⟨162,90⟩ ⟨1,-2⟩ 3)))
private theorem c_99 : checkTwoVarTree true (212992) (966656) (16384) (16384) (-868352) (507904) (16384) (16384) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitY2 (.splitX3 .skip (.leaf ⟨-4,7⟩ ⟨202,76⟩ ⟨1,-3⟩ 2)) (.splitX3 .skip (.leaf ⟨-1,12⟩ ⟨162,-22⟩ ⟨0,-1⟩ 5))) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨128,66⟩ ⟨1,-5⟩ 3))) (.splitY2 (.splitY3 (.leaf ⟨0,3⟩ ⟨104,-26⟩ ⟨0,-1⟩ 3) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨128,72⟩ ⟨1,-5⟩ 3))) (.leaf ⟨0,3⟩ ⟨110,-28⟩ ⟨0,-1⟩ 3))) (.leaf ⟨0,1⟩ ⟨178,76⟩ ⟨2,-9⟩ 5))
private theorem c_100 : checkTwoVarTree true (245760) (966656) (16384) (16384) (-868352) (507904) (16384) (16384) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitX2 t_99 t_100
private theorem c_101 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-868352) (507904) (16384) (16384) t_101 = true := combine_splitX2 (by decide) c_99 c_100
private def t_102 : TwoVarTree := .splitY2 t_98 t_101
private theorem c_102 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-868352) (507904) (16384) (16384) t_102 = true := combine_splitY2 (by decide) c_98 c_101
private def t_103 : TwoVarTree := .splitX3 t_97 t_102
private theorem c_103 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-884736) (507904) (32768) (16384) t_103 = true := combine_splitX3 (by decide) c_97 c_102
private def t_104 : TwoVarTree := .splitY3 t_96 t_103
private theorem c_104 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-884736) (491520) (32768) (32768) t_104 = true := combine_splitY3 (by decide) c_96 c_103
private def t_105 : TwoVarTree := .splitX2 t_81 t_104
private theorem c_105 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-884736) (491520) (32768) (32768) t_105 = true := combine_splitX2 (by decide) c_81 c_104
private def t_106 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨1,1⟩ ⟨154,76⟩ ⟨1,-3⟩ 2) .skip)) (.splitY3 (.splitY2 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨184,48⟩ ⟨1,-3⟩ 2)) (.leaf ⟨1,1⟩ ⟨168,48⟩ ⟨1,-2⟩ 2)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨174,48⟩ ⟨1,-3⟩ 2)))) (.leaf ⟨0,3⟩ ⟨186,28⟩ ⟨0,-3⟩ 5)) (.leaf ⟨0,3⟩ ⟨146,46⟩ ⟨0,-3⟩ 7))
private theorem c_106 : checkTwoVarTree true (147456) (933888) (16384) (16384) (-819200) (475136) (32768) (16384) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.splitY2 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨212,80⟩ ⟨0,-7⟩ 3)) (.leaf ⟨1,1⟩ ⟨154,56⟩ ⟨0,-5⟩ 4)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨202,76⟩ ⟨0,-7⟩ 3))) (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨200,56⟩ ⟨0,-9⟩ 5) .skip) (.leaf ⟨1,1⟩ ⟨212,38⟩ ⟨-1,-9⟩ 5))) (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨218,76⟩ ⟨-1,-7⟩ 4) (.leaf ⟨0,1⟩ ⟨200,84⟩ ⟨-1,-11⟩ 4)) (.leaf ⟨0,3⟩ ⟨170,12⟩ ⟨0,-2⟩ 2)))
private theorem c_107 : checkTwoVarTree true (180224) (925696) (16384) (8192) (-819200) (475136) (32768) (16384) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,3⟩ ⟨122,46⟩ ⟨0,-3⟩ 3) (.splitY2 (.leaf ⟨10,39⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-11⟩ 5))) (.leaf ⟨0,1⟩ ⟨218,76⟩ ⟨-1,-4⟩ 4))
private theorem c_108 : checkTwoVarTree true (180224) (942080) (16384) (8192) (-819200) (475136) (32768) (16384) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitY2 t_107 t_108
private theorem c_109 : checkTwoVarTree true (180224) (933888) (16384) (16384) (-819200) (475136) (32768) (16384) t_109 = true := combine_splitY2 (by decide) c_107 c_108
private def t_110 : TwoVarTree := .splitX2 t_106 t_109
private theorem c_110 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-819200) (475136) (32768) (16384) t_110 = true := combine_splitX2 (by decide) c_106 c_109
private def t_111 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨154,54⟩ ⟨1,-2⟩ 3))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨168,-4⟩ ⟨0,-2⟩ 4)))) (.splitY3 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨204,44⟩ ⟨-1,-7⟩ 7)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨200,20⟩ ⟨-1,-4⟩ 4))))) (.splitX2 (.leaf ⟨0,3⟩ ⟨146,58⟩ ⟨0,-6⟩ 6) (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨200,72⟩ ⟨1,-6⟩ 3) (.leaf ⟨11,39⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨0,1⟩ ⟨148,56⟩ ⟨1,-2⟩ 4))))
private theorem c_111 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-819200) (507904) (32768) (16384) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := .splitY3 t_110 t_111
private theorem c_112 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-819200) (491520) (32768) (32768) t_112 = true := combine_splitY3 (by decide) c_110 c_111
private def t_113 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,3⟩ ⟨218,28⟩ ⟨0,-3⟩ 5) (.splitX3 (.leaf ⟨1,1⟩ ⟨194,48⟩ ⟨1,-3⟩ 4) (.leaf ⟨0,1⟩ ⟨190,90⟩ ⟨2,-3⟩ 3))) (.splitY3 (.leaf ⟨0,1⟩ ⟨208,80⟩ ⟨0,-2⟩ 3) (.splitX3 (.leaf ⟨0,1⟩ ⟨150,80⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨18,0⟩ ⟨0,-1⟩ 3))))
private theorem c_113 : checkTwoVarTree true (147456) (966656) (16384) (16384) (-819200) (491520) (32768) (32768) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨160,76⟩ ⟨0,-3⟩ 4) (.leaf ⟨-1,4⟩ ⟨218,-16⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨-2,5⟩ ⟨162,58⟩ ⟨0,-4⟩ 5) (.splitY2 (.splitY3 (.leaf ⟨0,11⟩ ⟨158,-12⟩ ⟨0,-1⟩ 5) (.splitX3 (.leaf ⟨2,9⟩ ⟨142,-36⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,12⟩ ⟨172,-16⟩ ⟨0,-1⟩ 4))) (.leaf ⟨0,4⟩ ⟨134,-22⟩ ⟨0,-1⟩ 4))) (.leaf ⟨-1,4⟩ ⟨164,0⟩ ⟨0,-1⟩ 5)))
private theorem c_114 : checkTwoVarTree true (180224) (958464) (16384) (8192) (-819200) (491520) (32768) (32768) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := (.leaf ⟨-1,4⟩ ⟨202,28⟩ ⟨1,-1⟩ 6)
private theorem c_115 : checkTwoVarTree true (180224) (974848) (16384) (8192) (-819200) (491520) (32768) (32768) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := .splitY2 t_114 t_115
private theorem c_116 : checkTwoVarTree true (180224) (966656) (16384) (16384) (-819200) (491520) (32768) (32768) t_116 = true := combine_splitY2 (by decide) c_114 c_115
private def t_117 : TwoVarTree := .splitX2 t_113 t_116
private theorem c_117 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-819200) (491520) (32768) (32768) t_117 = true := combine_splitX2 (by decide) c_113 c_116
private def t_118 : TwoVarTree := .splitY2 t_112 t_117
private theorem c_118 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-819200) (491520) (32768) (32768) t_118 = true := combine_splitY2 (by decide) c_112 c_117
private def t_119 : TwoVarTree := (.splitY3 (.leaf ⟨0,3⟩ ⟨122,62⟩ ⟨1,-2⟩ 6) (.splitX3 (.splitY3 (.splitX2 (.splitY2 .skip (.leaf ⟨-1,5⟩ ⟨194,72⟩ ⟨1,-3⟩ 3)) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨142,78⟩ ⟨2,-9⟩ 4))) .skip) (.splitX2 (.leaf ⟨-2,5⟩ ⟨150,60⟩ ⟨1,-1⟩ 2) (.leaf ⟨-4,5⟩ ⟨146,82⟩ ⟨1,-1⟩ 3))))
private theorem c_119 : checkTwoVarTree true (212992) (925696) (16384) (8192) (-819200) (491520) (32768) (32768) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨4,7⟩ ⟨132,-84⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨218,78⟩ ⟨-1,-5⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨132,90⟩ ⟨3,-9⟩ 4) (.leaf ⟨0,1⟩ ⟨144,72⟩ ⟨2,-9⟩ 4)) (.leaf ⟨-2,5⟩ ⟨212,76⟩ ⟨1,-1⟩ 3)))
private theorem c_120 : checkTwoVarTree true (212992) (942080) (16384) (8192) (-819200) (491520) (32768) (32768) t_120 = true := by decide +kernel
private def t_121 : TwoVarTree := .splitY2 t_119 t_120
private theorem c_121 : checkTwoVarTree true (212992) (933888) (16384) (16384) (-819200) (491520) (32768) (32768) t_121 = true := combine_splitY2 (by decide) c_119 c_120
private def t_122 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨126,62⟩ ⟨1,-4⟩ 3) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨172,88⟩ ⟨2,-9⟩ 3))) (.splitY3 (.leaf ⟨-1,7⟩ ⟨118,-10⟩ ⟨0,-1⟩ 3) (.leaf ⟨-1,6⟩ ⟨96,-2⟩ ⟨0,-1⟩ 4))) (.leaf ⟨1,40⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨218,90⟩ ⟨1,-2⟩ 2))
private theorem c_122 : checkTwoVarTree true (245760) (925696) (16384) (8192) (-819200) (475136) (32768) (16384) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.leaf ⟨-1,4⟩ ⟨218,86⟩ ⟨2,-2⟩ 3) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨-1,6⟩ ⟨100,0⟩ ⟨0,-1⟩ 3)))) (.splitY2 (.splitY3 (.leaf ⟨1,39⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨1,40⟩ ⟨128,0⟩ ⟨0,0⟩ 6))) (.splitX2 (.leaf ⟨-4,9⟩ ⟨218,58⟩ ⟨1,-2⟩ 2) (.leaf ⟨0,1⟩ ⟨154,58⟩ ⟨0,-3⟩ 4)))
private theorem c_123 : checkTwoVarTree true (245760) (925696) (16384) (8192) (-819200) (507904) (32768) (16384) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := .splitY3 t_122 t_123
private theorem c_124 : checkTwoVarTree true (245760) (925696) (16384) (8192) (-819200) (491520) (32768) (32768) t_124 = true := combine_splitY3 (by decide) c_122 c_123
private def t_125 : TwoVarTree := (.splitY3 (.leaf ⟨-2,3⟩ ⟨202,88⟩ ⟨1,-2⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨152,76⟩ ⟨2,-9⟩ 5) (.leaf ⟨-2,3⟩ ⟨168,80⟩ ⟨1,-3⟩ 3)) (.leaf ⟨0,1⟩ ⟨218,84⟩ ⟨0,-4⟩ 3)))
private theorem c_125 : checkTwoVarTree true (245760) (942080) (16384) (8192) (-819200) (491520) (32768) (32768) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := .splitY2 t_124 t_125
private theorem c_126 : checkTwoVarTree true (245760) (933888) (16384) (16384) (-819200) (491520) (32768) (32768) t_126 = true := combine_splitY2 (by decide) c_124 c_125
private def t_127 : TwoVarTree := .splitX2 t_121 t_126
private theorem c_127 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-819200) (491520) (32768) (32768) t_127 = true := combine_splitX2 (by decide) c_121 c_126
private def t_128 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-2,5⟩ ⟨198,68⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,1⟩ ⟨208,84⟩ ⟨1,-1⟩ 3)) (.splitY2 (.leaf ⟨0,1⟩ ⟨190,86⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,1⟩ ⟨218,86⟩ ⟨0,-2⟩ 3)))
private theorem c_128 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-819200) (491520) (32768) (32768) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := .splitY2 t_127 t_128
private theorem c_129 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-819200) (491520) (32768) (32768) t_129 = true := combine_splitY2 (by decide) c_127 c_128
private def t_130 : TwoVarTree := .splitX2 t_118 t_129
private theorem c_130 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-819200) (491520) (32768) (32768) t_130 = true := combine_splitX2 (by decide) c_118 c_129
private def t_131 : TwoVarTree := .splitX3 t_105 t_130
private theorem c_131 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-851968) (491520) (65536) (32768) t_131 = true := combine_splitX3 (by decide) c_105 c_130
private def t_132 : TwoVarTree := .splitY3 t_66 t_131
private theorem c_132 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-851968) (458752) (65536) (65536) t_132 = true := combine_splitY3 (by decide) c_66 c_131

def s3_tree_208 : TwoVarTree := t_132
theorem s3_cert_208 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-851968) (458752) (65536) (65536) s3_tree_208 = true := c_132

end DualSmale
