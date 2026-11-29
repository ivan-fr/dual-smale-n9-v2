import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,2⟩ ⟨106,20⟩ ⟨1,-4⟩ 5) (.leaf ⟨0,0⟩ ⟨154,-28⟩ ⟨-2,-5⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨102,0⟩ ⟨-1,-5⟩ 3) (.leaf ⟨0,2⟩ ⟨126,0⟩ ⟨-1,-5⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨168,-32⟩ ⟨-2,-5⟩ 7) (.splitX3 (.splitX2 (.leaf ⟨0,4⟩ ⟨156,18⟩ ⟨3,-9⟩ 3) (.leaf ⟨0,1⟩ ⟨162,32⟩ ⟨2,-9⟩ 3)) (.leaf ⟨0,0⟩ ⟨124,0⟩ ⟨-1,-5⟩ 5))))
private theorem c_0 : checkTwoVarTree true (147456) (933888) (16384) (16384) (-491520) (819200) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨204,16⟩ ⟨1,-8⟩ 4) (.leaf ⟨0,0⟩ ⟨148,8⟩ ⟨0,-5⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,4⟩ ⟨128,12⟩ ⟨1,-5⟩ 3) (.leaf ⟨0,2⟩ ⟨96,6⟩ ⟨1,-5⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨172,16⟩ ⟨0,-5⟩ 5) (.splitX3 (.leaf ⟨0,2⟩ ⟨204,4⟩ ⟨1,-9⟩ 5) (.leaf ⟨0,0⟩ ⟨124,32⟩ ⟨1,-5⟩ 4))))
private theorem c_1 : checkTwoVarTree true (180224) (933888) (16384) (16384) (-491520) (819200) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitX2 t_0 t_1
private theorem c_2 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-491520) (819200) (32768) (32768) t_2 = true := combine_splitX2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨18,-2⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,24⟩ ⟨-1,-6⟩ 3) (.leaf ⟨0,0⟩ ⟨74,0⟩ ⟨-1,-3⟩ 3)) (.leaf ⟨-1,12⟩ ⟨182,-16⟩ ⟨0,0⟩ 3))) (.leaf ⟨0,2⟩ ⟨33,-5⟩ ⟨0,0⟩ 6))
private theorem c_3 : checkTwoVarTree true (147456) (933888) (16384) (16384) (-425984) (819200) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨214,30⟩ ⟨0,-7⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨132,48⟩ ⟨1,-6⟩ 4) (.leaf ⟨0,0⟩ ⟨180,56⟩ ⟨1,-8⟩ 3))) (.leaf ⟨0,2⟩ ⟨35,-2⟩ ⟨0,0⟩ 4))
private theorem c_4 : checkTwoVarTree true (180224) (933888) (16384) (16384) (-425984) (819200) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-425984) (819200) (32768) (32768) t_5 = true := combine_splitX2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitX3 t_2 t_5
private theorem c_6 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-458752) (819200) (65536) (32768) t_6 = true := combine_splitX3 (by decide) c_2 c_5
private def t_7 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨196,-16⟩ ⟨-1,-4⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,-14⟩ ⟨-1,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨104,16⟩ ⟨1,-5⟩ 3)) (.leaf ⟨0,0⟩ ⟨67,9⟩ ⟨0,-2⟩ 3))) (.leaf ⟨0,0⟩ ⟨200,-32⟩ ⟨-2,-5⟩ 4))
private theorem c_7 : checkTwoVarTree true (147456) (966656) (16384) (16384) (-491520) (819200) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨212,-8⟩ ⟨0,-5⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨132,2⟩ ⟨1,-5⟩ 5) (.leaf ⟨0,0⟩ ⟨36,1⟩ ⟨0,-1⟩ 3))) (.leaf ⟨0,0⟩ ⟨188,16⟩ ⟨0,-5⟩ 4))
private theorem c_8 : checkTwoVarTree true (180224) (966656) (16384) (16384) (-491520) (819200) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-491520) (819200) (32768) (32768) t_9 = true := combine_splitX2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitX2 (.leaf ⟨1,3⟩ ⟨200,-78⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨212,-28⟩ ⟨-1,-2⟩ 4))
private theorem c_10 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-425984) (819200) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-458752) (819200) (65536) (32768) t_11 = true := combine_splitX3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitY2 t_6 t_11
private theorem c_12 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-458752) (819200) (65536) (32768) t_12 = true := combine_splitY2 (by decide) c_6 c_11
private def t_13 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨126,0⟩ ⟨0,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨192,0⟩ ⟨0,-5⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨-2,9⟩ ⟨206,20⟩ ⟨5,-10⟩ 3) (.leaf ⟨0,1⟩ ⟨124,32⟩ ⟨2,-5⟩ 3)) (.leaf ⟨0,1⟩ ⟨166,-28⟩ ⟨-1,-7⟩ 5))) (.splitY3 (.leaf ⟨0,0⟩ ⟨184,-8⟩ ⟨0,-5⟩ 4) (.splitX3 (.leaf ⟨-1,5⟩ ⟨156,16⟩ ⟨3,-6⟩ 4) (.leaf ⟨0,0⟩ ⟨156,0⟩ ⟨0,-5⟩ 3))))
private theorem c_13 : checkTwoVarTree true (212992) (933888) (16384) (16384) (-491520) (819200) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨168,-34⟩ ⟨-1,-3⟩ 3) (.splitX3 (.leaf ⟨1,6⟩ ⟨218,-16⟩ ⟨3,-10⟩ 7) (.leaf ⟨0,2⟩ ⟨154,18⟩ ⟨2,-7⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨158,32⟩ ⟨1,-3⟩ 3) (.splitX3 (.leaf ⟨0,1⟩ ⟨100,8⟩ ⟨1,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨138,16⟩ ⟨1,-4⟩ 3))))
private theorem c_14 : checkTwoVarTree true (245760) (933888) (16384) (16384) (-491520) (819200) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-491520) (819200) (32768) (32768) t_15 = true := combine_splitX2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,4⟩ ⟨76,-11⟩ ⟨0,0⟩ 3) (.leaf ⟨1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨0,2⟩ ⟨202,4⟩ ⟨-1,-3⟩ 3)) (.splitY2 (.leaf ⟨1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨212,12⟩ ⟨0,-5⟩ 3)))
private theorem c_16 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-425984) (819200) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX3 t_15 t_16
private theorem c_17 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-458752) (819200) (65536) (32768) t_17 = true := combine_splitX3 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨208,-34⟩ ⟨0,-5⟩ 2) (.leaf ⟨0,1⟩ ⟨18,-1⟩ ⟨0,0⟩ 8)) (.leaf ⟨0,0⟩ ⟨200,-44⟩ ⟨-1,-3⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨146,0⟩ ⟨0,-3⟩ 7) (.leaf ⟨0,0⟩ ⟨69,-6⟩ ⟨0,-1⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨214,66⟩ ⟨2,-5⟩ 4) (.leaf ⟨-1,0⟩ ⟨212,84⟩ ⟨0,0⟩ 3)))
private theorem c_18 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-458752) (819200) (65536) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-458752) (819200) (65536) (32768) t_19 = true := combine_splitY2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitX2 t_12 t_19
private theorem c_20 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-458752) (819200) (65536) (32768) t_20 = true := combine_splitX2 (by decide) c_12 c_19
private def t_21 : TwoVarTree := (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨0,2⟩ ⟨192,24⟩ ⟨2,-11⟩ 3)))))
private theorem c_21 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-491520) (868352) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨80,19⟩ ⟨0,-4⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-6⟩ 4))) (.splitX3 (.leaf ⟨0,1⟩ ⟨75,-10⟩ ⟨0,-4⟩ 5) (.leaf ⟨0,0⟩ ⟨164,-8⟩ ⟨-1,-6⟩ 3)))
private theorem c_22 : checkTwoVarTree true (147456) (966656) (16384) (16384) (-491520) (868352) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨104,8⟩ ⟨1,-5⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨21,1⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨21,-1⟩ ⟨0,-1⟩ 4))) (.splitX3 (.leaf ⟨0,1⟩ ⟨116,4⟩ ⟨1,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨158,24⟩ ⟨1,-6⟩ 3)))
private theorem c_23 : checkTwoVarTree true (180224) (966656) (16384) (16384) (-491520) (868352) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-491520) (868352) (32768) (16384) t_24 = true := combine_splitX2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitY2 t_21 t_24
private theorem c_25 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-491520) (868352) (32768) (16384) t_25 = true := combine_splitY2 (by decide) c_21 c_24
private def t_26 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨134,0⟩ ⟨-1,-6⟩ 3))) (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,-3⟩ 7) (.leaf ⟨0,1⟩ ⟨70,-11⟩ ⟨0,-4⟩ 3))))))
private theorem c_26 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-491520) (901120) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitY3 t_25 t_26
private theorem c_27 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-491520) (884736) (32768) (32768) t_27 = true := combine_splitY3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨124,16⟩ ⟨-1,-8⟩ 3)) (.leaf ⟨0,3⟩ ⟨32,0⟩ ⟨0,0⟩ 8))) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨124,16⟩ ⟨-1,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨-2,-7⟩ 4)) (.leaf ⟨0,2⟩ ⟨35,-5⟩ ⟨0,0⟩ 5)) .skip))
private theorem c_28 : checkTwoVarTree true (147456) (933888) (16384) (16384) (-425984) (884736) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,2⟩ ⟨108,20⟩ ⟨1,-6⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨-1,-4⟩ 5) (.leaf ⟨0,0⟩ ⟨128,48⟩ ⟨1,-8⟩ 3))) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨130,-14⟩ ⟨-2,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨128,34⟩ ⟨1,-7⟩ 3)) (.leaf ⟨0,0⟩ ⟨160,66⟩ ⟨2,-9⟩ 4)) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨160,-8⟩ ⟨-3,-8⟩ 3))))))
private theorem c_29 : checkTwoVarTree true (180224) (933888) (16384) (16384) (-425984) (884736) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-425984) (884736) (32768) (32768) t_30 = true := combine_splitX2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨148,80⟩ ⟨2,-7⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,4⟩ ⟨164,-4⟩ ⟨-1,-5⟩ 4) (.leaf ⟨0,1⟩ ⟨72,10⟩ ⟨0,-2⟩ 3)))) (.splitY3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨154,16⟩ ⟨-1,-8⟩ 3) (.leaf ⟨0,0⟩ ⟨37,6⟩ ⟨0,-2⟩ 3)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3))))
private theorem c_31 : checkTwoVarTree true (147456) (966656) (16384) (16384) (-425984) (884736) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨72,8⟩ ⟨0,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨68,5⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨69,14⟩ ⟨0,-4⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-7⟩ 4)) (.splitX2 (.leaf ⟨0,1⟩ ⟨72,12⟩ ⟨0,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨178,84⟩ ⟨0,-7⟩ 3))))
private theorem c_32 : checkTwoVarTree true (180224) (958464) (16384) (8192) (-425984) (884736) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨68,7⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨86,36⟩ ⟨1,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨67,5⟩ ⟨0,-1⟩ 3)))
private theorem c_33 : checkTwoVarTree true (180224) (974848) (16384) (8192) (-425984) (884736) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY2 t_32 t_33
private theorem c_34 : checkTwoVarTree true (180224) (966656) (16384) (16384) (-425984) (884736) (32768) (32768) t_34 = true := combine_splitY2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitX2 t_31 t_34
private theorem c_35 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-425984) (884736) (32768) (32768) t_35 = true := combine_splitX2 (by decide) c_31 c_34
private def t_36 : TwoVarTree := .splitY2 t_30 t_35
private theorem c_36 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-425984) (884736) (32768) (32768) t_36 = true := combine_splitY2 (by decide) c_30 c_35
private def t_37 : TwoVarTree := .splitX3 t_27 t_36
private theorem c_37 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-458752) (884736) (65536) (32768) t_37 = true := combine_splitX3 (by decide) c_27 c_36
private def t_38 : TwoVarTree := (.splitY3 (.splitX2 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨0,8⟩ ⟨172,-4⟩ ⟨3,-7⟩ 4) (.leaf ⟨0,4⟩ ⟨126,8⟩ ⟨3,-7⟩ 3)))) (.splitY2 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,6⟩ ⟨216,-6⟩ ⟨3,-11⟩ 3))) (.splitX3 (.splitX2 .skip (.leaf ⟨1,3⟩ ⟨218,-6⟩ ⟨3,-11⟩ 2)) (.leaf ⟨0,1⟩ ⟨96,8⟩ ⟨1,-4⟩ 4)))) .skip)
private theorem c_38 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-491520) (884736) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨152,-8⟩ ⟨-1,-9⟩ 3) (.leaf ⟨0,1⟩ ⟨110,-4⟩ ⟨-1,-4⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨124,16⟩ ⟨-1,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨130,4⟩ ⟨-1,-5⟩ 3))) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨152,0⟩ ⟨-1,-5⟩ 7) (.leaf ⟨0,0⟩ ⟨69,11⟩ ⟨0,-2⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-6⟩ 5) (.leaf ⟨0,0⟩ ⟨132,8⟩ ⟨-1,-6⟩ 5)))))
private theorem c_39 : checkTwoVarTree true (212992) (933888) (16384) (16384) (-425984) (884736) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨122,-8⟩ ⟨-1,-4⟩ 3) (.leaf ⟨0,4⟩ ⟨186,-12⟩ ⟨1,-9⟩ 2)) (.leaf ⟨0,0⟩ ⟨130,40⟩ ⟨1,-5⟩ 4)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,4⟩ ⟨196,12⟩ ⟨2,-11⟩ 4))))
private theorem c_40 : checkTwoVarTree true (245760) (925696) (16384) (8192) (-425984) (884736) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨152,-16⟩ ⟨-1,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨71,2⟩ ⟨0,-2⟩ 2)) (.splitX3 (.splitX2 .skip (.leaf ⟨0,2⟩ ⟨176,18⟩ ⟨2,-9⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨86,11⟩ ⟨0,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨168,-16⟩ ⟨-2,-5⟩ 3))))
private theorem c_41 : checkTwoVarTree true (245760) (942080) (16384) (8192) (-425984) (884736) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY2 t_40 t_41
private theorem c_42 : checkTwoVarTree true (245760) (933888) (16384) (16384) (-425984) (884736) (32768) (32768) t_42 = true := combine_splitY2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitX2 t_39 t_42
private theorem c_43 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-425984) (884736) (32768) (32768) t_43 = true := combine_splitX2 (by decide) c_39 c_42
private def t_44 : TwoVarTree := .splitX3 t_38 t_43
private theorem c_44 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-458752) (884736) (65536) (32768) t_44 = true := combine_splitX3 (by decide) c_38 c_43
private def t_45 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,3⟩ ⟨116,0⟩ ⟨3,-6⟩ 3) (.leaf ⟨0,4⟩ ⟨156,4⟩ ⟨1,-4⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨104,0⟩ ⟨0,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨100,-32⟩ ⟨-1,-4⟩ 3))) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,2⟩ ⟨174,-26⟩ ⟨1,-8⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-3⟩ 3)) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨110,0⟩ ⟨1,-6⟩ 5))))
private theorem c_45 : checkTwoVarTree true (212992) (966656) (16384) (16384) (-491520) (884736) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨194,16⟩ ⟨2,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨128,16⟩ ⟨1,-4⟩ 4)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨146,32⟩ ⟨3,-8⟩ 3) (.leaf ⟨0,1⟩ ⟨89,-16⟩ ⟨0,-4⟩ 3)))) (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨128,8⟩ ⟨1,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨136,-24⟩ ⟨0,-3⟩ 3)) (.splitX3 (.leaf ⟨0,4⟩ ⟨162,4⟩ ⟨5,-9⟩ 6) (.leaf ⟨0,1⟩ ⟨124,8⟩ ⟨1,-4⟩ 3))))
private theorem c_46 : checkTwoVarTree true (245760) (966656) (16384) (16384) (-491520) (884736) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX2 t_45 t_46
private theorem c_47 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-491520) (884736) (32768) (32768) t_47 = true := combine_splitX2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨74,11⟩ ⟨0,-2⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨116,20⟩ ⟨1,-7⟩ 5) (.leaf ⟨0,1⟩ ⟨134,-16⟩ ⟨-1,-5⟩ 3)) (.leaf ⟨0,0⟩ ⟨192,54⟩ ⟨1,-7⟩ 4))) (.splitY3 (.leaf ⟨0,0⟩ ⟨69,-2⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨70,5⟩ ⟨0,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨35,2⟩ ⟨0,-1⟩ 2))))
private theorem c_48 : checkTwoVarTree true (212992) (966656) (16384) (16384) (-425984) (884736) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨184,32⟩ ⟨1,-5⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨46,1⟩ ⟨0,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨112,16⟩ ⟨1,-5⟩ 3)) (.leaf ⟨0,0⟩ ⟨168,32⟩ ⟨1,-6⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨204,-78⟩ ⟨-1,-2⟩ 2) (.leaf ⟨0,0⟩ ⟨69,3⟩ ⟨0,-2⟩ 4)))
private theorem c_49 : checkTwoVarTree true (245760) (966656) (16384) (16384) (-425984) (884736) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitX2 t_48 t_49
private theorem c_50 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-425984) (884736) (32768) (32768) t_50 = true := combine_splitX2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitX3 t_47 t_50
private theorem c_51 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-458752) (884736) (65536) (32768) t_51 = true := combine_splitX3 (by decide) c_47 c_50
private def t_52 : TwoVarTree := .splitY2 t_44 t_51
private theorem c_52 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-458752) (884736) (65536) (32768) t_52 = true := combine_splitY2 (by decide) c_44 c_51
private def t_53 : TwoVarTree := .splitX2 t_37 t_52
private theorem c_53 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-458752) (884736) (65536) (32768) t_53 = true := combine_splitX2 (by decide) c_37 c_52
private def t_54 : TwoVarTree := .splitY3 t_20 t_53
private theorem c_54 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-458752) (851968) (65536) (65536) t_54 = true := combine_splitY3 (by decide) c_20 c_53
private def t_55 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨212,86⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨154,14⟩ ⟨1,-4⟩ 3)) (.leaf ⟨-1,1⟩ ⟨212,-24⟩ ⟨0,0⟩ 4))
private theorem c_55 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-458752) (819200) (65536) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨210,20⟩ ⟨0,-7⟩ 5) (.splitX3 (.leaf ⟨0,1⟩ ⟨101,-18⟩ ⟨0,-5⟩ 5) (.leaf ⟨0,0⟩ ⟨164,0⟩ ⟨-1,-7⟩ 4))) (.splitY3 (.leaf ⟨0,0⟩ ⟨50,-2⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨212,22⟩ ⟨1,-8⟩ 5)))
private theorem c_56 : checkTwoVarTree true (147456) (999424) (16384) (16384) (-491520) (884736) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨68,3⟩ ⟨0,-2⟩ 4) (.splitX3 (.leaf ⟨0,1⟩ ⟨122,0⟩ ⟨1,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨152,20⟩ ⟨1,-7⟩ 4))) (.splitY3 (.leaf ⟨0,0⟩ ⟨65,-1⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨67,-1⟩ ⟨0,-2⟩ 5)))
private theorem c_57 : checkTwoVarTree true (180224) (999424) (16384) (16384) (-491520) (884736) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX2 t_56 t_57
private theorem c_58 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-491520) (884736) (32768) (32768) t_58 = true := combine_splitX2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 7) (.leaf ⟨0,0⟩ ⟨204,48⟩ ⟨-1,-1⟩ 3)) (.splitY2 (.leaf ⟨0,2⟩ ⟨200,66⟩ ⟨1,-3⟩ 6) (.leaf ⟨0,0⟩ ⟨200,60⟩ ⟨1,-2⟩ 3)))
private theorem c_59 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-425984) (884736) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-458752) (884736) (65536) (32768) t_60 = true := combine_splitX3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitY3 t_55 t_60
private theorem c_61 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-458752) (851968) (65536) (65536) t_61 = true := combine_splitY3 (by decide) c_55 c_60
private def t_62 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,1⟩ ⟨212,84⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-30⟩ ⟨0,-3⟩ 5) (.leaf ⟨0,0⟩ ⟨154,24⟩ ⟨2,-5⟩ 6)) (.splitX2 (.leaf ⟨0,0⟩ ⟨204,76⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-86⟩ ⟨1,-1⟩ 3))))
private theorem c_62 : checkTwoVarTree true (163840) (1032192) (32768) (16384) (-458752) (851968) (65536) (65536) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY2 t_61 t_62
private theorem c_63 : checkTwoVarTree true (163840) (1015808) (32768) (32768) (-458752) (851968) (65536) (65536) t_63 = true := combine_splitY2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨192,-84⟩ ⟨-1,-1⟩ 3) (.leaf ⟨-1,0⟩ ⟨212,-12⟩ ⟨0,0⟩ 4)) (.leaf ⟨-1,0⟩ ⟨212,-12⟩ ⟨0,0⟩ 3))
private theorem c_64 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-458752) (819200) (65536) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨78,-5⟩ ⟨0,-2⟩ 4) (.splitX3 (.leaf ⟨0,1⟩ ⟨57,-17⟩ ⟨0,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨74,-1⟩ ⟨0,-2⟩ 4))) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨0,-3⟩ 5)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨67,-4⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨0,1⟩ ⟨162,-8⟩ ⟨1,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨164,16⟩ ⟨1,-4⟩ 3))) (.leaf ⟨0,0⟩ ⟨67,-3⟩ ⟨0,-1⟩ 4)))
private theorem c_65 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-491520) (884736) (32768) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨172,-14⟩ ⟨-1,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨212,-50⟩ ⟨-1,-2⟩ 2)) (.leaf ⟨0,0⟩ ⟨65,-2⟩ ⟨0,-1⟩ 7))
private theorem c_66 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-425984) (884736) (32768) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitX3 t_65 t_66
private theorem c_67 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-458752) (884736) (65536) (32768) t_67 = true := combine_splitX3 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .splitY3 t_64 t_67
private theorem c_68 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-458752) (851968) (65536) (65536) t_68 = true := combine_splitY3 (by decide) c_64 c_67
private def t_69 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨204,-76⟩ ⟨1,-1⟩ 3) (.leaf ⟨-1,0⟩ ⟨212,-12⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨218,82⟩ ⟨5,-6⟩ 4) (.leaf ⟨0,0⟩ ⟨218,80⟩ ⟨5,-6⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))))
private theorem c_69 : checkTwoVarTree true (229376) (1032192) (32768) (16384) (-458752) (851968) (65536) (65536) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitY2 t_68 t_69
private theorem c_70 : checkTwoVarTree true (229376) (1015808) (32768) (32768) (-458752) (851968) (65536) (65536) t_70 = true := combine_splitY2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := .splitX2 t_63 t_70
private theorem c_71 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (-458752) (851968) (65536) (65536) t_71 = true := combine_splitX2 (by decide) c_63 c_70
private def t_72 : TwoVarTree := .splitY2 t_54 t_71
private theorem c_72 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-458752) (851968) (65536) (65536) t_72 = true := combine_splitY2 (by decide) c_54 c_71

def s3_tree_278 : TwoVarTree := t_72
theorem s3_cert_278 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-458752) (851968) (65536) (65536) s3_tree_278 = true := c_72

end DualSmale
