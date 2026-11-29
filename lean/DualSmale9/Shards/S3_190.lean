import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨152,-24⟩ ⟨1,-2⟩ 6))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨120,0⟩ ⟨1,-2⟩ 7) (.leaf ⟨1,1⟩ ⟨148,-16⟩ ⟨1,-2⟩ 4))))) (.splitY2 .skip (.splitX2 (.leaf ⟨2,4⟩ ⟨148,-36⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,2⟩ ⟨138,-20⟩ ⟨1,-1⟩ 4))))))
private theorem c_0 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-1015808) (147456) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨152,-16⟩ ⟨1,-2⟩ 3)))) .skip) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨2,2⟩ ⟨180,-28⟩ ⟨1,-2⟩ 8))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,2⟩ ⟨168,-20⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,1⟩ ⟨150,-8⟩ ⟨1,-1⟩ 3))))))))
private theorem c_1 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-1015808) (180224) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY3 t_0 t_1
private theorem c_2 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-1015808) (163840) (32768) (32768) t_2 = true := combine_splitY3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := .skip
private theorem c_3 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-1032192) (147456) (16384) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .skip
private theorem c_4 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-999424) (147456) (16384) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨128,16⟩ ⟨1,0⟩ 4)) .skip) (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨76,4⟩ ⟨1,-1⟩ 6) (.leaf ⟨0,1⟩ ⟨98,0⟩ ⟨1,-1⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨0,11⟩ ⟨118,-6⟩ ⟨1,-1⟩ 8) (.leaf ⟨0,3⟩ ⟨114,-12⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,1⟩ ⟨102,0⟩ ⟨1,-1⟩ 3))))
private theorem c_5 : checkTwoVarTree true (212992) (966656) (16384) (16384) (-999424) (147456) (16384) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨138,0⟩ ⟨1,0⟩ 4) (.splitY2 (.leaf ⟨1,1⟩ ⟨134,-4⟩ ⟨1,0⟩ 3) (.splitY3 (.splitX3 .skip (.leaf ⟨-1,2⟩ ⟨164,26⟩ ⟨1,0⟩ 2)) (.leaf ⟨1,8⟩ ⟨140,-36⟩ ⟨1,-1⟩ 3)))) (.splitX2 (.leaf ⟨0,1⟩ ⟨112,-8⟩ ⟨1,-1⟩ 4) (.leaf ⟨-1,6⟩ ⟨168,32⟩ ⟨1,0⟩ 3)))
private theorem c_6 : checkTwoVarTree true (245760) (966656) (16384) (16384) (-999424) (147456) (16384) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-999424) (147456) (16384) (16384) t_7 = true := combine_splitX2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitY2 t_4 t_7
private theorem c_8 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-999424) (147456) (16384) (16384) t_8 = true := combine_splitY2 (by decide) c_4 c_7
private def t_9 : TwoVarTree := .splitX3 t_3 t_8
private theorem c_9 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-1015808) (147456) (32768) (16384) t_9 = true := combine_splitX3 (by decide) c_3 c_8
private def t_10 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,2⟩ ⟨138,-16⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨98,2⟩ ⟨1,-1⟩ 5))) (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨1,5⟩ ⟨108,-8⟩ ⟨1,-1⟩ 4)) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨116,-16⟩ ⟨1,-1⟩ 4))) (.splitX2 (.leaf ⟨0,1⟩ ⟨104,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨-1,4⟩ ⟨170,22⟩ ⟨1,0⟩ 3))))))
private theorem c_10 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-1015808) (180224) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-1015808) (163840) (32768) (32768) t_11 = true := combine_splitY3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitX2 t_2 t_11
private theorem c_12 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-1015808) (163840) (32768) (32768) t_12 = true := combine_splitX2 (by decide) c_2 c_11
private def t_13 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 .skip (.leaf ⟨120,-8⟩ ⟨-5,-12⟩ ⟨0,1⟩ 2)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,1⟩ 4)))) (.splitY2 (.leaf ⟨42,121⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨1,1⟩ ⟨142,0⟩ ⟨1,-2⟩ 5) (.leaf ⟨0,7⟩ ⟨158,-4⟩ ⟨1,-2⟩ 4))))
private theorem c_13 : checkTwoVarTree true (147456) (933888) (16384) (16384) (-950272) (147456) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨124,0⟩ ⟨1,-1⟩ 5) (.leaf ⟨25,126⟩ ⟨128,0⟩ ⟨0,0⟩ 5))) (.splitX3 (.splitX2 (.leaf ⟨2,4⟩ ⟨136,-32⟩ ⟨1,-1⟩ 4) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨92,0⟩ ⟨1,-1⟩ 3)) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨78,8⟩ ⟨1,-1⟩ 3))) (.splitY3 (.leaf ⟨0,1⟩ ⟨78,4⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,1⟩ ⟨132,-16⟩ ⟨1,-1⟩ 3)))) (.leaf ⟨0,1⟩ ⟨148,8⟩ ⟨1,-1⟩ 4)))
private theorem c_14 : checkTwoVarTree true (180224) (933888) (16384) (16384) (-950272) (147456) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-950272) (147456) (32768) (16384) t_15 = true := combine_splitX2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨158,-32⟩ ⟨1,-2⟩ 8))) .skip) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨130,0⟩ ⟨1,-1⟩ 6))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨130,0⟩ ⟨1,-1⟩ 5)))))
private theorem c_16 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-966656) (180224) (16384) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨148,-20⟩ ⟨-4,-16⟩ ⟨1,1⟩ 2) (.splitX2 (.leaf ⟨1,5⟩ ⟨192,-18⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,3⟩ ⟨114,2⟩ ⟨1,-1⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨1,3⟩ ⟨142,-16⟩ ⟨1,-1⟩ 3) (.leaf ⟨32,0⟩ ⟨8,-31⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨30,-125⟩ ⟨0,0⟩ 4)))
private theorem c_17 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-933888) (180224) (16384) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX3 t_16 t_17
private theorem c_18 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-950272) (180224) (32768) (16384) t_18 = true := combine_splitX3 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitY3 t_15 t_18
private theorem c_19 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-950272) (163840) (32768) (32768) t_19 = true := combine_splitY3 (by decide) c_15 c_18
private def t_20 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨162,-32⟩ ⟨1,-2⟩ 4) (.splitY2 (.leaf ⟨1,3⟩ ⟨158,-36⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,1⟩ ⟨188,-48⟩ ⟨1,-2⟩ 3))) (.leaf ⟨0,1⟩ ⟨148,16⟩ ⟨1,-2⟩ 6)) (.leaf ⟨5,6⟩ ⟨186,-74⟩ ⟨1,-1⟩ 6)) (.leaf ⟨1,1⟩ ⟨116,4⟩ ⟨1,-1⟩ 4))
private theorem c_20 : checkTwoVarTree true (147456) (966656) (16384) (16384) (-950272) (163840) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨132,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,1⟩ ⟨146,-8⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,1⟩ ⟨202,0⟩ ⟨1,-2⟩ 4)) (.leaf ⟨1,5⟩ ⟨170,-14⟩ ⟨1,0⟩ 5))
private theorem c_21 : checkTwoVarTree true (180224) (958464) (16384) (8192) (-950272) (163840) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨2,9⟩ ⟨200,-68⟩ ⟨1,0⟩ 7) (.leaf ⟨-3,4⟩ ⟨206,58⟩ ⟨1,-1⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨176,0⟩ ⟨1,-2⟩ 4) (.leaf ⟨-1,3⟩ ⟨218,62⟩ ⟨2,-2⟩ 3)) (.leaf ⟨-3,4⟩ ⟨214,64⟩ ⟨1,-1⟩ 3)))
private theorem c_22 : checkTwoVarTree true (180224) (974848) (16384) (8192) (-950272) (163840) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitY2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (180224) (966656) (16384) (16384) (-950272) (163840) (32768) (32768) t_23 = true := combine_splitY2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitX2 t_20 t_23
private theorem c_24 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-950272) (163840) (32768) (32768) t_24 = true := combine_splitX2 (by decide) c_20 c_23
private def t_25 : TwoVarTree := .splitY2 t_19 t_24
private theorem c_25 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-950272) (163840) (32768) (32768) t_25 = true := combine_splitY2 (by decide) c_19 c_24
private def t_26 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨128,-2⟩ ⟨1,0⟩ 7)) (.leaf ⟨128,0⟩ ⟨37,-123⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨0,5⟩ ⟨134,-10⟩ ⟨1,-1⟩ 6)))
private theorem c_26 : checkTwoVarTree true (212992) (925696) (16384) (8192) (-950272) (163840) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,3⟩ ⟨94,-8⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨90,0⟩ ⟨1,-1⟩ 4)) (.leaf ⟨1,1⟩ ⟨144,14⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨158,0⟩ ⟨1,-1⟩ 4))
private theorem c_27 : checkTwoVarTree true (212992) (942080) (16384) (8192) (-950272) (147456) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨96,4⟩ ⟨1,-1⟩ 2)) .skip) (.leaf ⟨0,1⟩ ⟨80,8⟩ ⟨1,-1⟩ 5)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,7⟩ ⟨118,0⟩ ⟨1,-1⟩ 2)) (.splitX3 .skip (.leaf ⟨0,7⟩ ⟨136,-10⟩ ⟨1,-1⟩ 2))) (.leaf ⟨0,13⟩ ⟨130,-4⟩ ⟨1,-1⟩ 5))) (.leaf ⟨0,2⟩ ⟨156,-16⟩ ⟨1,-2⟩ 7))
private theorem c_28 : checkTwoVarTree true (212992) (942080) (16384) (8192) (-950272) (180224) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitY3 t_27 t_28
private theorem c_29 : checkTwoVarTree true (212992) (942080) (16384) (8192) (-950272) (163840) (32768) (32768) t_29 = true := combine_splitY3 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitY2 t_26 t_29
private theorem c_30 : checkTwoVarTree true (212992) (933888) (16384) (16384) (-950272) (163840) (32768) (32768) t_30 = true := combine_splitY2 (by decide) c_26 c_29
private def t_31 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨126,2⟩ ⟨1,0⟩ 4) (.leaf ⟨1,2⟩ ⟨128,2⟩ ⟨1,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨43,-121⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨110,16⟩ ⟨1,0⟩ 5) (.leaf ⟨0,2⟩ ⟨126,2⟩ ⟨1,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨43,-120⟩ ⟨0,0⟩ 3)))
private theorem c_31 : checkTwoVarTree true (245760) (925696) (16384) (8192) (-950272) (163840) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨104,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,1⟩ ⟨66,0⟩ ⟨1,-1⟩ 4)) (.leaf ⟨0,1⟩ ⟨112,-8⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,1⟩ ⟨150,16⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,4⟩ ⟨162,0⟩ ⟨1,-1⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,6⟩ ⟨128,-16⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,6⟩ ⟨134,-18⟩ ⟨1,-1⟩ 4)) (.leaf ⟨0,1⟩ ⟨164,0⟩ ⟨1,-1⟩ 3)))
private theorem c_32 : checkTwoVarTree true (245760) (942080) (16384) (8192) (-950272) (163840) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (245760) (933888) (16384) (16384) (-950272) (163840) (32768) (32768) t_33 = true := combine_splitY2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitX2 t_30 t_33
private theorem c_34 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-950272) (163840) (32768) (32768) t_34 = true := combine_splitX2 (by decide) c_30 c_33
private def t_35 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨118,0⟩ ⟨1,-1⟩ 6) (.leaf ⟨0,4⟩ ⟨184,36⟩ ⟨1,-1⟩ 3)) (.splitX3 (.leaf ⟨1,6⟩ ⟨192,-56⟩ ⟨1,-2⟩ 6) (.leaf ⟨0,1⟩ ⟨182,0⟩ ⟨1,-2⟩ 4)))
private theorem c_35 : checkTwoVarTree true (212992) (958464) (16384) (8192) (-950272) (163840) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨140,16⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨204,56⟩ ⟨1,-1⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨164,16⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨134,0⟩ ⟨1,-2⟩ 4)) (.leaf ⟨-2,2⟩ ⟨174,70⟩ ⟨1,-1⟩ 3)))
private theorem c_36 : checkTwoVarTree true (212992) (974848) (16384) (8192) (-950272) (163840) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitY2 t_35 t_36
private theorem c_37 : checkTwoVarTree true (212992) (966656) (16384) (16384) (-950272) (163840) (32768) (32768) t_37 = true := combine_splitY2 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,2⟩ ⟨126,0⟩ ⟨1,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨194,16⟩ ⟨1,-1⟩ 3)) (.splitX3 (.leaf ⟨0,1⟩ ⟨132,0⟩ ⟨1,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨160,32⟩ ⟨1,-1⟩ 3))) (.leaf ⟨0,1⟩ ⟨152,16⟩ ⟨1,-1⟩ 6))
private theorem c_38 : checkTwoVarTree true (245760) (966656) (16384) (16384) (-950272) (163840) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitX2 t_37 t_38
private theorem c_39 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-950272) (163840) (32768) (32768) t_39 = true := combine_splitX2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitY2 t_34 t_39
private theorem c_40 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-950272) (163840) (32768) (32768) t_40 = true := combine_splitY2 (by decide) c_34 c_39
private def t_41 : TwoVarTree := .splitX2 t_25 t_40
private theorem c_41 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-950272) (163840) (32768) (32768) t_41 = true := combine_splitX2 (by decide) c_25 c_40
private def t_42 : TwoVarTree := .splitX3 t_12 t_41
private theorem c_42 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-983040) (163840) (65536) (32768) t_42 = true := combine_splitX3 (by decide) c_12 c_41
private def t_43 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨2,2⟩ ⟨152,-8⟩ ⟨1,0⟩ 3))) .skip)))) .skip)
private theorem c_43 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-1015808) (229376) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨150,-4⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨110,-6⟩ ⟨1,-2⟩ 4)))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨2,2⟩ ⟨198,-48⟩ ⟨1,-2⟩ 4)))) (.splitY2 .skip (.splitX2 (.leaf ⟨1,2⟩ ⟨114,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨-1,5⟩ ⟨128,-2⟩ ⟨1,-1⟩ 4))))))
private theorem c_44 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-1015808) (212992) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨126,-2⟩ ⟨1,-2⟩ 4)))) .skip) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨154,-14⟩ ⟨1,-2⟩ 5))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,2⟩ ⟨146,-8⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,1⟩ ⟨168,-20⟩ ⟨1,-2⟩ 3))))))))
private theorem c_45 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-1015808) (245760) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY3 t_44 t_45
private theorem c_46 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-1015808) (229376) (32768) (32768) t_46 = true := combine_splitY3 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitX2 t_43 t_46
private theorem c_47 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-1015808) (229376) (32768) (32768) t_47 = true := combine_splitX2 (by decide) c_43 c_46
private def t_48 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨130,0⟩ ⟨1,-1⟩ 5))) .skip)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨148,-12⟩ ⟨1,-1⟩ 5) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨142,10⟩ ⟨1,-2⟩ 5))) (.splitX2 (.leaf ⟨1,1⟩ ⟨162,8⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,1⟩ ⟨146,14⟩ ⟨1,-2⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨2,4⟩ ⟨144,-10⟩ ⟨1,0⟩ 3) (.leaf ⟨1,1⟩ ⟨140,-2⟩ ⟨1,-1⟩ 4)) (.leaf ⟨1,1⟩ ⟨140,2⟩ ⟨1,-1⟩ 3))))
private theorem c_48 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-966656) (212992) (16384) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨2,6⟩ ⟨202,-24⟩ ⟨1,-2⟩ 2)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-4⟩ 6)))) (.splitY2 (.splitY3 (.leaf ⟨49,118⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨1,1⟩ ⟨154,-16⟩ ⟨1,-2⟩ 4))) (.leaf ⟨1,1⟩ ⟨176,-12⟩ ⟨1,-2⟩ 8)) (.splitY2 (.splitX2 (.leaf ⟨1,2⟩ ⟨138,-16⟩ ⟨1,-1⟩ 4) (.leaf ⟨32,0⟩ ⟨8,-31⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,1⟩ ⟨142,16⟩ ⟨1,-1⟩ 5)))
private theorem c_49 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-933888) (212992) (16384) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨214,12⟩ ⟨1,-2⟩ 2) (.leaf ⟨7,19⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨210,36⟩ ⟨1,-2⟩ 3)) (.leaf ⟨0,1⟩ ⟨186,12⟩ ⟨1,-2⟩ 5))
private theorem c_50 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-933888) (212992) (16384) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY2 t_49 t_50
private theorem c_51 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-933888) (212992) (16384) (16384) t_51 = true := combine_splitY2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitX3 t_48 t_51
private theorem c_52 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-950272) (212992) (32768) (16384) t_52 = true := combine_splitX3 (by decide) c_48 c_51
private def t_53 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨144,12⟩ ⟨1,-2⟩ 6)) .skip) (.leaf ⟨1,1⟩ ⟨168,2⟩ ⟨1,-2⟩ 5)) (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨1,1⟩ ⟨134,0⟩ ⟨1,-1⟩ 3) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨176,-4⟩ ⟨1,-2⟩ 3))) (.leaf ⟨2,4⟩ ⟨192,-36⟩ ⟨1,-2⟩ 5)) (.leaf ⟨1,0⟩ ⟨164,16⟩ ⟨2,-3⟩ 4))))
private theorem c_53 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-966656) (245760) (16384) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨1,3⟩ ⟨154,-16⟩ ⟨1,-2⟩ 3) .skip))) (.splitX2 (.leaf ⟨1,1⟩ ⟨152,8⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,1⟩ ⟨144,4⟩ ⟨1,-2⟩ 4))) (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨192,16⟩ ⟨2,-3⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨33,-124⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨2,4⟩ ⟨144,-14⟩ ⟨1,-2⟩ 3))) (.splitX2 (.leaf ⟨1,1⟩ ⟨218,38⟩ ⟨2,-3⟩ 5) (.leaf ⟨1,1⟩ ⟨148,0⟩ ⟨1,-2⟩ 4))))
private theorem c_54 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-933888) (245760) (16384) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitX2 (.leaf ⟨1,1⟩ ⟨212,22⟩ ⟨1,-1⟩ 7) (.splitY2 (.leaf ⟨1,1⟩ ⟨172,28⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨192,64⟩ ⟨1,-1⟩ 3)))
private theorem c_55 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-933888) (245760) (16384) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitY2 t_54 t_55
private theorem c_56 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-933888) (245760) (16384) (16384) t_56 = true := combine_splitY2 (by decide) c_54 c_55
private def t_57 : TwoVarTree := .splitX3 t_53 t_56
private theorem c_57 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-950272) (245760) (32768) (16384) t_57 = true := combine_splitX3 (by decide) c_53 c_56
private def t_58 : TwoVarTree := .splitY3 t_52 t_57
private theorem c_58 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-950272) (229376) (32768) (32768) t_58 = true := combine_splitY3 (by decide) c_52 c_57
private def t_59 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,6⟩ ⟨172,-44⟩ ⟨1,-2⟩ 5))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,4⟩ ⟨168,-40⟩ ⟨1,-2⟩ 5)))) (.splitY2 (.splitX2 (.leaf ⟨1,2⟩ ⟨144,-28⟩ ⟨1,-2⟩ 6) (.leaf ⟨1,1⟩ ⟨120,0⟩ ⟨1,-1⟩ 4)) (.leaf ⟨21,62⟩ ⟨128,0⟩ ⟨0,0⟩ 7)))
private theorem c_59 : checkTwoVarTree true (212992) (933888) (16384) (16384) (-950272) (212992) (32768) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨1,3⟩ ⟨128,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨130,0⟩ ⟨1,-1⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨0,11⟩ ⟨130,-8⟩ ⟨1,-1⟩ 5) (.leaf ⟨0,5⟩ ⟨160,-6⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨140,16⟩ ⟨1,-1⟩ 4)))
private theorem c_60 : checkTwoVarTree true (245760) (933888) (16384) (16384) (-950272) (212992) (32768) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitX2 t_59 t_60
private theorem c_61 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-950272) (212992) (32768) (16384) t_61 = true := combine_splitX2 (by decide) c_59 c_60
private def t_62 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨138,-16⟩ ⟨1,-2⟩ 4)))) .skip) (.splitY3 (.splitY2 .skip (.leaf ⟨1,4⟩ ⟨148,-46⟩ ⟨1,-1⟩ 7)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨166,-30⟩ ⟨1,-2⟩ 7)))))
private theorem c_62 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-966656) (245760) (16384) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,6⟩ ⟨148,-24⟩ ⟨1,-2⟩ 6) (.splitY2 (.splitY3 (.leaf ⟨34,83⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨132,0⟩ ⟨1,-2⟩ 3))) (.leaf ⟨1,1⟩ ⟨146,-16⟩ ⟨1,-2⟩ 4))) (.splitX2 (.leaf ⟨1,1⟩ ⟨144,0⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,1⟩ ⟨148,0⟩ ⟨1,-2⟩ 4)))
private theorem c_63 : checkTwoVarTree true (212992) (933888) (16384) (16384) (-933888) (245760) (16384) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨124,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,2⟩ ⟨132,0⟩ ⟨1,-1⟩ 4)) (.splitX2 (.leaf ⟨0,1⟩ ⟨144,0⟩ ⟨1,-2⟩ 4) (.leaf ⟨-2,8⟩ ⟨192,38⟩ ⟨1,0⟩ 2)))
private theorem c_64 : checkTwoVarTree true (245760) (933888) (16384) (16384) (-933888) (245760) (16384) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX2 t_63 t_64
private theorem c_65 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-933888) (245760) (16384) (16384) t_65 = true := combine_splitX2 (by decide) c_63 c_64
private def t_66 : TwoVarTree := .splitX3 t_62 t_65
private theorem c_66 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-950272) (245760) (32768) (16384) t_66 = true := combine_splitX3 (by decide) c_62 c_65
private def t_67 : TwoVarTree := .splitY3 t_61 t_66
private theorem c_67 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-950272) (229376) (32768) (32768) t_67 = true := combine_splitY3 (by decide) c_61 c_66
private def t_68 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,4⟩ ⟨192,-52⟩ ⟨1,-2⟩ 7) (.leaf ⟨0,1⟩ ⟨144,16⟩ ⟨1,-2⟩ 5)) (.splitX3 (.splitX2 (.leaf ⟨2,4⟩ ⟨170,-28⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,2⟩ ⟨148,-16⟩ ⟨1,-2⟩ 5)) (.leaf ⟨0,1⟩ ⟨166,16⟩ ⟨1,-2⟩ 4)))
private theorem c_68 : checkTwoVarTree true (212992) (958464) (16384) (8192) (-950272) (229376) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨142,2⟩ ⟨1,-2⟩ 7) (.leaf ⟨-4,4⟩ ⟨176,76⟩ ⟨1,-1⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨126,10⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,1⟩ ⟨132,10⟩ ⟨1,-2⟩ 4)) (.leaf ⟨0,1⟩ ⟨218,46⟩ ⟨1,-2⟩ 3)))
private theorem c_69 : checkTwoVarTree true (212992) (974848) (16384) (8192) (-950272) (229376) (32768) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitY2 t_68 t_69
private theorem c_70 : checkTwoVarTree true (212992) (966656) (16384) (16384) (-950272) (229376) (32768) (32768) t_70 = true := combine_splitY2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨-1,6⟩ ⟨176,48⟩ ⟨1,0⟩ 4) (.splitX3 (.leaf ⟨-1,6⟩ ⟨160,40⟩ ⟨1,0⟩ 4) (.leaf ⟨0,1⟩ ⟨178,16⟩ ⟨1,-2⟩ 4))) (.leaf ⟨-2,7⟩ ⟨188,16⟩ ⟨1,-1⟩ 5))
private theorem c_71 : checkTwoVarTree true (245760) (966656) (16384) (16384) (-950272) (229376) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitX2 t_70 t_71
private theorem c_72 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-950272) (229376) (32768) (32768) t_72 = true := combine_splitX2 (by decide) c_70 c_71
private def t_73 : TwoVarTree := .splitY2 t_67 t_72
private theorem c_73 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-950272) (229376) (32768) (32768) t_73 = true := combine_splitY2 (by decide) c_67 c_72
private def t_74 : TwoVarTree := .splitX2 t_58 t_73
private theorem c_74 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-950272) (229376) (32768) (32768) t_74 = true := combine_splitX2 (by decide) c_58 c_73
private def t_75 : TwoVarTree := .splitX3 t_47 t_74
private theorem c_75 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-983040) (229376) (65536) (32768) t_75 = true := combine_splitX3 (by decide) c_47 c_74
private def t_76 : TwoVarTree := .splitY3 t_42 t_75
private theorem c_76 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-983040) (196608) (65536) (65536) t_76 = true := combine_splitY3 (by decide) c_42 c_75
private def t_77 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨152,-16⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,1⟩ ⟨154,-16⟩ ⟨1,-2⟩ 4))) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨132,0⟩ ⟨1,-2⟩ 7) (.leaf ⟨1,1⟩ ⟨150,-16⟩ ⟨1,-1⟩ 2))))
private theorem c_77 : checkTwoVarTree true (147456) (991232) (16384) (8192) (-1015808) (163840) (32768) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨3,6⟩ ⟨166,-56⟩ ⟨1,0⟩ 3) (.leaf ⟨1,1⟩ ⟨146,-16⟩ ⟨1,-2⟩ 4)) (.leaf ⟨1,0⟩ ⟨170,0⟩ ⟨1,-2⟩ 5)) (.splitX3 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨134,0⟩ ⟨1,-2⟩ 5)) (.leaf ⟨1,0⟩ ⟨154,12⟩ ⟨1,-2⟩ 6)))
private theorem c_78 : checkTwoVarTree true (147456) (1007616) (16384) (8192) (-1015808) (163840) (32768) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitY2 t_77 t_78
private theorem c_79 : checkTwoVarTree true (147456) (999424) (16384) (16384) (-1015808) (163840) (32768) (32768) t_79 = true := combine_splitY2 (by decide) c_77 c_78
private def t_80 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨2,4⟩ ⟨184,-24⟩ ⟨1,0⟩ 3)) (.leaf ⟨2,2⟩ ⟨132,-16⟩ ⟨1,0⟩ 4)) (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨152,-8⟩ ⟨1,-2⟩ 3)) (.leaf ⟨2,2⟩ ⟨186,-38⟩ ⟨1,-2⟩ 4)) (.leaf ⟨0,1⟩ ⟨170,0⟩ ⟨1,-2⟩ 5)) (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨168,-16⟩ ⟨1,-2⟩ 3) (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨184,-16⟩ ⟨1,-2⟩ 3))) (.leaf ⟨0,1⟩ ⟨136,8⟩ ⟨1,-2⟩ 6))))
private theorem c_80 : checkTwoVarTree true (180224) (999424) (16384) (16384) (-1015808) (163840) (32768) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitX2 t_79 t_80
private theorem c_81 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-1015808) (163840) (32768) (32768) t_81 = true := combine_splitX2 (by decide) c_79 c_80
private def t_82 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨200,16⟩ ⟨1,-2⟩ 4) (.splitX3 (.leaf ⟨7,23⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.leaf ⟨-2,2⟩ ⟨166,86⟩ ⟨1,-1⟩ 2))) (.leaf ⟨0,1⟩ ⟨218,48⟩ ⟨1,-2⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-2⟩ 5) (.leaf ⟨-1,2⟩ ⟨218,58⟩ ⟨1,-1⟩ 3)))
private theorem c_82 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-950272) (163840) (32768) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitX3 t_81 t_82
private theorem c_83 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-983040) (163840) (65536) (32768) t_83 = true := combine_splitX3 (by decide) c_81 c_82
private def t_84 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 (.splitY3 (.leaf ⟨3,3⟩ ⟨202,-60⟩ ⟨1,-2⟩ 4) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨150,12⟩ ⟨1,-2⟩ 4))) (.leaf ⟨1,0⟩ ⟨158,12⟩ ⟨1,-2⟩ 5))) (.splitX3 .skip (.splitY3 (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨146,16⟩ ⟨1,-3⟩ 5) (.leaf ⟨1,2⟩ ⟨154,6⟩ ⟨1,0⟩ 2))) (.leaf ⟨1,0⟩ ⟨180,-10⟩ ⟨1,-4⟩ 4)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,5⟩ ⟨168,-26⟩ ⟨1,0⟩ 4))))))
private theorem c_84 : checkTwoVarTree true (147456) (999424) (16384) (16384) (-1015808) (229376) (32768) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨68,4⟩ ⟨1,-1⟩ 2) (.leaf ⟨1,0⟩ ⟨134,8⟩ ⟨1,-1⟩ 3))) (.splitX3 .skip (.splitX2 (.splitY3 (.leaf ⟨1,1⟩ ⟨174,-20⟩ ⟨1,-2⟩ 3) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨168,-16⟩ ⟨1,-4⟩ 3))) (.leaf ⟨1,0⟩ ⟨142,8⟩ ⟨2,-3⟩ 3)))) (.leaf ⟨1,2⟩ ⟨158,2⟩ ⟨1,0⟩ 3))
private theorem c_85 : checkTwoVarTree true (180224) (999424) (16384) (16384) (-1015808) (229376) (32768) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitX2 t_84 t_85
private theorem c_86 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-1015808) (229376) (32768) (32768) t_86 = true := combine_splitX2 (by decide) c_84 c_85
private def t_87 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨118,-80⟩ ⟨0,-1⟩ 5) (.splitY3 (.leaf ⟨0,1⟩ ⟨98,-16⟩ ⟨0,-1⟩ 3) (.leaf ⟨2,6⟩ ⟨180,-48⟩ ⟨1,0⟩ 3))) (.splitY2 (.leaf ⟨0,1⟩ ⟨176,42⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨218,42⟩ ⟨1,-2⟩ 3)))
private theorem c_87 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-950272) (229376) (32768) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitX3 t_86 t_87
private theorem c_88 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-983040) (229376) (65536) (32768) t_88 = true := combine_splitX3 (by decide) c_86 c_87
private def t_89 : TwoVarTree := .splitY3 t_83 t_88
private theorem c_89 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-983040) (196608) (65536) (65536) t_89 = true := combine_splitY3 (by decide) c_83 c_88
private def t_90 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨200,-8⟩ ⟨1,-2⟩ 6) (.leaf ⟨0,1⟩ ⟨186,32⟩ ⟨1,-2⟩ 4)) (.leaf ⟨1,1⟩ ⟨216,-72⟩ ⟨1,0⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 5)))
private theorem c_90 : checkTwoVarTree true (163840) (1032192) (32768) (16384) (-983040) (163840) (65536) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨116,-86⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,3⟩ ⟨158,-42⟩ ⟨1,0⟩ 5)) (.leaf ⟨1,1⟩ ⟨154,-84⟩ ⟨0,-1⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨1,3⟩ ⟨188,-60⟩ ⟨1,0⟩ 3) (.leaf ⟨1,5⟩ ⟨182,-54⟩ ⟨1,0⟩ 5)) (.leaf ⟨0,1⟩ ⟨218,30⟩ ⟨1,-1⟩ 3))) (.splitX2 (.leaf ⟨0,1⟩ ⟨196,-34⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨134,0⟩ ⟨0,-1⟩ 4)))
private theorem c_91 : checkTwoVarTree true (163840) (1032192) (32768) (16384) (-983040) (229376) (65536) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitY3 t_90 t_91
private theorem c_92 : checkTwoVarTree true (163840) (1032192) (32768) (16384) (-983040) (196608) (65536) (65536) t_92 = true := combine_splitY3 (by decide) c_90 c_91
private def t_93 : TwoVarTree := .splitY2 t_89 t_92
private theorem c_93 : checkTwoVarTree true (163840) (1015808) (32768) (32768) (-983040) (196608) (65536) (65536) t_93 = true := combine_splitY2 (by decide) c_89 c_92
private def t_94 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨96,-4⟩ ⟨1,-1⟩ 4)) (.leaf ⟨0,1⟩ ⟨138,0⟩ ⟨1,-1⟩ 4)) (.leaf ⟨2,2⟩ ⟨142,-24⟩ ⟨1,0⟩ 3)) (.splitY3 (.leaf ⟨0,1⟩ ⟨136,4⟩ ⟨1,-1⟩ 6) (.leaf ⟨0,1⟩ ⟨140,14⟩ ⟨1,-1⟩ 5)))
private theorem c_94 : checkTwoVarTree true (212992) (999424) (16384) (16384) (-1015808) (163840) (32768) (32768) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,3⟩ ⟨126,-18⟩ ⟨1,-1⟩ 6) (.leaf ⟨0,1⟩ ⟨134,0⟩ ⟨1,-1⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨104,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨-1,6⟩ ⟨176,20⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨144,0⟩ ⟨1,-1⟩ 4))) (.leaf ⟨0,1⟩ ⟨148,0⟩ ⟨1,-1⟩ 6))
private theorem c_95 : checkTwoVarTree true (245760) (999424) (16384) (16384) (-1015808) (163840) (32768) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitX2 t_94 t_95
private theorem c_96 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-1015808) (163840) (32768) (32768) t_96 = true := combine_splitX2 (by decide) c_94 c_95
private def t_97 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨218,54⟩ ⟨1,-1⟩ 5))
private theorem c_97 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-950272) (163840) (32768) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := .splitX3 t_96 t_97
private theorem c_98 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-983040) (163840) (65536) (32768) t_98 = true := combine_splitX3 (by decide) c_96 c_97
private def t_99 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨154,-38⟩ ⟨1,-2⟩ 4)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨136,-4⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,1⟩ ⟨130,0⟩ ⟨1,-2⟩ 8)))) (.splitY3 (.leaf ⟨0,1⟩ ⟨140,26⟩ ⟨1,-1⟩ 5) (.leaf ⟨1,0⟩ ⟨146,0⟩ ⟨1,-1⟩ 3))) (.splitY2 (.leaf ⟨5,17⟩ ⟨196,-68⟩ ⟨1,0⟩ 7) (.leaf ⟨-1,4⟩ ⟨208,16⟩ ⟨1,0⟩ 3)))
private theorem c_99 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-1015808) (229376) (32768) (32768) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨218,20⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,1⟩ ⟨202,28⟩ ⟨1,-2⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-2⟩ 3)) (.splitY2 (.leaf ⟨0,2⟩ ⟨150,8⟩ ⟨1,-1⟩ 2) (.leaf ⟨-2,2⟩ ⟨166,88⟩ ⟨1,-1⟩ 3)))
private theorem c_100 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-950272) (229376) (32768) (32768) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitX3 t_99 t_100
private theorem c_101 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-983040) (229376) (65536) (32768) t_101 = true := combine_splitX3 (by decide) c_99 c_100
private def t_102 : TwoVarTree := .splitY3 t_98 t_101
private theorem c_102 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-983040) (196608) (65536) (65536) t_102 = true := combine_splitY3 (by decide) c_98 c_101
private def t_103 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,2⟩ ⟨218,10⟩ ⟨1,0⟩ 3) .skip) (.leaf ⟨0,1⟩ ⟨214,36⟩ ⟨1,-1⟩ 8)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 5))) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨212,10⟩ ⟨1,-2⟩ 6) (.splitY2 (.leaf ⟨0,1⟩ ⟨184,16⟩ ⟨1,-2⟩ 4) .skip)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 4))))
private theorem c_103 : checkTwoVarTree true (229376) (1032192) (32768) (16384) (-983040) (196608) (65536) (65536) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitY2 t_102 t_103
private theorem c_104 : checkTwoVarTree true (229376) (1015808) (32768) (32768) (-983040) (196608) (65536) (65536) t_104 = true := combine_splitY2 (by decide) c_102 c_103
private def t_105 : TwoVarTree := .splitX2 t_93 t_104
private theorem c_105 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (-983040) (196608) (65536) (65536) t_105 = true := combine_splitX2 (by decide) c_93 c_104
private def t_106 : TwoVarTree := .splitY2 t_76 t_105
private theorem c_106 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-983040) (196608) (65536) (65536) t_106 = true := combine_splitY2 (by decide) c_76 c_105

def s3_tree_190 : TwoVarTree := t_106
theorem s3_cert_190 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-983040) (196608) (65536) (65536) s3_tree_190 = true := c_106

end DualSmale
