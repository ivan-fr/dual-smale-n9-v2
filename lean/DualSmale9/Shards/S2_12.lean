import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.splitY3 (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨112,4⟩ ⟨0,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨174,-48⟩ 5)) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨188,-64⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨184,-32⟩ 5))) (.leaf ⟨-1,0⟩ ⟨112,4⟩ ⟨0,-1⟩ 4)) (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨112,10⟩ ⟨0,-1⟩ 5) (.leaf ⟨-1,0⟩ ⟨112,16⟩ ⟨0,-1⟩ 4)) (.leaf ⟨-1,0⟩ ⟨128,6⟩ ⟨0,-1⟩ 3))))
private theorem c_0 : checkTwoVarTree false (-1015808) (344064) (32768) (16384) (163840) (-1015808) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨190,-40⟩ 6)) (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨112,6⟩ ⟨0,0⟩ 3))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,-6⟩ ⟨0,0⟩ 8) (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨112,-8⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨-1,0⟩ ⟨112,32⟩ ⟨0,-1⟩ 5) (.leaf ⟨-1,0⟩ ⟨120,10⟩ ⟨0,-1⟩ 6))))
private theorem c_1 : checkTwoVarTree false (-1015808) (344064) (32768) (16384) (229376) (-1015808) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitX3 t_0 t_1
private theorem c_2 : checkTwoVarTree false (-1015808) (344064) (32768) (16384) (196608) (-1015808) (65536) (32768) t_2 = true := combine_splitX3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitX3 (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_3 : checkTwoVarTree false (-1015808) (344064) (32768) (16384) (196608) (-950272) (65536) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY3 t_2 t_3
private theorem c_4 : checkTwoVarTree false (-1015808) (344064) (32768) (16384) (196608) (-983040) (65536) (65536) t_4 = true := combine_splitY3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,6⟩ ⟨0,-1⟩ 6) .skip)) (.splitX2 .skip (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 5) .skip))) (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip)) (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 3))))
private theorem c_5 : checkTwoVarTree false (-1015808) (376832) (32768) (16384) (196608) (-983040) (65536) (65536) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY2 t_4 t_5
private theorem c_6 : checkTwoVarTree false (-1015808) (360448) (32768) (32768) (196608) (-983040) (65536) (65536) t_6 = true := combine_splitY2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨212,-68⟩ 5) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨192,-48⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨166,-48⟩ 4)) .skip)) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨200,-64⟩ 6) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨190,-32⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨182,-40⟩ 4)) .skip)))
private theorem c_7 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (163840) (-1032192) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨182,-40⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨178,-32⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨166,-48⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨188,-32⟩ 4)))
private theorem c_8 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (147456) (-1007616) (16384) (8192) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,18⟩ ⟨0,-1⟩ 2) (.leaf ⟨-1,0⟩ ⟨112,-2⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,0⟩ ⟨112,-4⟩ ⟨0,-1⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨180,-32⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨166,-32⟩ 5)))
private theorem c_9 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (147456) (-991232) (16384) (8192) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY3 t_8 t_9
private theorem c_10 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (147456) (-999424) (16384) (16384) t_10 = true := combine_splitY3 (by decide) c_8 c_9
private def t_11 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨178,-32⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨178,-32⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,36⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨112,28⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,36⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,0⟩ ⟨108,32⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨112,6⟩ ⟨0,0⟩ 4))))
private theorem c_11 : checkTwoVarTree false (-966656) (344064) (16384) (16384) (180224) (-999424) (16384) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨182,-32⟩ 5) (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨188,-32⟩ 4))) (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨176,-32⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨168,-32⟩ 3)) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨180,-32⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨172,-32⟩ 4))))
private theorem c_12 : checkTwoVarTree false (-933888) (344064) (16384) (16384) (180224) (-999424) (16384) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX2 t_11 t_12
private theorem c_13 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (180224) (-999424) (16384) (16384) t_13 = true := combine_splitX2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitX3 t_10 t_13
private theorem c_14 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (163840) (-999424) (32768) (16384) t_14 = true := combine_splitX3 (by decide) c_10 c_13
private def t_15 : TwoVarTree := .splitY3 t_7 t_14
private theorem c_15 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (163840) (-1015808) (32768) (32768) t_15 = true := combine_splitY3 (by decide) c_7 c_14
private def t_16 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨192,-40⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨200,-28⟩ 4)) .skip)) (.splitY3 .skip (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨182,-30⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨178,-32⟩ 4)) .skip)))
private theorem c_16 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (229376) (-1032192) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨108,28⟩ ⟨0,0⟩ 6) (.splitY2 (.leaf ⟨-1,1⟩ ⟨116,-16⟩ ⟨-2,0⟩ 7) (.leaf ⟨-1,1⟩ ⟨124,-10⟩ ⟨-2,0⟩ 5))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,42⟩ ⟨0,0⟩ 4) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨196,-16⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨182,-8⟩ 4)) (.leaf ⟨-1,0⟩ ⟨112,-4⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,0⟩ ⟨108,38⟩ ⟨0,0⟩ 5))))
private theorem c_17 : checkTwoVarTree false (-966656) (344064) (16384) (16384) (212992) (-999424) (16384) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨170,-12⟩ 8)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨27,125⟩ 3)))
private theorem c_18 : checkTwoVarTree false (-933888) (344064) (16384) (16384) (212992) (-999424) (16384) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX2 t_17 t_18
private theorem c_19 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (212992) (-999424) (16384) (16384) t_19 = true := combine_splitX2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨96,44⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨104,34⟩ ⟨0,0⟩ 4)) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨170,-16⟩ 4) .skip) (.splitY2 (.leaf ⟨-1,1⟩ ⟨126,8⟩ ⟨-1,-1⟩ 4) (.leaf ⟨-1,0⟩ ⟨102,34⟩ ⟨0,0⟩ 4))))
private theorem c_20 : checkTwoVarTree false (-966656) (335872) (16384) (8192) (245760) (-999424) (16384) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,6⟩ ⟨0,0⟩ 5) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨158,-16⟩ 5) .skip) (.leaf ⟨-1,0⟩ ⟨110,36⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨104,40⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨182,8⟩ 4)) (.leaf ⟨-1,0⟩ ⟨116,6⟩ ⟨0,0⟩ 3))))
private theorem c_21 : checkTwoVarTree false (-966656) (352256) (16384) (8192) (245760) (-999424) (16384) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY2 t_20 t_21
private theorem c_22 : checkTwoVarTree false (-966656) (344064) (16384) (16384) (245760) (-999424) (16384) (16384) t_22 = true := combine_splitY2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitY3 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨31,124⟩ 3) (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨34,123⟩ 2))))
private theorem c_23 : checkTwoVarTree false (-933888) (344064) (16384) (16384) (245760) (-999424) (16384) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX2 t_22 t_23
private theorem c_24 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (245760) (-999424) (16384) (16384) t_24 = true := combine_splitX2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitX3 t_19 t_24
private theorem c_25 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (229376) (-999424) (32768) (16384) t_25 = true := combine_splitX3 (by decide) c_19 c_24
private def t_26 : TwoVarTree := .splitY3 t_16 t_25
private theorem c_26 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (229376) (-1015808) (32768) (32768) t_26 = true := combine_splitY3 (by decide) c_16 c_25
private def t_27 : TwoVarTree := .splitX3 t_15 t_26
private theorem c_27 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (196608) (-1015808) (65536) (32768) t_27 = true := combine_splitX3 (by decide) c_15 c_26
private def t_28 : TwoVarTree := (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_28 : checkTwoVarTree false (-966656) (344064) (16384) (16384) (163840) (-950272) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨3,25⟩ 2) (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,28⟩ ⟨0,0⟩ 4) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨2,11⟩ 3))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨3,26⟩ 3) (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,-18⟩ ⟨0,0⟩ 3) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨2,11⟩ 3))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_29 : checkTwoVarTree false (-933888) (344064) (16384) (16384) (163840) (-950272) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX2 t_28 t_29
private theorem c_30 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (163840) (-950272) (32768) (32768) t_30 = true := combine_splitX2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,-4⟩ ⟨0,0⟩ 5) (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,44⟩ ⟨0,-1⟩ 2) (.leaf ⟨-1,0⟩ ⟨112,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨136,-10⟩ ⟨0,0⟩ 5)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_31 : checkTwoVarTree false (-966656) (344064) (16384) (16384) (229376) (-950272) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,38⟩ ⟨0,0⟩ 5) (.splitY2 (.splitY3 (.leaf ⟨33,-124⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨96,46⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,1⟩ ⟨112,0⟩ ⟨-2,0⟩ 4)))
private theorem c_32 : checkTwoVarTree false (-933888) (335872) (16384) (8192) (212992) (-966656) (16384) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨128,-32⟩ ⟨-1,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨104,32⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitY3 .skip (.leaf ⟨-1,1⟩ ⟨118,-46⟩ ⟨-1,0⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨-1,1⟩ ⟨112,-6⟩ ⟨-2,0⟩ 4) .skip) (.leaf ⟨-1,0⟩ ⟨104,18⟩ ⟨0,0⟩ 3))))
private theorem c_33 : checkTwoVarTree false (-933888) (335872) (16384) (8192) (245760) (-966656) (16384) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX3 t_32 t_33
private theorem c_34 : checkTwoVarTree false (-933888) (335872) (16384) (8192) (229376) (-966656) (32768) (16384) t_34 = true := combine_splitX3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨13,46⟩ 3)
private theorem c_35 : checkTwoVarTree false (-933888) (335872) (16384) (8192) (229376) (-933888) (32768) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitY3 t_34 t_35
private theorem c_36 : checkTwoVarTree false (-933888) (335872) (16384) (8192) (229376) (-950272) (32768) (32768) t_36 = true := combine_splitY3 (by decide) c_34 c_35
private def t_37 : TwoVarTree := (.splitX2 (.leaf ⟨-1,0⟩ ⟨116,-12⟩ ⟨0,0⟩ 4) (.splitY2 (.splitY3 (.leaf ⟨-1,0⟩ ⟨102,12⟩ ⟨0,0⟩ 7) (.leaf ⟨-1,0⟩ ⟨112,-4⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,0⟩ ⟨104,-8⟩ ⟨0,0⟩ 5)))
private theorem c_37 : checkTwoVarTree false (-933888) (352256) (16384) (8192) (212992) (-966656) (16384) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,-4⟩ ⟨0,0⟩ 5) (.splitY2 (.leaf ⟨-1,1⟩ ⟨106,-62⟩ ⟨-1,0⟩ 7) (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨100,-12⟩ ⟨0,0⟩ 5) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨35,123⟩ 3)) (.leaf ⟨-1,0⟩ ⟨108,-6⟩ ⟨0,0⟩ 3))))
private theorem c_38 : checkTwoVarTree false (-933888) (352256) (16384) (8192) (245760) (-966656) (16384) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitX3 t_37 t_38
private theorem c_39 : checkTwoVarTree false (-933888) (352256) (16384) (8192) (229376) (-966656) (32768) (16384) t_39 = true := combine_splitX3 (by decide) c_37 c_38
private def t_40 : TwoVarTree := (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 7)
private theorem c_40 : checkTwoVarTree false (-933888) (352256) (16384) (8192) (229376) (-933888) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY3 t_39 t_40
private theorem c_41 : checkTwoVarTree false (-933888) (352256) (16384) (8192) (229376) (-950272) (32768) (32768) t_41 = true := combine_splitY3 (by decide) c_39 c_40
private def t_42 : TwoVarTree := .splitY2 t_36 t_41
private theorem c_42 : checkTwoVarTree false (-933888) (344064) (16384) (16384) (229376) (-950272) (32768) (32768) t_42 = true := combine_splitY2 (by decide) c_36 c_41
private def t_43 : TwoVarTree := .splitX2 t_31 t_42
private theorem c_43 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (229376) (-950272) (32768) (32768) t_43 = true := combine_splitX2 (by decide) c_31 c_42
private def t_44 : TwoVarTree := .splitX3 t_30 t_43
private theorem c_44 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (196608) (-950272) (65536) (32768) t_44 = true := combine_splitX3 (by decide) c_30 c_43
private def t_45 : TwoVarTree := .splitY3 t_27 t_44
private theorem c_45 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (196608) (-983040) (65536) (65536) t_45 = true := combine_splitY3 (by decide) c_27 c_44
private def t_46 : TwoVarTree := (.splitY3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨204,-48⟩ 4) .skip) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨178,-32⟩ 7) (.splitX2 (.leaf ⟨-1,0⟩ ⟨124,-6⟩ ⟨0,-1⟩ 3) (.leaf ⟨-1,0⟩ ⟨120,4⟩ ⟨0,0⟩ 5))) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨188,-32⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨172,-32⟩ 5))))
private theorem c_46 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (147456) (-1032192) (16384) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨182,-48⟩ 4) .skip) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,12⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨170,-32⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨176,-32⟩ 4))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,-4⟩ ⟨0,-1⟩ 3) (.splitY2 (.leaf ⟨-1,0⟩ ⟨112,-16⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨118,8⟩ ⟨0,0⟩ 3)))) .skip))
private theorem c_47 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (180224) (-1032192) (16384) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitX3 t_46 t_47
private theorem c_48 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (163840) (-1032192) (32768) (16384) t_48 = true := combine_splitX3 (by decide) c_46 c_47
private def t_49 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨124,-8⟩ ⟨0,-1⟩ 2) (.leaf ⟨-1,0⟩ ⟨126,-2⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,-8⟩ ⟨0,-1⟩ 3) (.leaf ⟨-1,0⟩ ⟨120,-12⟩ ⟨0,0⟩ 5))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,-14⟩ ⟨0,-1⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))
private theorem c_49 : checkTwoVarTree false (-966656) (376832) (16384) (16384) (163840) (-999424) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨174,-32⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨162,-32⟩ 5)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,-10⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨-1,0⟩ ⟨108,0⟩ ⟨0,0⟩ 7) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨190,-2⟩ 4))))
private theorem c_50 : checkTwoVarTree false (-933888) (368640) (16384) (8192) (147456) (-999424) (16384) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨150,-32⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨174,-16⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨112,-4⟩ ⟨0,0⟩ 4)))
private theorem c_51 : checkTwoVarTree false (-933888) (385024) (16384) (8192) (147456) (-999424) (16384) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitY2 t_50 t_51
private theorem c_52 : checkTwoVarTree false (-933888) (376832) (16384) (16384) (147456) (-999424) (16384) (16384) t_52 = true := combine_splitY2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨164,-32⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨154,-32⟩ 4)) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨168,-32⟩ 5) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨166,-28⟩ 5)))
private theorem c_53 : checkTwoVarTree false (-933888) (376832) (16384) (16384) (180224) (-1007616) (16384) (8192) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,-20⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨188,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 3))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨124,4⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨108,8⟩ ⟨0,0⟩ 4)))
private theorem c_54 : checkTwoVarTree false (-933888) (376832) (16384) (16384) (180224) (-991232) (16384) (8192) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY3 t_53 t_54
private theorem c_55 : checkTwoVarTree false (-933888) (376832) (16384) (16384) (180224) (-999424) (16384) (16384) t_55 = true := combine_splitY3 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitX3 t_52 t_55
private theorem c_56 : checkTwoVarTree false (-933888) (376832) (16384) (16384) (163840) (-999424) (32768) (16384) t_56 = true := combine_splitX3 (by decide) c_52 c_55
private def t_57 : TwoVarTree := .splitX2 t_49 t_56
private theorem c_57 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (163840) (-999424) (32768) (16384) t_57 = true := combine_splitX2 (by decide) c_49 c_56
private def t_58 : TwoVarTree := .splitY3 t_48 t_57
private theorem c_58 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (163840) (-1015808) (32768) (32768) t_58 = true := combine_splitY3 (by decide) c_48 c_57
private def t_59 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨186,-30⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨148,-32⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨112,-16⟩ ⟨0,0⟩ 6))) .skip)) (.splitY3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨186,-8⟩ 7) .skip)))
private theorem c_59 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (229376) (-1032192) (32768) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,-22⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,0⟩ ⟨114,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨112,-24⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨126,-6⟩ ⟨0,0⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨-1,0⟩ ⟨110,10⟩ ⟨0,0⟩ 6) (.leaf ⟨-1,0⟩ ⟨120,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,0⟩ ⟨112,8⟩ ⟨0,0⟩ 4))))
private theorem c_60 : checkTwoVarTree false (-966656) (368640) (16384) (8192) (229376) (-999424) (32768) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨140,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨120,-12⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,-20⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨112,-18⟩ ⟨0,0⟩ 5)))
private theorem c_61 : checkTwoVarTree false (-966656) (385024) (16384) (8192) (229376) (-999424) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitY2 t_60 t_61
private theorem c_62 : checkTwoVarTree false (-966656) (376832) (16384) (16384) (229376) (-999424) (32768) (16384) t_62 = true := combine_splitY2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨188,-8⟩ 4) .skip) (.leaf ⟨-1,0⟩ ⟨110,-6⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨194,-2⟩ 5) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 3)) (.leaf ⟨-1,0⟩ ⟨112,-8⟩ ⟨0,0⟩ 3))) (.splitY3 .skip (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨27,125⟩ 3))))
private theorem c_63 : checkTwoVarTree false (-933888) (368640) (16384) (8192) (212992) (-999424) (16384) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitY3 .skip (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨108,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨106,2⟩ ⟨0,0⟩ 4)) (.leaf ⟨-1,0⟩ ⟨108,4⟩ ⟨0,0⟩ 4)) .skip))
private theorem c_64 : checkTwoVarTree false (-933888) (368640) (16384) (8192) (245760) (-999424) (16384) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX3 t_63 t_64
private theorem c_65 : checkTwoVarTree false (-933888) (368640) (16384) (8192) (229376) (-999424) (32768) (16384) t_65 = true := combine_splitX3 (by decide) c_63 c_64
private def t_66 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨106,8⟩ ⟨0,0⟩ 6) (.leaf ⟨-1,0⟩ ⟨110,8⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨102,6⟩ ⟨0,0⟩ 4)) (.leaf ⟨-1,1⟩ ⟨116,-14⟩ ⟨-2,0⟩ 8))) (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨110,8⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,0⟩ ⟨104,8⟩ ⟨0,0⟩ 6)) (.splitY3 .skip (.splitY2 (.leaf ⟨-1,1⟩ ⟨120,-36⟩ ⟨-1,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨100,20⟩ ⟨0,0⟩ 4)))))
private theorem c_66 : checkTwoVarTree false (-933888) (385024) (16384) (8192) (229376) (-999424) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY2 t_65 t_66
private theorem c_67 : checkTwoVarTree false (-933888) (376832) (16384) (16384) (229376) (-999424) (32768) (16384) t_67 = true := combine_splitY2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .splitX2 t_62 t_67
private theorem c_68 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (229376) (-999424) (32768) (16384) t_68 = true := combine_splitX2 (by decide) c_62 c_67
private def t_69 : TwoVarTree := .splitY3 t_59 t_68
private theorem c_69 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (229376) (-1015808) (32768) (32768) t_69 = true := combine_splitY3 (by decide) c_59 c_68
private def t_70 : TwoVarTree := .splitX3 t_58 t_69
private theorem c_70 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (196608) (-1015808) (65536) (32768) t_70 = true := combine_splitX3 (by decide) c_58 c_69
private def t_71 : TwoVarTree := (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨3,26⟩ 3) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,-14⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨112,-10⟩ ⟨0,0⟩ 4))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨136,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,-14⟩ ⟨0,0⟩ 5)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2))))
private theorem c_71 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (163840) (-950272) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY2 (.leaf ⟨-1,0⟩ ⟨144,-18⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_72 : checkTwoVarTree false (-966656) (376832) (16384) (16384) (229376) (-950272) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨124,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨108,-2⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,-22⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,0⟩ ⟨96,-20⟩ ⟨0,0⟩ 7) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨27,99⟩ 3) (.leaf ⟨-1,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_73 : checkTwoVarTree false (-933888) (368640) (16384) (8192) (229376) (-950272) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,-22⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨112,-16⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨126,8⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨110,8⟩ ⟨0,0⟩ 4))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_74 : checkTwoVarTree false (-933888) (385024) (16384) (8192) (229376) (-950272) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitY2 t_73 t_74
private theorem c_75 : checkTwoVarTree false (-933888) (376832) (16384) (16384) (229376) (-950272) (32768) (32768) t_75 = true := combine_splitY2 (by decide) c_73 c_74
private def t_76 : TwoVarTree := .splitX2 t_72 t_75
private theorem c_76 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (229376) (-950272) (32768) (32768) t_76 = true := combine_splitX2 (by decide) c_72 c_75
private def t_77 : TwoVarTree := .splitX3 t_71 t_76
private theorem c_77 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (196608) (-950272) (65536) (32768) t_77 = true := combine_splitX3 (by decide) c_71 c_76
private def t_78 : TwoVarTree := .splitY3 t_70 t_77
private theorem c_78 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (196608) (-983040) (65536) (65536) t_78 = true := combine_splitY3 (by decide) c_70 c_77
private def t_79 : TwoVarTree := .splitY2 t_45 t_78
private theorem c_79 : checkTwoVarTree false (-950272) (360448) (32768) (32768) (196608) (-983040) (65536) (65536) t_79 = true := combine_splitY2 (by decide) c_45 c_78
private def t_80 : TwoVarTree := .splitX2 t_6 t_79
private theorem c_80 : checkTwoVarTree false (-983040) (360448) (65536) (32768) (196608) (-983040) (65536) (65536) t_80 = true := combine_splitX2 (by decide) c_6 c_79

def s2_tree_12 : TwoVarTree := t_80
theorem s2_cert_12 : checkTwoVarTree false (-983040) (360448) (65536) (32768) (196608) (-983040) (65536) (65536) s2_tree_12 = true := c_80

end DualSmale
