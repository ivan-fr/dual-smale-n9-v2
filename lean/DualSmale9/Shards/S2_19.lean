import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨188,-56⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨194,-56⟩ 3)) (.splitX3 (.splitY3 (.leaf ⟨1,-1⟩ ⟨1,0⟩ ⟨120,24⟩ 3) (.leaf ⟨1,-2⟩ ⟨1,0⟩ ⟨128,46⟩ 3)) (.splitY3 (.leaf ⟨17,-62⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨17,-61⟩ ⟨0,0⟩ ⟨128,0⟩ 4))))
private theorem c_0 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (278528) (-974848) (16384) (8192) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨180,-48⟩ 7) (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨102,20⟩ ⟨0,0⟩ 5))) (.splitX3 (.leaf ⟨16,-95⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨192,-56⟩ 4)))
private theorem c_1 : checkTwoVarTree false (-1015808) (180224) (32768) (16384) (278528) (-974848) (16384) (8192) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY2 t_0 t_1
private theorem c_2 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (278528) (-974848) (16384) (8192) t_2 = true := combine_splitY2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨102,42⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨116,-4⟩ ⟨-1,-1⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨110,50⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨92,48⟩ ⟨0,0⟩ 3))) (.splitX3 (.leaf ⟨18,-93⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨198,-56⟩ 4)))
private theorem c_3 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (278528) (-958464) (16384) (8192) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨112,48⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨112,-10⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitX2 (.leaf ⟨-1,1⟩ ⟨112,-22⟩ ⟨-1,-1⟩ 3) (.splitX3 (.leaf ⟨12,-63⟩ ⟨0,0⟩ ⟨64,0⟩ 2) (.leaf ⟨13,-44⟩ ⟨0,0⟩ ⟨64,0⟩ 4))) (.leaf ⟨29,-125⟩ ⟨0,0⟩ ⟨128,0⟩ 3)))
private theorem c_4 : checkTwoVarTree false (-1015808) (180224) (32768) (16384) (278528) (-958464) (16384) (8192) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY2 t_3 t_4
private theorem c_5 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (278528) (-958464) (16384) (8192) t_5 = true := combine_splitY2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitY3 t_2 t_5
private theorem c_6 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (278528) (-966656) (16384) (16384) t_6 = true := combine_splitY3 (by decide) c_2 c_5
private def t_7 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨112,-14⟩ ⟨-1,-1⟩ 3) (.splitY3 (.leaf ⟨11,-30⟩ ⟨0,0⟩ ⟨64,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨124,4⟩ ⟨-2,0⟩ 7))) (.splitX2 (.leaf ⟨-1,1⟩ ⟨112,2⟩ ⟨-1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨190,-56⟩ 3))) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨190,-56⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨184,-48⟩ 3)))
private theorem c_7 : checkTwoVarTree false (-1032192) (147456) (16384) (16384) (311296) (-974848) (16384) (8192) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨11,-30⟩ ⟨0,0⟩ ⟨64,0⟩ 5) (.splitY2 (.leaf ⟨23,-59⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.splitX2 (.leaf ⟨22,-59⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.splitX3 (.leaf ⟨21,-59⟩ ⟨0,0⟩ ⟨128,0⟩ 3) .skip)))) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨196,-56⟩ 4))
private theorem c_8 : checkTwoVarTree false (-999424) (147456) (16384) (16384) (311296) (-974848) (16384) (8192) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX2 t_7 t_8
private theorem c_9 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (311296) (-974848) (16384) (8192) t_9 = true := combine_splitX2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,52⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨112,-2⟩ ⟨-1,-1⟩ 6)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨108,24⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨-1,0⟩ ⟨96,36⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨100,-40⟩ ⟨-1,-1⟩ 3)))) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨190,-48⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨170,-48⟩ 4)))
private theorem c_10 : checkTwoVarTree false (-1015808) (180224) (32768) (16384) (311296) (-974848) (16384) (8192) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY2 t_9 t_10
private theorem c_11 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (311296) (-974848) (16384) (8192) t_11 = true := combine_splitY2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨96,-42⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨108,2⟩ ⟨-1,-1⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨100,50⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨112,-10⟩ ⟨-1,-1⟩ 3))) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨198,-48⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨180,-48⟩ 4)))
private theorem c_12 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (311296) (-958464) (16384) (8192) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,48⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨94,52⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,0⟩ ⟨110,26⟩ ⟨0,0⟩ 7))
private theorem c_13 : checkTwoVarTree false (-1032192) (180224) (16384) (16384) (311296) (-958464) (16384) (8192) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨182,-40⟩ 4) (.splitX2 (.leaf ⟨-1,1⟩ ⟨112,-16⟩ ⟨-1,-1⟩ 3) (.splitY3 (.leaf ⟨35,-87⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨35,-86⟩ ⟨0,0⟩ ⟨128,0⟩ 3)))) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 4) (.leaf ⟨-2,-45⟩ ⟨0,0⟩ ⟨60,0⟩ 3)) (.splitX2 (.leaf ⟨-1,1⟩ ⟨108,-16⟩ ⟨-1,-1⟩ 3) (.leaf ⟨-4,-93⟩ ⟨0,0⟩ ⟨128,0⟩ 3))))
private theorem c_14 : checkTwoVarTree false (-999424) (180224) (16384) (16384) (311296) (-958464) (16384) (8192) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX2 t_13 t_14
private theorem c_15 : checkTwoVarTree false (-1015808) (180224) (32768) (16384) (311296) (-958464) (16384) (8192) t_15 = true := combine_splitX2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitY2 t_12 t_15
private theorem c_16 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (311296) (-958464) (16384) (8192) t_16 = true := combine_splitY2 (by decide) c_12 c_15
private def t_17 : TwoVarTree := .splitY3 t_11 t_16
private theorem c_17 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (311296) (-966656) (16384) (16384) t_17 = true := combine_splitY3 (by decide) c_11 c_16
private def t_18 : TwoVarTree := .splitX3 t_6 t_17
private theorem c_18 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (294912) (-966656) (32768) (16384) t_18 = true := combine_splitX3 (by decide) c_6 c_17
private def t_19 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨110,40⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨100,42⟩ ⟨0,0⟩ 6)) (.leaf ⟨-1,0⟩ ⟨110,48⟩ ⟨0,0⟩ 8))
private theorem c_19 : checkTwoVarTree false (-1032192) (147456) (16384) (16384) (294912) (-933888) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitX2 (.leaf ⟨-1,1⟩ ⟨112,-4⟩ ⟨-1,-1⟩ 3) (.splitY3 (.leaf ⟨33,-124⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨108,-2⟩ ⟨-1,-1⟩ 3)))
private theorem c_20 : checkTwoVarTree false (-999424) (139264) (16384) (8192) (278528) (-933888) (16384) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.leaf ⟨36,-85⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitX2 (.leaf ⟨-1,1⟩ ⟨112,-4⟩ ⟨-1,-1⟩ 2) (.splitX3 (.leaf ⟨-1,1⟩ ⟨116,4⟩ ⟨-2,0⟩ 4) (.splitY3 (.splitY2 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨124,8⟩ ⟨0,0⟩ ⟨-17,143⟩ 2)) (.leaf ⟨-1,1⟩ ⟨118,2⟩ ⟨-2,0⟩ 4))))) (.leaf ⟨-5,-52⟩ ⟨0,0⟩ ⟨64,-2⟩ 8)) (.leaf ⟨-5,-128⟩ ⟨0,0⟩ ⟨128,0⟩ 5))
private theorem c_21 : checkTwoVarTree false (-999424) (139264) (16384) (8192) (311296) (-933888) (16384) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX3 t_20 t_21
private theorem c_22 : checkTwoVarTree false (-999424) (139264) (16384) (8192) (294912) (-933888) (32768) (16384) t_22 = true := combine_splitX3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨124,0⟩ ⟨-1,-1⟩ 3) (.leaf ⟨-1,1⟩ ⟨104,-4⟩ ⟨-1,-1⟩ 4)) (.splitX2 (.leaf ⟨-1,1⟩ ⟨112,0⟩ ⟨-1,-1⟩ 3) (.splitY3 (.splitX3 (.splitY3 (.leaf ⟨36,-85⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨104,-6⟩ ⟨-1,-1⟩ 3)) (.leaf ⟨-3,-128⟩ ⟨0,0⟩ ⟨128,0⟩ 2)) (.leaf ⟨-1,1⟩ ⟨108,0⟩ ⟨-1,-1⟩ 3))))
private theorem c_23 : checkTwoVarTree false (-999424) (155648) (16384) (8192) (294912) (-933888) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY2 t_22 t_23
private theorem c_24 : checkTwoVarTree false (-999424) (147456) (16384) (16384) (294912) (-933888) (32768) (16384) t_24 = true := combine_splitY2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitX2 t_19 t_24
private theorem c_25 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (294912) (-933888) (32768) (16384) t_25 = true := combine_splitX2 (by decide) c_19 c_24
private def t_26 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 3)
private theorem c_26 : checkTwoVarTree false (-1032192) (180224) (16384) (16384) (294912) (-933888) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨106,20⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨102,-32⟩ ⟨-1,-1⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,38⟩ ⟨0,0⟩ 3) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,1⟩ ⟨104,-10⟩ ⟨-1,-1⟩ 3) (.leaf ⟨108,4⟩ ⟨0,0⟩ ⟨-10,127⟩ 2)) (.leaf ⟨-1,1⟩ ⟨100,-32⟩ ⟨-1,-1⟩ 2)) (.leaf ⟨-1,1⟩ ⟨120,-34⟩ ⟨-2,0⟩ 7))))
private theorem c_27 : checkTwoVarTree false (-999424) (172032) (16384) (8192) (294912) (-933888) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨108,16⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨106,-30⟩ ⟨-1,-1⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨100,24⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨92,-34⟩ ⟨-1,-1⟩ 4)))
private theorem c_28 : checkTwoVarTree false (-999424) (188416) (16384) (8192) (294912) (-933888) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitY2 t_27 t_28
private theorem c_29 : checkTwoVarTree false (-999424) (180224) (16384) (16384) (294912) (-933888) (32768) (16384) t_29 = true := combine_splitY2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitX2 t_26 t_29
private theorem c_30 : checkTwoVarTree false (-1015808) (180224) (32768) (16384) (294912) (-933888) (32768) (16384) t_30 = true := combine_splitX2 (by decide) c_26 c_29
private def t_31 : TwoVarTree := .splitY2 t_25 t_30
private theorem c_31 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (294912) (-933888) (32768) (16384) t_31 = true := combine_splitY2 (by decide) c_25 c_30
private def t_32 : TwoVarTree := .splitY3 t_18 t_31
private theorem c_32 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (294912) (-950272) (32768) (32768) t_32 = true := combine_splitY3 (by decide) c_18 c_31
private def t_33 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨194,-64⟩ 4) .skip) .skip)) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨19,-92⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨27,-89⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) .skip) (.leaf ⟨8,-31⟩ ⟨0,0⟩ ⟨32,0⟩ 4))) (.splitY3 .skip (.splitY2 (.splitX2 (.splitX3 (.splitY3 .skip (.leaf ⟨18,-43⟩ ⟨0,0⟩ ⟨64,0⟩ 3)) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 .skip (.leaf ⟨152,-32⟩ ⟨0,-1⟩ ⟨48,151⟩ 2)) (.leaf ⟨-4,-93⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) .skip))))
private theorem c_33 : checkTwoVarTree false (-950272) (163840) (32768) (32768) (294912) (-966656) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨35,-123⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨34,-123⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-7,46⟩ 4)) (.splitY3 (.leaf ⟨112,12⟩ ⟨0,0⟩ ⟨-14,127⟩ 4) (.leaf ⟨-3,-128⟩ ⟨0,0⟩ ⟨128,0⟩ 3)))
private theorem c_34 : checkTwoVarTree false (-950272) (163840) (32768) (32768) (294912) (-933888) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitY3 t_33 t_34
private theorem c_35 : checkTwoVarTree false (-950272) (163840) (32768) (32768) (294912) (-950272) (32768) (32768) t_35 = true := combine_splitY3 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitX2 t_32 t_35
private theorem c_36 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (294912) (-950272) (32768) (32768) t_36 = true := combine_splitX2 (by decide) c_32 c_35
private def t_37 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨104,24⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨96,34⟩ ⟨0,0⟩ 5))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨112,-4⟩ ⟨0,0⟩ 6) (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨96,50⟩ ⟨0,0⟩ 3))))
private theorem c_37 : checkTwoVarTree false (-1032192) (212992) (16384) (16384) (294912) (-966656) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨112,-14⟩ ⟨-1,-1⟩ 4) (.splitX3 (.leaf ⟨16,-95⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨190,-48⟩ 4))) (.leaf ⟨29,-125⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitX2 (.leaf ⟨-1,1⟩ ⟨106,-36⟩ ⟨-1,-1⟩ 3) (.splitY3 (.splitX3 (.leaf ⟨-1,1⟩ ⟨104,-18⟩ ⟨-1,-1⟩ 5) (.leaf ⟨24,-91⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.leaf ⟨-1,1⟩ ⟨112,-14⟩ ⟨-1,-1⟩ 3))))
private theorem c_38 : checkTwoVarTree false (-999424) (212992) (16384) (16384) (278528) (-966656) (16384) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY3 (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨196,-32⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 4)) (.leaf ⟨-1,1⟩ ⟨104,-16⟩ ⟨-1,-1⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨198,-32⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨182,-32⟩ 4))) (.splitX2 (.leaf ⟨-1,1⟩ ⟨112,-14⟩ ⟨-1,-1⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 4) (.leaf ⟨-1,-23⟩ ⟨0,0⟩ ⟨32,0⟩ 4))))
private theorem c_39 : checkTwoVarTree false (-999424) (204800) (16384) (8192) (311296) (-966656) (16384) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitX2 (.leaf ⟨-1,1⟩ ⟨108,-12⟩ ⟨-1,-1⟩ 4) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨174,-32⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨164,-32⟩ 4)) (.leaf ⟨-1,1⟩ ⟨104,-8⟩ ⟨-1,-1⟩ 4)))
private theorem c_40 : checkTwoVarTree false (-999424) (221184) (16384) (8192) (311296) (-966656) (16384) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY2 t_39 t_40
private theorem c_41 : checkTwoVarTree false (-999424) (212992) (16384) (16384) (311296) (-966656) (16384) (16384) t_41 = true := combine_splitY2 (by decide) c_39 c_40
private def t_42 : TwoVarTree := .splitX3 t_38 t_41
private theorem c_42 : checkTwoVarTree false (-999424) (212992) (16384) (16384) (294912) (-966656) (32768) (16384) t_42 = true := combine_splitX3 (by decide) c_38 c_41
private def t_43 : TwoVarTree := .splitX2 t_37 t_42
private theorem c_43 : checkTwoVarTree false (-1015808) (212992) (32768) (16384) (294912) (-966656) (32768) (16384) t_43 = true := combine_splitX2 (by decide) c_37 c_42
private def t_44 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨126,42⟩ ⟨0,0⟩ 3) (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨108,36⟩ ⟨0,0⟩ 3))) (.leaf ⟨-1,0⟩ ⟨128,56⟩ ⟨0,0⟩ 5))
private theorem c_44 : checkTwoVarTree false (-1032192) (245760) (16384) (16384) (294912) (-966656) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,52⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨112,0⟩ ⟨-1,-1⟩ 6)) (.splitX2 (.leaf ⟨-1,1⟩ ⟨118,0⟩ ⟨-1,-1⟩ 3) (.splitY3 (.splitX3 (.leaf ⟨-1,1⟩ ⟨104,-14⟩ ⟨-1,-1⟩ 5) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨108,0⟩ ⟨-1,-1⟩ 4))) (.leaf ⟨-1,1⟩ ⟨112,-10⟩ ⟨-1,-1⟩ 3))))
private theorem c_45 : checkTwoVarTree false (-999424) (237568) (16384) (8192) (294912) (-966656) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,40⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨120,-16⟩ ⟨-1,-1⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨102,40⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨-1,1⟩ ⟨112,4⟩ ⟨-1,-1⟩ 4) (.leaf ⟨-1,1⟩ ⟨116,-8⟩ ⟨-1,-1⟩ 3))))
private theorem c_46 : checkTwoVarTree false (-999424) (253952) (16384) (8192) (294912) (-966656) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitY2 t_45 t_46
private theorem c_47 : checkTwoVarTree false (-999424) (245760) (16384) (16384) (294912) (-966656) (32768) (16384) t_47 = true := combine_splitY2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .splitX2 t_44 t_47
private theorem c_48 : checkTwoVarTree false (-1015808) (245760) (32768) (16384) (294912) (-966656) (32768) (16384) t_48 = true := combine_splitX2 (by decide) c_44 c_47
private def t_49 : TwoVarTree := .splitY2 t_43 t_48
private theorem c_49 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (294912) (-966656) (32768) (16384) t_49 = true := combine_splitY2 (by decide) c_43 c_48
private def t_50 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨190,-48⟩ 5) (.leaf ⟨25,-90⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) .skip) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨194,-26⟩ 6) (.leaf ⟨12,-45⟩ ⟨0,0⟩ ⟨64,0⟩ 6)) .skip)) (.splitY2 (.leaf ⟨31,-124⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.splitX2 (.leaf ⟨30,-125⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨31,-124⟩ ⟨0,0⟩ ⟨128,0⟩ 5))))
private theorem c_50 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (278528) (-966656) (16384) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨174,-24⟩ 4)) (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨152,-32⟩ 5))) .skip)) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨48,119⟩ 4) (.leaf ⟨-1,-23⟩ ⟨0,0⟩ ⟨32,0⟩ 4)) .skip) (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨47,119⟩ 3) (.leaf ⟨-4,-91⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) .skip)))
private theorem c_51 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (311296) (-966656) (16384) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitX3 t_50 t_51
private theorem c_52 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (294912) (-966656) (32768) (16384) t_52 = true := combine_splitX3 (by decide) c_50 c_51
private def t_53 : TwoVarTree := .splitX2 t_49 t_52
private theorem c_53 : checkTwoVarTree false (-983040) (229376) (65536) (32768) (294912) (-966656) (32768) (16384) t_53 = true := combine_splitX2 (by decide) c_49 c_52
private def t_54 : TwoVarTree := (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,26⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨96,32⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,24⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨104,-20⟩ ⟨-1,-1⟩ 3))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨112,28⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,32⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨96,28⟩ ⟨0,0⟩ 3)))))
private theorem c_54 : checkTwoVarTree false (-1015808) (212992) (32768) (16384) (294912) (-933888) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨112,42⟩ ⟨0,0⟩ 5)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 7)))
private theorem c_55 : checkTwoVarTree false (-1015808) (245760) (32768) (16384) (294912) (-933888) (32768) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitY2 t_54 t_55
private theorem c_56 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (294912) (-933888) (32768) (16384) t_56 = true := combine_splitY2 (by decide) c_54 c_55
private def t_57 : TwoVarTree := (.splitY2 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨19,52⟩ 5) (.splitX2 (.leaf ⟨130,-24⟩ ⟨0,-1⟩ ⟨38,115⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨38,105⟩ 5)))
private theorem c_57 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (278528) (-942080) (16384) (8192) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨36,-123⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-7,47⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨35,-123⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨104,-4⟩ ⟨0,0⟩ 3))) (.splitX3 (.leaf ⟨30,-125⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-7,47⟩ 2))))
private theorem c_58 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (278528) (-925696) (16384) (8192) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitY3 t_57 t_58
private theorem c_59 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (278528) (-933888) (16384) (16384) t_59 = true := combine_splitY3 (by decide) c_57 c_58
private def t_60 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨52,-117⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨116,10⟩ ⟨0,0⟩ ⟨-14,127⟩ 2)) .skip)
private theorem c_60 : checkTwoVarTree false (-950272) (212992) (32768) (16384) (311296) (-942080) (16384) (8192) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨-1,1⟩ ⟨110,-2⟩ ⟨-1,-1⟩ 3) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨41,100⟩ 3) (.leaf ⟨-1,-64⟩ ⟨0,0⟩ ⟨64,0⟩ 2))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,44⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX3 (.leaf ⟨-1,1⟩ ⟨112,-20⟩ ⟨-1,-1⟩ 3) (.leaf ⟨132,4⟩ ⟨0,0⟩ ⟨-8,137⟩ 2)) (.leaf ⟨-1,1⟩ ⟨122,-40⟩ ⟨-2,0⟩ 5))))
private theorem c_61 : checkTwoVarTree false (-966656) (245760) (16384) (16384) (311296) (-942080) (16384) (8192) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitX3 (.leaf ⟨31,-133⟩ ⟨0,0⟩ ⟨128,32⟩ 3) (.leaf ⟨-9,-124⟩ ⟨0,0⟩ ⟨128,-4⟩ 3))
private theorem c_62 : checkTwoVarTree false (-933888) (245760) (16384) (16384) (311296) (-942080) (16384) (8192) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitX2 t_61 t_62
private theorem c_63 : checkTwoVarTree false (-950272) (245760) (32768) (16384) (311296) (-942080) (16384) (8192) t_63 = true := combine_splitX2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitY2 t_60 t_63
private theorem c_64 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (311296) (-942080) (16384) (8192) t_64 = true := combine_splitY2 (by decide) c_60 c_63
private def t_65 : TwoVarTree := (.leaf ⟨-3,-128⟩ ⟨0,0⟩ ⟨128,0⟩ 3)
private theorem c_65 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (311296) (-925696) (16384) (8192) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitY3 t_64 t_65
private theorem c_66 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (311296) (-933888) (16384) (16384) t_66 = true := combine_splitY3 (by decide) c_64 c_65
private def t_67 : TwoVarTree := .splitX3 t_59 t_66
private theorem c_67 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (294912) (-933888) (32768) (16384) t_67 = true := combine_splitX3 (by decide) c_59 c_66
private def t_68 : TwoVarTree := .splitX2 t_56 t_67
private theorem c_68 : checkTwoVarTree false (-983040) (229376) (65536) (32768) (294912) (-933888) (32768) (16384) t_68 = true := combine_splitX2 (by decide) c_56 c_67
private def t_69 : TwoVarTree := .splitY3 t_53 t_68
private theorem c_69 : checkTwoVarTree false (-983040) (229376) (65536) (32768) (294912) (-950272) (32768) (32768) t_69 = true := combine_splitY3 (by decide) c_53 c_68
private def t_70 : TwoVarTree := .splitY2 t_36 t_69
private theorem c_70 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (294912) (-950272) (32768) (32768) t_70 = true := combine_splitY2 (by decide) c_36 c_69
private def t_71 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨0,-1⟩ ⟨0,0⟩ ⟨2,0⟩ 8) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨176,-48⟩ 3)) (.leaf ⟨5,-65⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨188,-56⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨194,-56⟩ 5)))
private theorem c_71 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (344064) (-974848) (16384) (8192) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨-1,1⟩ ⟨120,2⟩ ⟨-1,-1⟩ 3) (.splitY2 (.splitX3 (.leaf ⟨-1,1⟩ ⟨108,12⟩ ⟨-1,-1⟩ 4) (.leaf ⟨5,-65⟩ ⟨0,0⟩ ⟨114,20⟩ 3)) (.leaf ⟨-1,1⟩ ⟨104,-6⟩ ⟨-1,-1⟩ 8))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨100,28⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨-1,1⟩ ⟨106,-16⟩ ⟨-1,-1⟩ 5) (.leaf ⟨-1,1⟩ ⟨102,-26⟩ ⟨-1,-1⟩ 4))))
private theorem c_72 : checkTwoVarTree false (-1032192) (180224) (16384) (16384) (344064) (-974848) (16384) (8192) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨170,-48⟩ 6) (.leaf ⟨-5,-81⟩ ⟨0,0⟩ ⟨140,4⟩ 3))
private theorem c_73 : checkTwoVarTree false (-999424) (180224) (16384) (16384) (344064) (-974848) (16384) (8192) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitX2 t_72 t_73
private theorem c_74 : checkTwoVarTree false (-1015808) (180224) (32768) (16384) (344064) (-974848) (16384) (8192) t_74 = true := combine_splitX2 (by decide) c_72 c_73
private def t_75 : TwoVarTree := .splitY2 t_71 t_74
private theorem c_75 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (344064) (-974848) (16384) (8192) t_75 = true := combine_splitY2 (by decide) c_71 c_74
private def t_76 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨3,-48⟩ ⟨0,0⟩ ⟨64,0⟩ 4) (.leaf ⟨7,-96⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitX2 (.leaf ⟨6,-95⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.splitX3 (.leaf ⟨3,-103⟩ ⟨0,0⟩ ⟨148,4⟩ 3) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-3,64⟩ 2))))
private theorem c_76 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (344064) (-958464) (16384) (8192) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitY3 t_75 t_76
private theorem c_77 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (344064) (-966656) (16384) (16384) t_77 = true := combine_splitY3 (by decide) c_75 c_76
private def t_78 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨-4,-35⟩ ⟨0,0⟩ ⟨68,2⟩ 3) (.leaf ⟨-4,-33⟩ ⟨0,0⟩ ⟨64,4⟩ 3)) .skip)
private theorem c_78 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (376832) (-974848) (16384) (8192) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitX2 (.leaf ⟨-1,1⟩ ⟨112,-12⟩ ⟨-1,-1⟩ 3) (.splitY2 (.splitX3 (.splitY3 (.leaf ⟨-5,-37⟩ ⟨1,0⟩ ⟨132,8⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 3)) (.leaf ⟨-6,-33⟩ ⟨0,0⟩ ⟨62,0⟩ 3)) (.splitX3 (.leaf ⟨-1,1⟩ ⟨104,2⟩ ⟨-1,-1⟩ 5) (.leaf ⟨-1,1⟩ ⟨104,2⟩ ⟨-1,-1⟩ 5))))
private theorem c_79 : checkTwoVarTree false (-1032192) (172032) (16384) (8192) (376832) (-974848) (16384) (8192) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,38⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨-1,1⟩ ⟨88,-32⟩ ⟨-1,-1⟩ 4) (.leaf ⟨-1,1⟩ ⟨90,-38⟩ ⟨-1,-1⟩ 4)))
private theorem c_80 : checkTwoVarTree false (-1032192) (188416) (16384) (8192) (376832) (-974848) (16384) (8192) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitY2 t_79 t_80
private theorem c_81 : checkTwoVarTree false (-1032192) (180224) (16384) (16384) (376832) (-974848) (16384) (8192) t_81 = true := combine_splitY2 (by decide) c_79 c_80
private def t_82 : TwoVarTree := (.splitX3 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨190,-48⟩ 4)) .skip)
private theorem c_82 : checkTwoVarTree false (-999424) (180224) (16384) (16384) (376832) (-974848) (16384) (8192) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitX2 t_81 t_82
private theorem c_83 : checkTwoVarTree false (-1015808) (180224) (32768) (16384) (376832) (-974848) (16384) (8192) t_83 = true := combine_splitX2 (by decide) c_81 c_82
private def t_84 : TwoVarTree := .splitY2 t_78 t_83
private theorem c_84 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (376832) (-974848) (16384) (8192) t_84 = true := combine_splitY2 (by decide) c_78 c_83
private def t_85 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨-1,1⟩ ⟨104,-10⟩ ⟨-1,-1⟩ 3) (.splitY3 (.leaf ⟨-8,-87⟩ ⟨0,0⟩ ⟨148,8⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 2))) (.leaf ⟨-12,-75⟩ ⟨0,0⟩ ⟨118,-8⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨190,-32⟩ 5)) (.splitX3 (.leaf ⟨-17,-81⟩ ⟨0,0⟩ ⟨128,-12⟩ 3) (.leaf ⟨-18,-79⟩ ⟨0,0⟩ ⟨128,-10⟩ 3)))
private theorem c_85 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (376832) (-958464) (16384) (8192) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,1⟩ ⟨118,-10⟩ ⟨-1,-1⟩ 3) (.leaf ⟨-13,-92⟩ ⟨0,0⟩ ⟨128,0⟩ 6)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨102,24⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨104,-16⟩ ⟨-1,-1⟩ 4))) (.splitX3 (.leaf ⟨-15,-98⟩ ⟨0,0⟩ ⟨148,0⟩ 4) (.leaf ⟨-18,-55⟩ ⟨0,0⟩ ⟨88,-12⟩ 4)))
private theorem c_86 : checkTwoVarTree false (-1015808) (180224) (32768) (16384) (376832) (-958464) (16384) (8192) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitY2 t_85 t_86
private theorem c_87 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (376832) (-958464) (16384) (8192) t_87 = true := combine_splitY2 (by decide) c_85 c_86
private def t_88 : TwoVarTree := .splitY3 t_84 t_87
private theorem c_88 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (376832) (-966656) (16384) (16384) t_88 = true := combine_splitY3 (by decide) c_84 c_87
private def t_89 : TwoVarTree := .splitX3 t_77 t_88
private theorem c_89 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (360448) (-966656) (32768) (16384) t_89 = true := combine_splitX3 (by decide) c_77 c_88
private def t_90 : TwoVarTree := .skip
private theorem c_90 : checkTwoVarTree false (-950272) (163840) (32768) (32768) (360448) (-966656) (32768) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitX2 t_89 t_90
private theorem c_91 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (360448) (-966656) (32768) (16384) t_91 = true := combine_splitX2 (by decide) c_89 c_90
private def t_92 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 .skip (.splitY2 (.leaf ⟨-1,1⟩ ⟨128,-12⟩ ⟨-2,-1⟩ 4) (.leaf ⟨-1,1⟩ ⟨128,-4⟩ ⟨-2,-1⟩ 3))) (.splitX2 .skip (.leaf ⟨-1,1⟩ ⟨112,-18⟩ ⟨-1,-1⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨0,-79⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨-7,-96⟩ ⟨0,0⟩ ⟨160,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-9,128⟩ 5)))
private theorem c_92 : checkTwoVarTree false (-1015808) (212992) (32768) (16384) (344064) (-966656) (16384) (16384) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 .skip (.leaf ⟨-1,1⟩ ⟨104,-16⟩ ⟨-1,-1⟩ 4)) (.splitX2 .skip (.leaf ⟨-1,1⟩ ⟨112,-6⟩ ⟨-1,-1⟩ 3))) (.splitY3 (.leaf ⟨-11,-80⟩ ⟨0,0⟩ ⟨136,0⟩ 7) (.splitX3 (.leaf ⟨-17,-91⟩ ⟨0,0⟩ ⟨130,-14⟩ 3) (.leaf ⟨-23,-85⟩ ⟨0,0⟩ ⟨128,-14⟩ 3))))
private theorem c_93 : checkTwoVarTree false (-1015808) (212992) (32768) (16384) (376832) (-966656) (16384) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitX3 t_92 t_93
private theorem c_94 : checkTwoVarTree false (-1015808) (212992) (32768) (16384) (360448) (-966656) (32768) (16384) t_94 = true := combine_splitX3 (by decide) c_92 c_93
private def t_95 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨96,48⟩ ⟨0,0⟩ 4)) (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨96,42⟩ ⟨0,0⟩ 4))) (.splitX3 (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨108,48⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨104,56⟩ ⟨0,0⟩ 3))))
private theorem c_95 : checkTwoVarTree false (-1032192) (245760) (16384) (16384) (360448) (-966656) (32768) (16384) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨124,0⟩ ⟨-2,-1⟩ 6) (.leaf ⟨-1,1⟩ ⟨110,-4⟩ ⟨-1,-1⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨1,-80⟩ ⟨0,0⟩ ⟨122,6⟩ 3) (.leaf ⟨-11,-78⟩ ⟨0,0⟩ ⟨122,-4⟩ 7)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-9,128⟩ 4)))
private theorem c_96 : checkTwoVarTree false (-999424) (237568) (16384) (8192) (344064) (-966656) (16384) (16384) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := (.splitX2 (.leaf ⟨-1,1⟩ ⟨104,-8⟩ ⟨-1,-1⟩ 5) (.splitY3 .skip (.splitY2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-3,128⟩ 2) (.leaf ⟨-4,-45⟩ ⟨0,0⟩ ⟨63,0⟩ 3)) (.splitX3 (.leaf ⟨-1,1⟩ ⟨96,-14⟩ ⟨-1,-1⟩ 3) (.leaf ⟨-4,-46⟩ ⟨0,0⟩ ⟨64,-1⟩ 3)))))
private theorem c_97 : checkTwoVarTree false (-999424) (237568) (16384) (8192) (376832) (-966656) (16384) (16384) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := .splitX3 t_96 t_97
private theorem c_98 : checkTwoVarTree false (-999424) (237568) (16384) (8192) (360448) (-966656) (32768) (16384) t_98 = true := combine_splitX3 (by decide) c_96 c_97
private def t_99 : TwoVarTree := (.splitX2 (.leaf ⟨-1,1⟩ ⟨120,2⟩ ⟨-1,-1⟩ 4) (.splitY2 (.splitY3 (.leaf ⟨5,-96⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leaf ⟨-1,1⟩ ⟨112,-4⟩ ⟨-1,-1⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨-1,1⟩ ⟨112,-4⟩ ⟨-1,-1⟩ 3) (.splitX2 (.leaf ⟨-1,1⟩ ⟨112,0⟩ ⟨-1,-1⟩ 3) .skip)) (.leaf ⟨-1,1⟩ ⟨116,-22⟩ ⟨-1,-1⟩ 3))))
private theorem c_99 : checkTwoVarTree false (-999424) (253952) (16384) (8192) (344064) (-966656) (16384) (16384) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := (.splitX2 (.leaf ⟨-1,1⟩ ⟨112,-14⟩ ⟨-1,-1⟩ 4) (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨-1,1⟩ ⟨124,8⟩ ⟨-2,-1⟩ 4) (.leaf ⟨-1,1⟩ ⟨104,8⟩ ⟨-1,-1⟩ 4))) (.splitY3 (.splitX3 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨180,-8⟩ 4)) .skip) (.splitX3 (.leaf ⟨-1,1⟩ ⟨110,-14⟩ ⟨-1,-1⟩ 3) (.leaf ⟨-1,1⟩ ⟨122,4⟩ ⟨-2,-1⟩ 4)))))
private theorem c_100 : checkTwoVarTree false (-999424) (253952) (16384) (8192) (376832) (-966656) (16384) (16384) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitX3 t_99 t_100
private theorem c_101 : checkTwoVarTree false (-999424) (253952) (16384) (8192) (360448) (-966656) (32768) (16384) t_101 = true := combine_splitX3 (by decide) c_99 c_100
private def t_102 : TwoVarTree := .splitY2 t_98 t_101
private theorem c_102 : checkTwoVarTree false (-999424) (245760) (16384) (16384) (360448) (-966656) (32768) (16384) t_102 = true := combine_splitY2 (by decide) c_98 c_101
private def t_103 : TwoVarTree := .splitX2 t_95 t_102
private theorem c_103 : checkTwoVarTree false (-1015808) (245760) (32768) (16384) (360448) (-966656) (32768) (16384) t_103 = true := combine_splitX2 (by decide) c_95 c_102
private def t_104 : TwoVarTree := .splitY2 t_94 t_103
private theorem c_104 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (360448) (-966656) (32768) (16384) t_104 = true := combine_splitY2 (by decide) c_94 c_103
private def t_105 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitY2 (.splitX2 (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨-1,16⟩ 4) .skip) (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨-1,16⟩ 4))) (.splitY3 .skip (.splitY2 .skip (.leaf ⟨152,8⟩ ⟨0,-1⟩ ⟨1,168⟩ 5))))
private theorem c_105 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (360448) (-966656) (32768) (16384) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .splitX2 t_104 t_105
private theorem c_106 : checkTwoVarTree false (-983040) (229376) (65536) (32768) (360448) (-966656) (32768) (16384) t_106 = true := combine_splitX2 (by decide) c_104 c_105
private def t_107 : TwoVarTree := .splitY2 t_91 t_106
private theorem c_107 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (360448) (-966656) (32768) (16384) t_107 = true := combine_splitY2 (by decide) c_91 c_106
private def t_108 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨-1,1⟩ ⟨112,-14⟩ ⟨-1,-1⟩ 8) (.splitX2 (.leaf ⟨-1,1⟩ ⟨112,-2⟩ ⟨-1,-1⟩ 2) (.splitY2 (.leaf ⟨-1,1⟩ ⟨116,22⟩ ⟨-2,0⟩ 5) (.leaf ⟨-1,1⟩ ⟨122,8⟩ ⟨-2,0⟩ 4)))) (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨108,48⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨120,8⟩ ⟨-1,-1⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,48⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨108,10⟩ ⟨-1,-1⟩ 3))))
private theorem c_108 : checkTwoVarTree false (-1032192) (147456) (16384) (16384) (360448) (-933888) (32768) (16384) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨-6,-45⟩ ⟨0,0⟩ ⟨58,-6⟩ 3) (.leaf ⟨58,-1⟩ ⟨0,0⟩ ⟨-4,64⟩ 3)) (.splitY3 (.leaf ⟨100,-8⟩ ⟨0,0⟩ ⟨-3,136⟩ 5) (.leaf ⟨11,-110⟩ ⟨0,0⟩ ⟨128,16⟩ 3)))
private theorem c_109 : checkTwoVarTree false (-999424) (147456) (16384) (16384) (360448) (-933888) (32768) (16384) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitX2 t_108 t_109
private theorem c_110 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (360448) (-933888) (32768) (16384) t_110 = true := combine_splitX2 (by decide) c_108 c_109
private def t_111 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨104,26⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨110,22⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨108,-20⟩ ⟨-1,-1⟩ 3))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨112,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,26⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨96,38⟩ ⟨0,0⟩ 3))))
private theorem c_111 : checkTwoVarTree false (-1032192) (180224) (16384) (16384) (360448) (-933888) (32768) (16384) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := (.splitX2 (.leaf ⟨-1,1⟩ ⟨104,-20⟩ ⟨-1,-1⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨-1,16⟩ 3) (.leaf ⟨-1,1⟩ ⟨120,-34⟩ ⟨-2,0⟩ 3)) (.splitY3 (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨-1,16⟩ 3) (.leaf ⟨-1,1⟩ ⟨96,-24⟩ ⟨-1,-1⟩ 3))))
private theorem c_112 : checkTwoVarTree false (-999424) (172032) (16384) (8192) (344064) (-933888) (16384) (16384) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨-3,-39⟩ ⟨0,0⟩ ⟨52,2⟩ 4) (.leaf ⟨-1,1⟩ ⟨94,-28⟩ ⟨-1,-1⟩ 2)) (.splitY3 (.leaf ⟨-10,-89⟩ ⟨0,0⟩ ⟨128,0⟩ 7) (.leaf ⟨-1,1⟩ ⟨104,-16⟩ ⟨-1,-1⟩ 2))) (.splitY3 (.leaf ⟨112,8⟩ ⟨0,0⟩ ⟨-15,144⟩ 4) (.leaf ⟨56,-7⟩ ⟨0,0⟩ ⟨2,64⟩ 3)))
private theorem c_113 : checkTwoVarTree false (-999424) (172032) (16384) (8192) (376832) (-933888) (16384) (16384) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := .splitX3 t_112 t_113
private theorem c_114 : checkTwoVarTree false (-999424) (172032) (16384) (8192) (360448) (-933888) (32768) (16384) t_114 = true := combine_splitX3 (by decide) c_112 c_113
private def t_115 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨104,-24⟩ ⟨-1,-1⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨-1,16⟩ 3) (.leaf ⟨-1,1⟩ ⟨96,-26⟩ ⟨-1,-1⟩ 3)) (.splitY3 (.leaf ⟨-1,1⟩ ⟨116,-20⟩ ⟨-2,0⟩ 8) (.leaf ⟨-1,1⟩ ⟨96,-28⟩ ⟨-1,-1⟩ 2)))) (.splitX2 (.leaf ⟨-1,1⟩ ⟨92,-26⟩ ⟨-1,-1⟩ 4) (.splitY3 (.leaf ⟨-19,-105⟩ ⟨0,0⟩ ⟨136,-8⟩ 4) (.leaf ⟨116,-18⟩ ⟨0,0⟩ ⟨19,128⟩ 3))))
private theorem c_115 : checkTwoVarTree false (-999424) (188416) (16384) (8192) (360448) (-933888) (32768) (16384) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := .splitY2 t_114 t_115
private theorem c_116 : checkTwoVarTree false (-999424) (180224) (16384) (16384) (360448) (-933888) (32768) (16384) t_116 = true := combine_splitY2 (by decide) c_114 c_115
private def t_117 : TwoVarTree := .splitX2 t_111 t_116
private theorem c_117 : checkTwoVarTree false (-1015808) (180224) (32768) (16384) (360448) (-933888) (32768) (16384) t_117 = true := combine_splitX2 (by decide) c_111 c_116
private def t_118 : TwoVarTree := .splitY2 t_110 t_117
private theorem c_118 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (360448) (-933888) (32768) (16384) t_118 = true := combine_splitY2 (by decide) c_110 c_117
private def t_119 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-7,128⟩ 3) (.leaf ⟨5,-124⟩ ⟨0,0⟩ ⟨128,16⟩ 3)) (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨-4,-101⟩ ⟨0,0⟩ ⟨128,4⟩ 5) .skip)) (.leaf ⟨112,-22⟩ ⟨0,0⟩ ⟨9,128⟩ 5)))
private theorem c_119 : checkTwoVarTree false (-950272) (163840) (32768) (32768) (360448) (-933888) (32768) (16384) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := .splitX2 t_118 t_119
private theorem c_120 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (360448) (-933888) (32768) (16384) t_120 = true := combine_splitX2 (by decide) c_118 c_119
private def t_121 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨108,34⟩ ⟨0,0⟩ 5)) (.leaf ⟨-1,0⟩ ⟨112,-4⟩ ⟨0,0⟩ 6))
private theorem c_121 : checkTwoVarTree false (-1032192) (212992) (16384) (16384) (360448) (-933888) (32768) (16384) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,24⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,1⟩ ⟨120,-16⟩ ⟨-2,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨124,-16⟩ ⟨-2,0⟩ 3))) (.splitX2 (.leaf ⟨-1,1⟩ ⟨96,-24⟩ ⟨-1,-1⟩ 3) (.splitY3 (.leaf ⟨29,-2⟩ ⟨0,0⟩ ⟨1,36⟩ 4) (.leaf ⟨-1,1⟩ ⟨124,-16⟩ ⟨-2,0⟩ 4))))
private theorem c_122 : checkTwoVarTree false (-999424) (204800) (16384) (8192) (360448) (-933888) (32768) (16384) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨100,40⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨104,-8⟩ ⟨-1,-1⟩ 3)) (.splitX2 (.leaf ⟨-1,1⟩ ⟨108,-12⟩ ⟨-1,-1⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨-1,1⟩ ⟨116,8⟩ ⟨-2,0⟩ 8) (.leaf ⟨-1,1⟩ ⟨102,-8⟩ ⟨-1,-1⟩ 2)) (.leaf ⟨-1,1⟩ ⟨122,-6⟩ ⟨-2,0⟩ 5))))
private theorem c_123 : checkTwoVarTree false (-999424) (221184) (16384) (8192) (360448) (-933888) (32768) (16384) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := .splitY2 t_122 t_123
private theorem c_124 : checkTwoVarTree false (-999424) (212992) (16384) (16384) (360448) (-933888) (32768) (16384) t_124 = true := combine_splitY2 (by decide) c_122 c_123
private def t_125 : TwoVarTree := .splitX2 t_121 t_124
private theorem c_125 : checkTwoVarTree false (-1015808) (212992) (32768) (16384) (360448) (-933888) (32768) (16384) t_125 = true := combine_splitX2 (by decide) c_121 c_124
private def t_126 : TwoVarTree := (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_126 : checkTwoVarTree false (-1032192) (245760) (16384) (16384) (360448) (-933888) (32768) (16384) t_126 = true := by decide +kernel
private def t_127 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨110,44⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨112,-14⟩ ⟨-1,-1⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,52⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨104,-4⟩ ⟨-1,-1⟩ 4))) (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨108,34⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,42⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨96,40⟩ ⟨0,0⟩ 5))))
private theorem c_127 : checkTwoVarTree false (-999424) (245760) (16384) (16384) (360448) (-933888) (32768) (16384) t_127 = true := by decide +kernel
private def t_128 : TwoVarTree := .splitX2 t_126 t_127
private theorem c_128 : checkTwoVarTree false (-1015808) (245760) (32768) (16384) (360448) (-933888) (32768) (16384) t_128 = true := combine_splitX2 (by decide) c_126 c_127
private def t_129 : TwoVarTree := .splitY2 t_125 t_128
private theorem c_129 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (360448) (-933888) (32768) (16384) t_129 = true := combine_splitY2 (by decide) c_125 c_128
private def t_130 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨-1,16⟩ 3) (.leaf ⟨116,0⟩ ⟨0,0⟩ ⟨-7,108⟩ 3)) (.splitY3 (.leaf ⟨-12,-127⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨62,-7⟩ ⟨0,0⟩ ⟨2,64⟩ 4)))
private theorem c_130 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (360448) (-933888) (32768) (16384) t_130 = true := by decide +kernel
private def t_131 : TwoVarTree := .splitX2 t_129 t_130
private theorem c_131 : checkTwoVarTree false (-983040) (229376) (65536) (32768) (360448) (-933888) (32768) (16384) t_131 = true := combine_splitX2 (by decide) c_129 c_130
private def t_132 : TwoVarTree := .splitY2 t_120 t_131
private theorem c_132 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (360448) (-933888) (32768) (16384) t_132 = true := combine_splitY2 (by decide) c_120 c_131
private def t_133 : TwoVarTree := .splitY3 t_107 t_132
private theorem c_133 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (360448) (-950272) (32768) (32768) t_133 = true := combine_splitY3 (by decide) c_107 c_132
private def t_134 : TwoVarTree := .splitX3 t_70 t_133
private theorem c_134 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (327680) (-950272) (65536) (32768) t_134 = true := combine_splitX3 (by decide) c_70 c_133
private def t_135 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 .skip (.splitX3 (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-7,47⟩ 4)) .skip)) .skip)) .skip)
private theorem c_135 : checkTwoVarTree false (-851968) (196608) (65536) (65536) (327680) (-950272) (65536) (32768) t_135 = true := by decide +kernel
private def t_136 : TwoVarTree := .splitX2 t_134 t_135
private theorem c_136 : checkTwoVarTree false (-917504) (196608) (131072) (65536) (327680) (-950272) (65536) (32768) t_136 = true := combine_splitX2 (by decide) c_134 c_135

def s2_tree_19 : TwoVarTree := t_136
theorem s2_cert_19 : checkTwoVarTree false (-917504) (196608) (131072) (65536) (327680) (-950272) (65536) (32768) s2_tree_19 = true := c_136

end DualSmale
