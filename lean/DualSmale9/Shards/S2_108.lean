import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree false (294912) (933888) (32768) (16384) (-1032192) (-114688) (16384) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨182,48⟩ ⟨1,1⟩ 3)) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨186,56⟩ ⟨1,1⟩ 3))))
private theorem c_1 : checkTwoVarTree false (278528) (966656) (16384) (16384) (-1032192) (-114688) (16384) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨170,32⟩ ⟨1,1⟩ 4)))
private theorem c_2 : checkTwoVarTree false (311296) (958464) (16384) (8192) (-1032192) (-114688) (16384) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨170,48⟩ ⟨1,1⟩ 4) (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨70,-4⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨66,0⟩ ⟨1,0⟩ 4)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨68,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨66,0⟩ ⟨1,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨68,0⟩ ⟨1,0⟩ 4)))) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨72,0⟩ ⟨1,0⟩ 4)))) (.leaf ⟨0,0⟩ ⟨188,48⟩ ⟨1,1⟩ 4))
private theorem c_3 : checkTwoVarTree false (311296) (974848) (16384) (8192) (-1032192) (-114688) (16384) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY2 t_2 t_3
private theorem c_4 : checkTwoVarTree false (311296) (966656) (16384) (16384) (-1032192) (-114688) (16384) (16384) t_4 = true := combine_splitY2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitX2 t_1 t_4
private theorem c_5 : checkTwoVarTree false (294912) (966656) (32768) (16384) (-1032192) (-114688) (16384) (16384) t_5 = true := combine_splitX2 (by decide) c_1 c_4
private def t_6 : TwoVarTree := .splitY2 t_0 t_5
private theorem c_6 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-1032192) (-114688) (16384) (16384) t_6 = true := combine_splitY2 (by decide) c_0 c_5
private def t_7 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨11,61⟩ ⟨64,0⟩ ⟨0,0⟩ 6) (.leaf ⟨0,0⟩ ⟨182,32⟩ ⟨1,1⟩ 5))) (.splitY2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨174,32⟩ ⟨1,1⟩ 5) (.leaf ⟨0,0⟩ ⟨180,40⟩ ⟨1,1⟩ 4)))))
private theorem c_7 : checkTwoVarTree false (278528) (933888) (16384) (16384) (-999424) (-114688) (16384) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨5,126⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨168,16⟩ ⟨1,1⟩ 8) (.leaf ⟨0,0⟩ ⟨160,32⟩ ⟨1,1⟩ 5)) (.leaf ⟨0,0⟩ ⟨178,32⟩ ⟨1,1⟩ 4)) (.splitY2 (.leaf ⟨1,128⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,88⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_8 : checkTwoVarTree false (311296) (933888) (16384) (16384) (-999424) (-114688) (16384) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX2 t_7 t_8
private theorem c_9 : checkTwoVarTree false (294912) (933888) (32768) (16384) (-999424) (-114688) (16384) (16384) t_9 = true := combine_splitX2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨178,48⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨190,56⟩ ⟨1,1⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨194,48⟩ ⟨1,1⟩ 4) (.leaf ⟨25,87⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.splitX2 (.splitY2 (.leaf ⟨17,94⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨124,-22⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨106,-14⟩ ⟨1,0⟩ 5)))
private theorem c_10 : checkTwoVarTree false (278528) (966656) (16384) (16384) (-999424) (-114688) (16384) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY2 (.leaf ⟨0,0⟩ ⟨184,48⟩ ⟨1,1⟩ 4) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨16,43⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-2,5⟩ ⟨72,-4⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨72,-4⟩ ⟨1,0⟩ 4))) (.leaf ⟨0,0⟩ ⟨74,0⟩ ⟨1,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨68,0⟩ ⟨1,0⟩ 7) (.leaf ⟨0,0⟩ ⟨70,0⟩ ⟨1,0⟩ 7)) (.leaf ⟨0,0⟩ ⟨100,-8⟩ ⟨1,0⟩ 3))))
private theorem c_11 : checkTwoVarTree false (303104) (958464) (8192) (8192) (-999424) (-114688) (16384) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.leaf ⟨0,0⟩ ⟨190,56⟩ ⟨1,1⟩ 4)
private theorem c_12 : checkTwoVarTree false (319488) (958464) (8192) (8192) (-999424) (-114688) (16384) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX2 t_11 t_12
private theorem c_13 : checkTwoVarTree false (311296) (958464) (16384) (8192) (-999424) (-114688) (16384) (16384) t_13 = true := combine_splitX2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨23,59⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨-2,12⟩ ⟨112,0⟩ ⟨1,0⟩ 3)) (.splitY2 (.leaf ⟨-4,65⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-5,12⟩ ⟨108,0⟩ ⟨1,0⟩ 6)))
private theorem c_14 : checkTwoVarTree false (311296) (974848) (16384) (8192) (-999424) (-114688) (16384) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitY2 t_13 t_14
private theorem c_15 : checkTwoVarTree false (311296) (966656) (16384) (16384) (-999424) (-114688) (16384) (16384) t_15 = true := combine_splitY2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitX2 t_10 t_15
private theorem c_16 : checkTwoVarTree false (294912) (966656) (32768) (16384) (-999424) (-114688) (16384) (16384) t_16 = true := combine_splitX2 (by decide) c_10 c_15
private def t_17 : TwoVarTree := .splitY2 t_9 t_16
private theorem c_17 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-999424) (-114688) (16384) (16384) t_17 = true := combine_splitY2 (by decide) c_9 c_16
private def t_18 : TwoVarTree := .splitX3 t_6 t_17
private theorem c_18 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-1015808) (-114688) (32768) (16384) t_18 = true := combine_splitX3 (by decide) c_6 c_17
private def t_19 : TwoVarTree := .skip
private theorem c_19 : checkTwoVarTree false (294912) (933888) (32768) (16384) (-1032192) (-81920) (16384) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY2 .skip (.splitX2 (.leaf ⟨-2,8⟩ ⟨194,56⟩ ⟨1,1⟩ 6) (.splitY2 (.splitY3 .skip (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨80,-2⟩ ⟨1,0⟩ 4))) (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨78,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨102,-16⟩ ⟨1,0⟩ 4)))))
private theorem c_20 : checkTwoVarTree false (278528) (966656) (16384) (16384) (-1032192) (-81920) (16384) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨182,40⟩ ⟨1,1⟩ 4))) (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨72,0⟩ ⟨1,0⟩ 7)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨88,-6⟩ ⟨1,0⟩ 3))) (.leaf ⟨0,0⟩ ⟨96,-16⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨106,-28⟩ ⟨1,0⟩ 5)))
private theorem c_21 : checkTwoVarTree false (311296) (966656) (16384) (16384) (-1032192) (-81920) (16384) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX2 t_20 t_21
private theorem c_22 : checkTwoVarTree false (294912) (966656) (32768) (16384) (-1032192) (-81920) (16384) (16384) t_22 = true := combine_splitX2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitY2 t_19 t_22
private theorem c_23 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-1032192) (-81920) (16384) (16384) t_23 = true := combine_splitY2 (by decide) c_19 c_22
private def t_24 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨174,48⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨80,-12⟩ ⟨1,0⟩ 6))) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨41,121⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨41,121⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨88,-12⟩ ⟨1,0⟩ 3)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨96,-12⟩ ⟨1,0⟩ 3))))))
private theorem c_24 : checkTwoVarTree false (278528) (933888) (16384) (16384) (-999424) (-81920) (16384) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY2 (.splitX2 .skip (.leaf ⟨5,127⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨182,32⟩ ⟨1,1⟩ 5) (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨98,-18⟩ ⟨1,0⟩ 3)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨1,0⟩ 4)))) (.leaf ⟨120,-6⟩ ⟨-13,-157⟩ ⟨0,0⟩ 4)))
private theorem c_25 : checkTwoVarTree false (311296) (933888) (16384) (16384) (-999424) (-81920) (16384) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX2 t_24 t_25
private theorem c_26 : checkTwoVarTree false (294912) (933888) (32768) (16384) (-999424) (-81920) (16384) (16384) t_26 = true := combine_splitX2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨1,7⟩ ⟨128,-50⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨78,0⟩ ⟨1,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨104,-20⟩ ⟨1,0⟩ 7)) (.splitX2 (.leaf ⟨0,0⟩ ⟨114,0⟩ ⟨1,0⟩ 4) (.leaf ⟨-1,10⟩ ⟨150,-16⟩ ⟨1,0⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨7,36⟩ ⟨212,0⟩ ⟨0,1⟩ 3) (.leaf ⟨-5,96⟩ ⟨128,0⟩ ⟨0,0⟩ 7)) (.leaf ⟨-1,11⟩ ⟨158,-18⟩ ⟨1,0⟩ 4)))
private theorem c_27 : checkTwoVarTree false (294912) (966656) (32768) (16384) (-999424) (-81920) (16384) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitY2 t_26 t_27
private theorem c_28 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-999424) (-81920) (16384) (16384) t_28 = true := combine_splitY2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitX3 t_23 t_28
private theorem c_29 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-1015808) (-81920) (32768) (16384) t_29 = true := combine_splitX3 (by decide) c_23 c_28
private def t_30 : TwoVarTree := .splitY3 t_18 t_29
private theorem c_30 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-1015808) (-98304) (32768) (32768) t_30 = true := combine_splitY3 (by decide) c_18 c_29
private def t_31 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨29,123⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨41,-104⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨-7,-49⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨128,0⟩ ⟨41,-106⟩ ⟨0,0⟩ 6) (.leaf ⟨20,61⟩ ⟨64,0⟩ ⟨0,0⟩ 2))) (.leaf ⟨36,123⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨-5,128⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_31 : checkTwoVarTree false (294912) (933888) (32768) (16384) (-950272) (-98304) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨27,97⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4)) (.splitY2 (.leaf ⟨0,11⟩ ⟨158,-16⟩ ⟨1,0⟩ 8) (.leaf ⟨0,0⟩ ⟨172,0⟩ ⟨1,0⟩ 4)))
private theorem c_32 : checkTwoVarTree false (294912) (966656) (32768) (16384) (-950272) (-98304) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY2 t_31 t_32
private theorem c_33 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-950272) (-98304) (32768) (32768) t_33 = true := combine_splitY2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitX3 t_30 t_33
private theorem c_34 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-983040) (-98304) (65536) (32768) t_34 = true := combine_splitX3 (by decide) c_30 c_33
private def t_35 : TwoVarTree := .skip
private theorem c_35 : checkTwoVarTree false (294912) (933888) (32768) (16384) (-1032192) (-49152) (16384) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨-1,4⟩ ⟨112,-8⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨74,0⟩ ⟨1,0⟩ 5))) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨98,-16⟩ ⟨1,0⟩ 3)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨1,0⟩ 3))) (.leaf ⟨0,0⟩ ⟨96,-16⟩ ⟨1,0⟩ 4))))
private theorem c_36 : checkTwoVarTree false (278528) (933888) (16384) (16384) (-999424) (-49152) (16384) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨176,32⟩ ⟨1,1⟩ 5) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,0⟩ 5)))) (.leaf ⟨5,128⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨78,0⟩ ⟨1,0⟩ 5)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨96,-8⟩ ⟨1,0⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨100,-22⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨1,0⟩ 5))) (.leaf ⟨1,90⟩ ⟨124,-4⟩ ⟨0,0⟩ 3)))
private theorem c_37 : checkTwoVarTree false (311296) (933888) (16384) (16384) (-999424) (-49152) (16384) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX2 t_36 t_37
private theorem c_38 : checkTwoVarTree false (294912) (933888) (32768) (16384) (-999424) (-49152) (16384) (16384) t_38 = true := combine_splitX2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitX3 t_35 t_38
private theorem c_39 : checkTwoVarTree false (294912) (933888) (32768) (16384) (-1015808) (-49152) (32768) (16384) t_39 = true := combine_splitX3 (by decide) c_35 c_38
private def t_40 : TwoVarTree := .skip
private theorem c_40 : checkTwoVarTree false (294912) (933888) (32768) (16384) (-1032192) (-16384) (16384) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,8⟩ ⟨112,-4⟩ ⟨1,0⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,0⟩ 6) (.leaf ⟨0,0⟩ ⟨86,0⟩ ⟨1,0⟩ 4))))
private theorem c_41 : checkTwoVarTree false (278528) (933888) (16384) (16384) (-999424) (-16384) (16384) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨82,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨104,-32⟩ ⟨1,0⟩ 4))) (.leaf ⟨1,32⟩ ⟨32,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨116,-22⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨120,-30⟩ ⟨1,0⟩ 4)))
private theorem c_42 : checkTwoVarTree false (311296) (933888) (16384) (16384) (-999424) (-16384) (16384) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX2 t_41 t_42
private theorem c_43 : checkTwoVarTree false (294912) (933888) (32768) (16384) (-999424) (-16384) (16384) (16384) t_43 = true := combine_splitX2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .splitX3 t_40 t_43
private theorem c_44 : checkTwoVarTree false (294912) (933888) (32768) (16384) (-1015808) (-16384) (32768) (16384) t_44 = true := combine_splitX3 (by decide) c_40 c_43
private def t_45 : TwoVarTree := .splitY3 t_39 t_44
private theorem c_45 : checkTwoVarTree false (294912) (933888) (32768) (16384) (-1015808) (-32768) (32768) (32768) t_45 = true := combine_splitY3 (by decide) c_39 c_44
private def t_46 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨19,61⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨146,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨39,122⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨7,23⟩ ⟨32,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨0,27⟩ ⟨32,-1⟩ ⟨0,0⟩ 3) (.leaf ⟨-3,50⟩ ⟨64,0⟩ ⟨0,0⟩ 4)))
private theorem c_46 : checkTwoVarTree false (294912) (933888) (32768) (16384) (-950272) (-32768) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX3 t_45 t_46
private theorem c_47 : checkTwoVarTree false (294912) (933888) (32768) (16384) (-983040) (-32768) (65536) (32768) t_47 = true := combine_splitX3 (by decide) c_45 c_46
private def t_48 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨18,91⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-3,12⟩ ⟨116,0⟩ ⟨1,0⟩ 5))) (.splitX3 .skip (.leaf ⟨1,44⟩ ⟨192,4⟩ ⟨0,1⟩ 3)))
private theorem c_48 : checkTwoVarTree false (278528) (958464) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨106,-4⟩ ⟨1,0⟩ 5)) (.splitY2 (.leaf ⟨0,2⟩ ⟨102,-16⟩ ⟨1,0⟩ 4) (.leaf ⟨0,4⟩ ⟨136,-38⟩ ⟨1,0⟩ 3))) (.leaf ⟨0,0⟩ ⟨132,0⟩ ⟨1,0⟩ 5)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,12⟩ ⟨144,-26⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,4⟩ ⟨134,-26⟩ ⟨1,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨1,0⟩ 4)))
private theorem c_49 : checkTwoVarTree false (278528) (974848) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY2 t_48 t_49
private theorem c_50 : checkTwoVarTree false (278528) (966656) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_50 = true := combine_splitY2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨104,-32⟩ ⟨1,0⟩ 4))) (.splitX2 (.leaf ⟨-2,17⟩ ⟨136,-8⟩ ⟨1,0⟩ 4) (.leaf ⟨-1,4⟩ ⟨104,0⟩ ⟨1,0⟩ 4))) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨192,64⟩ ⟨1,1⟩ 3))) (.leaf ⟨-1,12⟩ ⟨160,-16⟩ ⟨1,0⟩ 5)))
private theorem c_51 : checkTwoVarTree false (311296) (958464) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,0⟩ 6) (.leaf ⟨0,0⟩ ⟨96,-6⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,0⟩ 8)) (.leaf ⟨0,0⟩ ⟨132,0⟩ ⟨1,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨-3,12⟩ ⟨128,-4⟩ ⟨1,0⟩ 6) (.leaf ⟨1,8⟩ ⟨148,-32⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨184,-16⟩ ⟨1,0⟩ 3)))
private theorem c_52 : checkTwoVarTree false (311296) (974848) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitY2 t_51 t_52
private theorem c_53 : checkTwoVarTree false (311296) (966656) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_53 = true := combine_splitY2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitX2 t_50 t_53
private theorem c_54 : checkTwoVarTree false (294912) (966656) (32768) (16384) (-1015808) (-32768) (32768) (32768) t_54 = true := combine_splitX2 (by decide) c_50 c_53
private def t_55 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4))
private theorem c_55 : checkTwoVarTree false (294912) (966656) (32768) (16384) (-950272) (-32768) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitX3 t_54 t_55
private theorem c_56 : checkTwoVarTree false (294912) (966656) (32768) (16384) (-983040) (-32768) (65536) (32768) t_56 = true := combine_splitX3 (by decide) c_54 c_55
private def t_57 : TwoVarTree := .splitY2 t_47 t_56
private theorem c_57 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-983040) (-32768) (65536) (32768) t_57 = true := combine_splitY2 (by decide) c_47 c_56
private def t_58 : TwoVarTree := .splitY3 t_34 t_57
private theorem c_58 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-983040) (-65536) (65536) (65536) t_58 = true := combine_splitY3 (by decide) c_34 c_57
private def t_59 : TwoVarTree := (.splitY3 (.splitX2 .skip (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨-25,88⟩ ⟨128,16⟩ ⟨0,0⟩ 4))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,4⟩ ⟨188,32⟩ ⟨1,1⟩ 4)) (.leaf ⟨-15,89⟩ ⟨128,8⟩ ⟨0,0⟩ 3)))))) (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨0,4⟩ ⟨188,40⟩ ⟨1,1⟩ 4))) (.splitY2 (.splitX3 .skip (.leaf ⟨0,2⟩ ⟨162,32⟩ ⟨1,1⟩ 4)) (.leaf ⟨0,2⟩ ⟨166,32⟩ ⟨1,1⟩ 4))))))
private theorem c_59 : checkTwoVarTree false (360448) (933888) (32768) (16384) (-1032192) (-114688) (16384) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨-7,-128⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨-3,-128⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨16,0⟩ ⟨-1,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨28,2⟩ ⟨-1,-38⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨55,1⟩ ⟨0,-64⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,103⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨98,-8⟩ ⟨-19,-138⟩ ⟨0,0⟩ 4)))
private theorem c_60 : checkTwoVarTree false (360448) (933888) (32768) (16384) (-999424) (-114688) (16384) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitX3 t_59 t_60
private theorem c_61 : checkTwoVarTree false (360448) (933888) (32768) (16384) (-1015808) (-114688) (32768) (16384) t_61 = true := combine_splitX3 (by decide) c_59 c_60
private def t_62 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨190,48⟩ ⟨1,1⟩ 3)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨192,56⟩ ⟨1,1⟩ 3)))) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨180,32⟩ ⟨1,1⟩ 3)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨184,40⟩ ⟨1,1⟩ 3))) (.leaf ⟨0,0⟩ ⟨188,32⟩ ⟨1,1⟩ 4)))))
private theorem c_62 : checkTwoVarTree false (360448) (933888) (32768) (16384) (-1032192) (-81920) (16384) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨-7,-128⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,112⟩ ⟨132,-14⟩ ⟨0,0⟩ 4)) (.leaf ⟨64,0⟩ ⟨-3,-64⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨64,0⟩ ⟨1,-64⟩ ⟨0,0⟩ 5) (.leaf ⟨96,0⟩ ⟨-5,-144⟩ ⟨0,0⟩ 3)))
private theorem c_63 : checkTwoVarTree false (360448) (933888) (32768) (16384) (-999424) (-81920) (16384) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitX3 t_62 t_63
private theorem c_64 : checkTwoVarTree false (360448) (933888) (32768) (16384) (-1015808) (-81920) (32768) (16384) t_64 = true := combine_splitX3 (by decide) c_62 c_63
private def t_65 : TwoVarTree := .splitY3 t_61 t_64
private theorem c_65 : checkTwoVarTree false (360448) (933888) (32768) (16384) (-1015808) (-98304) (32768) (32768) t_65 = true := combine_splitY3 (by decide) c_61 c_64
private def t_66 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨178,32⟩ ⟨1,1⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨168,32⟩ ⟨1,1⟩ 7) (.leaf ⟨0,0⟩ ⟨178,32⟩ ⟨1,1⟩ 4)) (.leaf ⟨0,0⟩ ⟨170,48⟩ ⟨1,1⟩ 4))) (.leaf ⟨4,85⟩ ⟨140,-8⟩ ⟨0,0⟩ 4))
private theorem c_66 : checkTwoVarTree false (344064) (958464) (16384) (8192) (-1015808) (-114688) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨176,32⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨178,48⟩ ⟨1,1⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨170,48⟩ ⟨1,1⟩ 6) (.leaf ⟨0,0⟩ ⟨180,56⟩ ⟨1,1⟩ 3))) (.leaf ⟨2,37⟩ ⟨66,-2⟩ ⟨0,0⟩ 4))
private theorem c_67 : checkTwoVarTree false (344064) (958464) (16384) (8192) (-1015808) (-81920) (32768) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY3 t_66 t_67
private theorem c_68 : checkTwoVarTree false (344064) (958464) (16384) (8192) (-1015808) (-98304) (32768) (32768) t_68 = true := combine_splitY3 (by decide) c_66 c_67
private def t_69 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨180,56⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨196,56⟩ ⟨1,1⟩ 3)) (.leaf ⟨1,4⟩ ⟨140,-32⟩ ⟨1,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨0,16⟩ ⟨31,-2⟩ ⟨0,0⟩ 7) (.leaf ⟨5,50⟩ ⟨104,-16⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨116,0⟩ ⟨1,0⟩ 5)))
private theorem c_69 : checkTwoVarTree false (344064) (974848) (16384) (8192) (-1015808) (-98304) (32768) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitY2 t_68 t_69
private theorem c_70 : checkTwoVarTree false (344064) (966656) (16384) (16384) (-1015808) (-98304) (32768) (32768) t_70 = true := combine_splitY2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨192,32⟩ ⟨1,1⟩ 7) (.leaf ⟨0,0⟩ ⟨190,48⟩ ⟨1,1⟩ 4)) (.leaf ⟨-2,77⟩ ⟨128,-16⟩ ⟨0,0⟩ 4)) (.leaf ⟨24,7⟩ ⟨5,-44⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨180,56⟩ ⟨1,1⟩ 6) (.leaf ⟨0,0⟩ ⟨190,64⟩ ⟨1,1⟩ 3)) (.leaf ⟨0,0⟩ ⟨208,56⟩ ⟨1,1⟩ 5)) (.leaf ⟨-4,34⟩ ⟨64,3⟩ ⟨0,0⟩ 3)))
private theorem c_71 : checkTwoVarTree false (376832) (958464) (16384) (8192) (-1015808) (-98304) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨188,64⟩ ⟨1,1⟩ 3) (.leaf ⟨-1,8⟩ ⟨120,-18⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨208,76⟩ ⟨1,1⟩ 3)) (.leaf ⟨1,3⟩ ⟨168,-48⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨-1,8⟩ ⟨122,-12⟩ ⟨1,0⟩ 7) (.leaf ⟨0,0⟩ ⟨128,-30⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨138,0⟩ ⟨1,0⟩ 4)))
private theorem c_72 : checkTwoVarTree false (376832) (974848) (16384) (8192) (-1015808) (-98304) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitY2 t_71 t_72
private theorem c_73 : checkTwoVarTree false (376832) (966656) (16384) (16384) (-1015808) (-98304) (32768) (32768) t_73 = true := combine_splitY2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitX2 t_70 t_73
private theorem c_74 : checkTwoVarTree false (360448) (966656) (32768) (16384) (-1015808) (-98304) (32768) (32768) t_74 = true := combine_splitX2 (by decide) c_70 c_73
private def t_75 : TwoVarTree := .splitY2 t_65 t_74
private theorem c_75 : checkTwoVarTree false (360448) (950272) (32768) (32768) (-1015808) (-98304) (32768) (32768) t_75 = true := combine_splitY2 (by decide) c_65 c_74
private def t_76 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨7,102⟩ ⟨132,-20⟩ ⟨0,0⟩ 6) (.leaf ⟨26,3⟩ ⟨4,-37⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨3,73⟩ ⟨136,-14⟩ ⟨0,0⟩ 3) (.leaf ⟨7,62⟩ ⟨142,0⟩ ⟨0,0⟩ 3)))
private theorem c_76 : checkTwoVarTree false (360448) (950272) (32768) (32768) (-950272) (-98304) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitX3 t_75 t_76
private theorem c_77 : checkTwoVarTree false (360448) (950272) (32768) (32768) (-983040) (-98304) (65536) (32768) t_77 = true := combine_splitX3 (by decide) c_75 c_76
private def t_78 : TwoVarTree := (.splitX2 (.splitY3 .skip (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨180,56⟩ ⟨1,1⟩ 5))))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨184,48⟩ ⟨1,1⟩ 7) (.leaf ⟨0,0⟩ ⟨184,56⟩ ⟨1,1⟩ 6))) (.splitY2 (.leaf ⟨0,4⟩ ⟨186,32⟩ ⟨1,1⟩ 7) (.splitY3 (.leaf ⟨0,4⟩ ⟨186,48⟩ ⟨1,1⟩ 3) (.splitX3 .skip (.leaf ⟨-2,31⟩ ⟨52,-4⟩ ⟨0,0⟩ 2)))))))
private theorem c_78 : checkTwoVarTree false (360448) (933888) (32768) (16384) (-1032192) (-49152) (16384) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨3,35⟩ ⟨192,8⟩ ⟨0,1⟩ 3) (.leaf ⟨0,0⟩ ⟨190,56⟩ ⟨1,1⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,0⟩ 6) (.leaf ⟨1,4⟩ ⟨136,-32⟩ ⟨1,0⟩ 3)))
private theorem c_79 : checkTwoVarTree false (344064) (966656) (16384) (16384) (-1032192) (-49152) (16384) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,64⟩ ⟨1,1⟩ 5) (.splitY2 (.leaf ⟨-5,61⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.leaf ⟨-3,32⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨-4,12⟩ ⟨128,0⟩ ⟨1,0⟩ 4) (.leaf ⟨1,6⟩ ⟨154,-24⟩ ⟨1,0⟩ 3)))
private theorem c_80 : checkTwoVarTree false (376832) (966656) (16384) (16384) (-1032192) (-49152) (16384) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitX2 t_79 t_80
private theorem c_81 : checkTwoVarTree false (360448) (966656) (32768) (16384) (-1032192) (-49152) (16384) (16384) t_81 = true := combine_splitX2 (by decide) c_79 c_80
private def t_82 : TwoVarTree := .splitY2 t_78 t_81
private theorem c_82 : checkTwoVarTree false (360448) (950272) (32768) (32768) (-1032192) (-49152) (16384) (16384) t_82 = true := combine_splitY2 (by decide) c_78 c_81
private def t_83 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨64,0⟩ ⟨-3,-64⟩ ⟨0,0⟩ 3) (.leaf ⟨9,49⟩ ⟨200,-4⟩ ⟨0,1⟩ 3)) (.leaf ⟨96,-2⟩ ⟨-13,-144⟩ ⟨0,0⟩ 5)) (.splitY2 (.leaf ⟨114,-8⟩ ⟨-13,-152⟩ ⟨0,0⟩ 6) (.leaf ⟨-11,81⟩ ⟨132,4⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨3,69⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨-5,59⟩ ⟨130,0⟩ ⟨0,0⟩ 3)))
private theorem c_83 : checkTwoVarTree false (360448) (950272) (32768) (32768) (-999424) (-49152) (16384) (16384) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitX3 t_82 t_83
private theorem c_84 : checkTwoVarTree false (360448) (950272) (32768) (32768) (-1015808) (-49152) (32768) (16384) t_84 = true := combine_splitX3 (by decide) c_82 c_83
private def t_85 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-1,30⟩ ⟨204,54⟩ ⟨0,1⟩ 2))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨8,35⟩ ⟨192,10⟩ ⟨0,1⟩ 2)))))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨70,0⟩ ⟨1,0⟩ 5)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨78,0⟩ ⟨1,0⟩ 4)))) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨-5,76⟩ ⟨120,-6⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨102,-20⟩ ⟨1,0⟩ 3))) (.leaf ⟨4,35⟩ ⟨204,20⟩ ⟨0,1⟩ 2)))))
private theorem c_85 : checkTwoVarTree false (360448) (933888) (32768) (16384) (-1032192) (-16384) (16384) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨20,52⟩ ⟨164,-32⟩ ⟨0,1⟩ 3) (.leaf ⟨-12,109⟩ ⟨144,4⟩ ⟨0,0⟩ 3)) (.leaf ⟨-18,79⟩ ⟨128,24⟩ ⟨0,0⟩ 5)) (.splitY2 (.leaf ⟨-5,45⟩ ⟨64,2⟩ ⟨0,0⟩ 5) (.leaf ⟨-5,32⟩ ⟨56,2⟩ ⟨0,0⟩ 3)))
private theorem c_86 : checkTwoVarTree false (360448) (933888) (32768) (16384) (-999424) (-16384) (16384) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitX3 t_85 t_86
private theorem c_87 : checkTwoVarTree false (360448) (933888) (32768) (16384) (-1015808) (-16384) (32768) (16384) t_87 = true := combine_splitX3 (by decide) c_85 c_86
private def t_88 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨3,43⟩ ⟨180,-16⟩ ⟨0,1⟩ 3) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,0⟩ 4)) (.splitY2 (.leaf ⟨1,6⟩ ⟨118,-24⟩ ⟨1,0⟩ 6) (.leaf ⟨0,0⟩ ⟨82,0⟩ ⟨1,0⟩ 6))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 5)) (.leaf ⟨2,35⟩ ⟨218,22⟩ ⟨0,1⟩ 3))
private theorem c_88 : checkTwoVarTree false (344064) (966656) (16384) (16384) (-1015808) (-16384) (32768) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,15⟩ ⟨138,-26⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨108,-20⟩ ⟨1,0⟩ 3)) (.leaf ⟨1,6⟩ ⟨118,-8⟩ ⟨1,0⟩ 4)) (.leaf ⟨-10,63⟩ ⟨124,-4⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨150,0⟩ ⟨1,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨156,-42⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨156,-24⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨166,16⟩ ⟨1,0⟩ 3)))
private theorem c_89 : checkTwoVarTree false (376832) (966656) (16384) (16384) (-1015808) (-16384) (32768) (16384) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitX2 t_88 t_89
private theorem c_90 : checkTwoVarTree false (360448) (966656) (32768) (16384) (-1015808) (-16384) (32768) (16384) t_90 = true := combine_splitX2 (by decide) c_88 c_89
private def t_91 : TwoVarTree := .splitY2 t_87 t_90
private theorem c_91 : checkTwoVarTree false (360448) (950272) (32768) (32768) (-1015808) (-16384) (32768) (16384) t_91 = true := combine_splitY2 (by decide) c_87 c_90
private def t_92 : TwoVarTree := .splitY3 t_84 t_91
private theorem c_92 : checkTwoVarTree false (360448) (950272) (32768) (32768) (-1015808) (-32768) (32768) (32768) t_92 = true := combine_splitY3 (by decide) c_84 c_91
private def t_93 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨-7,86⟩ ⟨128,14⟩ ⟨0,0⟩ 4) (.leaf ⟨-4,85⟩ ⟨140,6⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨180,40⟩ ⟨1,0⟩ 5)))
private theorem c_93 : checkTwoVarTree false (360448) (950272) (32768) (32768) (-950272) (-32768) (32768) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitX3 t_92 t_93
private theorem c_94 : checkTwoVarTree false (360448) (950272) (32768) (32768) (-983040) (-32768) (65536) (32768) t_94 = true := combine_splitX3 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .splitY3 t_77 t_94
private theorem c_95 : checkTwoVarTree false (360448) (950272) (32768) (32768) (-983040) (-65536) (65536) (65536) t_95 = true := combine_splitY3 (by decide) c_77 c_94
private def t_96 : TwoVarTree := .splitX2 t_58 t_95
private theorem c_96 : checkTwoVarTree false (327680) (950272) (65536) (32768) (-983040) (-65536) (65536) (65536) t_96 = true := combine_splitX2 (by decide) c_58 c_95
private def t_97 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨104,-16⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨112,-16⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨120,-24⟩ ⟨1,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨124,0⟩ ⟨1,0⟩ 5)) (.splitX3 (.splitX2 (.leaf ⟨0,12⟩ ⟨128,0⟩ ⟨1,0⟩ 6) (.leaf ⟨0,0⟩ ⟨136,-34⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨146,0⟩ ⟨1,0⟩ 3)))
private theorem c_97 : checkTwoVarTree false (278528) (991232) (16384) (8192) (-1015808) (-98304) (32768) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨114,0⟩ ⟨1,0⟩ 6) (.leaf ⟨0,0⟩ ⟨158,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨1,0⟩ 5))
private theorem c_98 : checkTwoVarTree false (278528) (1007616) (16384) (8192) (-1015808) (-98304) (32768) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitY2 t_97 t_98
private theorem c_99 : checkTwoVarTree false (278528) (999424) (16384) (16384) (-1015808) (-98304) (32768) (32768) t_99 = true := combine_splitY2 (by decide) c_97 c_98
private def t_100 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨108,-20⟩ ⟨1,0⟩ 4) (.splitY2 (.leaf ⟨0,0⟩ ⟨98,-16⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨84,0⟩ ⟨1,0⟩ 4))) (.leaf ⟨0,0⟩ ⟨114,0⟩ ⟨1,0⟩ 4)) (.splitX3 (.leaf ⟨0,6⟩ ⟨158,-36⟩ ⟨1,0⟩ 7) (.leaf ⟨0,0⟩ ⟨168,-2⟩ ⟨1,0⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨120,-4⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨1,0⟩ 4)))
private theorem c_100 : checkTwoVarTree false (311296) (999424) (16384) (16384) (-1015808) (-98304) (32768) (32768) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitX2 t_99 t_100
private theorem c_101 : checkTwoVarTree false (294912) (999424) (32768) (16384) (-1015808) (-98304) (32768) (32768) t_101 = true := combine_splitX2 (by decide) c_99 c_100
private def t_102 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨196,32⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨180,48⟩ ⟨1,0⟩ 5))
private theorem c_102 : checkTwoVarTree false (294912) (999424) (32768) (16384) (-950272) (-98304) (32768) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitX3 t_101 t_102
private theorem c_103 : checkTwoVarTree false (294912) (999424) (32768) (16384) (-983040) (-98304) (65536) (32768) t_103 = true := combine_splitX3 (by decide) c_101 c_102
private def t_104 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨118,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨122,-2⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨146,16⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,31⟩ ⟨200,18⟩ ⟨0,1⟩ 5)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4)) (.splitY2 (.leaf ⟨3,32⟩ ⟨218,16⟩ ⟨0,1⟩ 4) (.leaf ⟨0,0⟩ ⟨162,16⟩ ⟨1,0⟩ 5)))
private theorem c_104 : checkTwoVarTree false (294912) (999424) (32768) (16384) (-1015808) (-32768) (32768) (32768) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨214,86⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨218,90⟩ ⟨1,0⟩ 3))
private theorem c_105 : checkTwoVarTree false (294912) (999424) (32768) (16384) (-950272) (-32768) (32768) (32768) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .splitX3 t_104 t_105
private theorem c_106 : checkTwoVarTree false (294912) (999424) (32768) (16384) (-983040) (-32768) (65536) (32768) t_106 = true := combine_splitX3 (by decide) c_104 c_105
private def t_107 : TwoVarTree := .splitY3 t_103 t_106
private theorem c_107 : checkTwoVarTree false (294912) (999424) (32768) (16384) (-983040) (-65536) (65536) (65536) t_107 = true := combine_splitY3 (by decide) c_103 c_106
private def t_108 : TwoVarTree := .skip
private theorem c_108 : checkTwoVarTree false (294912) (1032192) (32768) (16384) (-983040) (-65536) (65536) (65536) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitY2 t_107 t_108
private theorem c_109 : checkTwoVarTree false (294912) (1015808) (32768) (32768) (-983040) (-65536) (65536) (65536) t_109 = true := combine_splitY2 (by decide) c_107 c_108
private def t_110 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨98,-8⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨104,-8⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨148,-16⟩ ⟨1,0⟩ 3)) (.splitX3 (.leaf ⟨-2,5⟩ ⟨122,-8⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨156,0⟩ ⟨1,0⟩ 3))) .skip) (.splitY2 (.leaf ⟨3,22⟩ ⟨60,-8⟩ ⟨0,0⟩ 5) .skip)) (.leaf ⟨1,14⟩ ⟨48,0⟩ ⟨0,0⟩ 4))
private theorem c_110 : checkTwoVarTree false (360448) (999424) (32768) (16384) (-983040) (-98304) (65536) (32768) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨126,0⟩ ⟨1,0⟩ 8) (.leaf ⟨0,0⟩ ⟨146,0⟩ ⟨1,0⟩ 4)) .skip) (.splitY2 (.leaf ⟨0,0⟩ ⟨156,0⟩ ⟨1,0⟩ 6) .skip)) (.leaf ⟨1,14⟩ ⟨64,0⟩ ⟨0,0⟩ 3))
private theorem c_111 : checkTwoVarTree false (360448) (999424) (32768) (16384) (-983040) (-32768) (65536) (32768) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := .splitY3 t_110 t_111
private theorem c_112 : checkTwoVarTree false (360448) (999424) (32768) (16384) (-983040) (-65536) (65536) (65536) t_112 = true := combine_splitY3 (by decide) c_110 c_111
private def t_113 : TwoVarTree := .skip
private theorem c_113 : checkTwoVarTree false (360448) (1032192) (32768) (16384) (-983040) (-65536) (65536) (65536) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := .splitY2 t_112 t_113
private theorem c_114 : checkTwoVarTree false (360448) (1015808) (32768) (32768) (-983040) (-65536) (65536) (65536) t_114 = true := combine_splitY2 (by decide) c_112 c_113
private def t_115 : TwoVarTree := .splitX2 t_109 t_114
private theorem c_115 : checkTwoVarTree false (327680) (1015808) (65536) (32768) (-983040) (-65536) (65536) (65536) t_115 = true := combine_splitX2 (by decide) c_109 c_114
private def t_116 : TwoVarTree := .splitY2 t_96 t_115
private theorem c_116 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-983040) (-65536) (65536) (65536) t_116 = true := combine_splitY2 (by decide) c_96 c_115

def s2_tree_108 : TwoVarTree := t_116
theorem s2_cert_108 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-983040) (-65536) (65536) (65536) s2_tree_108 = true := c_116

end DualSmale
