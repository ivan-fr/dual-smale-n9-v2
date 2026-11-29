import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree false (327680) (851968) (65536) (65536) (-1015808) (-294912) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leafQ3 4))) (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨128,8⟩ 5)) (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨128,20⟩ 4)))))) (.splitX3 (.splitY3 .skip (.splitY2 .skip (.leafQ3 6))) (.splitY3 (.leafQ3 5) (.splitY2 (.leafQ3 4) (.splitX2 (.leaf ⟨116,6⟩ ⟨-4,-75⟩ ⟨0,0⟩ 5) (.leaf ⟨50,0⟩ ⟨0,-37⟩ ⟨0,0⟩ 6)))))))
private theorem c_1 : checkTwoVarTree false (327680) (851968) (65536) (65536) (-950272) (-311296) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .skip
private theorem c_2 : checkTwoVarTree false (327680) (819200) (65536) (32768) (-950272) (-278528) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨64,0⟩ ⟨-2,-13⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨-7,-46⟩ ⟨0,0⟩ 3))) (.splitY2 (.leaf ⟨116,-4⟩ ⟨-9,-63⟩ ⟨0,0⟩ 6) (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨-9,-81⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.leaf ⟨134,0⟩ ⟨-9,-82⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 .skip (.leaf ⟨122,0⟩ ⟨-9,-80⟩ ⟨0,0⟩ 8)) (.leaf ⟨-3,119⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨114,0⟩ ⟨-9,-76⟩ ⟨0,0⟩ 4))))))
private theorem c_3 : checkTwoVarTree false (294912) (884736) (32768) (32768) (-950272) (-278528) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leafQ3 5))) (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨108,0⟩ 3)) (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,16⟩ 3)))))
private theorem c_4 : checkTwoVarTree false (360448) (884736) (32768) (32768) (-966656) (-278528) (16384) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 4)) (.splitX2 (.leaf ⟨58,1⟩ ⟨-2,-38⟩ ⟨0,0⟩ 3) (.leaf ⟨50,0⟩ ⟨0,-37⟩ ⟨0,0⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨102,0⟩ ⟨-1,-49⟩ ⟨0,0⟩ 4) (.leaf ⟨92,0⟩ ⟨1,-48⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨112,18⟩ ⟨0,-77⟩ ⟨0,0⟩ 4) (.leaf ⟨1,148⟩ ⟨112,0⟩ ⟨0,0⟩ 3))))
private theorem c_5 : checkTwoVarTree false (360448) (884736) (32768) (32768) (-933888) (-278528) (16384) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX3 t_4 t_5
private theorem c_6 : checkTwoVarTree false (360448) (884736) (32768) (32768) (-950272) (-278528) (32768) (16384) t_6 = true := combine_splitX3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitX2 t_3 t_6
private theorem c_7 : checkTwoVarTree false (327680) (884736) (65536) (32768) (-950272) (-278528) (32768) (16384) t_7 = true := combine_splitX2 (by decide) c_3 c_6
private def t_8 : TwoVarTree := .splitY2 t_2 t_7
private theorem c_8 : checkTwoVarTree false (327680) (851968) (65536) (65536) (-950272) (-278528) (32768) (16384) t_8 = true := combine_splitY2 (by decide) c_2 c_7
private def t_9 : TwoVarTree := .splitY3 t_1 t_8
private theorem c_9 : checkTwoVarTree false (327680) (851968) (65536) (65536) (-950272) (-294912) (32768) (32768) t_9 = true := combine_splitY3 (by decide) c_1 c_8
private def t_10 : TwoVarTree := .splitX3 t_0 t_9
private theorem c_10 : checkTwoVarTree false (327680) (851968) (65536) (65536) (-983040) (-294912) (65536) (32768) t_10 = true := combine_splitX3 (by decide) c_0 c_9
private def t_11 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.leafQ3 4)))) (.splitY2 .skip (.splitX2 (.splitX3 .skip (.splitY3 (.leafQ3 5) (.splitY2 .skip (.splitX2 .skip (.leafQ3 4))))) (.splitX3 .skip (.splitY3 (.leafQ3 4) (.leafQ3 4))))))
private theorem c_11 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-1015808) (-294912) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitX2 (.splitX3 .skip (.leafQ3 4)) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_12 : checkTwoVarTree false (458752) (819200) (65536) (32768) (-950272) (-311296) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 4)) (.splitY3 (.leafQ3 3) (.leafQ3 4))) (.splitX3 (.leafQ3 4) (.leafQ3 4)))
private theorem c_13 : checkTwoVarTree false (458752) (884736) (65536) (32768) (-950272) (-311296) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY2 t_12 t_13
private theorem c_14 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-950272) (-311296) (32768) (16384) t_14 = true := combine_splitY2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := (.splitX2 (.splitX3 .skip (.splitY3 (.leafQ3 3) (.leafQ3 4))) (.splitX3 (.leafQ3 4) (.leafQ3 4)))
private theorem c_15 : checkTwoVarTree false (458752) (819200) (65536) (32768) (-950272) (-278528) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY3 (.leafQ3 7) (.splitY2 (.leafQ3 5) (.splitX2 (.leafQ3 7) (.leafQ3 4))))
private theorem c_16 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-966656) (-278528) (16384) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leaf ⟨64,8⟩ ⟨3,-56⟩ ⟨0,0⟩ 3) (.leaf ⟨-3,68⟩ ⟨64,4⟩ ⟨0,0⟩ 3))) (.splitY2 (.leafQ3 6) (.splitX2 (.leaf ⟨128,10⟩ ⟨6,-113⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,66⟩ ⟨64,4⟩ ⟨0,0⟩ 3))))
private theorem c_17 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-933888) (-278528) (16384) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX3 t_16 t_17
private theorem c_18 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-950272) (-278528) (32768) (16384) t_18 = true := combine_splitX3 (by decide) c_16 c_17
private def t_19 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 5)) (.splitY2 (.leafQ3 5) (.leaf ⟨64,0⟩ ⟨11,-63⟩ ⟨0,0⟩ 4)))
private theorem c_19 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-950272) (-278528) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX2 t_18 t_19
private theorem c_20 : checkTwoVarTree false (458752) (884736) (65536) (32768) (-950272) (-278528) (32768) (16384) t_20 = true := combine_splitX2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitY2 t_15 t_20
private theorem c_21 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-950272) (-278528) (32768) (16384) t_21 = true := combine_splitY2 (by decide) c_15 c_20
private def t_22 : TwoVarTree := .splitY3 t_14 t_21
private theorem c_22 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-950272) (-294912) (32768) (32768) t_22 = true := combine_splitY3 (by decide) c_14 c_21
private def t_23 : TwoVarTree := .splitX3 t_11 t_22
private theorem c_23 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-983040) (-294912) (65536) (32768) t_23 = true := combine_splitX3 (by decide) c_11 c_22
private def t_24 : TwoVarTree := .splitX2 t_10 t_23
private theorem c_24 : checkTwoVarTree false (393216) (851968) (131072) (65536) (-983040) (-294912) (65536) (32768) t_24 = true := combine_splitX2 (by decide) c_10 c_23
private def t_25 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨110,-24⟩ 3)))) (.splitY2 .skip (.splitX2 (.splitX3 .skip (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-4⟩ 4))) (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-16⟩ 5))))))
private theorem c_25 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-1015808) (-311296) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨126,-24⟩ 2) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨108,-30⟩ 3)) (.leafQ3 4))) (.splitY2 (.splitX2 .skip (.leafQ3 4)) (.splitX2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,8⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-20⟩ 4)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,4⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨102,-20⟩ 4))))))
private theorem c_26 : checkTwoVarTree false (360448) (950272) (32768) (32768) (-1015808) (-311296) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX2 t_25 t_26
private theorem c_27 : checkTwoVarTree false (327680) (950272) (65536) (32768) (-1015808) (-311296) (32768) (16384) t_27 = true := combine_splitX2 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .skip
private theorem c_28 : checkTwoVarTree false (294912) (1015808) (32768) (32768) (-1032192) (-311296) (16384) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨124,-24⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-40⟩ 4)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨120,-42⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-38⟩ 3)))
private theorem c_29 : checkTwoVarTree false (294912) (999424) (32768) (16384) (-999424) (-319488) (16384) (8192) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,8⟩ 4) (.splitY2 (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-10⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-16⟩ 4)) (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-20⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨102,-10⟩ 4)))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,0⟩ 3) (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-20⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨102,-16⟩ 4))))
private theorem c_30 : checkTwoVarTree false (294912) (999424) (32768) (16384) (-999424) (-303104) (16384) (8192) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitY3 t_29 t_30
private theorem c_31 : checkTwoVarTree false (294912) (999424) (32768) (16384) (-999424) (-311296) (16384) (16384) t_31 = true := combine_splitY3 (by decide) c_29 c_30
private def t_32 : TwoVarTree := .skip
private theorem c_32 : checkTwoVarTree false (294912) (1032192) (32768) (16384) (-999424) (-311296) (16384) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY2 t_31 t_32
private theorem c_33 : checkTwoVarTree false (294912) (1015808) (32768) (32768) (-999424) (-311296) (16384) (16384) t_33 = true := combine_splitY2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitX3 t_28 t_33
private theorem c_34 : checkTwoVarTree false (294912) (1015808) (32768) (32768) (-1015808) (-311296) (32768) (16384) t_34 = true := combine_splitX3 (by decide) c_28 c_33
private def t_35 : TwoVarTree := .skip
private theorem c_35 : checkTwoVarTree false (360448) (1015808) (32768) (32768) (-1032192) (-311296) (16384) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨120,-40⟩ 2) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-36⟩ 3)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨120,-40⟩ 2) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-34⟩ 3))) .skip)
private theorem c_36 : checkTwoVarTree false (360448) (1015808) (32768) (32768) (-999424) (-319488) (16384) (8192) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,-6⟩ 3) (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨102,-22⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,10⟩ 4))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,-30⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,4⟩ 7))) .skip)
private theorem c_37 : checkTwoVarTree false (360448) (1015808) (32768) (32768) (-999424) (-303104) (16384) (8192) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY3 t_36 t_37
private theorem c_38 : checkTwoVarTree false (360448) (1015808) (32768) (32768) (-999424) (-311296) (16384) (16384) t_38 = true := combine_splitY3 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitX3 t_35 t_38
private theorem c_39 : checkTwoVarTree false (360448) (1015808) (32768) (32768) (-1015808) (-311296) (32768) (16384) t_39 = true := combine_splitX3 (by decide) c_35 c_38
private def t_40 : TwoVarTree := .splitX2 t_34 t_39
private theorem c_40 : checkTwoVarTree false (327680) (1015808) (65536) (32768) (-1015808) (-311296) (32768) (16384) t_40 = true := combine_splitX2 (by decide) c_34 c_39
private def t_41 : TwoVarTree := .splitY2 t_27 t_40
private theorem c_41 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-1015808) (-311296) (32768) (16384) t_41 = true := combine_splitY2 (by decide) c_27 c_40
private def t_42 : TwoVarTree := .skip
private theorem c_42 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-1032192) (-278528) (16384) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 .skip (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-6⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-6⟩ 5))) (.splitX3 .skip (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-16⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-12⟩ 4)))))
private theorem c_43 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-999424) (-286720) (16384) (8192) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 .skip (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-24⟩ 6) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,-46⟩ 6))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-44⟩ 6) (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-14⟩ 5) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨98,-40⟩ 5)))))
private theorem c_44 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-999424) (-270336) (16384) (8192) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitY3 t_43 t_44
private theorem c_45 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-999424) (-278528) (16384) (16384) t_45 = true := combine_splitY3 (by decide) c_43 c_44
private def t_46 : TwoVarTree := .splitX3 t_42 t_45
private theorem c_46 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-1015808) (-278528) (32768) (16384) t_46 = true := combine_splitX3 (by decide) c_42 c_45
private def t_47 : TwoVarTree := .skip
private theorem c_47 : checkTwoVarTree false (360448) (950272) (32768) (32768) (-1032192) (-278528) (16384) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨102,-16⟩ 4))) (.splitX2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,-16⟩ 4) (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨102,-16⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨100,-4⟩ 4))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨110,-16⟩ 3) (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,10⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,10⟩ 4)))))
private theorem c_48 : checkTwoVarTree false (360448) (950272) (32768) (32768) (-999424) (-286720) (16384) (8192) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 .skip (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨100,-2⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨102,-16⟩ 3)))) (.splitX2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-38⟩ 5) (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨100,-4⟩ 5) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨98,-32⟩ 4))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨106,-18⟩ 5) (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,8⟩ 5) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,-32⟩ 4)))))
private theorem c_49 : checkTwoVarTree false (360448) (950272) (32768) (32768) (-999424) (-270336) (16384) (8192) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY3 t_48 t_49
private theorem c_50 : checkTwoVarTree false (360448) (950272) (32768) (32768) (-999424) (-278528) (16384) (16384) t_50 = true := combine_splitY3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitX3 t_47 t_50
private theorem c_51 : checkTwoVarTree false (360448) (950272) (32768) (32768) (-1015808) (-278528) (32768) (16384) t_51 = true := combine_splitX3 (by decide) c_47 c_50
private def t_52 : TwoVarTree := .splitX2 t_46 t_51
private theorem c_52 : checkTwoVarTree false (327680) (950272) (65536) (32768) (-1015808) (-278528) (32768) (16384) t_52 = true := combine_splitX2 (by decide) c_46 c_51
private def t_53 : TwoVarTree := .skip
private theorem c_53 : checkTwoVarTree false (294912) (999424) (32768) (16384) (-1032192) (-278528) (16384) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,-8⟩ 4) (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-16⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-12⟩ 5))) (.splitX3 (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨106,-40⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,-54⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨172,32⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨186,32⟩ ⟨1,1⟩ 4))))
private theorem c_54 : checkTwoVarTree false (278528) (991232) (16384) (8192) (-999424) (-278528) (16384) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,-16⟩ 5) (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨102,-16⟩ 4) (.splitX2 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨102,-10⟩ 6) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨100,-4⟩ 5)))) (.splitX2 (.leaf ⟨0,0⟩ ⟨168,48⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨184,48⟩ ⟨1,1⟩ 3)))
private theorem c_55 : checkTwoVarTree false (278528) (1007616) (16384) (8192) (-999424) (-278528) (16384) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitY2 t_54 t_55
private theorem c_56 : checkTwoVarTree false (278528) (999424) (16384) (16384) (-999424) (-278528) (16384) (16384) t_56 = true := combine_splitY2 (by decide) c_54 c_55
private def t_57 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,-16⟩ 4) (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨102,-16⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨100,-4⟩ 4))) (.leaf ⟨0,0⟩ ⟨196,32⟩ ⟨1,1⟩ 5)) (.splitX3 (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-38⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,-52⟩ 4)) (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨100,-24⟩ 7) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨110,32⟩ 3))))
private theorem c_57 : checkTwoVarTree false (311296) (999424) (16384) (16384) (-999424) (-278528) (16384) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX2 t_56 t_57
private theorem c_58 : checkTwoVarTree false (294912) (999424) (32768) (16384) (-999424) (-278528) (16384) (16384) t_58 = true := combine_splitX2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitX3 t_53 t_58
private theorem c_59 : checkTwoVarTree false (294912) (999424) (32768) (16384) (-1015808) (-278528) (32768) (16384) t_59 = true := combine_splitX3 (by decide) c_53 c_58
private def t_60 : TwoVarTree := .skip
private theorem c_60 : checkTwoVarTree false (294912) (1032192) (32768) (16384) (-1015808) (-278528) (32768) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitY2 t_59 t_60
private theorem c_61 : checkTwoVarTree false (294912) (1015808) (32768) (32768) (-1015808) (-278528) (32768) (16384) t_61 = true := combine_splitY2 (by decide) c_59 c_60
private def t_62 : TwoVarTree := .skip
private theorem c_62 : checkTwoVarTree false (360448) (1015808) (32768) (32768) (-1032192) (-278528) (16384) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨108,-8⟩ 4) (.leaf ⟨0,35⟩ ⟨64,-4⟩ ⟨0,0⟩ 4)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨108,-16⟩ 4) (.leaf ⟨1,12⟩ ⟨28,0⟩ ⟨0,0⟩ 5)))
private theorem c_63 : checkTwoVarTree false (360448) (999424) (32768) (16384) (-999424) (-286720) (16384) (8192) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨106,-16⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,-52⟩ 4)) (.leaf ⟨-1,71⟩ ⟨132,-10⟩ ⟨0,0⟩ 5)) (.splitX3 (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-8⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,-48⟩ 3)) (.leaf ⟨5,45⟩ ⟨106,-6⟩ ⟨0,0⟩ 3)))
private theorem c_64 : checkTwoVarTree false (360448) (999424) (32768) (16384) (-999424) (-270336) (16384) (8192) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitY3 t_63 t_64
private theorem c_65 : checkTwoVarTree false (360448) (999424) (32768) (16384) (-999424) (-278528) (16384) (16384) t_65 = true := combine_splitY3 (by decide) c_63 c_64
private def t_66 : TwoVarTree := .skip
private theorem c_66 : checkTwoVarTree false (360448) (1032192) (32768) (16384) (-999424) (-278528) (16384) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY2 t_65 t_66
private theorem c_67 : checkTwoVarTree false (360448) (1015808) (32768) (32768) (-999424) (-278528) (16384) (16384) t_67 = true := combine_splitY2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .splitX3 t_62 t_67
private theorem c_68 : checkTwoVarTree false (360448) (1015808) (32768) (32768) (-1015808) (-278528) (32768) (16384) t_68 = true := combine_splitX3 (by decide) c_62 c_67
private def t_69 : TwoVarTree := .splitX2 t_61 t_68
private theorem c_69 : checkTwoVarTree false (327680) (1015808) (65536) (32768) (-1015808) (-278528) (32768) (16384) t_69 = true := combine_splitX2 (by decide) c_61 c_68
private def t_70 : TwoVarTree := .splitY2 t_52 t_69
private theorem c_70 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-1015808) (-278528) (32768) (16384) t_70 = true := combine_splitY2 (by decide) c_52 c_69
private def t_71 : TwoVarTree := .splitY3 t_41 t_70
private theorem c_71 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-1015808) (-294912) (32768) (32768) t_71 = true := combine_splitY3 (by decide) c_41 c_70
private def t_72 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,-50⟩ 4))) (.splitX2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-24⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,8⟩ 6)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-24⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨100,-14⟩ 4))))
private theorem c_72 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-966656) (-319488) (16384) (8192) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,2⟩ 6)) (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,-10⟩ 3))) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨102,-16⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,10⟩ 4)) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨114,4⟩ 3)) (.splitX3 (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨100,-8⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,6⟩ 4)) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,8⟩ 3))))
private theorem c_73 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-966656) (-303104) (16384) (8192) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitY3 t_72 t_73
private theorem c_74 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-966656) (-311296) (16384) (16384) t_74 = true := combine_splitY3 (by decide) c_72 c_73
private def t_75 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨98,-2⟩ 4) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨120,0⟩ 4)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨100,-14⟩ 4) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,0⟩ 3))) (.splitX2 (.leaf ⟨29,125⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.leaf ⟨128,0⟩ ⟨47,-119⟩ ⟨0,0⟩ 6)))
private theorem c_75 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-933888) (-319488) (16384) (8192) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,-12⟩ 4) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,-4⟩ 4)) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨108,-10⟩ 4) (.leaf ⟨-3,64⟩ ⟨64,0⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨15,62⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨48,-119⟩ ⟨0,0⟩ 3)))
private theorem c_76 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-933888) (-303104) (16384) (8192) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitY3 t_75 t_76
private theorem c_77 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-933888) (-311296) (16384) (16384) t_77 = true := combine_splitY3 (by decide) c_75 c_76
private def t_78 : TwoVarTree := .splitX3 t_74 t_77
private theorem c_78 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-950272) (-311296) (32768) (16384) t_78 = true := combine_splitX3 (by decide) c_74 c_77
private def t_79 : TwoVarTree := (.splitY2 (.leafQ3 7) (.splitX2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-24⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,4⟩ 4)) (.leafQ3 5)))
private theorem c_79 : checkTwoVarTree false (360448) (950272) (32768) (32768) (-966656) (-319488) (16384) (8192) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,10⟩ 5) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨110,-6⟩ 3)) (.leafQ3 5)) (.splitX2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,-4⟩ 5) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,16⟩ 3)) (.leaf ⟨-15,97⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))
private theorem c_80 : checkTwoVarTree false (360448) (950272) (32768) (32768) (-966656) (-303104) (16384) (8192) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitY3 t_79 t_80
private theorem c_81 : checkTwoVarTree false (360448) (950272) (32768) (32768) (-966656) (-311296) (16384) (16384) t_81 = true := combine_splitY3 (by decide) c_79 c_80
private def t_82 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨120,4⟩ ⟨-8,-107⟩ ⟨0,0⟩ 5) (.leaf ⟨-13,64⟩ ⟨64,4⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨120,0⟩ ⟨-8,-109⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨-3,-128⟩ ⟨0,0⟩ 3))) (.leaf ⟨16,0⟩ ⟨-1,-16⟩ ⟨0,0⟩ 4))
private theorem c_82 : checkTwoVarTree false (360448) (950272) (32768) (32768) (-933888) (-311296) (16384) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitX3 t_81 t_82
private theorem c_83 : checkTwoVarTree false (360448) (950272) (32768) (32768) (-950272) (-311296) (32768) (16384) t_83 = true := combine_splitX3 (by decide) c_81 c_82
private def t_84 : TwoVarTree := .splitX2 t_78 t_83
private theorem c_84 : checkTwoVarTree false (327680) (950272) (65536) (32768) (-950272) (-311296) (32768) (16384) t_84 = true := combine_splitX2 (by decide) c_78 c_83
private def t_85 : TwoVarTree := (.splitX2 (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨120,10⟩ 4)) (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,0⟩ 3)))
private theorem c_85 : checkTwoVarTree false (294912) (933888) (32768) (16384) (-966656) (-286720) (16384) (8192) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,8⟩ 5) (.splitY2 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,10⟩ 5) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,4⟩ 6))) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,20⟩ 4)) (.splitX3 (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,2⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,-2⟩ 4)) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨108,12⟩ 3)))
private theorem c_86 : checkTwoVarTree false (294912) (966656) (32768) (16384) (-966656) (-286720) (16384) (8192) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitY2 t_85 t_86
private theorem c_87 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-966656) (-286720) (16384) (8192) t_87 = true := combine_splitY2 (by decide) c_85 c_86
private def t_88 : TwoVarTree := (.splitX2 (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,0⟩ 5)) (.splitX3 (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,10⟩ 5) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨100,-16⟩ 5)) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,10⟩ 4)))
private theorem c_88 : checkTwoVarTree false (294912) (933888) (32768) (16384) (-966656) (-270336) (16384) (8192) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨100,-8⟩ 5) (.splitX2 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨98,-6⟩ 5) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,-2⟩ 5))) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨116,30⟩ 3)) (.leaf ⟨29,125⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,-2⟩ 6) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,-24⟩ 5)) (.leaf ⟨128,0⟩ ⟨47,-119⟩ ⟨0,0⟩ 3)))
private theorem c_89 : checkTwoVarTree false (294912) (966656) (32768) (16384) (-966656) (-270336) (16384) (8192) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitY2 t_88 t_89
private theorem c_90 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-966656) (-270336) (16384) (8192) t_90 = true := combine_splitY2 (by decide) c_88 c_89
private def t_91 : TwoVarTree := .splitY3 t_87 t_90
private theorem c_91 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-966656) (-278528) (16384) (16384) t_91 = true := combine_splitY3 (by decide) c_87 c_90
private def t_92 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨26,-71⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨26,125⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨40,-105⟩ ⟨0,0⟩ 3))) (.splitY2 (.leaf ⟨-1,64⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨52,117⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-3,66⟩ ⟨64,-2⟩ ⟨0,0⟩ 3)))) (.splitX2 (.leaf ⟨31,124⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨48,-119⟩ ⟨0,0⟩ 3)))
private theorem c_92 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-933888) (-278528) (16384) (16384) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitX3 t_91 t_92
private theorem c_93 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-950272) (-278528) (32768) (16384) t_93 = true := combine_splitX3 (by decide) c_91 c_92
private def t_94 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,2⟩ 7) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,-4⟩ 3)) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨108,4⟩ 3) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨108,12⟩ 3)))
private theorem c_94 : checkTwoVarTree false (360448) (933888) (32768) (16384) (-966656) (-286720) (16384) (8192) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,2⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨98,-6⟩ 4)) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,22⟩ 4)) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,20⟩ 3) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨108,24⟩ 4)))
private theorem c_95 : checkTwoVarTree false (360448) (933888) (32768) (16384) (-966656) (-270336) (16384) (8192) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitY3 t_94 t_95
private theorem c_96 : checkTwoVarTree false (360448) (933888) (32768) (16384) (-966656) (-278528) (16384) (16384) t_96 = true := combine_splitY3 (by decide) c_94 c_95
private def t_97 : TwoVarTree := (.splitX2 (.leaf ⟨134,0⟩ ⟨-9,-128⟩ ⟨0,0⟩ 3) (.leaf ⟨60,10⟩ ⟨3,-64⟩ ⟨0,0⟩ 3))
private theorem c_97 : checkTwoVarTree false (360448) (933888) (32768) (16384) (-933888) (-278528) (16384) (16384) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := .splitX3 t_96 t_97
private theorem c_98 : checkTwoVarTree false (360448) (933888) (32768) (16384) (-950272) (-278528) (32768) (16384) t_98 = true := combine_splitX3 (by decide) c_96 c_97
private def t_99 : TwoVarTree := (.splitX2 (.leaf ⟨64,0⟩ ⟨-5,-64⟩ ⟨0,0⟩ 6) (.leaf ⟨-7,50⟩ ⟨64,0⟩ ⟨0,0⟩ 4))
private theorem c_99 : checkTwoVarTree false (360448) (966656) (32768) (16384) (-950272) (-278528) (32768) (16384) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitY2 t_98 t_99
private theorem c_100 : checkTwoVarTree false (360448) (950272) (32768) (32768) (-950272) (-278528) (32768) (16384) t_100 = true := combine_splitY2 (by decide) c_98 c_99
private def t_101 : TwoVarTree := .splitX2 t_93 t_100
private theorem c_101 : checkTwoVarTree false (327680) (950272) (65536) (32768) (-950272) (-278528) (32768) (16384) t_101 = true := combine_splitX2 (by decide) c_93 c_100
private def t_102 : TwoVarTree := .splitY3 t_84 t_101
private theorem c_102 : checkTwoVarTree false (327680) (950272) (65536) (32768) (-950272) (-294912) (32768) (32768) t_102 = true := combine_splitY3 (by decide) c_84 c_101
private def t_103 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,-48⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,0⟩ 5)) (.leaf ⟨19,97⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨64,0⟩ ⟨20,-61⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitY3 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,26⟩ 4) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨108,20⟩ 4)) (.leaf ⟨7,33⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,75⟩ ⟨122,0⟩ ⟨0,0⟩ 5)))
private theorem c_103 : checkTwoVarTree false (278528) (991232) (16384) (8192) (-950272) (-294912) (32768) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.splitX3 (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-24⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,8⟩ 4)) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨120,12⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,1⟩ 2) (.leaf ⟨17,69⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) (.leaf ⟨64,0⟩ ⟨19,-61⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨204,68⟩ ⟨1,1⟩ 6))
private theorem c_104 : checkTwoVarTree false (278528) (1007616) (16384) (8192) (-950272) (-294912) (32768) (32768) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitY2 t_103 t_104
private theorem c_105 : checkTwoVarTree false (278528) (999424) (16384) (16384) (-950272) (-294912) (32768) (32768) t_105 = true := combine_splitY2 (by decide) c_103 c_104
private def t_106 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨186,6⟩ ⟨1,1⟩ 5) (.splitY3 (.leaf ⟨0,0⟩ ⟨158,16⟩ ⟨1,1⟩ 5) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨114,18⟩ 3) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨110,16⟩ 3)))) (.leaf ⟨64,0⟩ ⟨23,-60⟩ ⟨0,0⟩ 2))
private theorem c_106 : checkTwoVarTree false (311296) (991232) (16384) (8192) (-950272) (-311296) (32768) (16384) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨22,63⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,1⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,1⟩ 3))) (.leaf ⟨96,32⟩ ⟨46,-167⟩ ⟨0,0⟩ 3))
private theorem c_107 : checkTwoVarTree false (311296) (991232) (16384) (8192) (-950272) (-278528) (32768) (16384) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := .splitY3 t_106 t_107
private theorem c_108 : checkTwoVarTree false (311296) (991232) (16384) (8192) (-950272) (-294912) (32768) (32768) t_108 = true := combine_splitY3 (by decide) c_106 c_107
private def t_109 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨214,32⟩ ⟨1,1⟩ 8) (.leaf ⟨0,0⟩ ⟨218,70⟩ ⟨1,1⟩ 4))
private theorem c_109 : checkTwoVarTree false (311296) (1007616) (16384) (8192) (-950272) (-294912) (32768) (32768) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitY2 t_108 t_109
private theorem c_110 : checkTwoVarTree false (311296) (999424) (16384) (16384) (-950272) (-294912) (32768) (32768) t_110 = true := combine_splitY2 (by decide) c_108 c_109
private def t_111 : TwoVarTree := .splitX2 t_105 t_110
private theorem c_111 : checkTwoVarTree false (294912) (999424) (32768) (16384) (-950272) (-294912) (32768) (32768) t_111 = true := combine_splitX2 (by decide) c_105 c_110
private def t_112 : TwoVarTree := .skip
private theorem c_112 : checkTwoVarTree false (294912) (1032192) (32768) (16384) (-950272) (-294912) (32768) (32768) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := .splitY2 t_111 t_112
private theorem c_113 : checkTwoVarTree false (294912) (1015808) (32768) (32768) (-950272) (-294912) (32768) (32768) t_113 = true := combine_splitY2 (by decide) c_111 c_112
private def t_114 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨96,2⟩ ⟨-1,-158⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨6,49⟩ ⟨98,-16⟩ ⟨0,0⟩ 4)) .skip)
private theorem c_114 : checkTwoVarTree false (360448) (1015808) (32768) (32768) (-950272) (-294912) (32768) (32768) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := .splitX2 t_113 t_114
private theorem c_115 : checkTwoVarTree false (327680) (1015808) (65536) (32768) (-950272) (-294912) (32768) (32768) t_115 = true := combine_splitX2 (by decide) c_113 c_114
private def t_116 : TwoVarTree := .splitY2 t_102 t_115
private theorem c_116 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-950272) (-294912) (32768) (32768) t_116 = true := combine_splitY2 (by decide) c_102 c_115
private def t_117 : TwoVarTree := .splitX3 t_71 t_116
private theorem c_117 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-983040) (-294912) (65536) (32768) t_117 = true := combine_splitX3 (by decide) c_71 c_116
private def t_118 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 .skip (.splitY3 (.leafQ3 5) (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 5) (.leafQ3 4))))) (.splitX3 .skip (.splitY3 (.leafQ3 4) (.leafQ3 5)))) .skip)
private theorem c_118 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-1015808) (-311296) (32768) (16384) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := .skip
private theorem c_119 : checkTwoVarTree false (425984) (950272) (32768) (32768) (-1032192) (-278528) (16384) (16384) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 5) (.leafQ3 4)) (.splitX2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨108,-14⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,0⟩ 6)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,2⟩ 3) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,24⟩ 3))))
private theorem c_120 : checkTwoVarTree false (425984) (950272) (32768) (32768) (-999424) (-286720) (16384) (8192) t_120 = true := by decide +kernel
private def t_121 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨108,-12⟩ 4) (.leafQ3 5)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-4⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,0⟩ 6))) (.splitX2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-8⟩ 5) (.leaf ⟨1,91⟩ ⟨148,-4⟩ ⟨0,0⟩ 6)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-12⟩ 4) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨102,24⟩ 3))))
private theorem c_121 : checkTwoVarTree false (425984) (950272) (32768) (32768) (-999424) (-270336) (16384) (8192) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := .splitY3 t_120 t_121
private theorem c_122 : checkTwoVarTree false (425984) (950272) (32768) (32768) (-999424) (-278528) (16384) (16384) t_122 = true := combine_splitY3 (by decide) c_120 c_121
private def t_123 : TwoVarTree := .splitX3 t_119 t_122
private theorem c_123 : checkTwoVarTree false (425984) (950272) (32768) (32768) (-1015808) (-278528) (32768) (16384) t_123 = true := combine_splitX3 (by decide) c_119 c_122
private def t_124 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitY2 (.leafQ3 4) .skip) (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 4)) .skip)))
private theorem c_124 : checkTwoVarTree false (491520) (950272) (32768) (32768) (-1015808) (-278528) (32768) (16384) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := .splitX2 t_123 t_124
private theorem c_125 : checkTwoVarTree false (458752) (950272) (65536) (32768) (-1015808) (-278528) (32768) (16384) t_125 = true := combine_splitX2 (by decide) c_123 c_124
private def t_126 : TwoVarTree := .skip
private theorem c_126 : checkTwoVarTree false (458752) (1015808) (65536) (32768) (-1015808) (-278528) (32768) (16384) t_126 = true := by decide +kernel
private def t_127 : TwoVarTree := .splitY2 t_125 t_126
private theorem c_127 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-1015808) (-278528) (32768) (16384) t_127 = true := combine_splitY2 (by decide) c_125 c_126
private def t_128 : TwoVarTree := .splitY3 t_118 t_127
private theorem c_128 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-1015808) (-294912) (32768) (32768) t_128 = true := combine_splitY3 (by decide) c_118 c_127
private def t_129 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 7) (.splitY2 (.leafQ3 5) (.splitX2 (.leaf ⟨1,84⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨5,36⟩ ⟨64,-8⟩ ⟨0,0⟩ 3)))) (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨56,-13⟩ ⟨-6,-64⟩ ⟨0,0⟩ 3) (.leaf ⟨-14,103⟩ ⟨128,32⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨7,-128⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨5,-128⟩ ⟨0,0⟩ 2)))
private theorem c_129 : checkTwoVarTree false (425984) (950272) (32768) (32768) (-950272) (-311296) (32768) (16384) t_129 = true := by decide +kernel
private def t_130 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨7,-128⟩ ⟨0,0⟩ 5) (.leaf ⟨11,87⟩ ⟨108,-16⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨13,-127⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨26,0⟩ ⟨0,-41⟩ ⟨0,0⟩ 4) (.leaf ⟨88,8⟩ ⟨17,-159⟩ ⟨0,0⟩ 3)))
private theorem c_130 : checkTwoVarTree false (425984) (950272) (32768) (32768) (-950272) (-278528) (32768) (16384) t_130 = true := by decide +kernel
private def t_131 : TwoVarTree := .splitY3 t_129 t_130
private theorem c_131 : checkTwoVarTree false (425984) (950272) (32768) (32768) (-950272) (-294912) (32768) (32768) t_131 = true := combine_splitY3 (by decide) c_129 c_130
private def t_132 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leafQ3 5) (.leaf ⟨2,73⟩ ⟨112,16⟩ ⟨0,0⟩ 8)) (.splitX2 (.leaf ⟨52,-18⟩ ⟨-22,-77⟩ ⟨0,0⟩ 4) (.leaf ⟨96,-32⟩ ⟨-45,-164⟩ ⟨0,0⟩ 3))) .skip)
private theorem c_132 : checkTwoVarTree false (491520) (950272) (32768) (32768) (-950272) (-294912) (32768) (32768) t_132 = true := by decide +kernel
private def t_133 : TwoVarTree := .splitX2 t_131 t_132
private theorem c_133 : checkTwoVarTree false (458752) (950272) (65536) (32768) (-950272) (-294912) (32768) (32768) t_133 = true := combine_splitX2 (by decide) c_131 c_132
private def t_134 : TwoVarTree := .skip
private theorem c_134 : checkTwoVarTree false (458752) (1015808) (65536) (32768) (-950272) (-294912) (32768) (32768) t_134 = true := by decide +kernel
private def t_135 : TwoVarTree := .splitY2 t_133 t_134
private theorem c_135 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-950272) (-294912) (32768) (32768) t_135 = true := combine_splitY2 (by decide) c_133 c_134
private def t_136 : TwoVarTree := .splitX3 t_128 t_135
private theorem c_136 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-983040) (-294912) (65536) (32768) t_136 = true := combine_splitX3 (by decide) c_128 c_135
private def t_137 : TwoVarTree := .splitX2 t_117 t_136
private theorem c_137 : checkTwoVarTree false (393216) (983040) (131072) (65536) (-983040) (-294912) (65536) (32768) t_137 = true := combine_splitX2 (by decide) c_117 c_136
private def t_138 : TwoVarTree := .splitY2 t_24 t_137
private theorem c_138 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-983040) (-294912) (65536) (32768) t_138 = true := combine_splitY2 (by decide) c_24 c_137

def s2_tree_92 : TwoVarTree := t_138
theorem s2_cert_92 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-983040) (-294912) (65536) (32768) s2_tree_92 = true := c_138

end DualSmale
