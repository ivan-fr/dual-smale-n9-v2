import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨128,0⟩ ⟨-9,-12⟩ ⟨0,0⟩ 2) (.leaf ⟨-2,2⟩ ⟨192,-28⟩ ⟨5,-2⟩ 3)) (.splitY2 (.leafQ3 4) (.leafQ3 4))) (.leafQ3 5))))
private theorem c_0 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-360448) (802816) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 .skip (.leafQ3 2)) .skip) (.splitX2 (.leafQ3 5) (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 3))))
private theorem c_1 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-360448) (835584) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY3 t_0 t_1
private theorem c_2 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-360448) (819200) (32768) (32768) t_2 = true := combine_splitY3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.leafQ3 4) .skip) (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) (.leafQ3 2)))))
private theorem c_3 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-294912) (819200) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX3 t_2 t_3
private theorem c_4 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-327680) (819200) (65536) (32768) t_4 = true := combine_splitX3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .skip
private theorem c_5 : checkTwoVarTree true (-65536) (819200) (65536) (32768) (-360448) (819200) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨32,0⟩ ⟨-2,-3⟩ ⟨0,0⟩ 2) (.leaf ⟨0,8⟩ ⟨178,-36⟩ ⟨2,-1⟩ 5)) (.leaf ⟨104,0⟩ ⟨-8,-13⟩ ⟨0,0⟩ 2)) (.splitY2 .skip (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨13,-8⟩ 7)) (.leaf ⟨-1,2⟩ ⟨70,-3⟩ ⟨0,0⟩ 4))))
private theorem c_6 : checkTwoVarTree true (-98304) (868352) (32768) (16384) (-360448) (802816) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨204,-24⟩ ⟨5,-2⟩ 5) (.splitY2 (.leaf ⟨0,1⟩ ⟨65,-1⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,2⟩ ⟨176,-60⟩ ⟨0,0⟩ 2)))
private theorem c_7 : checkTwoVarTree true (-98304) (901120) (32768) (16384) (-360448) (802816) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (-98304) (884736) (32768) (32768) (-360448) (802816) (32768) (16384) t_8 = true := combine_splitY2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨204,-16⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,8⟩ ⟨208,-36⟩ ⟨14,-9⟩ 5))) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 2)) (.splitY2 .skip (.leaf ⟨-2,4⟩ ⟨204,28⟩ ⟨2,-1⟩ 3)))))
private theorem c_9 : checkTwoVarTree true (-98304) (884736) (32768) (32768) (-376832) (835584) (16384) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨57,-6⟩ ⟨0,0⟩ 3)) (.splitY2 .skip (.leaf ⟨-1,3⟩ ⟨71,-3⟩ ⟨0,0⟩ 4)))) (.splitX2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨204,-16⟩ ⟨3,-1⟩ 3))) (.splitY2 .skip (.splitX2 (.leafQ3 3) (.leaf ⟨0,4⟩ ⟨204,-30⟩ ⟨10,-5⟩ 4))))
private theorem c_10 : checkTwoVarTree true (-98304) (884736) (32768) (32768) (-344064) (835584) (16384) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (-98304) (884736) (32768) (32768) (-360448) (835584) (32768) (16384) t_11 = true := combine_splitX3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitY3 t_8 t_11
private theorem c_12 : checkTwoVarTree true (-98304) (884736) (32768) (32768) (-360448) (819200) (32768) (32768) t_12 = true := combine_splitY3 (by decide) c_8 c_11
private def t_13 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-5,-5⟩ 3) (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨0,4⟩ ⟨70,-15⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 .skip (.leaf ⟨3,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))))) (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-5,-5⟩ 6) (.splitY2 .skip (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) .skip)))))))
private theorem c_13 : checkTwoVarTree true (-32768) (868352) (32768) (16384) (-360448) (819200) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,2⟩ ⟨59,-4⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,8⟩ ⟨150,-8⟩ ⟨1,0⟩ 3) (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨19,-2⟩ ⟨0,0⟩ 4))) (.leaf ⟨0,2⟩ ⟨55,-4⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨-2,6⟩ ⟨148,-10⟩ ⟨5,-3⟩ 7) (.splitX3 (.leaf ⟨0,1⟩ ⟨34,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨67,-3⟩ ⟨0,0⟩ 3))))
private theorem c_14 : checkTwoVarTree true (-49152) (901120) (16384) (16384) (-360448) (819200) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,2⟩ ⟨37,-6⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨0,2⟩ ⟨55,-2⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) .skip))) (.splitX2 (.leaf ⟨0,4⟩ ⟨71,-12⟩ ⟨0,0⟩ 3) (.leaf ⟨0,2⟩ ⟨31,-4⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨-1,5⟩ ⟨176,-36⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,2⟩ ⟨55,-6⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3))))
private theorem c_15 : checkTwoVarTree true (-16384) (901120) (16384) (16384) (-360448) (819200) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX2 t_14 t_15
private theorem c_16 : checkTwoVarTree true (-32768) (901120) (32768) (16384) (-360448) (819200) (32768) (32768) t_16 = true := combine_splitX2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitY2 t_13 t_16
private theorem c_17 : checkTwoVarTree true (-32768) (884736) (32768) (32768) (-360448) (819200) (32768) (32768) t_17 = true := combine_splitY2 (by decide) c_13 c_16
private def t_18 : TwoVarTree := .splitX2 t_12 t_17
private theorem c_18 : checkTwoVarTree true (-65536) (884736) (65536) (32768) (-360448) (819200) (32768) (32768) t_18 = true := combine_splitX2 (by decide) c_12 c_17
private def t_19 : TwoVarTree := .splitY2 t_5 t_18
private theorem c_19 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-360448) (819200) (32768) (32768) t_19 = true := combine_splitY2 (by decide) c_5 c_18
private def t_20 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_20 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-294912) (802816) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .skip
private theorem c_21 : checkTwoVarTree true (-65536) (819200) (65536) (32768) (-294912) (835584) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leaf ⟨0,10⟩ ⟨166,-36⟩ ⟨9,-5⟩ 8)) (.splitX2 (.leafQ3 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 5)) (.leafQ3 5)))
private theorem c_22 : checkTwoVarTree true (-98304) (884736) (32768) (32768) (-311296) (835584) (16384) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY3 (.leafQ3 4) (.leafQ3 4))
private theorem c_23 : checkTwoVarTree true (-98304) (884736) (32768) (32768) (-278528) (835584) (16384) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX3 t_22 t_23
private theorem c_24 : checkTwoVarTree true (-98304) (884736) (32768) (32768) (-294912) (835584) (32768) (16384) t_24 = true := combine_splitX3 (by decide) c_22 c_23
private def t_25 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-10,-11⟩ 1) (.splitX3 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨-1,5⟩ ⟨92,-19⟩ ⟨0,0⟩ 6)) .skip))) (.splitY2 .skip (.splitX2 (.leaf ⟨-1,6⟩ ⟨80,0⟩ ⟨0,0⟩ 7) (.splitY2 (.splitY3 (.leaf ⟨-1,6⟩ ⟨76,-4⟩ ⟨0,0⟩ 7) .skip) (.leaf ⟨-1,6⟩ ⟨76,-2⟩ ⟨0,0⟩ 6)))))
private theorem c_25 : checkTwoVarTree true (-32768) (868352) (32768) (16384) (-311296) (835584) (16384) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-5,-6⟩ 1) (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) (.splitY2 .skip (.leaf ⟨-1,6⟩ ⟨70,0⟩ ⟨8,-3⟩ 3))))
private theorem c_26 : checkTwoVarTree true (-32768) (868352) (32768) (16384) (-278528) (835584) (16384) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX3 t_25 t_26
private theorem c_27 : checkTwoVarTree true (-32768) (868352) (32768) (16384) (-294912) (835584) (32768) (16384) t_27 = true := combine_splitX3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,3⟩ ⟨70,-7⟩ ⟨0,0⟩ 5) (.leaf ⟨0,2⟩ ⟨200,-30⟩ ⟨7,-4⟩ 3)) (.splitY2 (.leaf ⟨0,2⟩ ⟨61,-6⟩ ⟨0,0⟩ 5) (.leaf ⟨0,2⟩ ⟨204,-32⟩ ⟨3,-1⟩ 3)))
private theorem c_28 : checkTwoVarTree true (-32768) (901120) (32768) (16384) (-294912) (835584) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitY2 t_27 t_28
private theorem c_29 : checkTwoVarTree true (-32768) (884736) (32768) (32768) (-294912) (835584) (32768) (16384) t_29 = true := combine_splitY2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitX2 t_24 t_29
private theorem c_30 : checkTwoVarTree true (-65536) (884736) (65536) (32768) (-294912) (835584) (32768) (16384) t_30 = true := combine_splitX2 (by decide) c_24 c_29
private def t_31 : TwoVarTree := .splitY2 t_21 t_30
private theorem c_31 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-294912) (835584) (32768) (16384) t_31 = true := combine_splitY2 (by decide) c_21 c_30
private def t_32 : TwoVarTree := .splitY3 t_20 t_31
private theorem c_32 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-294912) (819200) (32768) (32768) t_32 = true := combine_splitY3 (by decide) c_20 c_31
private def t_33 : TwoVarTree := .splitX3 t_19 t_32
private theorem c_33 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-327680) (819200) (65536) (32768) t_33 = true := combine_splitX3 (by decide) c_19 c_32
private def t_34 : TwoVarTree := .splitX2 t_4 t_33
private theorem c_34 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (-327680) (819200) (65536) (32768) t_34 = true := combine_splitX2 (by decide) c_4 c_33
private def t_35 : TwoVarTree := (.splitY3 (.splitX2 (.leaf ⟨-2,5⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.splitY2 (.leaf ⟨-2,2⟩ ⟨200,-30⟩ ⟨3,-2⟩ 3) (.leaf ⟨-1,1⟩ ⟨104,-52⟩ ⟨0,0⟩ 2))) (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 5) (.leafQ3 2))))
private theorem c_35 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-360448) (819200) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-2,2⟩ ⟨200,-26⟩ ⟨1,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨96,-76⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitY3 (.leaf ⟨-1,1⟩ ⟨64,0⟩ ⟨0,0⟩ 2) (.leafQ3 3)) (.leaf ⟨-2,2⟩ ⟨200,-24⟩ ⟨1,-1⟩ 2)))
private theorem c_36 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-294912) (819200) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX3 t_35 t_36
private theorem c_37 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-327680) (819200) (65536) (32768) t_37 = true := combine_splitX3 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-3,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 8) (.leaf ⟨-3,5⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitY2 (.leaf ⟨-2,0⟩ ⟨212,-6⟩ ⟨1,-1⟩ 3) (.leaf ⟨-2,0⟩ ⟨212,-6⟩ ⟨1,-1⟩ 2)))
private theorem c_38 : checkTwoVarTree true (-196608) (1015808) (65536) (32768) (-327680) (819200) (65536) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY2 t_37 t_38
private theorem c_39 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-327680) (819200) (65536) (32768) t_39 = true := combine_splitY2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨3,-2⟩ 5) (.splitY2 (.leaf ⟨0,2⟩ ⟨208,-22⟩ ⟨2,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨5,-3⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 3) (.leafQ3 3))))
private theorem c_40 : checkTwoVarTree true (-98304) (933888) (32768) (16384) (-327680) (819200) (65536) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-2,2⟩ ⟨200,-20⟩ ⟨3,-2⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨5,-3⟩ 2)) (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 3))
private theorem c_41 : checkTwoVarTree true (-98304) (966656) (32768) (16384) (-327680) (819200) (65536) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY2 t_40 t_41
private theorem c_42 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-327680) (819200) (65536) (32768) t_42 = true := combine_splitY2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨67,-3⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨208,-16⟩ ⟨2,-1⟩ 3)) (.splitY2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨150,10⟩ ⟨1,-1⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨3,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-36⟩ ⟨5,-3⟩ 4)))
private theorem c_43 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-327680) (819200) (65536) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨2,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨204,-16⟩ ⟨1,-1⟩ 3))
private theorem c_44 : checkTwoVarTree true (-32768) (966656) (32768) (16384) (-327680) (819200) (65536) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitY2 t_43 t_44
private theorem c_45 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-327680) (819200) (65536) (32768) t_45 = true := combine_splitY2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := .splitX2 t_42 t_45
private theorem c_46 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-327680) (819200) (65536) (32768) t_46 = true := combine_splitX2 (by decide) c_42 c_45
private def t_47 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-2,2⟩ ⟨208,-16⟩ ⟨1,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨212,-28⟩ ⟨3,-2⟩ 2)) (.leaf ⟨0,0⟩ ⟨212,-24⟩ ⟨3,-2⟩ 2)) (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨5,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨208,-16⟩ ⟨1,-1⟩ 2)) (.leaf ⟨0,0⟩ ⟨208,-16⟩ ⟨2,-1⟩ 2)))
private theorem c_47 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (-327680) (819200) (65536) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitY2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-327680) (819200) (65536) (32768) t_48 = true := combine_splitY2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitX2 t_39 t_48
private theorem c_49 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (-327680) (819200) (65536) (32768) t_49 = true := combine_splitX2 (by decide) c_39 c_48
private def t_50 : TwoVarTree := .splitY2 t_34 t_49
private theorem c_50 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-327680) (819200) (65536) (32768) t_50 = true := combine_splitY2 (by decide) c_34 c_49
private def t_51 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 4) (.leafQ3 3)))) (.splitY2 .skip (.splitX2 (.leafQ3 3) .skip)))
private theorem c_51 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-360448) (884736) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.splitX3 (.leafQ3 2) (.leafQ3 2)))))
private theorem c_52 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-294912) (884736) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX3 t_51 t_52
private theorem c_53 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-327680) (884736) (65536) (32768) t_53 = true := combine_splitX3 (by decide) c_51 c_52
private def t_54 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 5) .skip)) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) (.splitX3 (.leafQ3 7) (.leafQ3 3)))) .skip)) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) .skip) (.splitY2 .skip (.splitX2 (.leaf ⟨0,2⟩ ⟨55,-6⟩ ⟨0,0⟩ 3) (.leaf ⟨0,2⟩ ⟨35,-6⟩ ⟨0,0⟩ 4)))))))) .skip)
private theorem c_54 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-360448) (884736) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .skip
private theorem c_55 : checkTwoVarTree true (-65536) (819200) (65536) (32768) (-294912) (868352) (32768) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 4)) (.splitY2 .skip (.leafQ3 3))) (.leafQ3 7))
private theorem c_56 : checkTwoVarTree true (-98304) (884736) (32768) (32768) (-294912) (868352) (32768) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨0,4⟩ ⟨200,-20⟩ ⟨2,-1⟩ 4) (.leafQ3 4)) (.splitY2 (.leaf ⟨-1,6⟩ ⟨80,0⟩ ⟨7,-3⟩ 4) (.leaf ⟨0,4⟩ ⟨204,-30⟩ ⟨2,-1⟩ 3)))) (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leafQ3 3)) (.splitY2 .skip (.leaf ⟨-1,3⟩ ⟨73,-8⟩ ⟨0,0⟩ 7)))))
private theorem c_57 : checkTwoVarTree true (-32768) (884736) (32768) (32768) (-311296) (868352) (16384) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 4) (.leaf ⟨0,4⟩ ⟨200,-20⟩ ⟨9,-5⟩ 5))) (.splitY2 .skip (.splitX2 (.leafQ3 3) (.splitX3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨67,-3⟩ ⟨0,0⟩ 5)))))
private theorem c_58 : checkTwoVarTree true (-32768) (884736) (32768) (32768) (-278528) (868352) (16384) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX3 t_57 t_58
private theorem c_59 : checkTwoVarTree true (-32768) (884736) (32768) (32768) (-294912) (868352) (32768) (16384) t_59 = true := combine_splitX3 (by decide) c_57 c_58
private def t_60 : TwoVarTree := .splitX2 t_56 t_59
private theorem c_60 : checkTwoVarTree true (-65536) (884736) (65536) (32768) (-294912) (868352) (32768) (16384) t_60 = true := combine_splitX2 (by decide) c_56 c_59
private def t_61 : TwoVarTree := .splitY2 t_55 t_60
private theorem c_61 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-294912) (868352) (32768) (16384) t_61 = true := combine_splitY2 (by decide) c_55 c_60
private def t_62 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leafQ3 4)) .skip))
private theorem c_62 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-294912) (901120) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY3 t_61 t_62
private theorem c_63 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-294912) (884736) (32768) (32768) t_63 = true := combine_splitY3 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitX3 t_54 t_63
private theorem c_64 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-327680) (884736) (65536) (32768) t_64 = true := combine_splitX3 (by decide) c_54 c_63
private def t_65 : TwoVarTree := .splitX2 t_53 t_64
private theorem c_65 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (-327680) (884736) (65536) (32768) t_65 = true := combine_splitX2 (by decide) c_53 c_64
private def t_66 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.splitX2 (.leaf ⟨-2,0⟩ ⟨200,-24⟩ ⟨3,-1⟩ 3) (.leaf ⟨-2,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 4)))
private theorem c_66 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-360448) (868352) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 2) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.leafQ3 2) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_67 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-360448) (901120) (32768) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY3 t_66 t_67
private theorem c_68 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-360448) (884736) (32768) (32768) t_68 = true := combine_splitY3 (by decide) c_66 c_67
private def t_69 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 4)) (.splitX2 (.leaf ⟨-2,0⟩ ⟨200,-24⟩ ⟨1,0⟩ 2) (.leaf ⟨-2,0⟩ ⟨200,-24⟩ ⟨1,-1⟩ 2))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leaf ⟨-2,0⟩ ⟨200,0⟩ ⟨3,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨1,0⟩ 3))))
private theorem c_69 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-294912) (884736) (32768) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitX3 t_68 t_69
private theorem c_70 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-327680) (884736) (65536) (32768) t_70 = true := combine_splitX3 (by decide) c_68 c_69
private def t_71 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.leafQ3 4) (.leaf ⟨0,0⟩ ⟨208,0⟩ ⟨3,-1⟩ 3)) (.splitX2 (.leafQ3 3) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)))) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)))
private theorem c_71 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-376832) (868352) (16384) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨11,-4⟩ 2)) (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨3,-2⟩ 2)) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 5)) (.leafQ3 8)))
private theorem c_72 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-344064) (868352) (16384) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitX3 t_71 t_72
private theorem c_73 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-360448) (868352) (32768) (16384) t_73 = true := combine_splitX3 (by decide) c_71 c_72
private def t_74 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨67,-3⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,2⟩ ⟨148,-10⟩ ⟨3,-1⟩ 4)) (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨59,-6⟩ ⟨0,0⟩ 3) (.leaf ⟨0,2⟩ ⟨55,-4⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨-2,4⟩ ⟨208,2⟩ ⟨1,-1⟩ 4)))
private theorem c_74 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-360448) (868352) (32768) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨40,-4⟩ ⟨2,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨140,-10⟩ ⟨3,-1⟩ 4))
private theorem c_75 : checkTwoVarTree true (-32768) (966656) (32768) (16384) (-360448) (868352) (32768) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitY2 t_74 t_75
private theorem c_76 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-360448) (868352) (32768) (16384) t_76 = true := combine_splitY2 (by decide) c_74 c_75
private def t_77 : TwoVarTree := .splitX2 t_73 t_76
private theorem c_77 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-360448) (868352) (32768) (16384) t_77 = true := combine_splitX2 (by decide) c_73 c_76
private def t_78 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 .skip (.leafQ3 4))) (.splitX2 (.leafQ3 2) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨15,-5⟩ 3))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leaf ⟨0,0⟩ ⟨184,-16⟩ ⟨2,-1⟩ 3))))
private theorem c_78 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-376832) (901120) (16384) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 6) (.leafQ3 4)) (.leafQ3 6))
private theorem c_79 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-344064) (901120) (16384) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitX3 t_78 t_79
private theorem c_80 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-360448) (901120) (32768) (16384) t_80 = true := combine_splitX3 (by decide) c_78 c_79
private def t_81 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitY3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 7)) (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨150,-10⟩ ⟨5,-3⟩ 3))) .skip)) (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,2⟩ ⟨210,24⟩ ⟨2,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨204,-16⟩ ⟨2,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨208,-8⟩ ⟨1,-1⟩ 3)) (.splitY2 (.splitX3 (.leaf ⟨0,4⟩ ⟨204,0⟩ ⟨8,-5⟩ 6) (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨1,-1⟩ 3))))
private theorem c_81 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-360448) (901120) (32768) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX2 t_80 t_81
private theorem c_82 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-360448) (901120) (32768) (16384) t_82 = true := combine_splitX2 (by decide) c_80 c_81
private def t_83 : TwoVarTree := .splitY3 t_77 t_82
private theorem c_83 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-360448) (884736) (32768) (32768) t_83 = true := combine_splitY3 (by decide) c_77 c_82
private def t_84 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨3,-2⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨184,0⟩ ⟨13,-5⟩ 4) (.leafQ3 5))) (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨3,-2⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨6,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨136,-8⟩ ⟨5,-3⟩ 5)) (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨2,-1⟩ 3)))
private theorem c_84 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (-360448) (884736) (32768) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitY2 t_83 t_84
private theorem c_85 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-360448) (884736) (32768) (32768) t_85 = true := combine_splitY2 (by decide) c_83 c_84
private def t_86 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 3)) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨5,-2⟩ 8) (.splitY2 (.leaf ⟨0,2⟩ ⟨208,0⟩ ⟨3,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨192,-28⟩ ⟨9,-5⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨3,-2⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨7,-3⟩ 2))))
private theorem c_86 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-294912) (868352) (32768) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨3,-2⟩ 3))
private theorem c_87 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (-294912) (868352) (32768) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitY2 t_86 t_87
private theorem c_88 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-294912) (868352) (32768) (16384) t_88 = true := combine_splitY2 (by decide) c_86 c_87
private def t_89 : TwoVarTree := (.splitX3 (.leafQ3 4) (.leafQ3 2))
private theorem c_89 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-294912) (901120) (32768) (16384) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨2,-1⟩ 6)) (.splitX2 (.leafQ3 4) (.splitX3 .skip (.splitY3 (.leaf ⟨0,2⟩ ⟨200,-8⟩ ⟨10,-3⟩ 3) .skip)))) (.splitX2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨11,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨40,0⟩ ⟨3,-1⟩ 3)))
private theorem c_90 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-311296) (901120) (16384) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leaf ⟨0,0⟩ ⟨200,-20⟩ ⟨5,-2⟩ 3)) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨11,-4⟩ 3)) (.splitY2 (.splitX2 (.leafQ3 2) (.splitX3 (.leafQ3 4) (.leafQ3 2))) (.leaf ⟨0,0⟩ ⟨176,-4⟩ ⟨11,-4⟩ 4)))
private theorem c_91 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-278528) (901120) (16384) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitX3 t_90 t_91
private theorem c_92 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-294912) (901120) (32768) (16384) t_92 = true := combine_splitX3 (by decide) c_90 c_91
private def t_93 : TwoVarTree := .splitX2 t_89 t_92
private theorem c_93 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-294912) (901120) (32768) (16384) t_93 = true := combine_splitX2 (by decide) c_89 c_92
private def t_94 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨7,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨3,-1⟩ 2)) (.splitY2 (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨3,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨3,-2⟩ 2)))
private theorem c_94 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (-294912) (901120) (32768) (16384) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitY2 t_93 t_94
private theorem c_95 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-294912) (901120) (32768) (16384) t_95 = true := combine_splitY2 (by decide) c_93 c_94
private def t_96 : TwoVarTree := .splitY3 t_88 t_95
private theorem c_96 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-294912) (884736) (32768) (32768) t_96 = true := combine_splitY3 (by decide) c_88 c_95
private def t_97 : TwoVarTree := .splitX3 t_85 t_96
private theorem c_97 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-327680) (884736) (65536) (32768) t_97 = true := combine_splitX3 (by decide) c_85 c_96
private def t_98 : TwoVarTree := .splitX2 t_70 t_97
private theorem c_98 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (-327680) (884736) (65536) (32768) t_98 = true := combine_splitX2 (by decide) c_70 c_97
private def t_99 : TwoVarTree := .splitY2 t_65 t_98
private theorem c_99 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-327680) (884736) (65536) (32768) t_99 = true := combine_splitY2 (by decide) c_65 c_98
private def t_100 : TwoVarTree := .splitY3 t_50 t_99
private theorem c_100 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-327680) (851968) (65536) (65536) t_100 = true := combine_splitY3 (by decide) c_50 c_99

def s3_tree_109 : TwoVarTree := t_100
theorem s3_cert_109 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-327680) (851968) (65536) (65536) s3_tree_109 = true := c_100

end DualSmale
