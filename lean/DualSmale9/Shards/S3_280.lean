import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,2⟩ ⟨65,-2⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,3⟩ ⟨200,-68⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨-1,5⟩ ⟨134,4⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,5⟩ ⟨204,-64⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨2,-1⟩ 4) (.leaf ⟨-1,1⟩ ⟨204,76⟩ ⟨0,0⟩ 3)))
private theorem c_0 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-327680) (819200) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨55,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨0,2⟩ ⟨55,-2⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨34,-1⟩ ⟨0,0⟩ 4)) .skip) (.splitY3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨34,-3⟩ ⟨0,0⟩ 3)))))
private theorem c_1 : checkTwoVarTree true (16384) (933888) (16384) (16384) (-360448) (884736) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨55,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,12⟩ ⟨188,-18⟩ ⟨5,-6⟩ 5)) (.leaf ⟨0,1⟩ ⟨32,0⟩ ⟨0,0⟩ 4)) .skip) (.splitY3 (.leaf ⟨0,2⟩ ⟨73,-8⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨33,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨0,2⟩ ⟨61,-2⟩ ⟨0,0⟩ 3)))))
private theorem c_2 : checkTwoVarTree true (49152) (933888) (16384) (16384) (-360448) (884736) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-360448) (884736) (32768) (32768) t_3 = true := combine_splitX2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨59,-2⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨28,-1⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,2⟩ ⟨73,-9⟩ ⟨0,0⟩ 5))) (.splitY3 (.leaf ⟨0,0⟩ ⟨208,0⟩ ⟨2,-1⟩ 3) (.splitX3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,2⟩ ⟨152,-12⟩ ⟨5,-3⟩ 3))))
private theorem c_4 : checkTwoVarTree true (16384) (933888) (16384) (16384) (-294912) (884736) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨55,-4⟩ ⟨0,0⟩ 4) (.leaf ⟨0,2⟩ ⟨55,-2⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,2⟩ ⟨71,-7⟩ ⟨0,0⟩ 6))) (.splitY3 (.leaf ⟨0,0⟩ ⟨150,-8⟩ ⟨1,-1⟩ 3) (.splitX3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,2⟩ ⟨150,-10⟩ ⟨1,-1⟩ 3))))
private theorem c_5 : checkTwoVarTree true (49152) (933888) (16384) (16384) (-294912) (884736) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-294912) (884736) (32768) (32768) t_6 = true := combine_splitX2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitX3 t_3 t_6
private theorem c_7 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-327680) (884736) (65536) (32768) t_7 = true := combine_splitX3 (by decide) c_3 c_6
private def t_8 : TwoVarTree := .splitY3 t_0 t_7
private theorem c_8 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-327680) (851968) (65536) (65536) t_8 = true := combine_splitY3 (by decide) c_0 c_7
private def t_9 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨144,-10⟩ ⟨5,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨192,84⟩ ⟨2,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨5,-3⟩ 6))
private theorem c_9 : checkTwoVarTree true (32768) (966656) (32768) (16384) (-327680) (819200) (65536) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,2⟩ ⟨204,20⟩ ⟨1,0⟩ 3))) (.leaf ⟨0,2⟩ ⟨204,20⟩ ⟨1,-1⟩ 5)) (.splitY2 (.splitY3 (.leaf ⟨0,4⟩ ⟨154,-4⟩ ⟨4,-3⟩ 3) (.splitX3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 6) (.leaf ⟨0,1⟩ ⟨67,-3⟩ ⟨0,0⟩ 3))) (.leaf ⟨0,2⟩ ⟨148,-4⟩ ⟨0,-1⟩ 8)))
private theorem c_10 : checkTwoVarTree true (32768) (966656) (32768) (16384) (-360448) (884736) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,2⟩ ⟨152,-12⟩ ⟨3,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨2,-1⟩ 3)) (.splitY2 (.leaf ⟨0,2⟩ ⟨150,-10⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨150,-10⟩ ⟨1,-1⟩ 3)))
private theorem c_11 : checkTwoVarTree true (32768) (966656) (32768) (16384) (-294912) (884736) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX3 t_10 t_11
private theorem c_12 : checkTwoVarTree true (32768) (966656) (32768) (16384) (-327680) (884736) (65536) (32768) t_12 = true := combine_splitX3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitY3 t_9 t_12
private theorem c_13 : checkTwoVarTree true (32768) (966656) (32768) (16384) (-327680) (851968) (65536) (65536) t_13 = true := combine_splitY3 (by decide) c_9 c_12
private def t_14 : TwoVarTree := .splitY2 t_8 t_13
private theorem c_14 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-327680) (851968) (65536) (65536) t_14 = true := combine_splitY2 (by decide) c_8 c_13
private def t_15 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,2⟩ ⟨38,-7⟩ ⟨0,0⟩ 4) (.leaf ⟨0,3⟩ ⟨200,-72⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨0,4⟩ ⟨73,-12⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨67,-3⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨-2,1⟩ ⟨212,84⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨204,76⟩ ⟨0,0⟩ 3)))
private theorem c_15 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-327680) (819200) (65536) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,4⟩ ⟨67,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,2⟩ ⟨55,0⟩ ⟨0,0⟩ 4)) .skip) (.splitY3 (.leaf ⟨0,1⟩ ⟨33,0⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨55,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨0,2⟩ ⟨55,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨0,2⟩ ⟨55,0⟩ ⟨0,0⟩ 3)))))
private theorem c_16 : checkTwoVarTree true (81920) (933888) (16384) (16384) (-360448) (884736) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨16,-1⟩ ⟨0,0⟩ 4) (.leaf ⟨0,3⟩ ⟨42,-8⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,6⟩ ⟨97,-28⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.leaf ⟨0,5⟩ ⟨140,-12⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨55,0⟩ ⟨0,0⟩ 3)) (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨55,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨0,2⟩ ⟨55,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,2⟩ ⟨55,0⟩ ⟨0,0⟩ 3)))))
private theorem c_17 : checkTwoVarTree true (114688) (933888) (16384) (16384) (-360448) (884736) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX2 t_16 t_17
private theorem c_18 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-360448) (884736) (32768) (32768) t_18 = true := combine_splitX2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,2⟩ ⟨73,-9⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,4⟩ ⟨73,-12⟩ ⟨0,0⟩ 4) (.leaf ⟨0,4⟩ ⟨74,-9⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨29,0⟩ ⟨0,0⟩ 7))) (.splitY3 (.leaf ⟨0,0⟩ ⟨150,26⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,2⟩ ⟨73,-9⟩ ⟨0,0⟩ 7)))
private theorem c_19 : checkTwoVarTree true (81920) (933888) (16384) (16384) (-294912) (884736) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨35,-2⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨37,-4⟩ ⟨0,0⟩ 4) (.leaf ⟨0,2⟩ ⟨39,-4⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨28,0⟩ ⟨0,0⟩ 5))) (.splitY3 (.leaf ⟨-4,11⟩ ⟨218,-44⟩ ⟨7,-6⟩ 3) (.leaf ⟨0,1⟩ ⟨35,-3⟩ ⟨0,0⟩ 5)))
private theorem c_20 : checkTwoVarTree true (114688) (933888) (16384) (16384) (-294912) (884736) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX2 t_19 t_20
private theorem c_21 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-294912) (884736) (32768) (32768) t_21 = true := combine_splitX2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .splitX3 t_18 t_21
private theorem c_22 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-327680) (884736) (65536) (32768) t_22 = true := combine_splitX3 (by decide) c_18 c_21
private def t_23 : TwoVarTree := .splitY3 t_15 t_22
private theorem c_23 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-327680) (851968) (65536) (65536) t_23 = true := combine_splitY3 (by decide) c_15 c_22
private def t_24 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-2,1⟩ ⟨212,80⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨212,40⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨204,-48⟩ ⟨2,-1⟩ 3))
private theorem c_24 : checkTwoVarTree true (98304) (966656) (32768) (16384) (-327680) (819200) (65536) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,2⟩ ⟨212,8⟩ ⟨1,-1⟩ 3) (.splitX3 (.leaf ⟨0,1⟩ ⟨34,-1⟩ ⟨0,0⟩ 5) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨0,1⟩ ⟨64,-1⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨-2,2⟩ ⟨212,48⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨0,1⟩ ⟨33,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4)))
private theorem c_25 : checkTwoVarTree true (98304) (966656) (32768) (16384) (-360448) (884736) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-2,4⟩ ⟨214,-14⟩ ⟨2,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨148,18⟩ ⟨3,-1⟩ 3)) (.splitY2 (.leaf ⟨0,1⟩ ⟨67,-3⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨204,84⟩ ⟨2,-1⟩ 3)))
private theorem c_26 : checkTwoVarTree true (98304) (966656) (32768) (16384) (-294912) (884736) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX3 t_25 t_26
private theorem c_27 : checkTwoVarTree true (98304) (966656) (32768) (16384) (-327680) (884736) (65536) (32768) t_27 = true := combine_splitX3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitY3 t_24 t_27
private theorem c_28 : checkTwoVarTree true (98304) (966656) (32768) (16384) (-327680) (851968) (65536) (65536) t_28 = true := combine_splitY3 (by decide) c_24 c_27
private def t_29 : TwoVarTree := .splitY2 t_23 t_28
private theorem c_29 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-327680) (851968) (65536) (65536) t_29 = true := combine_splitY2 (by decide) c_23 c_28
private def t_30 : TwoVarTree := .splitX2 t_14 t_29
private theorem c_30 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-327680) (851968) (65536) (65536) t_30 = true := combine_splitX2 (by decide) c_14 c_29
private def t_31 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨208,4⟩ ⟨2,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨1,-1⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨140,42⟩ ⟨3,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨148,86⟩ ⟨3,1⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨6,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨3,-1⟩ 3))))
private theorem c_31 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-327680) (851968) (65536) (65536) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨1,-1⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨204,-16⟩ ⟨2,-1⟩ 2)))
private theorem c_32 : checkTwoVarTree true (32768) (1032192) (32768) (16384) (-327680) (851968) (65536) (65536) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (32768) (1015808) (32768) (32768) (-327680) (851968) (65536) (65536) t_33 = true := combine_splitY2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨184,84⟩ ⟨3,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨204,28⟩ ⟨2,-1⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨204,84⟩ ⟨2,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨208,-32⟩ ⟨2,-1⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨5,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨5,-3⟩ 3))))
private theorem c_34 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-327680) (851968) (65536) (65536) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨208,-24⟩ ⟨4,-3⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨184,84⟩ ⟨2,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨1,-1⟩ 2)))
private theorem c_35 : checkTwoVarTree true (98304) (1032192) (32768) (16384) (-327680) (851968) (65536) (65536) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitY2 t_34 t_35
private theorem c_36 : checkTwoVarTree true (98304) (1015808) (32768) (32768) (-327680) (851968) (65536) (65536) t_36 = true := combine_splitY2 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .splitX2 t_33 t_36
private theorem c_37 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-327680) (851968) (65536) (65536) t_37 = true := combine_splitX2 (by decide) c_33 c_36
private def t_38 : TwoVarTree := .splitY2 t_30 t_37
private theorem c_38 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-327680) (851968) (65536) (65536) t_38 = true := combine_splitY2 (by decide) c_30 c_37
private def t_39 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,2⟩ ⟨55,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,3⟩ ⟨200,-72⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,5⟩ ⟨176,-40⟩ ⟨0,0⟩ 6)) (.splitX2 (.leaf ⟨-1,2⟩ ⟨212,20⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨212,72⟩ ⟨0,0⟩ 3)))
private theorem c_39 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-327680) (819200) (65536) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,12⟩ ⟨158,-16⟩ ⟨0,0⟩ 6) (.leaf ⟨0,3⟩ ⟨50,-18⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,4⟩ ⟨63,-4⟩ ⟨0,0⟩ 3)) (.splitY2 .skip (.leaf ⟨0,6⟩ ⟨79,-16⟩ ⟨0,0⟩ 3))))) (.splitY3 (.leaf ⟨-1,7⟩ ⟨186,-14⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨33,-4⟩ ⟨0,0⟩ 6) (.leaf ⟨0,8⟩ ⟨190,-8⟩ ⟨-1,-3⟩ 5)) (.leaf ⟨0,2⟩ ⟨55,0⟩ ⟨0,0⟩ 7))))
private theorem c_40 : checkTwoVarTree true (147456) (933888) (16384) (16384) (-360448) (884736) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,3⟩ ⟨37,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨19,-3⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,6⟩ ⟨79,-16⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,12⟩ ⟨164,-32⟩ ⟨0,0⟩ 5)))) (.splitY3 (.leaf ⟨0,5⟩ ⟨148,-12⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,4⟩ ⟨200,-4⟩ ⟨-2,-7⟩ 5) (.leaf ⟨-2,4⟩ ⟨212,84⟩ ⟨3,-9⟩ 4)) (.leaf ⟨0,2⟩ ⟨55,0⟩ ⟨0,0⟩ 4))))
private theorem c_41 : checkTwoVarTree true (180224) (933888) (16384) (16384) (-360448) (884736) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX2 t_40 t_41
private theorem c_42 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-360448) (884736) (32768) (32768) t_42 = true := combine_splitX2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,2⟩ ⟨73,-9⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨-1,12⟩ ⟨180,-32⟩ ⟨0,0⟩ 3) (.leaf ⟨0,6⟩ ⟨82,-23⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,2⟩ ⟨55,0⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 5)))
private theorem c_43 : checkTwoVarTree true (147456) (933888) (16384) (16384) (-294912) (884736) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,5⟩ ⟨214,16⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,3⟩ ⟨44,-10⟩ ⟨0,0⟩ 3) (.leaf ⟨-5,11⟩ ⟨180,36⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,2⟩ ⟨55,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨-2,7⟩ ⟨200,36⟩ ⟨0,0⟩ 5))
private theorem c_44 : checkTwoVarTree true (180224) (933888) (16384) (16384) (-294912) (884736) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitX2 t_43 t_44
private theorem c_45 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-294912) (884736) (32768) (32768) t_45 = true := combine_splitX2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := .splitX3 t_42 t_45
private theorem c_46 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-327680) (884736) (65536) (32768) t_46 = true := combine_splitX3 (by decide) c_42 c_45
private def t_47 : TwoVarTree := .splitY3 t_39 t_46
private theorem c_47 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-327680) (851968) (65536) (65536) t_47 = true := combine_splitY3 (by decide) c_39 c_46
private def t_48 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨212,72⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,2⟩ ⟨212,4⟩ ⟨0,0⟩ 2)) (.leaf ⟨-1,2⟩ ⟨212,4⟩ ⟨0,0⟩ 3))
private theorem c_48 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-327680) (819200) (65536) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,8⟩ ⟨218,32⟩ ⟨8,-5⟩ 4) (.splitX3 (.leaf ⟨0,3⟩ ⟨100,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6) (.leaf ⟨0,1⟩ ⟨32,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨0,1⟩ ⟨66,-1⟩ ⟨0,0⟩ 3)))
private theorem c_49 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-360448) (884736) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitX2 (.leaf ⟨-1,2⟩ ⟨152,-20⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,1⟩ ⟨148,-20⟩ ⟨0,0⟩ 4))
private theorem c_50 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-294912) (884736) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitX3 t_49 t_50
private theorem c_51 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-327680) (884736) (65536) (32768) t_51 = true := combine_splitX3 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitY3 t_48 t_51
private theorem c_52 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-327680) (851968) (65536) (65536) t_52 = true := combine_splitY3 (by decide) c_48 c_51
private def t_53 : TwoVarTree := .splitY2 t_47 t_52
private theorem c_53 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-327680) (851968) (65536) (65536) t_53 = true := combine_splitY2 (by decide) c_47 c_52
private def t_54 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,4⟩ ⟨204,40⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,2⟩ ⟨212,40⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,1⟩ ⟨200,24⟩ ⟨0,0⟩ 2) (.leaf ⟨0,1⟩ ⟨200,-24⟩ ⟨0,0⟩ 2)))
private theorem c_54 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-327680) (819200) (65536) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY3 (.leaf ⟨-1,9⟩ ⟨146,-2⟩ ⟨0,0⟩ 8) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨128,24⟩ ⟨-1,-7⟩ 3)) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨132,20⟩ ⟨-1,-7⟩ 3))) (.splitX2 (.leaf ⟨0,2⟩ ⟨33,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,1⟩ ⟨16,0⟩ ⟨0,0⟩ 4))))
private theorem c_55 : checkTwoVarTree true (212992) (925696) (16384) (8192) (-360448) (884736) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitY3 (.leaf ⟨0,1⟩ ⟨34,-1⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨208,84⟩ ⟨2,-9⟩ 3) (.leaf ⟨0,0⟩ ⟨162,16⟩ ⟨-1,-7⟩ 3)) (.leaf ⟨0,2⟩ ⟨57,2⟩ ⟨0,0⟩ 3)))
private theorem c_56 : checkTwoVarTree true (212992) (942080) (16384) (8192) (-360448) (884736) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitY2 t_55 t_56
private theorem c_57 : checkTwoVarTree true (212992) (933888) (16384) (16384) (-360448) (884736) (32768) (32768) t_57 = true := combine_splitY2 (by decide) c_55 c_56
private def t_58 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,2⟩ ⟨35,-4⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨66,0⟩ ⟨-1,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨-1,-3⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨78,0⟩ ⟨-1,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨72,32⟩ ⟨1,-4⟩ 3)))) (.splitY3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨168,52⟩ ⟨1,-7⟩ 4) (.leaf ⟨0,2⟩ ⟨66,-1⟩ ⟨0,0⟩ 3))))
private theorem c_58 : checkTwoVarTree true (245760) (933888) (16384) (16384) (-360448) (884736) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX2 t_57 t_58
private theorem c_59 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-360448) (884736) (32768) (32768) t_59 = true := combine_splitX2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨-1,4⟩ ⟨204,40⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨-1,10⟩ ⟨212,14⟩ ⟨0,0⟩ 4) (.leaf ⟨0,2⟩ ⟨61,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨0,1⟩ ⟨34,-1⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨-1,2⟩ ⟨212,56⟩ ⟨0,0⟩ 2) (.leaf ⟨0,2⟩ ⟨55,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)))
private theorem c_60 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-294912) (884736) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitX3 t_59 t_60
private theorem c_61 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-327680) (884736) (65536) (32768) t_61 = true := combine_splitX3 (by decide) c_59 c_60
private def t_62 : TwoVarTree := .splitY3 t_54 t_61
private theorem c_62 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-327680) (851968) (65536) (65536) t_62 = true := combine_splitY3 (by decide) c_54 c_61
private def t_63 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨200,40⟩ ⟨0,0⟩ 3) (.leaf ⟨-2,3⟩ ⟨212,72⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨-1,8⟩ ⟨212,-8⟩ ⟨0,0⟩ 6) (.leaf ⟨-1,2⟩ ⟨144,28⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨0,2⟩ ⟨71,-7⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨200,36⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨212,60⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨148,44⟩ ⟨0,0⟩ 3))))
private theorem c_63 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-327680) (851968) (65536) (65536) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitY2 t_62 t_63
private theorem c_64 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-327680) (851968) (65536) (65536) t_64 = true := combine_splitY2 (by decide) c_62 c_63
private def t_65 : TwoVarTree := .splitX2 t_53 t_64
private theorem c_65 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-327680) (851968) (65536) (65536) t_65 = true := combine_splitX2 (by decide) c_53 c_64
private def t_66 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨-1,2⟩ ⟨212,-12⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨208,16⟩ ⟨2,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨204,76⟩ ⟨3,-2⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨184,84⟩ ⟨2,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨212,8⟩ ⟨3,-2⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨200,8⟩ ⟨5,-3⟩ 5) (.leaf ⟨0,0⟩ ⟨212,-20⟩ ⟨4,-3⟩ 2))))
private theorem c_66 : checkTwoVarTree true (163840) (1015808) (32768) (32768) (-327680) (851968) (65536) (65536) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨200,40⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨154,-48⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨212,-24⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨200,8⟩ ⟨5,-3⟩ 6))) (.splitY3 (.leaf ⟨0,1⟩ ⟨212,48⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨204,40⟩ ⟨3,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨204,-60⟩ ⟨1,-2⟩ 2))))
private theorem c_67 : checkTwoVarTree true (229376) (1015808) (32768) (32768) (-327680) (851968) (65536) (65536) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitX2 t_66 t_67
private theorem c_68 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (-327680) (851968) (65536) (65536) t_68 = true := combine_splitX2 (by decide) c_66 c_67
private def t_69 : TwoVarTree := .splitY2 t_65 t_68
private theorem c_69 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-327680) (851968) (65536) (65536) t_69 = true := combine_splitY2 (by decide) c_65 c_68
private def t_70 : TwoVarTree := .splitX2 t_38 t_69
private theorem c_70 : checkTwoVarTree true (131072) (983040) (131072) (65536) (-327680) (851968) (65536) (65536) t_70 = true := combine_splitX2 (by decide) c_38 c_69

def s3_tree_280 : TwoVarTree := t_70
theorem s3_cert_280 : checkTwoVarTree true (131072) (983040) (131072) (65536) (-327680) (851968) (65536) (65536) s3_tree_280 = true := c_70

end DualSmale
