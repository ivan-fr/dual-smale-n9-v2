import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,6⟩ ⟨176,-42⟩ ⟨1,0⟩ 3) (.leaf ⟨0,1⟩ ⟨174,14⟩ ⟨1,-2⟩ 4)) (.splitY2 (.leaf ⟨0,1⟩ ⟨172,16⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨190,4⟩ ⟨1,-1⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨202,22⟩ ⟨1,-2⟩ 8) (.leaf ⟨0,1⟩ ⟨216,82⟩ ⟨1,-1⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨176,72⟩ ⟨1,-1⟩ 3))))
private theorem c_0 : checkTwoVarTree true (294912) (999424) (32768) (16384) (-983040) (294912) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨196,-8⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨182,30⟩ ⟨1,-1⟩ 3)) (.splitY2 (.leaf ⟨0,1⟩ ⟨162,16⟩ ⟨1,-2⟩ 5) (.leaf ⟨0,1⟩ ⟨208,48⟩ ⟨1,-2⟩ 3)))
private theorem c_1 : checkTwoVarTree true (294912) (999424) (32768) (16384) (-1015808) (360448) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨154,32⟩ ⟨1,-2⟩ 5) (.leaf ⟨0,1⟩ ⟨150,0⟩ ⟨0,-3⟩ 4)) (.splitX3 (.leaf ⟨0,1⟩ ⟨78,-18⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,25⟩ ⟨144,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨2,4⟩ ⟨212,-10⟩ ⟨1,0⟩ 2)) (.leaf ⟨0,1⟩ ⟨218,44⟩ ⟨1,-1⟩ 4))
private theorem c_2 : checkTwoVarTree true (294912) (999424) (32768) (16384) (-950272) (360448) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (294912) (999424) (32768) (16384) (-983040) (360448) (65536) (32768) t_3 = true := combine_splitX3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitY3 t_0 t_3
private theorem c_4 : checkTwoVarTree true (294912) (999424) (32768) (16384) (-983040) (327680) (65536) (65536) t_4 = true := combine_splitY3 (by decide) c_0 c_3
private def t_5 : TwoVarTree := .skip
private theorem c_5 : checkTwoVarTree true (294912) (1032192) (32768) (16384) (-983040) (327680) (65536) (65536) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (294912) (1015808) (32768) (32768) (-983040) (327680) (65536) (65536) t_6 = true := combine_splitY2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,25⟩ ⟨120,-2⟩ ⟨0,0⟩ 6) .skip) (.splitY2 (.leaf ⟨0,1⟩ ⟨202,0⟩ ⟨1,-2⟩ 4) .skip)) (.splitX2 (.leaf ⟨0,0⟩ ⟨192,76⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨212,90⟩ ⟨1,-1⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨216,20⟩ ⟨1,-1⟩ 3) (.splitY2 (.leaf ⟨0,1⟩ ⟨218,10⟩ ⟨1,-1⟩ 2) .skip)) (.splitX2 (.leaf ⟨0,1⟩ ⟨218,90⟩ ⟨1,-1⟩ 7) (.leaf ⟨0,2⟩ ⟨182,86⟩ ⟨1,-1⟩ 3)))) .skip)
private theorem c_7 : checkTwoVarTree true (360448) (1015808) (32768) (32768) (-983040) (327680) (65536) (65536) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (-983040) (327680) (65536) (65536) t_8 = true := combine_splitX2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)))) .skip)
private theorem c_9 : checkTwoVarTree true (294912) (1015808) (32768) (32768) (-851968) (327680) (65536) (65536) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 7) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))) .skip)
private theorem c_10 : checkTwoVarTree true (360448) (1015808) (32768) (32768) (-851968) (327680) (65536) (65536) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (-851968) (327680) (65536) (65536) t_11 = true := combine_splitX2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitX3 t_8 t_11
private theorem c_12 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (-917504) (327680) (131072) (65536) t_12 = true := combine_splitX3 (by decide) c_8 c_11
private def t_13 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,3⟩ ⟨16,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,25⟩ ⟨128,-16⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨170,2⟩ ⟨0,-3⟩ 4)) (.splitX3 (.leaf ⟨2,10⟩ ⟨150,-48⟩ ⟨0,-1⟩ 3) (.splitX2 (.leaf ⟨0,1⟩ ⟨128,10⟩ ⟨0,-3⟩ 4) (.leaf ⟨1,0⟩ ⟨130,-84⟩ ⟨0,-1⟩ 2)))) (.leaf ⟨0,4⟩ ⟨174,-76⟩ ⟨0,-1⟩ 4)) (.leaf ⟨1,1⟩ ⟨156,-86⟩ ⟨0,-1⟩ 5)))
private theorem c_13 : checkTwoVarTree true (294912) (999424) (32768) (16384) (-983040) (425984) (65536) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨2,2⟩ ⟨218,-56⟩ ⟨-1,-4⟩ 4) (.splitX3 .skip (.leaf ⟨1,2⟩ ⟨154,-30⟩ ⟨-1,-3⟩ 4))) (.leaf ⟨0,5⟩ ⟨184,-72⟩ ⟨0,-1⟩ 5)) (.splitY2 (.leaf ⟨0,1⟩ ⟨168,82⟩ ⟨2,-3⟩ 3) (.leaf ⟨0,1⟩ ⟨204,-4⟩ ⟨-1,-4⟩ 5))))
private theorem c_14 : checkTwoVarTree true (294912) (999424) (32768) (16384) (-983040) (491520) (65536) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitY3 t_13 t_14
private theorem c_15 : checkTwoVarTree true (294912) (999424) (32768) (16384) (-983040) (458752) (65536) (65536) t_15 = true := combine_splitY3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .skip
private theorem c_16 : checkTwoVarTree true (294912) (1032192) (32768) (16384) (-983040) (458752) (65536) (65536) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (294912) (1015808) (32768) (32768) (-983040) (458752) (65536) (65536) t_17 = true := combine_splitY2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨218,-6⟩ ⟨1,-2⟩ 3) (.leaf ⟨2,13⟩ ⟨132,0⟩ ⟨0,0⟩ 8))) (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨208,66⟩ ⟨1,-1⟩ 3) .skip) (.leaf ⟨-1,2⟩ ⟨174,6⟩ ⟨0,-1⟩ 4)))) .skip)
private theorem c_18 : checkTwoVarTree true (360448) (1015808) (32768) (32768) (-983040) (458752) (65536) (65536) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (-983040) (458752) (65536) (65536) t_19 = true := combine_splitX2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨212,-44⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-1⟩ 5)) (.leaf ⟨-5,13⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_20 : checkTwoVarTree true (294912) (999424) (32768) (16384) (-851968) (425984) (65536) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,4⟩ ⟨160,-70⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,3⟩ ⟨198,-78⟩ ⟨0,-1⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨-1,4⟩ ⟨184,-48⟩ ⟨0,-1⟩ 3) (.leaf ⟨-1,4⟩ ⟨168,-44⟩ ⟨0,-1⟩ 5)) (.leaf ⟨0,1⟩ ⟨218,86⟩ ⟨0,-4⟩ 7))) (.splitX2 (.leaf ⟨0,0⟩ ⟨176,48⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨156,-4⟩ ⟨-1,-1⟩ 4)))
private theorem c_21 : checkTwoVarTree true (294912) (999424) (32768) (16384) (-851968) (491520) (65536) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY3 t_20 t_21
private theorem c_22 : checkTwoVarTree true (294912) (999424) (32768) (16384) (-851968) (458752) (65536) (65536) t_22 = true := combine_splitY3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .skip
private theorem c_23 : checkTwoVarTree true (294912) (1032192) (32768) (16384) (-851968) (458752) (65536) (65536) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (294912) (1015808) (32768) (32768) (-851968) (458752) (65536) (65536) t_24 = true := combine_splitY2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨144,16⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨212,42⟩ ⟨0,-1⟩ 3)) (.leaf ⟨-2,7⟩ ⟨64,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨184,-54⟩ ⟨0,-1⟩ 3) .skip) (.leaf ⟨-1,4⟩ ⟨212,36⟩ ⟨0,-1⟩ 4)) (.leaf ⟨0,0⟩ ⟨200,84⟩ ⟨0,-1⟩ 3))) .skip)
private theorem c_25 : checkTwoVarTree true (360448) (1015808) (32768) (32768) (-851968) (458752) (65536) (65536) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX2 t_24 t_25
private theorem c_26 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (-851968) (458752) (65536) (65536) t_26 = true := combine_splitX2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitX3 t_19 t_26
private theorem c_27 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (-917504) (458752) (131072) (65536) t_27 = true := combine_splitX3 (by decide) c_19 c_26
private def t_28 : TwoVarTree := .splitY3 t_12 t_27
private theorem c_28 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (-917504) (393216) (131072) (131072) t_28 = true := combine_splitY3 (by decide) c_12 c_27

def s3_tree_217 : TwoVarTree := t_28
theorem s3_cert_217 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (-917504) (393216) (131072) (131072) s3_tree_217 = true := c_28

end DualSmale
