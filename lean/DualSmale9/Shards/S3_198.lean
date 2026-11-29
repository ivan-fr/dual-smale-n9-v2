import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (131072) (655360) (131072) (131072) (-917504) (393216) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree true (393216) (655360) (131072) (131072) (-983040) (327680) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .skip
private theorem c_2 : checkTwoVarTree true (393216) (589824) (131072) (65536) (-851968) (327680) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_3 : checkTwoVarTree true (327680) (720896) (65536) (65536) (-851968) (327680) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_4 : checkTwoVarTree true (458752) (688128) (65536) (32768) (-851968) (294912) (65536) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨128,0⟩ ⟨9,-51⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨12,-51⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨132,0⟩ ⟨19,-83⟩ ⟨0,0⟩ 7) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨20,-87⟩ ⟨0,0⟩ 2))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_5 : checkTwoVarTree true (425984) (753664) (32768) (32768) (-851968) (294912) (65536) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨15,-49⟩ ⟨0,0⟩ 7)) (.splitY2 (.leaf ⟨64,0⟩ ⟨9,-24⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨7,-83⟩ ⟨0,0⟩ 6))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_6 : checkTwoVarTree true (491520) (737280) (32768) (16384) (-851968) (294912) (65536) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨112,-4⟩ ⟨16,-71⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨122,2⟩ ⟨25,-86⟩ ⟨0,0⟩ 2))) (.leaf ⟨128,0⟩ ⟨23,-78⟩ ⟨0,0⟩ 5)) (.splitY2 (.leaf ⟨128,0⟩ ⟨5,-80⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨104,-8⟩ ⟨58,-185⟩ ⟨1,0⟩ 4) (.splitX3 (.leaf ⟨126,-16⟩ ⟨5,-128⟩ ⟨0,0⟩ 8) (.leaf ⟨120,0⟩ ⟨40,-121⟩ ⟨0,0⟩ 2))))) (.leaf ⟨128,0⟩ ⟨28,-89⟩ ⟨0,0⟩ 3))
private theorem c_7 : checkTwoVarTree true (491520) (770048) (32768) (16384) (-851968) (294912) (65536) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-851968) (294912) (65536) (32768) t_8 = true := combine_splitY2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .splitX2 t_5 t_8
private theorem c_9 : checkTwoVarTree true (458752) (753664) (65536) (32768) (-851968) (294912) (65536) (32768) t_9 = true := combine_splitX2 (by decide) c_5 c_8
private def t_10 : TwoVarTree := .splitY2 t_4 t_9
private theorem c_10 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-851968) (294912) (65536) (32768) t_10 = true := combine_splitY2 (by decide) c_4 c_9
private def t_11 : TwoVarTree := .skip
private theorem c_11 : checkTwoVarTree true (458752) (688128) (65536) (32768) (-884736) (360448) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .skip
private theorem c_12 : checkTwoVarTree true (425984) (753664) (32768) (32768) (-884736) (360448) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX3 .skip (.leaf ⟨118,0⟩ ⟨30,-81⟩ ⟨0,0⟩ 3)))) (.splitX2 (.splitY2 (.splitX3 .skip (.leaf ⟨66,0⟩ ⟨14,-47⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨31,102⟩ ⟨128,0⟩ ⟨0,1⟩ 3))) (.splitY2 (.splitX3 .skip (.leaf ⟨23,108⟩ ⟨160,20⟩ ⟨0,1⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨64,-4⟩ ⟨3,-72⟩ ⟨0,0⟩ 6)) (.leaf ⟨112,-8⟩ ⟨25,-121⟩ ⟨0,0⟩ 3)))))
private theorem c_13 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-884736) (344064) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨15,77⟩ ⟨214,24⟩ ⟨1,1⟩ 3))) (.splitY2 (.leaf ⟨3,107⟩ ⟨160,34⟩ ⟨0,1⟩ 5) (.leaf ⟨112,-14⟩ ⟨3,-128⟩ ⟨0,0⟩ 4)))))
private theorem c_14 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-884736) (376832) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitY3 t_13 t_14
private theorem c_15 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-884736) (360448) (32768) (32768) t_15 = true := combine_splitY3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitX2 t_12 t_15
private theorem c_16 : checkTwoVarTree true (458752) (753664) (65536) (32768) (-884736) (360448) (32768) (32768) t_16 = true := combine_splitX2 (by decide) c_12 c_15
private def t_17 : TwoVarTree := .splitY2 t_11 t_16
private theorem c_17 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-884736) (360448) (32768) (32768) t_17 = true := combine_splitY2 (by decide) c_11 c_16
private def t_18 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)
private theorem c_18 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-819200) (360448) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX3 t_17 t_18
private theorem c_19 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-851968) (360448) (65536) (32768) t_19 = true := combine_splitX3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitY3 t_10 t_19
private theorem c_20 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-851968) (327680) (65536) (65536) t_20 = true := combine_splitY3 (by decide) c_10 c_19
private def t_21 : TwoVarTree := .splitX2 t_3 t_20
private theorem c_21 : checkTwoVarTree true (393216) (720896) (131072) (65536) (-851968) (327680) (65536) (65536) t_21 = true := combine_splitX2 (by decide) c_3 c_20
private def t_22 : TwoVarTree := .splitY2 t_2 t_21
private theorem c_22 : checkTwoVarTree true (393216) (655360) (131072) (131072) (-851968) (327680) (65536) (65536) t_22 = true := combine_splitY2 (by decide) c_2 c_21
private def t_23 : TwoVarTree := .splitX3 t_1 t_22
private theorem c_23 : checkTwoVarTree true (393216) (655360) (131072) (131072) (-917504) (327680) (131072) (65536) t_23 = true := combine_splitX3 (by decide) c_1 c_22
private def t_24 : TwoVarTree := .skip
private theorem c_24 : checkTwoVarTree true (393216) (655360) (131072) (131072) (-983040) (458752) (65536) (65536) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .skip
private theorem c_25 : checkTwoVarTree true (393216) (589824) (131072) (65536) (-851968) (458752) (65536) (65536) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨128,0⟩ ⟨8,-53⟩ ⟨0,0⟩ 2) .skip))))))) .skip)
private theorem c_26 : checkTwoVarTree true (327680) (720896) (65536) (65536) (-851968) (458752) (65536) (65536) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨12,25⟩ ⟨130,0⟩ ⟨1,0⟩ 6)))))) .skip)))
private theorem c_27 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-884736) (425984) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨112,-6⟩ ⟨20,-67⟩ ⟨0,0⟩ 5) .skip)))))
private theorem c_28 : checkTwoVarTree true (458752) (688128) (65536) (32768) (-819200) (425984) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨64,0⟩ ⟨7,-26⟩ ⟨0,0⟩ 2) .skip))) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨11,-53⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨116,0⟩ ⟨17,-88⟩ ⟨0,0⟩ 3)))) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨100,-6⟩ ⟨15,-74⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨106,0⟩ ⟨21,-83⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.leaf ⟨6,83⟩ ⟨192,32⟩ ⟨1,1⟩ 4))))))
private theorem c_29 : checkTwoVarTree true (425984) (753664) (32768) (32768) (-819200) (425984) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨94,0⟩ ⟨17,-52⟩ ⟨0,0⟩ 5) .skip) (.splitY3 (.leaf ⟨124,8⟩ ⟨27,-84⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.leaf ⟨94,0⟩ ⟨18,-73⟩ ⟨0,0⟩ 3)))) (.splitY2 (.splitY3 (.leaf ⟨124,4⟩ ⟨32,-83⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨10,-83⟩ ⟨0,0⟩ 4)) (.splitY3 (.leaf ⟨120,2⟩ ⟨31,-97⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨27,134⟩ ⟨128,16⟩ ⟨0,0⟩ 2)))))
private theorem c_30 : checkTwoVarTree true (491520) (737280) (32768) (16384) (-819200) (425984) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨132,0⟩ ⟨29,-109⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.leaf ⟨39,96⟩ ⟨204,-16⟩ ⟨1,1⟩ 3))) (.splitY3 (.leaf ⟨29,125⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨132,-8⟩ ⟨5,-144⟩ ⟨0,0⟩ 3)) (.leaf ⟨120,2⟩ ⟨37,-127⟩ ⟨0,0⟩ 2))))
private theorem c_31 : checkTwoVarTree true (475136) (770048) (16384) (16384) (-819200) (425984) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨120,-18⟩ ⟨13,-127⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨128,0⟩ ⟨11,-128⟩ ⟨0,0⟩ 5) (.leaf ⟨55,6⟩ ⟨26,-60⟩ ⟨0,0⟩ 3))) (.leaf ⟨128,0⟩ ⟨9,-128⟩ ⟨0,0⟩ 3))
private theorem c_32 : checkTwoVarTree true (507904) (770048) (16384) (16384) (-819200) (425984) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (491520) (770048) (32768) (16384) (-819200) (425984) (32768) (32768) t_33 = true := combine_splitX2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitY2 t_30 t_33
private theorem c_34 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-819200) (425984) (32768) (32768) t_34 = true := combine_splitY2 (by decide) c_30 c_33
private def t_35 : TwoVarTree := .splitX2 t_29 t_34
private theorem c_35 : checkTwoVarTree true (458752) (753664) (65536) (32768) (-819200) (425984) (32768) (32768) t_35 = true := combine_splitX2 (by decide) c_29 c_34
private def t_36 : TwoVarTree := .splitY2 t_28 t_35
private theorem c_36 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-819200) (425984) (32768) (32768) t_36 = true := combine_splitY2 (by decide) c_28 c_35
private def t_37 : TwoVarTree := .splitX3 t_27 t_36
private theorem c_37 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-851968) (425984) (65536) (32768) t_37 = true := combine_splitX3 (by decide) c_27 c_36
private def t_38 : TwoVarTree := .skip
private theorem c_38 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-884736) (491520) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .skip
private theorem c_39 : checkTwoVarTree true (458752) (688128) (65536) (32768) (-819200) (491520) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨21,-82⟩ ⟨0,0⟩ 2))))) .skip)
private theorem c_40 : checkTwoVarTree true (425984) (753664) (32768) (32768) (-819200) (491520) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX3 .skip (.leaf ⟨136,14⟩ ⟨39,-129⟩ ⟨0,0⟩ 5)))) (.splitX2 (.splitY2 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨29,83⟩ ⟨184,-16⟩ ⟨1,1⟩ 3))) (.splitX3 .skip (.leaf ⟨56,-7⟩ ⟨1,-64⟩ ⟨0,0⟩ 4))) (.splitY2 (.splitX3 .skip (.leaf ⟨6,107⟩ ⟨128,16⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 .skip (.leaf ⟨13,27⟩ ⟨150,-16⟩ ⟨1,0⟩ 4)) (.leaf ⟨25,86⟩ ⟨130,0⟩ ⟨0,0⟩ 4)))))
private theorem c_41 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-819200) (475136) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨22,115⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX2 .skip (.leaf ⟨112,4⟩ ⟨26,-143⟩ ⟨0,0⟩ 7)) (.splitX2 (.leaf ⟨11,25⟩ ⟨146,-4⟩ ⟨1,0⟩ 4) (.leaf ⟨13,81⟩ ⟨128,6⟩ ⟨0,0⟩ 4))))))
private theorem c_42 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-819200) (507904) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitY3 t_41 t_42
private theorem c_43 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-819200) (491520) (32768) (32768) t_43 = true := combine_splitY3 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .splitX2 t_40 t_43
private theorem c_44 : checkTwoVarTree true (458752) (753664) (65536) (32768) (-819200) (491520) (32768) (32768) t_44 = true := combine_splitX2 (by decide) c_40 c_43
private def t_45 : TwoVarTree := .splitY2 t_39 t_44
private theorem c_45 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-819200) (491520) (32768) (32768) t_45 = true := combine_splitY2 (by decide) c_39 c_44
private def t_46 : TwoVarTree := .splitX3 t_38 t_45
private theorem c_46 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-851968) (491520) (65536) (32768) t_46 = true := combine_splitX3 (by decide) c_38 c_45
private def t_47 : TwoVarTree := .splitY3 t_37 t_46
private theorem c_47 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-851968) (458752) (65536) (65536) t_47 = true := combine_splitY3 (by decide) c_37 c_46
private def t_48 : TwoVarTree := .splitX2 t_26 t_47
private theorem c_48 : checkTwoVarTree true (393216) (720896) (131072) (65536) (-851968) (458752) (65536) (65536) t_48 = true := combine_splitX2 (by decide) c_26 c_47
private def t_49 : TwoVarTree := .splitY2 t_25 t_48
private theorem c_49 : checkTwoVarTree true (393216) (655360) (131072) (131072) (-851968) (458752) (65536) (65536) t_49 = true := combine_splitY2 (by decide) c_25 c_48
private def t_50 : TwoVarTree := .splitX3 t_24 t_49
private theorem c_50 : checkTwoVarTree true (393216) (655360) (131072) (131072) (-917504) (458752) (131072) (65536) t_50 = true := combine_splitX3 (by decide) c_24 c_49
private def t_51 : TwoVarTree := .splitY3 t_23 t_50
private theorem c_51 : checkTwoVarTree true (393216) (655360) (131072) (131072) (-917504) (393216) (131072) (131072) t_51 = true := combine_splitY3 (by decide) c_23 c_50
private def t_52 : TwoVarTree := .splitX2 t_0 t_51
private theorem c_52 : checkTwoVarTree true (262144) (655360) (262144) (131072) (-917504) (393216) (131072) (131072) t_52 = true := combine_splitX2 (by decide) c_0 c_51

def s3_tree_198 : TwoVarTree := t_52
theorem s3_cert_198 : checkTwoVarTree true (262144) (655360) (262144) (131072) (-917504) (393216) (131072) (131072) s3_tree_198 = true := c_52

end DualSmale
