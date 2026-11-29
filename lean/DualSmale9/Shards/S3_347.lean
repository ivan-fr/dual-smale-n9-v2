import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (655360) (589824) (131072) (65536) (131072) (655360) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree true (589824) (589824) (65536) (65536) (393216) (589824) (131072) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.leaf ⟨208,8⟩ ⟨3,-4⟩ ⟨0,0⟩ 4)
private theorem c_2 : checkTwoVarTree true (589824) (589824) (65536) (65536) (327680) (720896) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_3 : checkTwoVarTree true (589824) (589824) (65536) (65536) (458752) (688128) (65536) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨9,-31⟩ 1) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨20,-61⟩ 2)) (.splitY2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨11,26⟩ ⟨0,0⟩ ⟨28,0⟩ 2)) (.splitX3 (.leaf ⟨57,75⟩ ⟨80,0⟩ ⟨0,0⟩ 1) (.leaf ⟨57,67⟩ ⟨128,0⟩ ⟨19,-5⟩ 2))))))
private theorem c_4 : checkTwoVarTree true (589824) (589824) (65536) (65536) (425984) (753664) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨21,-53⟩ 1) (.leaf ⟨47,84⟩ ⟨0,0⟩ ⟨144,0⟩ 2)) (.splitX3 (.leaf ⟨128,0⟩ ⟨37,-52⟩ ⟨0,0⟩ 1) (.leaf ⟨112,8⟩ ⟨0,0⟩ ⟨81,-115⟩ 2))))
private theorem c_5 : checkTwoVarTree true (589824) (589824) (65536) (65536) (491520) (737280) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨48,0⟩ ⟨0,0⟩ ⟨33,-59⟩ 2) (.leaf ⟨33,69⟩ ⟨0,0⟩ ⟨128,0⟩ 2)) (.splitY3 (.leaf ⟨47,78⟩ ⟨0,0⟩ ⟨144,-2⟩ 2) (.leaf ⟨28,51⟩ ⟨0,0⟩ ⟨112,8⟩ 2)))))
private theorem c_6 : checkTwoVarTree true (589824) (589824) (65536) (65536) (491520) (770048) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY3 t_5 t_6
private theorem c_7 : checkTwoVarTree true (589824) (589824) (65536) (65536) (491520) (753664) (32768) (32768) t_7 = true := combine_splitY3 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitX3 t_4 t_7
private theorem c_8 : checkTwoVarTree true (589824) (589824) (65536) (65536) (458752) (753664) (65536) (32768) t_8 = true := combine_splitX3 (by decide) c_4 c_7
private def t_9 : TwoVarTree := .splitY3 t_3 t_8
private theorem c_9 : checkTwoVarTree true (589824) (589824) (65536) (65536) (458752) (720896) (65536) (65536) t_9 = true := combine_splitY3 (by decide) c_3 c_8
private def t_10 : TwoVarTree := .splitX3 t_2 t_9
private theorem c_10 : checkTwoVarTree true (589824) (589824) (65536) (65536) (393216) (720896) (131072) (65536) t_10 = true := combine_splitX3 (by decide) c_2 c_9
private def t_11 : TwoVarTree := .splitY3 t_1 t_10
private theorem c_11 : checkTwoVarTree true (589824) (589824) (65536) (65536) (393216) (655360) (131072) (131072) t_11 = true := combine_splitY3 (by decide) c_1 c_10
private def t_12 : TwoVarTree := .skip
private theorem c_12 : checkTwoVarTree true (720896) (557056) (65536) (32768) (393216) (589824) (131072) (65536) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_13 : checkTwoVarTree true (720896) (557056) (65536) (32768) (327680) (720896) (65536) (65536) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨12,23⟩ ⟨0,0⟩ ⟨22,0⟩ 2) (.leaf ⟨63,113⟩ ⟨0,0⟩ ⟨128,0⟩ 2)))))
private theorem c_14 : checkTwoVarTree true (688128) (540672) (32768) (16384) (458752) (720896) (65536) (65536) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨112,0⟩ ⟨42,-47⟩ ⟨0,0⟩ 1) (.splitY3 (.leaf ⟨96,0⟩ ⟨43,-46⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨124,0⟩ ⟨0,0⟩ ⟨57,-116⟩ 2) (.leaf ⟨53,93⟩ ⟨0,0⟩ ⟨128,0⟩ 2)))))
private theorem c_15 : checkTwoVarTree true (688128) (573440) (32768) (16384) (458752) (720896) (65536) (65536) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY2 t_14 t_15
private theorem c_16 : checkTwoVarTree true (688128) (557056) (32768) (32768) (458752) (720896) (65536) (65536) t_16 = true := combine_splitY2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨84,0⟩ ⟨21,-19⟩ ⟨0,0⟩ 1) (.leaf ⟨120,99⟩ ⟨112,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨152,0⟩ ⟨73,-63⟩ ⟨0,0⟩ 1) (.leaf ⟨110,93⟩ ⟨128,0⟩ ⟨0,0⟩ 2))))
private theorem c_17 : checkTwoVarTree true (753664) (557056) (32768) (32768) (458752) (720896) (65536) (65536) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX2 t_16 t_17
private theorem c_18 : checkTwoVarTree true (720896) (557056) (65536) (32768) (458752) (720896) (65536) (65536) t_18 = true := combine_splitX2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitX3 t_13 t_18
private theorem c_19 : checkTwoVarTree true (720896) (557056) (65536) (32768) (393216) (720896) (131072) (65536) t_19 = true := combine_splitX3 (by decide) c_13 c_18
private def t_20 : TwoVarTree := .splitY3 t_12 t_19
private theorem c_20 : checkTwoVarTree true (720896) (557056) (65536) (32768) (393216) (655360) (131072) (131072) t_20 = true := combine_splitY3 (by decide) c_12 c_19
private def t_21 : TwoVarTree := .skip
private theorem c_21 : checkTwoVarTree true (720896) (622592) (65536) (32768) (393216) (589824) (131072) (65536) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)
private theorem c_22 : checkTwoVarTree true (720896) (622592) (65536) (32768) (327680) (720896) (65536) (65536) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY3 (.leaf ⟨80,0⟩ ⟨5,-6⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨128,0⟩ ⟨99,-98⟩ ⟨0,0⟩ 1) (.splitY3 (.leaf ⟨104,2⟩ ⟨69,-68⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨63,63⟩ ⟨112,-4⟩ ⟨0,0⟩ 1) (.leaf ⟨47,79⟩ ⟨0,0⟩ ⟨128,-4⟩ 2)))))
private theorem c_23 : checkTwoVarTree true (688128) (606208) (32768) (16384) (458752) (720896) (65536) (65536) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY3 (.leaf ⟨42,45⟩ ⟨40,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨116,0⟩ ⟨103,-107⟩ ⟨0,0⟩ 1) (.splitY3 (.leaf ⟨78,85⟩ ⟨128,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨63,60⟩ ⟨128,-8⟩ ⟨0,0⟩ 1) (.leaf ⟨63,62⟩ ⟨128,-2⟩ ⟨15,-4⟩ 2)))))
private theorem c_24 : checkTwoVarTree true (688128) (638976) (32768) (16384) (458752) (720896) (65536) (65536) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY2 t_23 t_24
private theorem c_25 : checkTwoVarTree true (688128) (622592) (32768) (32768) (458752) (720896) (65536) (65536) t_25 = true := combine_splitY2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨88,-8⟩ ⟨21,-21⟩ ⟨0,0⟩ 1) (.leaf ⟨112,-16⟩ ⟨85,-99⟩ ⟨0,0⟩ 4)) (.splitY3 (.leaf ⟨50,45⟩ ⟨32,0⟩ ⟨0,0⟩ 1) (.leaf ⟨112,-18⟩ ⟨95,-117⟩ ⟨0,0⟩ 2)))
private theorem c_26 : checkTwoVarTree true (753664) (622592) (32768) (32768) (458752) (720896) (65536) (65536) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX2 t_25 t_26
private theorem c_27 : checkTwoVarTree true (720896) (622592) (65536) (32768) (458752) (720896) (65536) (65536) t_27 = true := combine_splitX2 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitX3 t_22 t_27
private theorem c_28 : checkTwoVarTree true (720896) (622592) (65536) (32768) (393216) (720896) (131072) (65536) t_28 = true := combine_splitX3 (by decide) c_22 c_27
private def t_29 : TwoVarTree := .splitY3 t_21 t_28
private theorem c_29 : checkTwoVarTree true (720896) (622592) (65536) (32768) (393216) (655360) (131072) (131072) t_29 = true := combine_splitY3 (by decide) c_21 c_28
private def t_30 : TwoVarTree := .splitY2 t_20 t_29
private theorem c_30 : checkTwoVarTree true (720896) (589824) (65536) (65536) (393216) (655360) (131072) (131072) t_30 = true := combine_splitY2 (by decide) c_20 c_29
private def t_31 : TwoVarTree := .splitX2 t_11 t_30
private theorem c_31 : checkTwoVarTree true (655360) (589824) (131072) (65536) (393216) (655360) (131072) (131072) t_31 = true := combine_splitX2 (by decide) c_11 c_30
private def t_32 : TwoVarTree := .splitX3 t_0 t_31
private theorem c_32 : checkTwoVarTree true (655360) (589824) (131072) (65536) (262144) (655360) (262144) (131072) t_32 = true := combine_splitX3 (by decide) c_0 c_31
private def t_33 : TwoVarTree := .skip
private theorem c_33 : checkTwoVarTree true (655360) (720896) (131072) (65536) (131072) (655360) (131072) (131072) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .skip
private theorem c_34 : checkTwoVarTree true (589824) (688128) (65536) (32768) (393216) (589824) (131072) (65536) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitY2 (.leaf ⟨59,78⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨44,0⟩ ⟨47,-60⟩ ⟨0,0⟩ 2)))
private theorem c_35 : checkTwoVarTree true (589824) (688128) (65536) (32768) (327680) (720896) (65536) (65536) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨86,95⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_36 : checkTwoVarTree true (589824) (688128) (65536) (32768) (458752) (688128) (65536) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY3 (.leaf ⟨62,97⟩ ⟨76,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitY3 (.leaf ⟨62,97⟩ ⟨88,0⟩ ⟨0,0⟩ 1) (.splitY2 (.leaf ⟨29,74⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.leaf ⟨31,47⟩ ⟨140,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.splitY2 (.leaf ⟨25,86⟩ ⟨0,0⟩ ⟨112,16⟩ 1) (.leaf ⟨31,47⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨24,43⟩ ⟨0,0⟩ ⟨128,-4⟩ 3))))
private theorem c_37 : checkTwoVarTree true (557056) (688128) (32768) (32768) (425984) (753664) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨96,0⟩ ⟨115,-149⟩ ⟨0,0⟩ 2) (.leaf ⟨43,64⟩ ⟨136,16⟩ ⟨0,0⟩ 1)) (.leaf ⟨34,55⟩ ⟨136,20⟩ ⟨0,0⟩ 2))
private theorem c_38 : checkTwoVarTree true (622592) (688128) (32768) (32768) (425984) (753664) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitX2 t_37 t_38
private theorem c_39 : checkTwoVarTree true (589824) (688128) (65536) (32768) (425984) (753664) (32768) (32768) t_39 = true := combine_splitX2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨62,101⟩ ⟨88,0⟩ ⟨0,0⟩ 1) (.splitY2 (.leaf ⟨11,21⟩ ⟨0,0⟩ ⟨32,0⟩ 1) (.leaf ⟨43,65⟩ ⟨144,0⟩ ⟨15,-1⟩ 1))) (.splitY3 (.leaf ⟨47,83⟩ ⟨3,0⟩ ⟨128,0⟩ 1) (.leaf ⟨28,55⟩ ⟨0,0⟩ ⟨128,8⟩ 2))) (.splitY2 (.leaf ⟨57,70⟩ ⟨144,-2⟩ ⟨0,0⟩ 4) (.leaf ⟨34,51⟩ ⟨112,8⟩ ⟨0,0⟩ 2)))
private theorem c_40 : checkTwoVarTree true (589824) (688128) (65536) (32768) (491520) (737280) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨13,29⟩ ⟨0,0⟩ ⟨72,4⟩ 2) (.leaf ⟨26,51⟩ ⟨0,0⟩ ⟨150,0⟩ 3)) (.splitY3 (.leaf ⟨14,21⟩ ⟨0,0⟩ ⟨64,0⟩ 3) (.splitY2 .skip (.leaf ⟨28,43⟩ ⟨3,1⟩ ⟨152,0⟩ 2))))
private theorem c_41 : checkTwoVarTree true (557056) (688128) (32768) (32768) (491520) (770048) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨17,19⟩ ⟨48,-2⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨26,59⟩ ⟨0,0⟩ ⟨136,6⟩ 2) (.leaf ⟨34,43⟩ ⟨132,4⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨14,25⟩ ⟨16,2⟩ ⟨42,0⟩ 4) (.splitY2 (.leaf ⟨28,47⟩ ⟨0,0⟩ ⟨124,-2⟩ 2) (.leaf ⟨28,43⟩ ⟨35,4⟩ ⟨96,-4⟩ 2))))
private theorem c_42 : checkTwoVarTree true (622592) (688128) (32768) (32768) (491520) (770048) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX2 t_41 t_42
private theorem c_43 : checkTwoVarTree true (589824) (688128) (65536) (32768) (491520) (770048) (32768) (16384) t_43 = true := combine_splitX2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .splitY3 t_40 t_43
private theorem c_44 : checkTwoVarTree true (589824) (688128) (65536) (32768) (491520) (753664) (32768) (32768) t_44 = true := combine_splitY3 (by decide) c_40 c_43
private def t_45 : TwoVarTree := .splitX3 t_39 t_44
private theorem c_45 : checkTwoVarTree true (589824) (688128) (65536) (32768) (458752) (753664) (65536) (32768) t_45 = true := combine_splitX3 (by decide) c_39 c_44
private def t_46 : TwoVarTree := .splitY3 t_36 t_45
private theorem c_46 : checkTwoVarTree true (589824) (688128) (65536) (32768) (458752) (720896) (65536) (65536) t_46 = true := combine_splitY3 (by decide) c_36 c_45
private def t_47 : TwoVarTree := .splitX3 t_35 t_46
private theorem c_47 : checkTwoVarTree true (589824) (688128) (65536) (32768) (393216) (720896) (131072) (65536) t_47 = true := combine_splitX3 (by decide) c_35 c_46
private def t_48 : TwoVarTree := .splitY3 t_34 t_47
private theorem c_48 : checkTwoVarTree true (589824) (688128) (65536) (32768) (393216) (655360) (131072) (131072) t_48 = true := combine_splitY3 (by decide) c_34 c_47
private def t_49 : TwoVarTree := .skip
private theorem c_49 : checkTwoVarTree true (589824) (753664) (65536) (32768) (393216) (589824) (131072) (65536) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨49,-118⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨46,-119⟩ ⟨0,0⟩ 3)) (.leaf ⟨64,0⟩ ⟨29,-57⟩ ⟨0,0⟩ 2))
private theorem c_50 : checkTwoVarTree true (589824) (753664) (65536) (32768) (327680) (720896) (65536) (65536) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY2 (.leaf ⟨128,0⟩ ⟨56,-115⟩ ⟨0,0⟩ 2) (.leaf ⟨96,-2⟩ ⟨101,-164⟩ ⟨0,0⟩ 2))
private theorem c_51 : checkTwoVarTree true (557056) (753664) (32768) (32768) (458752) (688128) (65536) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨30,39⟩ ⟨144,-14⟩ ⟨0,0⟩ 2) (.leaf ⟨32,0⟩ ⟨49,-71⟩ ⟨0,0⟩ 1)) (.leaf ⟨17,40⟩ ⟨134,24⟩ ⟨0,0⟩ 4))
private theorem c_52 : checkTwoVarTree true (557056) (753664) (32768) (32768) (425984) (753664) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨31,57⟩ ⟨144,12⟩ ⟨0,0⟩ 1) (.leaf ⟨31,45⟩ ⟨128,-4⟩ ⟨0,0⟩ 3)) (.leaf ⟨17,38⟩ ⟨110,16⟩ ⟨0,0⟩ 2))
private theorem c_53 : checkTwoVarTree true (557056) (753664) (32768) (32768) (491520) (737280) (32768) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨31,45⟩ ⟨132,0⟩ ⟨15,-2⟩ 2) (.leaf ⟨17,40⟩ ⟨126,26⟩ ⟨0,0⟩ 1)) (.splitY2 (.leaf ⟨26,43⟩ ⟨32,2⟩ ⟨128,-4⟩ 2) (.leaf ⟨17,24⟩ ⟨100,-2⟩ ⟨0,0⟩ 2)))
private theorem c_54 : checkTwoVarTree true (557056) (753664) (32768) (32768) (475136) (770048) (16384) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨14,21⟩ ⟨10,0⟩ ⟨64,-2⟩ 2) (.leaf ⟨17,40⟩ ⟨132,22⟩ ⟨0,0⟩ 2)) (.splitY2 (.leaf ⟨4,10⟩ ⟨0,0⟩ ⟨35,6⟩ 3) (.splitX2 (.leafQ3 3) (.leaf ⟨9,12⟩ ⟨52,0⟩ ⟨0,0⟩ 1))))
private theorem c_55 : checkTwoVarTree true (557056) (753664) (32768) (32768) (507904) (770048) (16384) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitX3 t_54 t_55
private theorem c_56 : checkTwoVarTree true (557056) (753664) (32768) (32768) (491520) (770048) (32768) (16384) t_56 = true := combine_splitX3 (by decide) c_54 c_55
private def t_57 : TwoVarTree := .splitY3 t_53 t_56
private theorem c_57 : checkTwoVarTree true (557056) (753664) (32768) (32768) (491520) (753664) (32768) (32768) t_57 = true := combine_splitY3 (by decide) c_53 c_56
private def t_58 : TwoVarTree := .splitX3 t_52 t_57
private theorem c_58 : checkTwoVarTree true (557056) (753664) (32768) (32768) (458752) (753664) (65536) (32768) t_58 = true := combine_splitX3 (by decide) c_52 c_57
private def t_59 : TwoVarTree := .splitY3 t_51 t_58
private theorem c_59 : checkTwoVarTree true (557056) (753664) (32768) (32768) (458752) (720896) (65536) (65536) t_59 = true := combine_splitY3 (by decide) c_51 c_58
private def t_60 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨116,2⟩ ⟨105,-134⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨34,43⟩ ⟨128,0⟩ ⟨0,0⟩ 1) (.splitX2 (.leaf ⟨33,40⟩ ⟨144,-4⟩ ⟨0,0⟩ 2) (.leaf ⟨10,11⟩ ⟨38,-1⟩ ⟨0,0⟩ 1)))) (.splitY3 (.leaf ⟨17,23⟩ ⟨48,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨19,24⟩ ⟨80,0⟩ ⟨0,0⟩ 1) (.leaf ⟨19,23⟩ ⟨88,0⟩ ⟨0,0⟩ 4))))
private theorem c_60 : checkTwoVarTree true (622592) (753664) (32768) (32768) (458752) (720896) (65536) (65536) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitX2 t_59 t_60
private theorem c_61 : checkTwoVarTree true (589824) (753664) (65536) (32768) (458752) (720896) (65536) (65536) t_61 = true := combine_splitX2 (by decide) c_59 c_60
private def t_62 : TwoVarTree := .splitX3 t_50 t_61
private theorem c_62 : checkTwoVarTree true (589824) (753664) (65536) (32768) (393216) (720896) (131072) (65536) t_62 = true := combine_splitX3 (by decide) c_50 c_61
private def t_63 : TwoVarTree := .splitY3 t_49 t_62
private theorem c_63 : checkTwoVarTree true (589824) (753664) (65536) (32768) (393216) (655360) (131072) (131072) t_63 = true := combine_splitY3 (by decide) c_49 c_62
private def t_64 : TwoVarTree := .splitY2 t_48 t_63
private theorem c_64 : checkTwoVarTree true (589824) (720896) (65536) (65536) (393216) (655360) (131072) (131072) t_64 = true := combine_splitY2 (by decide) c_48 c_63
private def t_65 : TwoVarTree := .skip
private theorem c_65 : checkTwoVarTree true (720896) (688128) (65536) (32768) (393216) (589824) (131072) (65536) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitX2 (.leaf ⟨112,-16⟩ ⟨81,-121⟩ ⟨0,0⟩ 1) (.leaf ⟨95,90⟩ ⟨136,0⟩ ⟨0,0⟩ 1))
private theorem c_66 : checkTwoVarTree true (720896) (688128) (65536) (32768) (327680) (720896) (65536) (65536) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨108,107⟩ ⟨128,-4⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨21,24⟩ ⟨48,2⟩ ⟨0,0⟩ 1) (.splitX2 (.leaf ⟨37,59⟩ ⟨128,24⟩ ⟨0,0⟩ 1) (.leaf ⟨55,53⟩ ⟨128,-4⟩ ⟨0,0⟩ 1)))) (.splitY3 (.leaf ⟨120,-20⟩ ⟨68,-103⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨42,49⟩ ⟨112,4⟩ ⟨0,0⟩ 1) (.leaf ⟨38,43⟩ ⟨112,0⟩ ⟨0,0⟩ 2))))
private theorem c_67 : checkTwoVarTree true (688128) (688128) (32768) (32768) (458752) (720896) (65536) (65536) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitY2 (.leaf ⟨112,-16⟩ ⟨93,-119⟩ ⟨0,0⟩ 4) (.leaf ⟨41,39⟩ ⟨88,0⟩ ⟨0,0⟩ 2))
private theorem c_68 : checkTwoVarTree true (753664) (688128) (32768) (32768) (458752) (720896) (65536) (65536) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitX2 t_67 t_68
private theorem c_69 : checkTwoVarTree true (720896) (688128) (65536) (32768) (458752) (720896) (65536) (65536) t_69 = true := combine_splitX2 (by decide) c_67 c_68
private def t_70 : TwoVarTree := .splitX3 t_66 t_69
private theorem c_70 : checkTwoVarTree true (720896) (688128) (65536) (32768) (393216) (720896) (131072) (65536) t_70 = true := combine_splitX3 (by decide) c_66 c_69
private def t_71 : TwoVarTree := .splitY3 t_65 t_70
private theorem c_71 : checkTwoVarTree true (720896) (688128) (65536) (32768) (393216) (655360) (131072) (131072) t_71 = true := combine_splitY3 (by decide) c_65 c_70
private def t_72 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨38,41⟩ ⟨100,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 1)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨63,68⟩ ⟨112,0⟩ ⟨0,0⟩ 1) (.leaf ⟨19,22⟩ ⟨68,2⟩ ⟨0,0⟩ 3)) (.leaf ⟨21,23⟩ ⟨76,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,11⟩ ⟨184,0⟩ ⟨0,0⟩ 1)))))
private theorem c_72 : checkTwoVarTree true (720896) (753664) (65536) (32768) (393216) (655360) (131072) (131072) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitY2 t_71 t_72
private theorem c_73 : checkTwoVarTree true (720896) (720896) (65536) (65536) (393216) (655360) (131072) (131072) t_73 = true := combine_splitY2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitX2 t_64 t_73
private theorem c_74 : checkTwoVarTree true (655360) (720896) (131072) (65536) (393216) (655360) (131072) (131072) t_74 = true := combine_splitX2 (by decide) c_64 c_73
private def t_75 : TwoVarTree := .splitX3 t_33 t_74
private theorem c_75 : checkTwoVarTree true (655360) (720896) (131072) (65536) (262144) (655360) (262144) (131072) t_75 = true := combine_splitX3 (by decide) c_33 c_74
private def t_76 : TwoVarTree := .splitY2 t_32 t_75
private theorem c_76 : checkTwoVarTree true (655360) (655360) (131072) (131072) (262144) (655360) (262144) (131072) t_76 = true := combine_splitY2 (by decide) c_32 c_75

def s3_tree_347 : TwoVarTree := t_76
theorem s3_cert_347 : checkTwoVarTree true (655360) (655360) (131072) (131072) (262144) (655360) (262144) (131072) s3_tree_347 = true := c_76

end DualSmale
