import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (655360) (655360) (131072) (131072) (-983040) (589824) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree true (589824) (589824) (65536) (65536) (-851968) (589824) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨20,34⟩ ⟨210,32⟩ ⟨1,0⟩ 3))) .skip))) (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨20,31⟩ ⟨216,24⟩ ⟨1,0⟩ 8) (.leaf ⟨20,35⟩ ⟨218,34⟩ ⟨1,0⟩ 2))) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨20,31⟩ ⟨218,26⟩ ⟨1,0⟩ 3)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨10,23⟩ ⟨218,86⟩ ⟨1,0⟩ 3)))))))))
private theorem c_2 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-884736) (557056) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .skip
private theorem c_3 : checkTwoVarTree true (688128) (557056) (32768) (32768) (-819200) (557056) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨86,-95⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨55,65⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.splitX3 .skip (.leaf ⟨33,52⟩ ⟨112,10⟩ ⟨0,0⟩ 5)))))
private theorem c_4 : checkTwoVarTree true (753664) (540672) (32768) (16384) (-819200) (557056) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨52,71⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨96,8⟩ ⟨105,-118⟩ ⟨0,0⟩ 4)) .skip)) (.splitY2 (.splitY3 (.leaf ⟨51,73⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨40,5⟩ ⟨56,-64⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨128,0⟩ ⟨83,-97⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨80,20⟩ ⟨143,-129⟩ ⟨0,0⟩ 3)))))
private theorem c_5 : checkTwoVarTree true (753664) (573440) (32768) (16384) (-819200) (557056) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (753664) (557056) (32768) (32768) (-819200) (557056) (32768) (32768) t_6 = true := combine_splitY2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitX2 t_3 t_6
private theorem c_7 : checkTwoVarTree true (720896) (557056) (65536) (32768) (-819200) (557056) (32768) (32768) t_7 = true := combine_splitX2 (by decide) c_3 c_6
private def t_8 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨69,-108⟩ ⟨0,0⟩ 2)))) (.splitX2 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨65,107⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitX3 .skip (.leaf ⟨96,8⟩ ⟨99,-133⟩ ⟨0,0⟩ 8)) (.splitX3 (.splitX2 .skip (.leaf ⟨19,41⟩ ⟨180,24⟩ ⟨1,0⟩ 4)) (.leaf ⟨48,-2⟩ ⟨49,-79⟩ ⟨0,0⟩ 4))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨18,35⟩ ⟨194,46⟩ ⟨1,0⟩ 3)))))))
private theorem c_8 : checkTwoVarTree true (688128) (622592) (32768) (32768) (-819200) (557056) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨42,57⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨54,69⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨48,73⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.splitX2 (.leaf ⟨23,39⟩ ⟨82,0⟩ ⟨0,0⟩ 3) (.leaf ⟨23,41⟩ ⟨216,60⟩ ⟨1,0⟩ 2)))))
private theorem c_9 : checkTwoVarTree true (737280) (606208) (16384) (16384) (-819200) (557056) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨80,-16⟩ ⟨61,-174⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 .skip (.leaf ⟨20,38⟩ ⟨218,50⟩ ⟨1,0⟩ 3)) (.leaf ⟨72,-8⟩ ⟨83,-167⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨39,43⟩ ⟨218,6⟩ ⟨1,0⟩ 2) (.splitX3 (.leaf ⟨23,36⟩ ⟨218,28⟩ ⟨1,0⟩ 6) (.leaf ⟨25,34⟩ ⟨130,0⟩ ⟨0,0⟩ 3))))
private theorem c_10 : checkTwoVarTree true (770048) (606208) (16384) (16384) (-819200) (557056) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (753664) (606208) (32768) (16384) (-819200) (557056) (32768) (32768) t_11 = true := combine_splitX2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨19,43⟩ ⟨188,36⟩ ⟨1,0⟩ 5) (.leaf ⟨20,37⟩ ⟨210,60⟩ ⟨1,0⟩ 3)) (.leaf ⟨32,41⟩ ⟨130,-6⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨5,9⟩ ⟨24,0⟩ ⟨0,0⟩ 6))) (.splitY3 (.leaf ⟨27,58⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 .skip (.leaf ⟨19,32⟩ ⟨218,28⟩ ⟨1,0⟩ 3)) (.leaf ⟨25,35⟩ ⟨218,36⟩ ⟨1,0⟩ 3))))
private theorem c_12 : checkTwoVarTree true (737280) (638976) (16384) (16384) (-819200) (557056) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.leaf ⟨20,39⟩ ⟨218,52⟩ ⟨1,0⟩ 7) (.leaf ⟨20,37⟩ ⟨218,48⟩ ⟨1,0⟩ 3))
private theorem c_13 : checkTwoVarTree true (770048) (638976) (16384) (16384) (-819200) (557056) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (753664) (638976) (32768) (16384) (-819200) (557056) (32768) (32768) t_14 = true := combine_splitX2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitY2 t_11 t_14
private theorem c_15 : checkTwoVarTree true (753664) (622592) (32768) (32768) (-819200) (557056) (32768) (32768) t_15 = true := combine_splitY2 (by decide) c_11 c_14
private def t_16 : TwoVarTree := .splitX2 t_8 t_15
private theorem c_16 : checkTwoVarTree true (720896) (622592) (65536) (32768) (-819200) (557056) (32768) (32768) t_16 = true := combine_splitX2 (by decide) c_8 c_15
private def t_17 : TwoVarTree := .splitY2 t_7 t_16
private theorem c_17 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-819200) (557056) (32768) (32768) t_17 = true := combine_splitY2 (by decide) c_7 c_16
private def t_18 : TwoVarTree := .splitX3 t_2 t_17
private theorem c_18 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-851968) (557056) (65536) (32768) t_18 = true := combine_splitX3 (by decide) c_2 c_17
private def t_19 : TwoVarTree := .skip
private theorem c_19 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-884736) (622592) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨20,41⟩ ⟨214,58⟩ ⟨1,0⟩ 3)))))) .skip))
private theorem c_20 : checkTwoVarTree true (720896) (557056) (65536) (32768) (-819200) (622592) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .skip
private theorem c_21 : checkTwoVarTree true (688128) (622592) (32768) (32768) (-819200) (622592) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨25,37⟩ ⟨218,28⟩ ⟨1,0⟩ 4)) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨24,37⟩ ⟨218,26⟩ ⟨1,0⟩ 2)) (.splitX3 .skip (.leaf ⟨20,26⟩ ⟨218,0⟩ ⟨1,0⟩ 8)))))
private theorem c_22 : checkTwoVarTree true (753664) (606208) (32768) (16384) (-819200) (622592) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨20,35⟩ ⟨218,30⟩ ⟨1,0⟩ 3))) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨19,31⟩ ⟨218,26⟩ ⟨1,0⟩ 5)) .skip)) (.splitY2 (.leaf ⟨21,24⟩ ⟨218,-8⟩ ⟨1,0⟩ 5) (.splitY3 (.leaf ⟨20,25⟩ ⟨218,6⟩ ⟨1,0⟩ 3) (.splitX3 .skip (.splitX2 (.leaf ⟨19,35⟩ ⟨140,-4⟩ ⟨0,0⟩ 5) (.leaf ⟨12,14⟩ ⟨218,20⟩ ⟨1,-1⟩ 4))))))
private theorem c_23 : checkTwoVarTree true (753664) (638976) (32768) (16384) (-819200) (622592) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (753664) (622592) (32768) (32768) (-819200) (622592) (32768) (32768) t_24 = true := combine_splitY2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitX2 t_21 t_24
private theorem c_25 : checkTwoVarTree true (720896) (622592) (65536) (32768) (-819200) (622592) (32768) (32768) t_25 = true := combine_splitX2 (by decide) c_21 c_24
private def t_26 : TwoVarTree := .splitY2 t_20 t_25
private theorem c_26 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-819200) (622592) (32768) (32768) t_26 = true := combine_splitY2 (by decide) c_20 c_25
private def t_27 : TwoVarTree := .splitX3 t_19 t_26
private theorem c_27 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-851968) (622592) (65536) (32768) t_27 = true := combine_splitX3 (by decide) c_19 c_26
private def t_28 : TwoVarTree := .splitY3 t_18 t_27
private theorem c_28 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-851968) (589824) (65536) (65536) t_28 = true := combine_splitY3 (by decide) c_18 c_27
private def t_29 : TwoVarTree := .splitX2 t_1 t_28
private theorem c_29 : checkTwoVarTree true (655360) (589824) (131072) (65536) (-851968) (589824) (65536) (65536) t_29 = true := combine_splitX2 (by decide) c_1 c_28
private def t_30 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX3 .skip (.splitX2 .skip (.leaf ⟨8,13⟩ ⟨160,14⟩ ⟨1,0⟩ 4)))) (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨9,16⟩ ⟨160,12⟩ ⟨1,0⟩ 5) (.leaf ⟨10,19⟩ ⟨196,8⟩ ⟨1,0⟩ 3))) (.splitX3 .skip (.splitX2 (.leaf ⟨3,18⟩ ⟨168,46⟩ ⟨1,0⟩ 3) (.splitY2 (.leaf ⟨9,16⟩ ⟨208,28⟩ ⟨1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨162,0⟩ ⟨1,-1⟩ 4))))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨6,8⟩ ⟨162,0⟩ ⟨1,-1⟩ 6)))))))))
private theorem c_30 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-884736) (557056) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨17,27⟩ ⟨176,-4⟩ ⟨1,0⟩ 5))))) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨17,36⟩ ⟨160,22⟩ ⟨1,0⟩ 4)))) (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨16,29⟩ ⟨168,14⟩ ⟨1,0⟩ 5))) (.splitY2 (.splitX2 (.leaf ⟨19,36⟩ ⟨172,6⟩ ⟨1,0⟩ 4) (.leaf ⟨17,38⟩ ⟨196,24⟩ ⟨1,0⟩ 3)) (.splitX2 (.leaf ⟨17,31⟩ ⟨198,24⟩ ⟨1,0⟩ 3) (.leaf ⟨18,24⟩ ⟨162,-6⟩ ⟨1,-1⟩ 4)))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨11,28⟩ ⟨188,32⟩ ⟨1,0⟩ 4))))))))
private theorem c_31 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-819200) (557056) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨6,14⟩ ⟨116,-4⟩ ⟨1,-1⟩ 7)) (.leaf ⟨8,15⟩ ⟨162,24⟩ ⟨1,0⟩ 4)))))
private theorem c_32 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-835584) (540672) (16384) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨10,27⟩ ⟨160,4⟩ ⟨1,0⟩ 3)) (.leaf ⟨11,25⟩ ⟨164,16⟩ ⟨1,0⟩ 4))))
private theorem c_33 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-802816) (540672) (16384) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 .skip (.leaf ⟨6,23⟩ ⟨142,22⟩ ⟨1,0⟩ 4)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨5,16⟩ ⟨140,0⟩ ⟨1,-1⟩ 4) .skip) (.leaf ⟨8,14⟩ ⟨140,0⟩ ⟨1,-1⟩ 4)) (.leaf ⟨8,25⟩ ⟨176,8⟩ ⟨1,0⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨15,22⟩ ⟨172,-12⟩ ⟨1,0⟩ 3) (.leaf ⟨6,24⟩ ⟨184,48⟩ ⟨1,0⟩ 3)) (.splitX2 (.leaf ⟨8,16⟩ ⟨172,4⟩ ⟨1,-1⟩ 4) (.leaf ⟨8,16⟩ ⟨180,16⟩ ⟨1,-1⟩ 3))))
private theorem c_34 : checkTwoVarTree true (557056) (770048) (32768) (16384) (-802816) (540672) (16384) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitY2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-802816) (540672) (16384) (16384) t_35 = true := combine_splitY2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitX3 t_32 t_35
private theorem c_36 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-819200) (540672) (32768) (16384) t_36 = true := combine_splitX3 (by decide) c_32 c_35
private def t_37 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨7,21⟩ ⟨160,0⟩ ⟨1,0⟩ 3))) .skip) (.splitY2 (.splitX2 .skip (.leaf ⟨4,21⟩ ⟨160,32⟩ ⟨1,0⟩ 4)) (.splitX2 (.leaf ⟨12,24⟩ ⟨176,-20⟩ ⟨1,0⟩ 3) (.leaf ⟨9,12⟩ ⟨162,0⟩ ⟨1,-1⟩ 4))))))
private theorem c_37 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-819200) (573440) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY3 t_36 t_37
private theorem c_38 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-819200) (557056) (32768) (32768) t_38 = true := combine_splitY3 (by decide) c_36 c_37
private def t_39 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨16,29⟩ ⟨170,0⟩ ⟨1,0⟩ 3) (.leaf ⟨16,29⟩ ⟨192,14⟩ ⟨1,0⟩ 3))) (.splitX3 (.splitX2 .skip (.leaf ⟨11,23⟩ ⟨168,4⟩ ⟨1,0⟩ 4)) (.splitX2 (.leaf ⟨11,24⟩ ⟨178,32⟩ ⟨1,0⟩ 3) (.leaf ⟨14,19⟩ ⟨184,0⟩ ⟨1,-1⟩ 4))))
private theorem c_39 : checkTwoVarTree true (606208) (737280) (16384) (16384) (-819200) (540672) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitX3 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨11,28⟩ ⟨168,4⟩ ⟨1,0⟩ 4)) (.splitX2 (.splitY2 .skip (.leaf ⟨5,25⟩ ⟨166,26⟩ ⟨1,0⟩ 3)) (.splitY2 (.leaf ⟨12,24⟩ ⟨184,6⟩ ⟨1,0⟩ 3) (.leaf ⟨11,15⟩ ⟨162,0⟩ ⟨1,-1⟩ 4)))))
private theorem c_40 : checkTwoVarTree true (606208) (737280) (16384) (16384) (-819200) (573440) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY3 t_39 t_40
private theorem c_41 : checkTwoVarTree true (606208) (737280) (16384) (16384) (-819200) (557056) (32768) (32768) t_41 = true := combine_splitY3 (by decide) c_39 c_40
private def t_42 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨8,26⟩ ⟨168,28⟩ ⟨1,0⟩ 3)) (.leaf ⟨17,21⟩ ⟨204,2⟩ ⟨1,0⟩ 3)) (.leaf ⟨27,58⟩ ⟨144,-12⟩ ⟨0,0⟩ 5)) (.splitX3 .skip (.splitX2 (.leaf ⟨8,28⟩ ⟨186,32⟩ ⟨1,0⟩ 3) (.leaf ⟨13,19⟩ ⟨164,-2⟩ ⟨1,-1⟩ 4))))
private theorem c_42 : checkTwoVarTree true (638976) (729088) (16384) (8192) (-819200) (557056) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨8,25⟩ ⟨182,34⟩ ⟨1,0⟩ 3) (.leaf ⟨10,14⟩ ⟨136,0⟩ ⟨1,-1⟩ 6)) (.leaf ⟨9,30⟩ ⟨218,74⟩ ⟨1,0⟩ 2)) (.splitX3 (.splitX2 .skip (.leaf ⟨8,18⟩ ⟨180,32⟩ ⟨1,0⟩ 4)) (.leaf ⟨12,20⟩ ⟨218,40⟩ ⟨1,0⟩ 4)))
private theorem c_43 : checkTwoVarTree true (638976) (745472) (16384) (8192) (-819200) (557056) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitY2 t_42 t_43
private theorem c_44 : checkTwoVarTree true (638976) (737280) (16384) (16384) (-819200) (557056) (32768) (32768) t_44 = true := combine_splitY2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .splitX2 t_41 t_44
private theorem c_45 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-819200) (557056) (32768) (32768) t_45 = true := combine_splitX2 (by decide) c_41 c_44
private def t_46 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨10,17⟩ ⟨164,12⟩ ⟨1,0⟩ 4) (.splitY2 (.leaf ⟨10,23⟩ ⟨188,14⟩ ⟨1,0⟩ 3) (.leaf ⟨8,13⟩ ⟨144,4⟩ ⟨1,-1⟩ 4))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 4)) (.splitX3 .skip (.splitX2 (.leaf ⟨10,16⟩ ⟨160,-6⟩ ⟨1,-1⟩ 4) (.leaf ⟨5,23⟩ ⟨206,60⟩ ⟨1,0⟩ 3))))
private theorem c_46 : checkTwoVarTree true (606208) (761856) (16384) (8192) (-819200) (557056) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨7,12⟩ ⟨134,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨5,8⟩ ⟨148,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨3,22⟩ ⟨206,74⟩ ⟨1,0⟩ 3)) (.leaf ⟨4,12⟩ ⟨192,40⟩ ⟨1,-1⟩ 4)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨6,10⟩ ⟨128,0⟩ ⟨1,-1⟩ 4)) (.leaf ⟨3,18⟩ ⟨180,48⟩ ⟨1,0⟩ 4)) (.leaf ⟨3,20⟩ ⟨212,80⟩ ⟨1,0⟩ 4)))
private theorem c_47 : checkTwoVarTree true (606208) (778240) (16384) (8192) (-819200) (557056) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitY2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (606208) (770048) (16384) (16384) (-819200) (557056) (32768) (32768) t_48 = true := combine_splitY2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨8,21⟩ ⟨208,48⟩ ⟨1,0⟩ 3) (.leaf ⟨9,15⟩ ⟨170,16⟩ ⟨1,-1⟩ 3)) (.leaf ⟨9,21⟩ ⟨214,58⟩ ⟨1,-1⟩ 3)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨10,21⟩ ⟨192,-2⟩ ⟨1,0⟩ 3) (.leaf ⟨7,18⟩ ⟨194,24⟩ ⟨1,0⟩ 3)) (.leaf ⟨11,15⟩ ⟨218,16⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3)))
private theorem c_49 : checkTwoVarTree true (638976) (761856) (16384) (8192) (-819200) (557056) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3) (.splitX3 (.leaf ⟨6,15⟩ ⟨210,70⟩ ⟨1,0⟩ 5) (.leaf ⟨5,11⟩ ⟨218,58⟩ ⟨1,-1⟩ 3)))
private theorem c_50 : checkTwoVarTree true (638976) (778240) (16384) (8192) (-819200) (557056) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY2 t_49 t_50
private theorem c_51 : checkTwoVarTree true (638976) (770048) (16384) (16384) (-819200) (557056) (32768) (32768) t_51 = true := combine_splitY2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitX2 t_48 t_51
private theorem c_52 : checkTwoVarTree true (622592) (770048) (32768) (16384) (-819200) (557056) (32768) (32768) t_52 = true := combine_splitX2 (by decide) c_48 c_51
private def t_53 : TwoVarTree := .splitY2 t_45 t_52
private theorem c_53 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-819200) (557056) (32768) (32768) t_53 = true := combine_splitY2 (by decide) c_45 c_52
private def t_54 : TwoVarTree := .splitX2 t_38 t_53
private theorem c_54 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-819200) (557056) (32768) (32768) t_54 = true := combine_splitX2 (by decide) c_38 c_53
private def t_55 : TwoVarTree := .splitY2 t_31 t_54
private theorem c_55 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-819200) (557056) (32768) (32768) t_55 = true := combine_splitY2 (by decide) c_31 c_54
private def t_56 : TwoVarTree := .splitX3 t_30 t_55
private theorem c_56 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-851968) (557056) (65536) (32768) t_56 = true := combine_splitX3 (by decide) c_30 c_55
private def t_57 : TwoVarTree := .skip
private theorem c_57 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-884736) (622592) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .skip
private theorem c_58 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-819200) (622592) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX3 .skip (.leaf ⟨9,13⟩ ⟨176,0⟩ ⟨1,-2⟩ 3))))) .skip)))) .skip)
private theorem c_59 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-819200) (622592) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨5,10⟩ ⟨154,50⟩ ⟨1,0⟩ 3)) (.splitX2 (.leaf ⟨7,10⟩ ⟨160,0⟩ ⟨1,-1⟩ 6) (.leaf ⟨5,10⟩ ⟨174,16⟩ ⟨1,-1⟩ 4)))))
private theorem c_60 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-835584) (606208) (16384) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨9,15⟩ ⟨138,0⟩ ⟨1,-1⟩ 4))) (.splitX2 (.splitY2 .skip (.leaf ⟨6,12⟩ ⟨156,0⟩ ⟨1,-1⟩ 5)) (.leaf ⟨9,18⟩ ⟨186,0⟩ ⟨1,-1⟩ 5))))
private theorem c_61 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-802816) (606208) (16384) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 .skip (.splitY2 (.leaf ⟨7,12⟩ ⟨148,0⟩ ⟨1,-1⟩ 7) (.leaf ⟨9,12⟩ ⟨166,-6⟩ ⟨1,-1⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨7,12⟩ ⟨148,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨4,19⟩ ⟨178,8⟩ ⟨1,-1⟩ 3)) (.leaf ⟨3,7⟩ ⟨164,16⟩ ⟨1,-1⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨8,17⟩ ⟨206,32⟩ ⟨1,0⟩ 3) (.leaf ⟨9,15⟩ ⟨214,16⟩ ⟨1,-1⟩ 3)) (.leaf ⟨7,13⟩ ⟨218,22⟩ ⟨1,-1⟩ 4)))
private theorem c_62 : checkTwoVarTree true (622592) (770048) (32768) (16384) (-802816) (606208) (16384) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY2 t_61 t_62
private theorem c_63 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-802816) (606208) (16384) (16384) t_63 = true := combine_splitY2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitX3 t_60 t_63
private theorem c_64 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-819200) (606208) (32768) (16384) t_64 = true := combine_splitX3 (by decide) c_60 c_63
private def t_65 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨5,9⟩ ⟨146,16⟩ ⟨1,-1⟩ 4))) .skip) (.splitY2 (.splitX2 .skip (.splitY2 (.leaf ⟨11,15⟩ ⟨202,-24⟩ ⟨1,0⟩ 3) (.splitY3 (.leaf ⟨8,10⟩ ⟨168,0⟩ ⟨1,-2⟩ 3) .skip))) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨5,8⟩ ⟨164,0⟩ ⟨1,-2⟩ 3) .skip) (.leaf ⟨5,11⟩ ⟨196,52⟩ ⟨1,0⟩ 3)) (.leaf ⟨11,12⟩ ⟨218,-40⟩ ⟨1,-1⟩ 2))))))
private theorem c_65 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-819200) (638976) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitY3 t_64 t_65
private theorem c_66 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-819200) (622592) (32768) (32768) t_66 = true := combine_splitY3 (by decide) c_64 c_65
private def t_67 : TwoVarTree := .splitX2 t_59 t_66
private theorem c_67 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-819200) (622592) (32768) (32768) t_67 = true := combine_splitX2 (by decide) c_59 c_66
private def t_68 : TwoVarTree := .splitY2 t_58 t_67
private theorem c_68 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-819200) (622592) (32768) (32768) t_68 = true := combine_splitY2 (by decide) c_58 c_67
private def t_69 : TwoVarTree := .splitX3 t_57 t_68
private theorem c_69 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-851968) (622592) (65536) (32768) t_69 = true := combine_splitX3 (by decide) c_57 c_68
private def t_70 : TwoVarTree := .splitY3 t_56 t_69
private theorem c_70 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-851968) (589824) (65536) (65536) t_70 = true := combine_splitY3 (by decide) c_56 c_69
private def t_71 : TwoVarTree := .skip
private theorem c_71 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-884736) (557056) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨59,-114⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 .skip (.leaf ⟨33,77⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨57,-114⟩ ⟨0,0⟩ 3))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨23,31⟩ ⟨216,0⟩ ⟨1,0⟩ 3)))))
private theorem c_72 : checkTwoVarTree true (671744) (671744) (16384) (16384) (-819200) (557056) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨18,38⟩ ⟨178,18⟩ ⟨1,0⟩ 5) (.leaf ⟨19,36⟩ ⟨206,32⟩ ⟨1,0⟩ 3)) (.leaf ⟨29,54⟩ ⟨136,4⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨18,36⟩ ⟨210,36⟩ ⟨1,0⟩ 4) (.leaf ⟨18,53⟩ ⟨128,16⟩ ⟨0,0⟩ 3))))
private theorem c_73 : checkTwoVarTree true (704512) (663552) (16384) (8192) (-819200) (557056) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨18,30⟩ ⟨206,32⟩ ⟨1,0⟩ 4) (.leaf ⟨19,30⟩ ⟨218,40⟩ ⟨1,0⟩ 2)) (.leaf ⟨20,31⟩ ⟨174,12⟩ ⟨1,-1⟩ 5)) (.splitX3 (.splitX2 .skip (.leaf ⟨19,26⟩ ⟨218,4⟩ ⟨1,0⟩ 3)) (.leaf ⟨15,28⟩ ⟨64,0⟩ ⟨0,0⟩ 3)))
private theorem c_74 : checkTwoVarTree true (704512) (679936) (16384) (8192) (-819200) (557056) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitY2 t_73 t_74
private theorem c_75 : checkTwoVarTree true (704512) (671744) (16384) (16384) (-819200) (557056) (32768) (32768) t_75 = true := combine_splitY2 (by decide) c_73 c_74
private def t_76 : TwoVarTree := .splitX2 t_72 t_75
private theorem c_76 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-819200) (557056) (32768) (32768) t_76 = true := combine_splitX2 (by decide) c_72 c_75
private def t_77 : TwoVarTree := .splitX3 t_71 t_76
private theorem c_77 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-851968) (557056) (65536) (32768) t_77 = true := combine_splitX3 (by decide) c_71 c_76
private def t_78 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitX3 .skip (.splitX2 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨19,28⟩ ⟨218,12⟩ ⟨1,0⟩ 3)) (.splitX2 (.leaf ⟨18,26⟩ ⟨214,4⟩ ⟨1,0⟩ 4) (.leaf ⟨19,27⟩ ⟨218,4⟩ ⟨1,0⟩ 2))))) .skip))
private theorem c_78 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-851968) (622592) (65536) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitY3 t_77 t_78
private theorem c_79 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-851968) (589824) (65536) (65536) t_79 = true := combine_splitY3 (by decide) c_77 c_78
private def t_80 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨9,26⟩ ⟨184,48⟩ ⟨1,0⟩ 7))) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨9,22⟩ ⟨180,32⟩ ⟨1,0⟩ 4) (.leaf ⟨9,26⟩ ⟨208,56⟩ ⟨1,0⟩ 3))) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨9,18⟩ ⟨202,48⟩ ⟨1,0⟩ 3))))))
private theorem c_80 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-884736) (557056) (32768) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨17,29⟩ ⟨172,4⟩ ⟨1,0⟩ 5) (.leaf ⟨18,29⟩ ⟨200,16⟩ ⟨1,0⟩ 3)) (.leaf ⟨18,36⟩ ⟨218,48⟩ ⟨1,0⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨18,30⟩ ⟨202,8⟩ ⟨1,0⟩ 3) (.leaf ⟨10,29⟩ ⟨72,6⟩ ⟨0,0⟩ 3))))
private theorem c_81 : checkTwoVarTree true (671744) (696320) (16384) (8192) (-819200) (557056) (32768) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨17,27⟩ ⟨202,8⟩ ⟨1,0⟩ 3) (.leaf ⟨18,25⟩ ⟨218,20⟩ ⟨1,0⟩ 3)) (.leaf ⟨19,28⟩ ⟨212,8⟩ ⟨1,-1⟩ 5)) (.splitX3 (.splitX2 .skip (.leaf ⟨9,24⟩ ⟨182,34⟩ ⟨1,0⟩ 4)) (.leaf ⟨20,25⟩ ⟨218,2⟩ ⟨1,0⟩ 3)))
private theorem c_82 : checkTwoVarTree true (671744) (712704) (16384) (8192) (-819200) (557056) (32768) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitY2 t_81 t_82
private theorem c_83 : checkTwoVarTree true (671744) (704512) (16384) (16384) (-819200) (557056) (32768) (32768) t_83 = true := combine_splitY2 (by decide) c_81 c_82
private def t_84 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨16,29⟩ ⟨218,56⟩ ⟨1,0⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨9,26⟩ ⟨188,40⟩ ⟨1,0⟩ 4) (.leaf ⟨9,24⟩ ⟨206,68⟩ ⟨1,0⟩ 3)) (.leaf ⟨17,37⟩ ⟨126,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨14,25⟩ ⟨218,40⟩ ⟨1,0⟩ 6))
private theorem c_84 : checkTwoVarTree true (704512) (704512) (16384) (16384) (-819200) (557056) (32768) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitX2 t_83 t_84
private theorem c_85 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-819200) (557056) (32768) (32768) t_85 = true := combine_splitX2 (by decide) c_83 c_84
private def t_86 : TwoVarTree := .splitX3 t_80 t_85
private theorem c_86 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-851968) (557056) (65536) (32768) t_86 = true := combine_splitX3 (by decide) c_80 c_85
private def t_87 : TwoVarTree := .skip
private theorem c_87 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-884736) (622592) (32768) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨9,28⟩ ⟨186,34⟩ ⟨1,0⟩ 4))) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨11,18⟩ ⟨154,0⟩ ⟨1,-1⟩ 3) .skip)) (.splitY2 (.leaf ⟨11,16⟩ ⟨162,0⟩ ⟨1,-1⟩ 7) (.leaf ⟨11,14⟩ ⟨172,0⟩ ⟨1,-1⟩ 3)))) .skip))
private theorem c_88 : checkTwoVarTree true (671744) (704512) (16384) (16384) (-819200) (622592) (32768) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨16,25⟩ ⟨218,16⟩ ⟨1,0⟩ 3)) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨11,14⟩ ⟨176,-2⟩ ⟨1,-1⟩ 3))))) (.splitY3 (.splitX3 (.leaf ⟨13,20⟩ ⟨218,6⟩ ⟨1,0⟩ 6) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 5)) (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨12,13⟩ ⟨200,-16⟩ ⟨1,-1⟩ 3)) (.leaf ⟨9,13⟩ ⟨206,12⟩ ⟨1,-1⟩ 4)))))
private theorem c_89 : checkTwoVarTree true (704512) (704512) (16384) (16384) (-819200) (622592) (32768) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitX2 t_88 t_89
private theorem c_90 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-819200) (622592) (32768) (32768) t_90 = true := combine_splitX2 (by decide) c_88 c_89
private def t_91 : TwoVarTree := .splitX3 t_87 t_90
private theorem c_91 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-851968) (622592) (65536) (32768) t_91 = true := combine_splitX3 (by decide) c_87 c_90
private def t_92 : TwoVarTree := .splitY3 t_86 t_91
private theorem c_92 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-851968) (589824) (65536) (65536) t_92 = true := combine_splitY3 (by decide) c_86 c_91
private def t_93 : TwoVarTree := .splitY2 t_79 t_92
private theorem c_93 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-851968) (589824) (65536) (65536) t_93 = true := combine_splitY2 (by decide) c_79 c_92
private def t_94 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨20,30⟩ ⟨218,12⟩ ⟨1,0⟩ 3))) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨19,28⟩ ⟨218,10⟩ ⟨1,0⟩ 5)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨10,22⟩ ⟨216,62⟩ ⟨1,0⟩ 3))))) (.splitY2 (.leaf ⟨15,26⟩ ⟨218,36⟩ ⟨1,0⟩ 4) (.leaf ⟨14,19⟩ ⟨218,46⟩ ⟨1,0⟩ 3)))
private theorem c_94 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-884736) (557056) (32768) (32768) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨20,35⟩ ⟨218,58⟩ ⟨1,0⟩ 3) (.leaf ⟨19,32⟩ ⟨218,26⟩ ⟨1,0⟩ 6)) (.splitY3 (.leaf ⟨23,35⟩ ⟨136,-8⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨9,26⟩ ⟨208,76⟩ ⟨1,0⟩ 3) (.leaf ⟨16,18⟩ ⟨178,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨20,25⟩ ⟨218,26⟩ ⟨1,-1⟩ 3)))) (.splitY2 (.leaf ⟨15,35⟩ ⟨148,22⟩ ⟨0,0⟩ 4) (.leaf ⟨15,20⟩ ⟨116,-4⟩ ⟨0,0⟩ 3)))
private theorem c_95 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-819200) (557056) (32768) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitX3 t_94 t_95
private theorem c_96 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-851968) (557056) (65536) (32768) t_96 = true := combine_splitX3 (by decide) c_94 c_95
private def t_97 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.leaf ⟨7,10⟩ ⟨60,-4⟩ ⟨0,0⟩ 5)))
private theorem c_97 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-884736) (622592) (32768) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨9,22⟩ ⟨196,60⟩ ⟨1,0⟩ 4)) (.splitX2 (.leaf ⟨22,27⟩ ⟨218,-2⟩ ⟨1,0⟩ 2) (.leaf ⟨14,18⟩ ⟨178,16⟩ ⟨1,-1⟩ 4))) (.splitX3 .skip (.splitX2 .skip (.splitY2 (.leaf ⟨25,39⟩ ⟨152,0⟩ ⟨0,0⟩ 6) (.leaf ⟨10,12⟩ ⟨178,0⟩ ⟨1,-1⟩ 4)))))
private theorem c_98 : checkTwoVarTree true (737280) (663552) (16384) (8192) (-819200) (622592) (32768) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨23,33⟩ ⟨144,-4⟩ ⟨0,0⟩ 4)) (.leaf ⟨22,35⟩ ⟨144,-16⟩ ⟨0,0⟩ 5)) (.splitX3 .skip (.splitX2 (.leaf ⟨4,24⟩ ⟨212,86⟩ ⟨1,0⟩ 4) (.leaf ⟨12,18⟩ ⟨206,8⟩ ⟨1,-1⟩ 3))))
private theorem c_99 : checkTwoVarTree true (737280) (679936) (16384) (8192) (-819200) (622592) (32768) (32768) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitY2 t_98 t_99
private theorem c_100 : checkTwoVarTree true (737280) (671744) (16384) (16384) (-819200) (622592) (32768) (32768) t_100 = true := combine_splitY2 (by decide) c_98 c_99
private def t_101 : TwoVarTree := (.splitY2 (.leaf ⟨15,22⟩ ⟨218,28⟩ ⟨1,0⟩ 3) (.leaf ⟨15,20⟩ ⟨120,-16⟩ ⟨0,0⟩ 4))
private theorem c_101 : checkTwoVarTree true (770048) (671744) (16384) (16384) (-819200) (622592) (32768) (32768) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitX2 t_100 t_101
private theorem c_102 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-819200) (622592) (32768) (32768) t_102 = true := combine_splitX2 (by decide) c_100 c_101
private def t_103 : TwoVarTree := .splitX3 t_97 t_102
private theorem c_103 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-851968) (622592) (65536) (32768) t_103 = true := combine_splitX3 (by decide) c_97 c_102
private def t_104 : TwoVarTree := .splitY3 t_96 t_103
private theorem c_104 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-851968) (589824) (65536) (65536) t_104 = true := combine_splitY3 (by decide) c_96 c_103
private def t_105 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3) (.splitX2 (.leaf ⟨9,26⟩ ⟨216,68⟩ ⟨1,0⟩ 3) (.leaf ⟨5,36⟩ ⟨120,24⟩ ⟨0,0⟩ 3))) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4))) (.leaf ⟨10,19⟩ ⟨218,60⟩ ⟨1,0⟩ 4)) (.leaf ⟨14,21⟩ ⟨128,0⟩ ⟨0,0⟩ 5))
private theorem c_105 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-884736) (557056) (32768) (32768) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨21,36⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨11,22⟩ ⟨112,4⟩ ⟨0,0⟩ 4)) (.leaf ⟨7,10⟩ ⟨78,0⟩ ⟨0,0⟩ 3))
private theorem c_106 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-819200) (557056) (32768) (32768) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitX3 t_105 t_106
private theorem c_107 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-851968) (557056) (65536) (32768) t_107 = true := combine_splitX3 (by decide) c_105 c_106
private def t_108 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨10,15⟩ ⟨218,26⟩ ⟨1,0⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 5) (.leaf ⟨6,11⟩ ⟨106,14⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨11,19⟩ ⟨218,40⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 6)))
private theorem c_108 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-851968) (622592) (65536) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitY3 t_107 t_108
private theorem c_109 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-851968) (589824) (65536) (65536) t_109 = true := combine_splitY3 (by decide) c_107 c_108
private def t_110 : TwoVarTree := .splitY2 t_104 t_109
private theorem c_110 : checkTwoVarTree true (753664) (688128) (32768) (32768) (-851968) (589824) (65536) (65536) t_110 = true := combine_splitY2 (by decide) c_104 c_109
private def t_111 : TwoVarTree := .splitX2 t_93 t_110
private theorem c_111 : checkTwoVarTree true (720896) (688128) (65536) (32768) (-851968) (589824) (65536) (65536) t_111 = true := combine_splitX2 (by decide) c_93 c_110
private def t_112 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨9,20⟩ ⟨172,32⟩ ⟨1,0⟩ 4))) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨8,17⟩ ⟨154,32⟩ ⟨1,0⟩ 5)) (.splitX3 .skip (.leaf ⟨8,13⟩ ⟨154,24⟩ ⟨1,0⟩ 5)))) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4)) (.splitX3 .skip (.splitX2 (.leaf ⟨9,16⟩ ⟨202,42⟩ ⟨1,0⟩ 3) (.leaf ⟨10,13⟩ ⟨176,0⟩ ⟨1,-1⟩ 4)))) (.leaf ⟨11,16⟩ ⟨218,28⟩ ⟨1,0⟩ 3)))
private theorem c_112 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-884736) (557056) (32768) (32768) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨18,25⟩ ⟨218,14⟩ ⟨1,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨8,18⟩ ⟨170,40⟩ ⟨1,0⟩ 4) (.leaf ⟨3,26⟩ ⟨204,68⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 4))) (.splitY3 (.leaf ⟨17,37⟩ ⟨126,-14⟩ ⟨0,0⟩ 6) (.splitX3 (.splitX2 (.leaf ⟨7,19⟩ ⟨204,56⟩ ⟨1,0⟩ 3) (.leaf ⟨9,15⟩ ⟨164,12⟩ ⟨1,-1⟩ 3)) (.leaf ⟨9,19⟩ ⟨218,50⟩ ⟨1,-1⟩ 4))))
private theorem c_113 : checkTwoVarTree true (671744) (737280) (16384) (16384) (-819200) (557056) (32768) (32768) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := (.leaf ⟨8,28⟩ ⟨218,66⟩ ⟨1,0⟩ 4)
private theorem c_114 : checkTwoVarTree true (704512) (737280) (16384) (16384) (-819200) (557056) (32768) (32768) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := .splitX2 t_113 t_114
private theorem c_115 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-819200) (557056) (32768) (32768) t_115 = true := combine_splitX2 (by decide) c_113 c_114
private def t_116 : TwoVarTree := .splitX3 t_112 t_115
private theorem c_116 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-851968) (557056) (65536) (32768) t_116 = true := combine_splitX3 (by decide) c_112 c_115
private def t_117 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.leaf ⟨11,13⟩ ⟨218,-8⟩ ⟨1,0⟩ 3)))
private theorem c_117 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-884736) (622592) (32768) (32768) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨9,20⟩ ⟨210,48⟩ ⟨1,0⟩ 3) (.leaf ⟨9,15⟩ ⟨176,16⟩ ⟨1,-1⟩ 3))) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨5,13⟩ ⟨148,16⟩ ⟨1,-1⟩ 3))))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨7,13⟩ ⟨154,28⟩ ⟨1,0⟩ 3) (.leaf ⟨9,13⟩ ⟨170,0⟩ ⟨1,-1⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,19⟩ ⟨180,72⟩ ⟨1,0⟩ 4) (.leaf ⟨6,10⟩ ⟨184,16⟩ ⟨1,-1⟩ 4)))))
private theorem c_118 : checkTwoVarTree true (671744) (737280) (16384) (16384) (-819200) (622592) (32768) (32768) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := (.leaf ⟨12,16⟩ ⟨218,6⟩ ⟨1,0⟩ 5)
private theorem c_119 : checkTwoVarTree true (704512) (737280) (16384) (16384) (-819200) (622592) (32768) (32768) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := .splitX2 t_118 t_119
private theorem c_120 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-819200) (622592) (32768) (32768) t_120 = true := combine_splitX2 (by decide) c_118 c_119
private def t_121 : TwoVarTree := .splitX3 t_117 t_120
private theorem c_121 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-851968) (622592) (65536) (32768) t_121 = true := combine_splitX3 (by decide) c_117 c_120
private def t_122 : TwoVarTree := .splitY3 t_116 t_121
private theorem c_122 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-851968) (589824) (65536) (65536) t_122 = true := combine_splitY3 (by decide) c_116 c_121
private def t_123 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨9,15⟩ ⟨212,28⟩ ⟨1,0⟩ 7) (.splitX2 (.leaf ⟨13,19⟩ ⟨218,-4⟩ ⟨1,0⟩ 2) (.leaf ⟨9,11⟩ ⟨162,0⟩ ⟨1,-1⟩ 3))) (.splitX3 .skip (.splitX2 (.leaf ⟨7,11⟩ ⟨134,0⟩ ⟨1,-1⟩ 5) (.leaf ⟨9,13⟩ ⟨218,36⟩ ⟨1,0⟩ 2)))) (.leaf ⟨5,16⟩ ⟨218,62⟩ ⟨1,0⟩ 4)) (.splitY2 (.leaf ⟨11,14⟩ ⟨218,24⟩ ⟨1,0⟩ 2) (.leaf ⟨5,15⟩ ⟨218,90⟩ ⟨1,0⟩ 2)))
private theorem c_123 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-884736) (557056) (32768) (32768) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨7,24⟩ ⟨218,86⟩ ⟨1,0⟩ 2) (.leaf ⟨5,23⟩ ⟨218,74⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 6))
private theorem c_124 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-819200) (557056) (32768) (32768) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := .splitX3 t_123 t_124
private theorem c_125 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-851968) (557056) (65536) (32768) t_125 = true := combine_splitX3 (by decide) c_123 c_124
private def t_126 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 5)) (.leaf ⟨5,11⟩ ⟨218,82⟩ ⟨1,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨8,15⟩ ⟨218,26⟩ ⟨1,0⟩ 4) (.leaf ⟨8,11⟩ ⟨218,18⟩ ⟨1,-1⟩ 4)) (.leaf ⟨5,15⟩ ⟨218,90⟩ ⟨1,0⟩ 3)))
private theorem c_126 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-851968) (622592) (65536) (32768) t_126 = true := by decide +kernel
private def t_127 : TwoVarTree := .splitY3 t_125 t_126
private theorem c_127 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-851968) (589824) (65536) (65536) t_127 = true := combine_splitY3 (by decide) c_125 c_126
private def t_128 : TwoVarTree := .splitY2 t_122 t_127
private theorem c_128 : checkTwoVarTree true (688128) (753664) (32768) (32768) (-851968) (589824) (65536) (65536) t_128 = true := combine_splitY2 (by decide) c_122 c_127
private def t_129 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨15,24⟩ ⟨140,-2⟩ ⟨0,0⟩ 5) (.leaf ⟨8,11⟩ ⟨218,30⟩ ⟨1,-1⟩ 5)) (.leaf ⟨4,5⟩ ⟨51,-7⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨7,26⟩ ⟨146,24⟩ ⟨0,0⟩ 4) (.leaf ⟨8,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_129 : checkTwoVarTree true (753664) (737280) (32768) (16384) (-851968) (557056) (65536) (32768) t_129 = true := by decide +kernel
private def t_130 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨7,14⟩ ⟨218,64⟩ ⟨1,0⟩ 3) (.leaf ⟨8,11⟩ ⟨134,-16⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨10,13⟩ ⟨218,26⟩ ⟨1,-1⟩ 4) (.leaf ⟨8,11⟩ ⟨134,-16⟩ ⟨0,0⟩ 3)))
private theorem c_130 : checkTwoVarTree true (753664) (737280) (32768) (16384) (-851968) (622592) (65536) (32768) t_130 = true := by decide +kernel
private def t_131 : TwoVarTree := .splitY3 t_129 t_130
private theorem c_131 : checkTwoVarTree true (753664) (737280) (32768) (16384) (-851968) (589824) (65536) (65536) t_131 = true := combine_splitY3 (by decide) c_129 c_130
private def t_132 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨6,11⟩ ⟨102,0⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨7,12⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨212,90⟩ ⟨1,-1⟩ 5) .skip) (.splitX2 (.leaf ⟨7,11⟩ ⟨138,-4⟩ ⟨0,0⟩ 3) .skip)))
private theorem c_132 : checkTwoVarTree true (753664) (770048) (32768) (16384) (-851968) (589824) (65536) (65536) t_132 = true := by decide +kernel
private def t_133 : TwoVarTree := .splitY2 t_131 t_132
private theorem c_133 : checkTwoVarTree true (753664) (753664) (32768) (32768) (-851968) (589824) (65536) (65536) t_133 = true := combine_splitY2 (by decide) c_131 c_132
private def t_134 : TwoVarTree := .splitX2 t_128 t_133
private theorem c_134 : checkTwoVarTree true (720896) (753664) (65536) (32768) (-851968) (589824) (65536) (65536) t_134 = true := combine_splitX2 (by decide) c_128 c_133
private def t_135 : TwoVarTree := .splitY2 t_111 t_134
private theorem c_135 : checkTwoVarTree true (720896) (720896) (65536) (65536) (-851968) (589824) (65536) (65536) t_135 = true := combine_splitY2 (by decide) c_111 c_134
private def t_136 : TwoVarTree := .splitX2 t_70 t_135
private theorem c_136 : checkTwoVarTree true (655360) (720896) (131072) (65536) (-851968) (589824) (65536) (65536) t_136 = true := combine_splitX2 (by decide) c_70 c_135
private def t_137 : TwoVarTree := .splitY2 t_29 t_136
private theorem c_137 : checkTwoVarTree true (655360) (655360) (131072) (131072) (-851968) (589824) (65536) (65536) t_137 = true := combine_splitY2 (by decide) c_29 c_136
private def t_138 : TwoVarTree := .splitX3 t_0 t_137
private theorem c_138 : checkTwoVarTree true (655360) (655360) (131072) (131072) (-917504) (589824) (131072) (65536) t_138 = true := combine_splitX3 (by decide) c_0 c_137
private def t_139 : TwoVarTree := .skip
private theorem c_139 : checkTwoVarTree true (655360) (655360) (131072) (131072) (-983040) (720896) (65536) (65536) t_139 = true := by decide +kernel
private def t_140 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨11,20⟩ ⟨218,24⟩ ⟨1,0⟩ 3))))))) .skip))
private theorem c_140 : checkTwoVarTree true (655360) (589824) (131072) (65536) (-851968) (720896) (65536) (65536) t_140 = true := by decide +kernel
private def t_141 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨5,8⟩ ⟨154,14⟩ ⟨1,-1⟩ 5))))) .skip)))) .skip)
private theorem c_141 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-851968) (720896) (65536) (65536) t_141 = true := by decide +kernel
private def t_142 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨10,14⟩ ⟨218,20⟩ ⟨1,-1⟩ 5)) .skip) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3)))) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨11,16⟩ ⟨218,2⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨7,10⟩ ⟨102,-16⟩ ⟨0,0⟩ 6))) .skip)))
private theorem c_142 : checkTwoVarTree true (720896) (688128) (65536) (32768) (-851968) (720896) (65536) (65536) t_142 = true := by decide +kernel
private def t_143 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.splitY2 (.leaf ⟨12,12⟩ ⟨218,-46⟩ ⟨1,-1⟩ 4) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3) .skip)))) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨8,9⟩ ⟨218,-14⟩ ⟨1,-2⟩ 6)) .skip) (.leaf ⟨3,6⟩ ⟨218,42⟩ ⟨1,-1⟩ 5)) (.leaf ⟨5,9⟩ ⟨218,46⟩ ⟨1,-1⟩ 4))) .skip)) (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨7,10⟩ ⟨218,30⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨186,-16⟩ ⟨0,-1⟩ 5))) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,3⟩ ⟨63,2⟩ ⟨0,0⟩ 3) .skip)) .skip)))
private theorem c_143 : checkTwoVarTree true (720896) (753664) (65536) (32768) (-851968) (720896) (65536) (65536) t_143 = true := by decide +kernel
private def t_144 : TwoVarTree := .splitY2 t_142 t_143
private theorem c_144 : checkTwoVarTree true (720896) (720896) (65536) (65536) (-851968) (720896) (65536) (65536) t_144 = true := combine_splitY2 (by decide) c_142 c_143
private def t_145 : TwoVarTree := .splitX2 t_141 t_144
private theorem c_145 : checkTwoVarTree true (655360) (720896) (131072) (65536) (-851968) (720896) (65536) (65536) t_145 = true := combine_splitX2 (by decide) c_141 c_144
private def t_146 : TwoVarTree := .splitY2 t_140 t_145
private theorem c_146 : checkTwoVarTree true (655360) (655360) (131072) (131072) (-851968) (720896) (65536) (65536) t_146 = true := combine_splitY2 (by decide) c_140 c_145
private def t_147 : TwoVarTree := .splitX3 t_139 t_146
private theorem c_147 : checkTwoVarTree true (655360) (655360) (131072) (131072) (-917504) (720896) (131072) (65536) t_147 = true := combine_splitX3 (by decide) c_139 c_146
private def t_148 : TwoVarTree := .splitY3 t_138 t_147
private theorem c_148 : checkTwoVarTree true (655360) (655360) (131072) (131072) (-917504) (655360) (131072) (131072) t_148 = true := combine_splitY3 (by decide) c_138 c_147

def s3_tree_259 : TwoVarTree := t_148
theorem s3_cert_259 : checkTwoVarTree true (655360) (655360) (131072) (131072) (-917504) (655360) (131072) (131072) s3_tree_259 = true := c_148

end DualSmale
