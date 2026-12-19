import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229571 : CertTree := (.conflictDup 2 5 6 8)
theorem t229571_ok : checkTreeNode 11 72 17 [2,9,1,16,4,3,15,6,8,5] [] [] t229571 = true := by
  decide +kernel
def t229570 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t229570_ok : checkTreeNode 11 72 17 [2,9,1,0,4,3,15,6,8,5] [16] [] t229570 = true := by
  decide +kernel
def t229569 : CertTree := (.conflictDup 0 4 6 9)
theorem t229569_ok : checkTreeNode 11 72 17 [2,9,1,16,4,3,15,5,8,6] [] [] t229569 = true := by
  decide +kernel
def t229568 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t229568_ok : checkTreeNode 11 72 17 [2,9,1,0,4,3,15,5,8,6] [16] [] t229568 = true := by
  decide +kernel
def t227940 : CertTree := (.branch false t229570 [(3,t229571)])
theorem t227940_ok : checkTreeNode 11 72 16 [2,9,1,0,4,3,15,6,8,5] [] [] t227940 = true := by
  dsimp only [t227940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229570_ok,t229571_ok]
  decide +kernel
def t227939 : CertTree := (.conflictDup 3 5 7 10)
theorem t227939_ok : checkTreeNode 11 72 16 [2,9,1,15,4,3,0,6,8,5] [] [] t227939 = true := by
  decide +kernel
def t227938 : CertTree := (.dual 8 [(1,p 0x890730839468c41842082102),(2,p 0x39ce)] [])
theorem t227938_ok : checkTreeNode 11 72 16 [2,9,1,0,4,3,0,6,8,5] [15] [] t227938 = true := by
  decide +kernel
def t227937 : CertTree := (.branch false t229568 [(3,t229569)])
theorem t227937_ok : checkTreeNode 11 72 16 [2,9,1,0,4,3,15,5,8,6] [] [] t227937 = true := by
  dsimp only [t227937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229568_ok,t229569_ok]
  decide +kernel
def t227936 : CertTree := (.conflictDup 3 5 7 10)
theorem t227936_ok : checkTreeNode 11 72 16 [2,9,1,15,4,3,0,5,8,6] [] [] t227936 = true := by
  decide +kernel
def t227935 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t227935_ok : checkTreeNode 11 72 16 [2,9,1,0,4,3,0,5,8,6] [15] [] t227935 = true := by
  decide +kernel
def t224774 : CertTree := (.branch false t227938 [(3,t227939),(6,t227940)])
theorem t224774_ok : checkTreeNode 11 72 15 [2,9,1,0,4,3,0,6,8,5] [] [] t224774 = true := by
  dsimp only [t224774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227938_ok,t227939_ok,t227940_ok]
  decide +kernel
def t224773 : CertTree := (.branch false t227935 [(3,t227936),(6,t227937)])
theorem t224773_ok : checkTreeNode 11 72 15 [2,9,1,0,4,3,0,5,8,6] [] [] t224773 = true := by
  dsimp only [t224773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227935_ok,t227936_ok,t227937_ok]
  decide +kernel
def t217655 : CertTree := (.advance 7 9 t224774)
theorem t217655_ok : checkTreeNode 11 72 14 [2,9,1,0,4,3,0,6,8,5] [] [] t217655 = true := by
  dsimp only [t217655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224774_ok]
  decide +kernel
def t217654 : CertTree := (.advance 8 10 t224773)
theorem t217654_ok : checkTreeNode 11 72 14 [2,9,1,0,4,3,0,5,8,6] [] [] t217654 = true := by
  dsimp only [t217654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224773_ok]
  decide +kernel
def t203191 : CertTree := (.conflictDup 6 8 8 10)
theorem t203191_ok : checkTreeNode 11 72 13 [2,6,1,0,10,3,12,4,11,5] [] [] t203191 = true := by
  decide +kernel
def t203190 : CertTree := (.conflictDup 2 4 4 6)
theorem t203190_ok : checkTreeNode 11 72 13 [2,6,1,12,10,3,0,4,11,5] [] [] t203190 = true := by
  decide +kernel
def t203189 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t203189_ok : checkTreeNode 11 72 13 [2,6,1,0,10,3,0,4,11,5] [12] [] t203189 = true := by
  decide +kernel
def t203188 : CertTree := (.advance 8 10 t217655)
theorem t203188_ok : checkTreeNode 11 72 13 [2,9,1,0,4,3,0,6,8,5] [] [] t203188 = true := by
  dsimp only [t203188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217655_ok]
  decide +kernel
def t203187 : CertTree := (.advance 7 9 t217654)
theorem t203187_ok : checkTreeNode 11 72 13 [2,9,1,0,4,3,0,5,8,6] [] [] t203187 = true := by
  dsimp only [t203187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217654_ok]
  decide +kernel
def t177076 : CertTree := (.branch false t203189 [(3,t203190),(6,t203191)])
theorem t177076_ok : checkTreeNode 11 72 12 [2,6,1,0,10,3,0,4,11,5] [] [] t177076 = true := by
  dsimp only [t177076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203189_ok,t203190_ok,t203191_ok]
  decide +kernel
def t177075 : CertTree := (.dual 9999 [(833,p 0x15292812938949868c41842082102),(1667,p 0x152528122106)] [])
theorem t177075_ok : checkTreeNode 11 72 12 [2,6,1,0,10,3,11,4,0,5] [] [] t177075 = true := by
  decide +kernel
def t177074 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t177074_ok : checkTreeNode 11 72 12 [2,6,1,11,10,3,0,4,0,5] [] [] t177074 = true := by
  decide +kernel
def t177073 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t177073_ok : checkTreeNode 11 72 12 [2,6,1,0,10,3,0,4,0,5] [11] [] t177073 = true := by
  decide +kernel
def t177072 : CertTree := (.advance 0 3 t203188)
theorem t177072_ok : checkTreeNode 11 72 12 [2,9,1,0,4,3,0,6,8,5] [] [] t177072 = true := by
  dsimp only [t177072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203188_ok]
  decide +kernel
def t177071 : CertTree := (.advance 0 3 t203187)
theorem t177071_ok : checkTreeNode 11 72 12 [2,9,1,0,4,3,0,5,8,6] [] [] t177071 = true := by
  dsimp only [t177071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203187_ok]
  decide +kernel
def t142587 : CertTree := (.dual 3 [(1,p 0x88e730d24420c2104)] [])
theorem t142587_ok : checkTreeNode 11 72 11 [2,6,1,0,0,3,0,4,10,5] [] [] t142587 = true := by
  decide +kernel
def t142586 : CertTree := (.dual 10 [(1,p 0x1529281a48841842082102),(1,p 0x1525281a48841842082102),(1,p 0x5494a06922106)] [])
theorem t142586_ok : checkTreeNode 11 72 11 [2,6,1,0,0,3,10,4,0,5] [] [] t142586 = true := by
  decide +kernel
def t142585 : CertTree := (.branch false t177073 [(3,t177074),(6,t177075),(8,t177076)])
theorem t142585_ok : checkTreeNode 11 72 11 [2,6,1,0,10,3,0,4,0,5] [] [] t142585 = true := by
  dsimp only [t142585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177073_ok,t177074_ok,t177075_ok,t177076_ok]
  decide +kernel
def t142584 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462903146),(1,p 0x2a5250448398314a)] [])
theorem t142584_ok : checkTreeNode 11 72 11 [2,6,1,10,0,3,0,4,0,5] [] [] t142584 = true := by
  decide +kernel
def t142583 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t142583_ok : checkTreeNode 11 72 11 [2,6,1,0,0,3,0,4,0,5] [10] [] t142583 = true := by
  decide +kernel
def t142582 : CertTree := (.advance 0 2 t177072)
theorem t142582_ok : checkTreeNode 11 72 11 [2,9,1,0,4,3,0,6,8,5] [] [] t142582 = true := by
  dsimp only [t142582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177072_ok]
  decide +kernel
def t142581 : CertTree := (.advance 0 2 t177071)
theorem t142581_ok : checkTreeNode 11 72 11 [2,9,1,0,4,3,0,5,8,6] [] [] t142581 = true := by
  dsimp only [t142581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177071_ok]
  decide +kernel
def t103154 : CertTree := (.branch false t142583 [(3,t142584),(4,t142585),(6,t142586),(8,t142587)])
theorem t103154_ok : checkTreeNode 11 72 10 [2,6,1,0,0,3,0,4,0,5] [] [] t103154 = true := by
  dsimp only [t103154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142583_ok,t142584_ok,t142585_ok,t142586_ok,t142587_ok]
  decide +kernel
def t103153 : CertTree := (.conflictDup 6 8 8 10)
theorem t103153_ok : checkTreeNode 11 72 10 [2,0,1,0,5,3,9,4,7,6] [] [] t103153 = true := by
  decide +kernel
def t103152 : CertTree := (.conflictDup 3 6 7 10)
theorem t103152_ok : checkTreeNode 11 72 10 [2,0,1,9,5,3,0,4,7,6] [] [] t103152 = true := by
  decide +kernel
def t103151 : CertTree := (.conflictDup 0 2 7 9)
theorem t103151_ok : checkTreeNode 11 72 10 [2,9,1,0,5,3,0,4,7,6] [] [] t103151 = true := by
  decide +kernel
def t103150 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103150_ok : checkTreeNode 11 72 10 [2,0,1,0,5,3,0,4,7,6] [9] [] t103150 = true := by
  decide +kernel
def t103149 : CertTree := (.conflictDup 6 8 8 10)
theorem t103149_ok : checkTreeNode 11 72 10 [2,0,1,0,5,3,9,4,6,7] [] [] t103149 = true := by
  decide +kernel
def t103148 : CertTree := (.conflictDup 3 6 7 10)
theorem t103148_ok : checkTreeNode 11 72 10 [2,0,1,9,5,3,0,4,6,7] [] [] t103148 = true := by
  decide +kernel
def t103147 : CertTree := (.conflictDup 1 3 7 9)
theorem t103147_ok : checkTreeNode 11 72 10 [2,9,1,0,5,3,0,4,6,7] [] [] t103147 = true := by
  decide +kernel
def t103146 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103146_ok : checkTreeNode 11 72 10 [2,0,1,0,5,3,0,4,6,7] [9] [] t103146 = true := by
  decide +kernel
def t103145 : CertTree := (.dual 10002 [(417,p 0xd1883122082),(1458,p 0xb14830e1882),(417,p 0x910830e1882)] [])
theorem t103145_ok : checkTreeNode 11 72 10 [2,0,1,0,4,3,9,8,6,5] [] [] t103145 = true := by
  decide +kernel
def t103144 : CertTree := (.conflictDup 2 5 7 9)
theorem t103144_ok : checkTreeNode 11 72 10 [2,0,1,9,4,3,0,8,6,5] [] [] t103144 = true := by
  decide +kernel
def t103143 : CertTree := (.conflictDup 0 2 8 10)
theorem t103143_ok : checkTreeNode 11 72 10 [2,9,1,0,4,3,0,8,6,5] [] [] t103143 = true := by
  decide +kernel
def t103142 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103142_ok : checkTreeNode 11 72 10 [2,0,1,0,4,3,0,8,6,5] [9] [] t103142 = true := by
  decide +kernel
def t103141 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t103141_ok : checkTreeNode 11 72 10 [2,0,1,0,4,3,9,6,8,5] [] [] t103141 = true := by
  decide +kernel
def t103140 : CertTree := (.conflictDup 3 5 8 10)
theorem t103140_ok : checkTreeNode 11 72 10 [2,0,1,9,4,3,0,6,8,5] [] [] t103140 = true := by
  decide +kernel
def t103139 : CertTree := (.advance 1 3 t142582)
theorem t103139_ok : checkTreeNode 11 72 10 [2,9,1,0,4,3,0,6,8,5] [] [] t103139 = true := by
  dsimp only [t103139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142582_ok]
  decide +kernel
def t103138 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103138_ok : checkTreeNode 11 72 10 [2,0,1,0,4,3,0,6,8,5] [9] [] t103138 = true := by
  decide +kernel
def t103137 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t103137_ok : checkTreeNode 11 72 10 [2,0,1,0,4,3,9,8,5,6] [] [] t103137 = true := by
  decide +kernel
def t103136 : CertTree := (.conflictDup 3 5 7 9)
theorem t103136_ok : checkTreeNode 11 72 10 [2,0,1,9,4,3,0,8,5,6] [] [] t103136 = true := by
  decide +kernel
def t103135 : CertTree := (.conflictDup 0 2 8 10)
theorem t103135_ok : checkTreeNode 11 72 10 [2,9,1,0,4,3,0,8,5,6] [] [] t103135 = true := by
  decide +kernel
def t103134 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103134_ok : checkTreeNode 11 72 10 [2,0,1,0,4,3,0,8,5,6] [9] [] t103134 = true := by
  decide +kernel
def t103133 : CertTree := (.conflictDup 6 8 8 10)
theorem t103133_ok : checkTreeNode 11 72 10 [2,0,1,0,4,3,9,5,8,6] [] [] t103133 = true := by
  decide +kernel
def t103132 : CertTree := (.conflictDup 2 5 8 10)
theorem t103132_ok : checkTreeNode 11 72 10 [2,0,1,9,4,3,0,5,8,6] [] [] t103132 = true := by
  decide +kernel
def t103131 : CertTree := (.advance 1 3 t142581)
theorem t103131_ok : checkTreeNode 11 72 10 [2,9,1,0,4,3,0,5,8,6] [] [] t103131 = true := by
  dsimp only [t103131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142581_ok]
  decide +kernel
def t103130 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103130_ok : checkTreeNode 11 72 10 [2,0,1,0,4,3,0,5,8,6] [9] [] t103130 = true := by
  decide +kernel
def t63901 : CertTree := (.conflictDup 6 8 8 10)
theorem t63901_ok : checkTreeNode 11 72 9 [2,0,1,0,6,3,8,4,7,5] [] [] t63901 = true := by
  decide +kernel
def t63900 : CertTree := (.conflictDup 2 4 4 6)
theorem t63900_ok : checkTreeNode 11 72 9 [2,0,1,8,6,3,0,4,7,5] [] [] t63900 = true := by
  decide +kernel
def t63899 : CertTree := (.conflictDup 0 3 7 9)
theorem t63899_ok : checkTreeNode 11 72 9 [2,8,1,0,6,3,0,4,7,5] [] [] t63899 = true := by
  decide +kernel
def t63898 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t63898_ok : checkTreeNode 11 72 9 [2,0,1,0,6,3,0,4,7,5] [8] [] t63898 = true := by
  decide +kernel
def t63897 : CertTree := (.advance 0 3 t103154)
theorem t63897_ok : checkTreeNode 11 72 9 [2,6,1,0,0,3,0,4,0,5] [] [] t63897 = true := by
  dsimp only [t63897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103154_ok]
  decide +kernel
def t63896 : CertTree := (.conflictDup 5 7 8 10)
theorem t63896_ok : checkTreeNode 11 72 9 [2,0,1,0,7,3,8,4,5,6] [] [] t63896 = true := by
  decide +kernel
def t63895 : CertTree := (.conflictDup 3 5 7 10)
theorem t63895_ok : checkTreeNode 11 72 9 [2,0,1,8,7,3,0,4,5,6] [] [] t63895 = true := by
  decide +kernel
def t63894 : CertTree := (.conflictDup 0 3 8 10)
theorem t63894_ok : checkTreeNode 11 72 9 [2,8,1,0,7,3,0,4,5,6] [] [] t63894 = true := by
  decide +kernel
def t63893 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t63893_ok : checkTreeNode 11 72 9 [2,0,1,0,7,3,0,4,5,6] [8] [] t63893 = true := by
  decide +kernel
def t63892 : CertTree := (.branch false t103150 [(1,t103151),(3,t103152),(6,t103153)])
theorem t63892_ok : checkTreeNode 11 72 9 [2,0,1,0,5,3,0,4,7,6] [] [] t63892 = true := by
  dsimp only [t63892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103150_ok,t103151_ok,t103152_ok,t103153_ok]
  decide +kernel
def t63891 : CertTree := (.branch false t103146 [(1,t103147),(3,t103148),(6,t103149)])
theorem t63891_ok : checkTreeNode 11 72 9 [2,0,1,0,5,3,0,4,6,7] [] [] t63891 = true := by
  dsimp only [t63891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103146_ok,t103147_ok,t103148_ok,t103149_ok]
  decide +kernel
def t63890 : CertTree := (.dual 9998 [(247,p 0x44d1483162882),(185,p 0x44b1483162882),(864,p 0x44b1483122082),(185,p 0x3cb1483122082),(62,p 0x14a50e1882)] [])
theorem t63890_ok : checkTreeNode 11 72 9 [2,0,1,0,0,3,4,8,6,5] [] [] t63890 = true := by
  decide +kernel
def t63889 : CertTree := (.conflictDup 4 6 8 10)
theorem t63889_ok : checkTreeNode 11 72 9 [2,0,1,0,8,3,4,0,6,5] [] [] t63889 = true := by
  decide +kernel
def t63888 : CertTree := (.dual 100 [(4,p 0x2a520e29061e39481ca3122082),(4,p 0x2a520e25061e39481ca3122082),(4,p 0x2a520e25061e314818a3122082),(7,p 0xe1882)] [])
theorem t63888_ok : checkTreeNode 11 72 9 [2,0,1,8,0,3,4,0,6,5] [] [] t63888 = true := by
  decide +kernel
def t63887 : CertTree := (.conflictDup 0 3 8 10)
theorem t63887_ok : checkTreeNode 11 72 9 [2,8,1,0,0,3,4,0,6,5] [] [] t63887 = true := by
  decide +kernel
def t63886 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t63886_ok : checkTreeNode 11 72 9 [2,0,1,0,0,3,4,0,6,5] [8] [] t63886 = true := by
  decide +kernel
def t63885 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t63885_ok : checkTreeNode 11 72 9 [2,0,1,0,0,3,4,8,5,6] [] [] t63885 = true := by
  decide +kernel
def t63884 : CertTree := (.conflictDup 4 6 8 10)
theorem t63884_ok : checkTreeNode 11 72 9 [2,0,1,0,8,3,4,0,5,6] [] [] t63884 = true := by
  decide +kernel
def t63883 : CertTree := (.dual 10003 [(1429,p 0x2a4a0e25061e314818a3122082),(357,p 0xe1882)] [])
theorem t63883_ok : checkTreeNode 11 72 9 [2,0,1,8,0,3,4,0,5,6] [] [] t63883 = true := by
  decide +kernel
def t63882 : CertTree := (.conflictDup 0 3 8 10)
theorem t63882_ok : checkTreeNode 11 72 9 [2,8,1,0,0,3,4,0,5,6] [] [] t63882 = true := by
  decide +kernel
def t63881 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t63881_ok : checkTreeNode 11 72 9 [2,0,1,0,0,3,4,0,5,6] [8] [] t63881 = true := by
  decide +kernel
def t63880 : CertTree := (.branch false t103142 [(1,t103143),(3,t103144),(6,t103145)])
theorem t63880_ok : checkTreeNode 11 72 9 [2,0,1,0,4,3,0,8,6,5] [] [] t63880 = true := by
  dsimp only [t63880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103142_ok,t103143_ok,t103144_ok,t103145_ok]
  decide +kernel
def t63879 : CertTree := (.conflictDup 5 7 8 10)
theorem t63879_ok : checkTreeNode 11 72 9 [2,0,1,0,4,3,8,0,6,5] [] [] t63879 = true := by
  decide +kernel
def t63878 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t63878_ok : checkTreeNode 11 72 9 [2,0,1,8,4,3,0,0,6,5] [] [] t63878 = true := by
  decide +kernel
def t63877 : CertTree := (.conflictDup 0 3 8 10)
theorem t63877_ok : checkTreeNode 11 72 9 [2,8,1,0,4,3,0,0,6,5] [] [] t63877 = true := by
  decide +kernel
def t63876 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t63876_ok : checkTreeNode 11 72 9 [2,0,1,0,4,3,0,0,6,5] [8] [] t63876 = true := by
  decide +kernel
def t63875 : CertTree := (.branch false t103138 [(1,t103139),(3,t103140),(6,t103141)])
theorem t63875_ok : checkTreeNode 11 72 9 [2,0,1,0,4,3,0,6,8,5] [] [] t63875 = true := by
  dsimp only [t63875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103138_ok,t103139_ok,t103140_ok,t103141_ok]
  decide +kernel
def t63874 : CertTree := (.dual 10000 [(714,p 0x54a4a0524e292614928f1c831a3082),(715,p 0x1525280e1882)] [])
theorem t63874_ok : checkTreeNode 11 72 9 [2,0,1,0,4,3,8,6,0,5] [] [] t63874 = true := by
  decide +kernel
def t63873 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t63873_ok : checkTreeNode 11 72 9 [2,0,1,8,4,3,0,6,0,5] [] [] t63873 = true := by
  decide +kernel
def t63872 : CertTree := (.dual 9998 [(833,p 0x54a4a0992730839468c41862083102),(3334,p 0x94a439ce),(1666,p 0x4a52)] [])
theorem t63872_ok : checkTreeNode 11 72 9 [2,8,1,0,4,3,0,6,0,5] [] [] t63872 = true := by
  decide +kernel
def t63871 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t63871_ok : checkTreeNode 11 72 9 [2,0,1,0,4,3,0,6,0,5] [8] [] t63871 = true := by
  decide +kernel
def t63870 : CertTree := (.branch false t103134 [(1,t103135),(3,t103136),(6,t103137)])
theorem t63870_ok : checkTreeNode 11 72 9 [2,0,1,0,4,3,0,8,5,6] [] [] t63870 = true := by
  dsimp only [t63870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103134_ok,t103135_ok,t103136_ok,t103137_ok]
  decide +kernel
def t63869 : CertTree := (.conflictDup 5 7 8 10)
theorem t63869_ok : checkTreeNode 11 72 9 [2,0,1,0,4,3,8,0,5,6] [] [] t63869 = true := by
  decide +kernel
def t63868 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t63868_ok : checkTreeNode 11 72 9 [2,0,1,8,4,3,0,0,5,6] [] [] t63868 = true := by
  decide +kernel
def t63867 : CertTree := (.conflictDup 0 3 8 10)
theorem t63867_ok : checkTreeNode 11 72 9 [2,8,1,0,4,3,0,0,5,6] [] [] t63867 = true := by
  decide +kernel
def t63866 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t63866_ok : checkTreeNode 11 72 9 [2,0,1,0,4,3,0,0,5,6] [8] [] t63866 = true := by
  decide +kernel
def t63865 : CertTree := (.branch false t103130 [(1,t103131),(3,t103132),(6,t103133)])
theorem t63865_ok : checkTreeNode 11 72 9 [2,0,1,0,4,3,0,5,8,6] [] [] t63865 = true := by
  dsimp only [t63865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103130_ok,t103131_ok,t103132_ok,t103133_ok]
  decide +kernel
def t63864 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t63864_ok : checkTreeNode 11 72 9 [2,0,1,0,4,3,8,5,0,6] [] [] t63864 = true := by
  decide +kernel
def t63863 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t63863_ok : checkTreeNode 11 72 9 [2,0,1,8,4,3,0,5,0,6] [] [] t63863 = true := by
  decide +kernel
def t63862 : CertTree := (.dual 9998 [(833,p 0x54a4a0992730839468c41862083102),(3334,p 0x94a439ce),(1666,p 0x4a52)] [])
theorem t63862_ok : checkTreeNode 11 72 9 [2,8,1,0,4,3,0,5,0,6] [] [] t63862 = true := by
  decide +kernel
def t63861 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t63861_ok : checkTreeNode 11 72 9 [2,0,1,0,4,3,0,5,0,6] [8] [] t63861 = true := by
  decide +kernel
def t32696 : CertTree := (.conflictDup 6 8 8 10)
theorem t32696_ok : checkTreeNode 11 72 8 [2,0,1,0,0,3,7,4,6,5] [] [] t32696 = true := by
  decide +kernel
def t32695 : CertTree := (.conflictDup 4 6 7 9)
theorem t32695_ok : checkTreeNode 11 72 8 [2,0,1,0,7,3,0,4,6,5] [] [] t32695 = true := by
  decide +kernel
def t32694 : CertTree := (.dual 10003 [(667,p 0x1528e61e314818a3122082),(866,p 0x1120e61a314818a3122082),(134,p 0x2241cc14a5122082)] [])
theorem t32694_ok : checkTreeNode 11 72 8 [2,0,1,7,0,3,0,4,6,5] [] [] t32694 = true := by
  decide +kernel
def t32693 : CertTree := (.conflictDup 0 3 7 9)
theorem t32693_ok : checkTreeNode 11 72 8 [2,7,1,0,0,3,0,4,6,5] [] [] t32693 = true := by
  decide +kernel
def t32692 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t32692_ok : checkTreeNode 11 72 8 [2,0,1,0,0,3,0,4,6,5] [7] [] t32692 = true := by
  decide +kernel
def t32691 : CertTree := (.branch false t63898 [(1,t63899),(3,t63900),(6,t63901)])
theorem t32691_ok : checkTreeNode 11 72 8 [2,0,1,0,6,3,0,4,7,5] [] [] t32691 = true := by
  dsimp only [t32691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63898_ok,t63899_ok,t63900_ok,t63901_ok]
  decide +kernel
def t32690 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t32690_ok : checkTreeNode 11 72 8 [2,0,1,0,6,3,7,4,0,5] [] [] t32690 = true := by
  decide +kernel
def t32689 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t32689_ok : checkTreeNode 11 72 8 [2,0,1,7,6,3,0,4,0,5] [] [] t32689 = true := by
  decide +kernel
def t32688 : CertTree := (.conflictDup 0 2 4 6)
theorem t32688_ok : checkTreeNode 11 72 8 [2,7,1,0,6,3,0,4,0,5] [] [] t32688 = true := by
  decide +kernel
def t32687 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t32687_ok : checkTreeNode 11 72 8 [2,0,1,0,6,3,0,4,0,5] [7] [] t32687 = true := by
  decide +kernel
def t32686 : CertTree := (.advance 0 2 t63897)
theorem t32686_ok : checkTreeNode 11 72 8 [2,6,1,0,0,3,0,4,0,5] [] [] t32686 = true := by
  dsimp only [t32686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63897_ok]
  decide +kernel
def t32685 : CertTree := (.conflictDup 6 8 8 10)
theorem t32685_ok : checkTreeNode 11 72 8 [2,0,1,0,0,3,7,4,5,6] [] [] t32685 = true := by
  decide +kernel
def t32684 : CertTree := (.branch false t63893 [(1,t63894),(3,t63895),(6,t63896)])
theorem t32684_ok : checkTreeNode 11 72 8 [2,0,1,0,7,3,0,4,5,6] [] [] t32684 = true := by
  dsimp only [t32684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63893_ok,t63894_ok,t63895_ok,t63896_ok]
  decide +kernel
def t32683 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314814a3122082)] [])
theorem t32683_ok : checkTreeNode 11 72 8 [2,0,1,7,0,3,0,4,5,6] [] [] t32683 = true := by
  decide +kernel
def t32682 : CertTree := (.conflictDup 0 2 7 9)
theorem t32682_ok : checkTreeNode 11 72 8 [2,7,1,0,0,3,0,4,5,6] [] [] t32682 = true := by
  decide +kernel
def t32681 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t32681_ok : checkTreeNode 11 72 8 [2,0,1,0,0,3,0,4,5,6] [7] [] t32681 = true := by
  decide +kernel
def t32680 : CertTree := (.advance 4 6 t63892)
theorem t32680_ok : checkTreeNode 11 72 8 [2,0,1,0,5,3,0,4,7,6] [] [] t32680 = true := by
  dsimp only [t32680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63892_ok]
  decide +kernel
def t32679 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t32679_ok : checkTreeNode 11 72 8 [2,0,1,0,5,3,7,4,0,6] [] [] t32679 = true := by
  decide +kernel
def t32678 : CertTree := (.conflictDup 2 4 4 6)
theorem t32678_ok : checkTreeNode 11 72 8 [2,0,1,7,5,3,0,4,0,6] [] [] t32678 = true := by
  decide +kernel
def t32677 : CertTree := (.conflictDup 1 3 4 6)
theorem t32677_ok : checkTreeNode 11 72 8 [2,7,1,0,5,3,0,4,0,6] [] [] t32677 = true := by
  decide +kernel
def t32676 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t32676_ok : checkTreeNode 11 72 8 [2,0,1,0,5,3,0,4,0,6] [7] [] t32676 = true := by
  decide +kernel
def t32675 : CertTree := (.advance 4 6 t63891)
theorem t32675_ok : checkTreeNode 11 72 8 [2,0,1,0,5,3,0,4,6,7] [] [] t32675 = true := by
  dsimp only [t32675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63891_ok]
  decide +kernel
def t32674 : CertTree := (.conflictDup 5 7 7 9)
theorem t32674_ok : checkTreeNode 11 72 8 [2,0,1,0,5,3,7,4,6,0] [] [] t32674 = true := by
  decide +kernel
def t32673 : CertTree := (.conflictDup 2 4 4 6)
theorem t32673_ok : checkTreeNode 11 72 8 [2,0,1,7,5,3,0,4,6,0] [] [] t32673 = true := by
  decide +kernel
def t32672 : CertTree := (.conflictDup 0 3 7 9)
theorem t32672_ok : checkTreeNode 11 72 8 [2,7,1,0,5,3,0,4,6,0] [] [] t32672 = true := by
  decide +kernel
def t32671 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t32671_ok : checkTreeNode 11 72 8 [2,0,1,0,5,3,0,4,6,0] [7] [] t32671 = true := by
  decide +kernel
def t32670 : CertTree := (.branch false t63886 [(1,t63887),(3,t63888),(4,t63889),(7,t63890)])
theorem t32670_ok : checkTreeNode 11 72 8 [2,0,1,0,0,3,4,0,6,5] [] [] t32670 = true := by
  dsimp only [t32670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63886_ok,t63887_ok,t63888_ok,t63889_ok,t63890_ok]
  decide +kernel
def t32669 : CertTree := (.branch false t63881 [(1,t63882),(3,t63883),(4,t63884),(7,t63885)])
theorem t32669_ok : checkTreeNode 11 72 8 [2,0,1,0,0,3,4,0,5,6] [] [] t32669 = true := by
  dsimp only [t32669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63881_ok,t63882_ok,t63883_ok,t63884_ok,t63885_ok]
  decide +kernel
def t32668 : CertTree := (.branch false t63876 [(1,t63877),(3,t63878),(6,t63879),(7,t63880)])
theorem t32668_ok : checkTreeNode 11 72 8 [2,0,1,0,4,3,0,0,6,5] [] [] t32668 = true := by
  dsimp only [t32668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63876_ok,t63877_ok,t63878_ok,t63879_ok,t63880_ok]
  decide +kernel
def t32667 : CertTree := (.branch false t63871 [(1,t63872),(3,t63873),(6,t63874),(8,t63875)])
theorem t32667_ok : checkTreeNode 11 72 8 [2,0,1,0,4,3,0,6,0,5] [] [] t32667 = true := by
  dsimp only [t32667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63871_ok,t63872_ok,t63873_ok,t63874_ok,t63875_ok]
  decide +kernel
def t32666 : CertTree := (.branch false t63866 [(1,t63867),(3,t63868),(6,t63869),(7,t63870)])
theorem t32666_ok : checkTreeNode 11 72 8 [2,0,1,0,4,3,0,0,5,6] [] [] t32666 = true := by
  dsimp only [t32666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63866_ok,t63867_ok,t63868_ok,t63869_ok,t63870_ok]
  decide +kernel
def t32665 : CertTree := (.branch false t63861 [(1,t63862),(3,t63863),(6,t63864),(8,t63865)])
theorem t32665_ok : checkTreeNode 11 72 8 [2,0,1,0,4,3,0,5,0,6] [] [] t32665 = true := by
  dsimp only [t32665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63861_ok,t63862_ok,t63863_ok,t63864_ok,t63865_ok]
  decide +kernel
def t13943 : CertTree := (.branch false t32692 [(1,t32693),(3,t32694),(4,t32695),(6,t32696)])
theorem t13943_ok : checkTreeNode 11 72 7 [2,0,1,0,0,3,0,4,6,5] [] [] t13943 = true := by
  dsimp only [t13943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32692_ok,t32693_ok,t32694_ok,t32695_ok,t32696_ok]
  decide +kernel
def t13942 : CertTree := (.dual 10003 [(541,p 0xa94940a49c524c44f1883162882),(405,p 0xa94940a49c524c44b1483122082),(811,p 0x2a4a5034910830e1882)] [])
theorem t13942_ok : checkTreeNode 11 72 7 [2,0,1,0,0,3,6,4,0,5] [] [] t13942 = true := by
  decide +kernel
def t13941 : CertTree := (.branch false t32687 [(1,t32688),(3,t32689),(6,t32690),(8,t32691)])
theorem t13941_ok : checkTreeNode 11 72 7 [2,0,1,0,6,3,0,4,0,5] [] [] t13941 = true := by
  dsimp only [t13941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32687_ok,t32688_ok,t32689_ok,t32690_ok,t32691_ok]
  decide +kernel
def t13940 : CertTree := (.dual 10002 [(833,p 0xa94941524e61a314818a3122082),(834,p 0xa94941320e61a314814a3122082)] [])
theorem t13940_ok : checkTreeNode 11 72 7 [2,0,1,6,0,3,0,4,0,5] [] [] t13940 = true := by
  decide +kernel
def t13939 : CertTree := (.advance 1 3 t32686)
theorem t13939_ok : checkTreeNode 11 72 7 [2,6,1,0,0,3,0,4,0,5] [] [] t13939 = true := by
  dsimp only [t13939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32686_ok]
  decide +kernel
def t13938 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f1883162882),(2,p 0x1529282a41cc3cd1483122082),(2,p 0x54a4a078e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t13938_ok : checkTreeNode 11 72 7 [2,0,1,0,0,3,0,4,0,5] [6] [] t13938 = true := by
  decide +kernel
def t13937 : CertTree := (.branch false t32681 [(1,t32682),(3,t32683),(4,t32684),(6,t32685)])
theorem t13937_ok : checkTreeNode 11 72 7 [2,0,1,0,0,3,0,4,5,6] [] [] t13937 = true := by
  dsimp only [t13937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32681_ok,t32682_ok,t32683_ok,t32684_ok,t32685_ok]
  decide +kernel
def t13936 : CertTree := (.conflictDup 5 7 7 9)
theorem t13936_ok : checkTreeNode 11 72 7 [2,0,1,0,0,3,6,4,5,0] [] [] t13936 = true := by
  decide +kernel
def t13935 : CertTree := (.conflictDup 4 6 7 9)
theorem t13935_ok : checkTreeNode 11 72 7 [2,0,1,0,6,3,0,4,5,0] [] [] t13935 = true := by
  decide +kernel
def t13934 : CertTree := (.dual 10002 [(833,p 0x15294914a41524e61a314818a3122082),(834,p 0x15294914a41320e61a314814a3122082)] [])
theorem t13934_ok : checkTreeNode 11 72 7 [2,0,1,6,0,3,0,4,5,0] [] [] t13934 = true := by
  decide +kernel
def t13933 : CertTree := (.conflictDup 0 3 7 9)
theorem t13933_ok : checkTreeNode 11 72 7 [2,6,1,0,0,3,0,4,5,0] [] [] t13933 = true := by
  decide +kernel
def t13932 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f1883162882),(2,p 0x2a529229482a41cc3cd1483122082),(2,p 0xa94a48a52078e730d14840e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t13932_ok : checkTreeNode 11 72 7 [2,0,1,0,0,3,0,4,5,0] [6] [] t13932 = true := by
  decide +kernel
def t13931 : CertTree := (.branch false t32676 [(1,t32677),(3,t32678),(6,t32679),(8,t32680)])
theorem t13931_ok : checkTreeNode 11 72 7 [2,0,1,0,5,3,0,4,0,6] [] [] t13931 = true := by
  dsimp only [t13931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32676_ok,t32677_ok,t32678_ok,t32679_ok,t32680_ok]
  decide +kernel
def t13930 : CertTree := (.branch false t32671 [(1,t32672),(3,t32673),(6,t32674),(9,t32675)])
theorem t13930_ok : checkTreeNode 11 72 7 [2,0,1,0,5,3,0,4,6,0] [] [] t13930 = true := by
  dsimp only [t13930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32671_ok,t32672_ok,t32673_ok,t32674_ok,t32675_ok]
  decide +kernel
def t13929 : CertTree := (.dual 30 [(1,p 0xaaa5250292714930f1883162882),(2,p 0x555292814938d1483122082),(2,p 0xaaa525014840e1882),(1,p 0x2a525210840a1082),(9,p 0x5294)] [])
theorem t13929_ok : checkTreeNode 11 72 7 [2,0,1,0,5,3,6,4,0,0] [] [] t13929 = true := by
  decide +kernel
def t13928 : CertTree := (.dual 30 [(1,p 0xaaa525054a39841ca1ce4162882),(2,p 0x55529282a41cc1ce5122082),(2,p 0x2aa94940f1ce60e1882),(1,p 0x2a52521ce70a1082),(9,p 0x5294)] [])
theorem t13928_ok : checkTreeNode 11 72 7 [2,0,1,6,5,3,0,4,0,0] [] [] t13928 = true := by
  decide +kernel
def t13927 : CertTree := (.conflictDup 0 2 4 6)
theorem t13927_ok : checkTreeNode 11 72 7 [2,6,1,0,5,3,0,4,0,0] [] [] t13927 = true := by
  decide +kernel
def t13926 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f1883162882),(2,p 0x2aa94941520e60e728d1483122082),(2,p 0x55529281e39cc14840e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t13926_ok : checkTreeNode 11 72 7 [2,0,1,0,5,3,0,4,0,0] [6] [] t13926 = true := by
  decide +kernel
def t13925 : CertTree := (.advance 5 7 t32670)
theorem t13925_ok : checkTreeNode 11 72 7 [2,0,1,0,0,3,4,0,6,5] [] [] t13925 = true := by
  dsimp only [t13925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32670_ok]
  decide +kernel
def t13924 : CertTree := (.dual 10003 [(541,p 0xa94940a49c524c44f1883162882),(405,p 0xa94940a49c524c44b1483122082),(811,p 0x2a4a5034910830e1882)] [])
theorem t13924_ok : checkTreeNode 11 72 7 [2,0,1,0,0,3,4,6,0,5] [] [] t13924 = true := by
  decide +kernel
def t13923 : CertTree := (.dual 10000 [(714,p 0xaaa520e290614828f1c831a3082),(715,p 0x1525080e1882)] [])
theorem t13923_ok : checkTreeNode 11 72 7 [2,0,1,0,6,3,4,0,0,5] [] [] t13923 = true := by
  decide +kernel
def t13922 : CertTree := (.conflictDup 2 4 5 7)
theorem t13922_ok : checkTreeNode 11 72 7 [2,0,1,6,0,3,4,0,0,5] [] [] t13922 = true := by
  decide +kernel
def t13921 : CertTree := (.conflictDup 1 3 5 7)
theorem t13921_ok : checkTreeNode 11 72 7 [2,6,1,0,0,3,4,0,0,5] [] [] t13921 = true := by
  decide +kernel
def t13920 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f1883162882),(2,p 0x1554a41c420c3cd1483122082),(2,p 0xa94840d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t13920_ok : checkTreeNode 11 72 7 [2,0,1,0,0,3,4,0,0,5] [6] [] t13920 = true := by
  decide +kernel
def t13919 : CertTree := (.advance 5 7 t32669)
theorem t13919_ok : checkTreeNode 11 72 7 [2,0,1,0,0,3,4,0,5,6] [] [] t13919 = true := by
  dsimp only [t13919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32669_ok]
  decide +kernel
def t13918 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t13918_ok : checkTreeNode 11 72 7 [2,0,1,0,0,3,4,6,5,0] [] [] t13918 = true := by
  decide +kernel
def t13917 : CertTree := (.dual 10005 [(556,p 0x1529492a520e290610828f1c831a2082),(1111,p 0xa94a49321071083091083121882),(4444,p 0x5294)] [])
theorem t13917_ok : checkTreeNode 11 72 7 [2,0,1,0,6,3,4,0,5,0] [] [] t13917 = true := by
  decide +kernel
def t13916 : CertTree := (.conflictDup 2 4 5 7)
theorem t13916_ok : checkTreeNode 11 72 7 [2,0,1,6,0,3,4,0,5,0] [] [] t13916 = true := by
  decide +kernel
def t13915 : CertTree := (.conflictDup 1 3 5 7)
theorem t13915_ok : checkTreeNode 11 72 7 [2,6,1,0,0,3,4,0,5,0] [] [] t13915 = true := by
  decide +kernel
def t13914 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f1883162882),(2,p 0x2a529254a41c420c3cd1483122082),(2,p 0x15294914840d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t13914_ok : checkTreeNode 11 72 7 [2,0,1,0,0,3,4,0,5,0] [6] [] t13914 = true := by
  decide +kernel
def t13913 : CertTree := (.advance 4 6 t32668)
theorem t13913_ok : checkTreeNode 11 72 7 [2,0,1,0,4,3,0,0,6,5] [] [] t13913 = true := by
  dsimp only [t13913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32668_ok]
  decide +kernel
def t13912 : CertTree := (.advance 4 6 t32667)
theorem t13912_ok : checkTreeNode 11 72 7 [2,0,1,0,4,3,0,6,0,5] [] [] t13912 = true := by
  dsimp only [t13912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32667_ok]
  decide +kernel
def t13911 : CertTree := (.dual 10000 [(714,p 0xaaa520e290614828f1c831a3082),(715,p 0x1525080e1882)] [])
theorem t13911_ok : checkTreeNode 11 72 7 [2,0,1,0,4,3,6,0,0,5] [] [] t13911 = true := by
  decide +kernel
def t13910 : CertTree := (.conflictDup 2 4 4 6)
theorem t13910_ok : checkTreeNode 11 72 7 [2,0,1,6,4,3,0,0,0,5] [] [] t13910 = true := by
  decide +kernel
def t13909 : CertTree := (.conflictDup 1 3 4 6)
theorem t13909_ok : checkTreeNode 11 72 7 [2,6,1,0,4,3,0,0,0,5] [] [] t13909 = true := by
  decide +kernel
def t13908 : CertTree := (.dual 30 [(1,p 0x1555528e610728f1883162882),(2,p 0x1555520e60e728d1483122082),(2,p 0x2aa9e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t13908_ok : checkTreeNode 11 72 7 [2,0,1,0,4,3,0,0,0,5] [6] [] t13908 = true := by
  decide +kernel
def t13907 : CertTree := (.advance 4 6 t32666)
theorem t13907_ok : checkTreeNode 11 72 7 [2,0,1,0,4,3,0,0,5,6] [] [] t13907 = true := by
  dsimp only [t13907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32666_ok]
  decide +kernel
def t13906 : CertTree := (.dual 10000 [(714,p 0x15294914a41528e614728f1c831a3082),(715,p 0x1529490e1882),(3571,p 0x5294)] [])
theorem t13906_ok : checkTreeNode 11 72 7 [2,0,1,0,4,3,0,6,5,0] [] [] t13906 = true := by
  decide +kernel
def t13905 : CertTree := (.dual 10000 [(714,p 0x1529492a520e290614828f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t13905_ok : checkTreeNode 11 72 7 [2,0,1,0,4,3,6,0,5,0] [] [] t13905 = true := by
  decide +kernel
def t13904 : CertTree := (.conflictDup 2 4 4 6)
theorem t13904_ok : checkTreeNode 11 72 7 [2,0,1,6,4,3,0,0,5,0] [] [] t13904 = true := by
  decide +kernel
def t13903 : CertTree := (.conflictDup 1 3 4 6)
theorem t13903_ok : checkTreeNode 11 72 7 [2,6,1,0,4,3,0,0,5,0] [] [] t13903 = true := by
  decide +kernel
def t13902 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f1883162882),(2,p 0x2a529255520e60e728d1483122082),(2,p 0x54a524a9e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t13902_ok : checkTreeNode 11 72 7 [2,0,1,0,4,3,0,0,5,0] [6] [] t13902 = true := by
  decide +kernel
def t13901 : CertTree := (.advance 4 6 t32665)
theorem t13901_ok : checkTreeNode 11 72 7 [2,0,1,0,4,3,0,5,0,6] [] [] t13901 = true := by
  dsimp only [t13901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32665_ok]
  decide +kernel
def t13900 : CertTree := (.dual 10000 [(714,p 0x15294914a41528e614728f1c831a3082),(715,p 0x1529490e1882),(3571,p 0x5294)] [])
theorem t13900_ok : checkTreeNode 11 72 7 [2,0,1,0,4,3,0,5,6,0] [] [] t13900 = true := by
  decide +kernel
def t13899 : CertTree := (.dual 30 [(1,p 0xaaa5250292714930f1883162882),(2,p 0x555292814938d1483122082),(2,p 0xaaa525014840e1882),(1,p 0x2a525210840a1082),(9,p 0x5294)] [])
theorem t13899_ok : checkTreeNode 11 72 7 [2,0,1,0,4,3,6,5,0,0] [] [] t13899 = true := by
  decide +kernel
def t13898 : CertTree := (.conflictDup 2 4 4 6)
theorem t13898_ok : checkTreeNode 11 72 7 [2,0,1,6,4,3,0,5,0,0] [] [] t13898 = true := by
  decide +kernel
def t13897 : CertTree := (.conflictDup 1 3 4 6)
theorem t13897_ok : checkTreeNode 11 72 7 [2,6,1,0,4,3,0,5,0,0] [] [] t13897 = true := by
  decide +kernel
def t13896 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f1883162882),(2,p 0x2aa94941520e60e728d1483122082),(2,p 0x55529281e39cc14840e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t13896_ok : checkTreeNode 11 72 7 [2,0,1,0,4,3,0,5,0,0] [6] [] t13896 = true := by
  decide +kernel
def t4568 : CertTree := (.branch false t13938 [(1,t13939),(3,t13940),(4,t13941),(6,t13942),(8,t13943)])
theorem t4568_ok : checkTreeNode 11 72 6 [2,0,1,0,0,3,0,4,0,5] [] [] t4568 = true := by
  dsimp only [t4568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13938_ok,t13939_ok,t13940_ok,t13941_ok,t13942_ok,t13943_ok]
  decide +kernel
def t4567 : CertTree := (.branch false t13932 [(1,t13933),(3,t13934),(4,t13935),(6,t13936),(9,t13937)])
theorem t4567_ok : checkTreeNode 11 72 6 [2,0,1,0,0,3,0,4,5,0] [] [] t4567 = true := by
  dsimp only [t4567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13932_ok,t13933_ok,t13934_ok,t13935_ok,t13936_ok,t13937_ok]
  decide +kernel
def t4566 : CertTree := (.dual 9998 [(247,p 0x2aa94940a49c4a4c44d1483162882),(185,p 0x2aa94940a49c4a4c44b1483162882),(617,p 0x2aa94940a49c4a4c44b1483122082),(247,p 0x1554a4a0524e44b1483122082),(185,p 0x1554a4a0524e3cb1483122082),(62,p 0x2a4a5214a50e1882)] [])
theorem t4566_ok : checkTreeNode 11 72 6 [2,0,1,0,0,3,5,4,0,0] [] [] t4566 = true := by
  decide +kernel
def t4565 : CertTree := (.branch false t13926 [(1,t13927),(3,t13928),(6,t13929),(8,t13930),(9,t13931)])
theorem t4565_ok : checkTreeNode 11 72 6 [2,0,1,0,5,3,0,4,0,0] [] [] t4565 = true := by
  dsimp only [t4565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13926_ok,t13927_ok,t13928_ok,t13929_ok,t13930_ok,t13931_ok]
  decide +kernel
def t4564 : CertTree := (.dual 10002 [(833,p 0x2aa94941524e61a314818a3122082),(834,p 0x2aa94941320e61a314814a3122082)] [])
theorem t4564_ok : checkTreeNode 11 72 6 [2,0,1,5,0,3,0,4,0,0] [] [] t4564 = true := by
  decide +kernel
def t4563 : CertTree := (.dual 10002 [(483,p 0x2aa94941524e62268c41862083102),(827,p 0x2aa9494111ce61a58841842082102),(69,p 0xaa64a5020e71a2108),(1518,p 0x2a992940839c294a),(69,p 0x154c94a0294a),(3931,p 0x5294)] [])
theorem t4563_ok : checkTreeNode 11 72 6 [2,5,1,0,0,3,0,4,0,0] [] [] t4563 = true := by
  decide +kernel
def t4562 : CertTree := (.dual 30 [(1,p 0x55529282a51cc44f1883162882),(2,p 0x55529282a41cc3cd1483122082),(2,p 0x1554a4a078e730d14840e1882),(1,p 0x1529290e738b10840a1082),(9,p 0x5294)] [])
theorem t4562_ok : checkTreeNode 11 72 6 [2,0,1,0,0,3,0,4,0,0] [5] [] t4562 = true := by
  decide +kernel
def t4561 : CertTree := (.branch false t13920 [(1,t13921),(3,t13922),(4,t13923),(7,t13924),(8,t13925)])
theorem t4561_ok : checkTreeNode 11 72 6 [2,0,1,0,0,3,4,0,0,5] [] [] t4561 = true := by
  dsimp only [t4561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13920_ok,t13921_ok,t13922_ok,t13923_ok,t13924_ok,t13925_ok]
  decide +kernel
def t4560 : CertTree := (.branch false t13914 [(1,t13915),(3,t13916),(4,t13917),(7,t13918),(9,t13919)])
theorem t4560_ok : checkTreeNode 11 72 6 [2,0,1,0,0,3,4,0,5,0] [] [] t4560 = true := by
  dsimp only [t4560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13914_ok,t13915_ok,t13916_ok,t13917_ok,t13918_ok,t13919_ok]
  decide +kernel
def t4559 : CertTree := (.dual 9998 [(247,p 0x2aa94940a49c4a4c44d1483162882),(185,p 0x2aa94940a49c4a4c44b1483162882),(617,p 0x2aa94940a49c4a4c44b1483122082),(247,p 0x1554a4a0524e44b1483122082),(185,p 0x1554a4a0524e3cb1483122082),(62,p 0x2a4a5214a50e1882)] [])
theorem t4559_ok : checkTreeNode 11 72 6 [2,0,1,0,0,3,4,5,0,0] [] [] t4559 = true := by
  decide +kernel
def t4558 : CertTree := (.dual 9999 [(714,p 0x2aaaa520e290614828f1c831a3082),(476,p 0x55321080e1082),(953,p 0x154c84201084),(476,p 0x5494a41084),(952,p 0x2a4a52),(2858,p 0x5294)] [])
theorem t4558_ok : checkTreeNode 11 72 6 [2,0,1,0,5,3,4,0,0,0] [] [] t4558 = true := by
  decide +kernel
def t4557 : CertTree := (.dual 10001 [(159,p 0x2aaaa520e29061e39481ca31e3882),(952,p 0x2aaaa520e29061e394818a3122082),(1111,p 0x1525290a1082),(2857,p 0x5294)] [])
theorem t4557_ok : checkTreeNode 11 72 6 [2,0,1,5,0,3,4,0,0,0] [] [] t4557 = true := by
  decide +kernel
def t4556 : CertTree := (.conflictDup 0 2 5 7)
theorem t4556_ok : checkTreeNode 11 72 6 [2,5,1,0,0,3,4,0,0,0] [] [] t4556 = true := by
  decide +kernel
def t4555 : CertTree := (.dual 30 [(1,p 0x55554a41c520c44f1883162882),(2,p 0x55554a41c420c3cd1483122082),(2,p 0x2aa94840d14840e1882),(1,p 0xa94948b10840a1082),(9,p 0x5294)] [])
theorem t4555_ok : checkTreeNode 11 72 6 [2,0,1,0,0,3,4,0,0,0] [5] [] t4555 = true := by
  decide +kernel
def t4554 : CertTree := (.branch false t13908 [(1,t13909),(3,t13910),(6,t13911),(7,t13912),(8,t13913)])
theorem t4554_ok : checkTreeNode 11 72 6 [2,0,1,0,4,3,0,0,0,5] [] [] t4554 = true := by
  dsimp only [t4554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13908_ok,t13909_ok,t13910_ok,t13911_ok,t13912_ok,t13913_ok]
  decide +kernel
def t4553 : CertTree := (.branch false t13902 [(1,t13903),(3,t13904),(6,t13905),(7,t13906),(9,t13907)])
theorem t4553_ok : checkTreeNode 11 72 6 [2,0,1,0,4,3,0,0,5,0] [] [] t4553 = true := by
  dsimp only [t4553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13902_ok,t13903_ok,t13904_ok,t13905_ok,t13906_ok,t13907_ok]
  decide +kernel
def t4552 : CertTree := (.branch false t13896 [(1,t13897),(3,t13898),(6,t13899),(8,t13900),(9,t13901)])
theorem t4552_ok : checkTreeNode 11 72 6 [2,0,1,0,4,3,0,5,0,0] [] [] t4552 = true := by
  dsimp only [t4552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13896_ok,t13897_ok,t13898_ok,t13899_ok,t13900_ok,t13901_ok]
  decide +kernel
def t4551 : CertTree := (.dual 9999 [(714,p 0x2aaaa520e290614828f1c831a3082),(476,p 0x55321080e1082),(953,p 0x154c84201084),(476,p 0x5494a41084),(952,p 0x2a4a52),(2858,p 0x5294)] [])
theorem t4551_ok : checkTreeNode 11 72 6 [2,0,1,0,4,3,5,0,0,0] [] [] t4551 = true := by
  decide +kernel
def t4550 : CertTree := (.dual 30 [(1,p 0x1555554a39841ca1ce4162882),(2,p 0xaaaaaa41cc1ce5122082),(2,p 0x55554f1ce60e1882),(1,p 0x2a52521ce70a1082),(9,p 0x5294)] [])
theorem t4550_ok : checkTreeNode 11 72 6 [2,0,1,5,4,3,0,0,0,0] [] [] t4550 = true := by
  decide +kernel
def t4549 : CertTree := (.conflictDup 0 2 4 6)
theorem t4549_ok : checkTreeNode 11 72 6 [2,5,1,0,4,3,0,0,0,0] [] [] t4549 = true := by
  decide +kernel
def t4548 : CertTree := (.dual 30 [(1,p 0x55555528e610728f1883162882),(2,p 0x55555520e60e728d1483122082),(2,p 0xaaaa9e39cc14840e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t4548_ok : checkTreeNode 11 72 6 [2,0,1,0,4,3,0,0,0,0] [5] [] t4548 = true := by
  decide +kernel
def t1149 : CertTree := (.branch false t4562 [(1,t4563),(3,t4564),(4,t4565),(6,t4566),(8,t4567),(9,t4568)])
theorem t1149_ok : checkTreeNode 11 72 5 [2,0,1,0,0,3,0,4,0,0] [] [] t1149 = true := by
  dsimp only [t1149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4562_ok,t4563_ok,t4564_ok,t4565_ok,t4566_ok,t4567_ok,t4568_ok]
  decide +kernel
def t1148 : CertTree := (.branch false t4555 [(1,t4556),(3,t4557),(4,t4558),(7,t4559),(8,t4560),(9,t4561)])
theorem t1148_ok : checkTreeNode 11 72 5 [2,0,1,0,0,3,4,0,0,0] [] [] t1148 = true := by
  dsimp only [t1148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4555_ok,t4556_ok,t4557_ok,t4558_ok,t4559_ok,t4560_ok,t4561_ok]
  decide +kernel
def t1147 : CertTree := (.branch false t4548 [(1,t4549),(3,t4550),(6,t4551),(7,t4552),(8,t4553),(9,t4554)])
theorem t1147_ok : checkTreeNode 11 72 5 [2,0,1,0,4,3,0,0,0,0] [] [] t1147 = true := by
  dsimp only [t1147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4548_ok,t4549_ok,t4550_ok,t4551_ok,t4552_ok,t4553_ok,t4554_ok]
  decide +kernel
def t1146 : CertTree := (.dual 10000 [(263,p 0x55555524e61e39481ca3162882),(921,p 0x55555520e61a314818a3122082),(132,p 0x5555531ce61a314818a3122082),(263,p 0x5554d11ce616294814a3122082),(526,p 0x5494a439ce),(658,p 0x2a4a52),(3158,p 0x5294)] [])
theorem t1146_ok : checkTreeNode 11 72 5 [2,0,1,4,0,3,0,0,0,0] [] [] t1146 = true := by
  decide +kernel
def t1145 : CertTree := (.dual 10000 [(208,p 0x55555324e62268c41862083102),(209,p 0x5554d11ce61a48841842082102),(1041,p 0x155534473986922106),(2292,p 0x155513c73986922106),(417,p 0x154c8420294a),(1875,p 0xa5284210)] [])
theorem t1145_ok : checkTreeNode 11 72 5 [2,4,1,0,0,3,0,0,0,0] [] [] t1145 = true := by
  decide +kernel
end Pure11L72
