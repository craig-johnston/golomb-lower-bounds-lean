import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t201012 : CertTree := (.conflictDup 5 7 8 11)
theorem t201012_ok : checkTreeNode 12 85 14 [2,5,0,1,11,4,13,10,8,6,3] [] [] t201012 = true := by
  decide +kernel
def t201011 : CertTree := (.conflictDup 2 4 8 10)
theorem t201011_ok : checkTreeNode 12 85 14 [2,5,13,1,11,4,0,10,8,6,3] [] [] t201011 = true := by
  decide +kernel
def t201010 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t201010_ok : checkTreeNode 12 85 14 [2,5,0,1,11,4,0,10,8,6,3] [13] [] t201010 = true := by
  decide +kernel
def t201009 : CertTree := (.conflictDup 4 6 8 10)
theorem t201009_ok : checkTreeNode 12 85 14 [2,5,0,1,13,4,8,10,11,6,3] [] [] t201009 = true := by
  decide +kernel
def t201008 : CertTree := (.conflictDup 0 3 8 11)
theorem t201008_ok : checkTreeNode 12 85 14 [2,5,13,1,0,4,8,10,11,6,3] [] [] t201008 = true := by
  decide +kernel
def t201007 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t201007_ok : checkTreeNode 12 85 14 [2,5,0,1,0,4,8,10,11,6,3] [13] [] t201007 = true := by
  decide +kernel
def t185116 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t185116_ok : checkTreeNode 12 85 13 [2,7,0,1,0,4,6,12,11,5,3] [] [] t185116 = true := by
  decide +kernel
def t185115 : CertTree := (.conflictDup 4 6 8 10)
theorem t185115_ok : checkTreeNode 12 85 13 [2,7,0,1,12,4,6,0,11,5,3] [] [] t185115 = true := by
  decide +kernel
def t185114 : CertTree := (.conflictDup 1 3 8 11)
theorem t185114_ok : checkTreeNode 12 85 13 [2,7,12,1,0,4,6,0,11,5,3] [] [] t185114 = true := by
  decide +kernel
def t185113 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t185113_ok : checkTreeNode 12 85 13 [2,7,0,1,0,4,6,0,11,5,3] [12] [] t185113 = true := by
  decide +kernel
def t185112 : CertTree := (.conflictDup 6 8 8 10)
theorem t185112_ok : checkTreeNode 12 85 13 [2,7,0,1,0,4,6,11,12,5,3] [] [] t185112 = true := by
  decide +kernel
def t185111 : CertTree := (.conflictDup 3 6 6 8)
theorem t185111_ok : checkTreeNode 12 85 13 [2,7,0,1,12,4,6,11,0,5,3] [] [] t185111 = true := by
  decide +kernel
def t185110 : CertTree := (.conflictDup 0 3 5 8)
theorem t185110_ok : checkTreeNode 12 85 13 [2,7,12,1,0,4,6,11,0,5,3] [] [] t185110 = true := by
  decide +kernel
def t185109 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t185109_ok : checkTreeNode 12 85 13 [2,7,0,1,0,4,6,11,0,5,3] [12] [] t185109 = true := by
  decide +kernel
def t185108 : CertTree := (.conflictDup 3 6 8 11)
theorem t185108_ok : checkTreeNode 12 85 13 [2,5,0,1,12,4,11,10,8,6,3] [] [] t185108 = true := by
  decide +kernel
def t185107 : CertTree := (.conflictDup 1 3 8 11)
theorem t185107_ok : checkTreeNode 12 85 13 [2,5,12,1,0,4,11,10,8,6,3] [] [] t185107 = true := by
  decide +kernel
def t185106 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185106_ok : checkTreeNode 12 85 13 [2,5,0,1,0,4,11,10,8,6,3] [12] [] t185106 = true := by
  decide +kernel
def t185105 : CertTree := (.branch false t201010 [(2,t201011),(6,t201012)])
theorem t185105_ok : checkTreeNode 12 85 13 [2,5,0,1,11,4,0,10,8,6,3] [] [] t185105 = true := by
  dsimp only [t185105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201010_ok,t201011_ok,t201012_ok]
  decide +kernel
def t185104 : CertTree := (.conflictDup 3 6 8 10)
theorem t185104_ok : checkTreeNode 12 85 13 [2,5,0,1,12,4,10,8,11,6,3] [] [] t185104 = true := by
  decide +kernel
def t185103 : CertTree := (.conflictDup 0 4 8 11)
theorem t185103_ok : checkTreeNode 12 85 13 [2,5,12,1,0,4,10,8,11,6,3] [] [] t185103 = true := by
  decide +kernel
def t185102 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185102_ok : checkTreeNode 12 85 13 [2,5,0,1,0,4,10,8,11,6,3] [12] [] t185102 = true := by
  decide +kernel
def t185101 : CertTree := (.branch false t201007 [(2,t201008),(4,t201009)])
theorem t185101_ok : checkTreeNode 12 85 13 [2,5,0,1,0,4,8,10,11,6,3] [] [] t185101 = true := by
  dsimp only [t185101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201007_ok,t201008_ok,t201009_ok]
  decide +kernel
def t156181 : CertTree := (.conflictDup 5 7 8 10)
theorem t156181_ok : checkTreeNode 12 85 12 [2,7,0,1,0,4,11,6,10,5,3] [] [] t156181 = true := by
  decide +kernel
def t156180 : CertTree := (.conflictDup 4 6 8 10)
theorem t156180_ok : checkTreeNode 12 85 12 [2,7,0,1,11,4,0,6,10,5,3] [] [] t156180 = true := by
  decide +kernel
def t156179 : CertTree := (.conflictDup 1 3 8 11)
theorem t156179_ok : checkTreeNode 12 85 12 [2,7,11,1,0,4,0,6,10,5,3] [] [] t156179 = true := by
  decide +kernel
def t156178 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t156178_ok : checkTreeNode 12 85 12 [2,7,0,1,0,4,0,6,10,5,3] [11] [] t156178 = true := by
  decide +kernel
def t156177 : CertTree := (.conflictDup 6 8 8 10)
theorem t156177_ok : checkTreeNode 12 85 12 [2,7,0,1,0,4,10,6,11,5,3] [] [] t156177 = true := by
  decide +kernel
def t156176 : CertTree := (.conflictDup 3 6 6 8)
theorem t156176_ok : checkTreeNode 12 85 12 [2,7,0,1,11,4,10,6,0,5,3] [] [] t156176 = true := by
  decide +kernel
def t156175 : CertTree := (.conflictDup 0 3 5 8)
theorem t156175_ok : checkTreeNode 12 85 12 [2,7,11,1,0,4,10,6,0,5,3] [] [] t156175 = true := by
  decide +kernel
def t156174 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156174_ok : checkTreeNode 12 85 12 [2,7,0,1,0,4,10,6,0,5,3] [11] [] t156174 = true := by
  decide +kernel
def t156173 : CertTree := (.branch false t185113 [(2,t185114),(4,t185115),(7,t185116)])
theorem t156173_ok : checkTreeNode 12 85 12 [2,7,0,1,0,4,6,0,11,5,3] [] [] t156173 = true := by
  dsimp only [t156173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185113_ok,t185114_ok,t185115_ok,t185116_ok]
  decide +kernel
def t156172 : CertTree := (.branch false t185109 [(2,t185110),(4,t185111),(8,t185112)])
theorem t156172_ok : checkTreeNode 12 85 12 [2,7,0,1,0,4,6,11,0,5,3] [] [] t156172 = true := by
  dsimp only [t156172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185109_ok,t185110_ok,t185111_ok,t185112_ok]
  decide +kernel
def t156171 : CertTree := (.dual 9996 [(208,p 0x5d72d0712830841442083c718838c2),(625,p 0x5d72d0712830841442083c518828c2)] [])
theorem t156171_ok : checkTreeNode 12 85 12 [2,7,0,1,11,4,6,0,0,5,3] [] [] t156171 = true := by
  decide +kernel
def t156170 : CertTree := (.dual 5 [(1,p 0xba2420e21061e3148),(2,p 0x264210)] [])
theorem t156170_ok : checkTreeNode 12 85 12 [2,7,11,1,0,4,6,0,0,5,3] [] [] t156170 = true := by
  decide +kernel
def t156169 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t156169_ok : checkTreeNode 12 85 12 [2,7,0,1,0,4,6,0,0,5,3] [11] [] t156169 = true := by
  decide +kernel
def t156168 : CertTree := (.dual 10001 [(714,p 0x2241482c418820c2),(715,p 0x1e314824418820c2)] [])
theorem t156168_ok : checkTreeNode 12 85 12 [2,6,0,1,0,4,9,11,5,7,3] [] [] t156168 = true := by
  decide +kernel
def t156167 : CertTree := (.conflictDup 4 6 8 11)
theorem t156167_ok : checkTreeNode 12 85 12 [2,6,0,1,11,4,9,0,5,7,3] [] [] t156167 = true := by
  decide +kernel
def t156166 : CertTree := (.conflictDup 2 4 8 10)
theorem t156166_ok : checkTreeNode 12 85 12 [2,6,11,1,0,4,9,0,5,7,3] [] [] t156166 = true := by
  decide +kernel
def t156165 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t156165_ok : checkTreeNode 12 85 12 [2,6,0,1,0,4,9,0,5,7,3] [11] [] t156165 = true := by
  decide +kernel
def t156164 : CertTree := (.branch false t185106 [(2,t185107),(4,t185108)])
theorem t156164_ok : checkTreeNode 12 85 12 [2,5,0,1,0,4,11,10,8,6,3] [] [] t156164 = true := by
  dsimp only [t156164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185106_ok,t185107_ok,t185108_ok]
  decide +kernel
def t156163 : CertTree := (.advance 3 5 t185105)
theorem t156163_ok : checkTreeNode 12 85 12 [2,5,0,1,11,4,0,10,8,6,3] [] [] t156163 = true := by
  dsimp only [t156163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185105_ok]
  decide +kernel
def t156162 : CertTree := (.conflictDup 1 4 8 11)
theorem t156162_ok : checkTreeNode 12 85 12 [2,5,11,1,0,4,0,10,8,6,3] [] [] t156162 = true := by
  decide +kernel
def t156161 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t156161_ok : checkTreeNode 12 85 12 [2,5,0,1,0,4,0,10,8,6,3] [11] [] t156161 = true := by
  decide +kernel
def t156160 : CertTree := (.conflictDup 6 8 8 11)
theorem t156160_ok : checkTreeNode 12 85 12 [2,5,0,1,0,4,11,8,10,6,3] [] [] t156160 = true := by
  decide +kernel
def t156159 : CertTree := (.conflictDup 3 6 8 10)
theorem t156159_ok : checkTreeNode 12 85 12 [2,5,0,1,11,4,0,8,10,6,3] [] [] t156159 = true := by
  decide +kernel
def t156158 : CertTree := (.conflictDup 0 4 8 11)
theorem t156158_ok : checkTreeNode 12 85 12 [2,5,11,1,0,4,0,8,10,6,3] [] [] t156158 = true := by
  decide +kernel
def t156157 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t156157_ok : checkTreeNode 12 85 12 [2,5,0,1,0,4,0,8,10,6,3] [11] [] t156157 = true := by
  decide +kernel
def t156156 : CertTree := (.branch false t185102 [(2,t185103),(4,t185104)])
theorem t156156_ok : checkTreeNode 12 85 12 [2,5,0,1,0,4,10,8,11,6,3] [] [] t156156 = true := by
  dsimp only [t156156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185102_ok,t185103_ok,t185104_ok]
  decide +kernel
def t156155 : CertTree := (.dual 9997 [(833,p 0xb96940b49c4a4c34618830c2),(1667,p 0x4a52)] [])
theorem t156155_ok : checkTreeNode 12 85 12 [2,5,0,1,11,4,10,8,0,6,3] [] [] t156155 = true := by
  decide +kernel
def t156154 : CertTree := (.conflictDup 0 3 6 8)
theorem t156154_ok : checkTreeNode 12 85 12 [2,5,11,1,0,4,10,8,0,6,3] [] [] t156154 = true := by
  decide +kernel
def t156153 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156153_ok : checkTreeNode 12 85 12 [2,5,0,1,0,4,10,8,0,6,3] [11] [] t156153 = true := by
  decide +kernel
def t156152 : CertTree := (.conflictDup 6 8 8 11)
theorem t156152_ok : checkTreeNode 12 85 12 [2,5,0,1,0,4,8,11,10,6,3] [] [] t156152 = true := by
  decide +kernel
def t156151 : CertTree := (.conflictDup 3 6 8 10)
theorem t156151_ok : checkTreeNode 12 85 12 [2,5,0,1,11,4,8,0,10,6,3] [] [] t156151 = true := by
  decide +kernel
def t156150 : CertTree := (.conflictDup 0 4 8 11)
theorem t156150_ok : checkTreeNode 12 85 12 [2,5,11,1,0,4,8,0,10,6,3] [] [] t156150 = true := by
  decide +kernel
def t156149 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t156149_ok : checkTreeNode 12 85 12 [2,5,0,1,0,4,8,0,10,6,3] [11] [] t156149 = true := by
  decide +kernel
def t156148 : CertTree := (.advance 5 7 t185101)
theorem t156148_ok : checkTreeNode 12 85 12 [2,5,0,1,0,4,8,10,11,6,3] [] [] t156148 = true := by
  dsimp only [t156148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185101_ok]
  decide +kernel
def t156147 : CertTree := (.conflictDup 3 5 5 7)
theorem t156147_ok : checkTreeNode 12 85 12 [2,5,0,1,11,4,8,10,0,6,3] [] [] t156147 = true := by
  decide +kernel
def t156146 : CertTree := (.conflictDup 0 3 6 8)
theorem t156146_ok : checkTreeNode 12 85 12 [2,5,11,1,0,4,8,10,0,6,3] [] [] t156146 = true := by
  decide +kernel
def t156145 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156145_ok : checkTreeNode 12 85 12 [2,5,0,1,0,4,8,10,0,6,3] [11] [] t156145 = true := by
  decide +kernel
def t116271 : CertTree := (.dual 10001 [(435,p 0x1524e61e39482c418820c2),(869,p 0x1320e61a314824418820c2),(870,p 0x1e39cc34629020c6)] [])
theorem t116271_ok : checkTreeNode 12 85 11 [2,7,0,1,0,4,0,10,6,5,3] [] [] t116271 = true := by
  decide +kernel
def t116270 : CertTree := (.conflictDup 5 7 8 11)
theorem t116270_ok : checkTreeNode 12 85 11 [2,7,0,1,0,4,10,0,6,5,3] [] [] t116270 = true := by
  decide +kernel
def t116269 : CertTree := (.conflictDup 4 6 8 11)
theorem t116269_ok : checkTreeNode 12 85 11 [2,7,0,1,10,4,0,0,6,5,3] [] [] t116269 = true := by
  decide +kernel
def t116268 : CertTree := (.conflictDup 2 4 8 10)
theorem t116268_ok : checkTreeNode 12 85 11 [2,7,10,1,0,4,0,0,6,5,3] [] [] t116268 = true := by
  decide +kernel
def t116267 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t116267_ok : checkTreeNode 12 85 11 [2,7,0,1,0,4,0,0,6,5,3] [10] [] t116267 = true := by
  decide +kernel
def t116266 : CertTree := (.branch false t156178 [(2,t156179),(4,t156180),(6,t156181)])
theorem t116266_ok : checkTreeNode 12 85 11 [2,7,0,1,0,4,0,6,10,5,3] [] [] t116266 = true := by
  dsimp only [t116266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156178_ok,t156179_ok,t156180_ok,t156181_ok]
  decide +kernel
def t116265 : CertTree := (.branch false t156174 [(2,t156175),(4,t156176),(8,t156177)])
theorem t116265_ok : checkTreeNode 12 85 11 [2,7,0,1,0,4,10,6,0,5,3] [] [] t116265 = true := by
  dsimp only [t116265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156174_ok,t156175_ok,t156176_ok,t156177_ok]
  decide +kernel
def t116264 : CertTree := (.dual 10001 [(526,p 0x5cb4a0b94730839441c834618830c2),(527,p 0x5cb4a0890730739439c82c418820c2),(1052,p 0x4a52)] [])
theorem t116264_ok : checkTreeNode 12 85 11 [2,7,0,1,10,4,0,6,0,5,3] [] [] t116264 = true := by
  decide +kernel
def t116263 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839868c520528c2944),(3333,p 0x39ce)] [])
theorem t116263_ok : checkTreeNode 12 85 11 [2,7,10,1,0,4,0,6,0,5,3] [] [] t116263 = true := by
  decide +kernel
def t116262 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t116262_ok : checkTreeNode 12 85 11 [2,7,0,1,0,4,0,6,0,5,3] [10] [] t116262 = true := by
  decide +kernel
def t116261 : CertTree := (.branch false t156169 [(2,t156170),(4,t156171),(7,t156172),(8,t156173)])
theorem t116261_ok : checkTreeNode 12 85 11 [2,7,0,1,0,4,6,0,0,5,3] [] [] t116261 = true := by
  dsimp only [t116261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156169_ok,t156170_ok,t156171_ok,t156172_ok,t156173_ok]
  decide +kernel
def t116260 : CertTree := (.branch false t156165 [(2,t156166),(4,t156167),(7,t156168)])
theorem t116260_ok : checkTreeNode 12 85 11 [2,6,0,1,0,4,9,0,5,7,3] [] [] t116260 = true := by
  dsimp only [t116260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156165_ok,t156166_ok,t156167_ok,t156168_ok]
  decide +kernel
def t116259 : CertTree := (.branch false t156161 [(2,t156162),(4,t156163),(6,t156164)])
theorem t116259_ok : checkTreeNode 12 85 11 [2,5,0,1,0,4,0,10,8,6,3] [] [] t116259 = true := by
  dsimp only [t116259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156161_ok,t156162_ok,t156163_ok,t156164_ok]
  decide +kernel
def t116258 : CertTree := (.conflictDup 5 7 8 10)
theorem t116258_ok : checkTreeNode 12 85 11 [2,5,0,1,0,4,10,0,8,6,3] [] [] t116258 = true := by
  decide +kernel
def t116257 : CertTree := (.conflictDup 4 6 8 10)
theorem t116257_ok : checkTreeNode 12 85 11 [2,5,0,1,10,4,0,0,8,6,3] [] [] t116257 = true := by
  decide +kernel
def t116256 : CertTree := (.conflictDup 0 3 8 11)
theorem t116256_ok : checkTreeNode 12 85 11 [2,5,10,1,0,4,0,0,8,6,3] [] [] t116256 = true := by
  decide +kernel
def t116255 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t116255_ok : checkTreeNode 12 85 11 [2,5,0,1,0,4,0,0,8,6,3] [10] [] t116255 = true := by
  decide +kernel
def t116254 : CertTree := (.branch false t156157 [(2,t156158),(4,t156159),(6,t156160)])
theorem t116254_ok : checkTreeNode 12 85 11 [2,5,0,1,0,4,0,8,10,6,3] [] [] t116254 = true := by
  dsimp only [t116254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156157_ok,t156158_ok,t156159_ok,t156160_ok]
  decide +kernel
def t116253 : CertTree := (.branch false t156153 [(2,t156154),(4,t156155),(8,t156156)])
theorem t116253_ok : checkTreeNode 12 85 11 [2,5,0,1,0,4,10,8,0,6,3] [] [] t116253 = true := by
  dsimp only [t116253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156153_ok,t156154_ok,t156155_ok,t156156_ok]
  decide +kernel
def t116252 : CertTree := (.dual 10001 [(526,p 0x5cb4a0b94730839441c834618830c2),(527,p 0x5cb4a0890730739439c82c418820c2),(1052,p 0x4a52)] [])
theorem t116252_ok : checkTreeNode 12 85 11 [2,5,0,1,10,4,0,8,0,6,3] [] [] t116252 = true := by
  decide +kernel
def t116251 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839868c520528c2944),(3333,p 0x39ce)] [])
theorem t116251_ok : checkTreeNode 12 85 11 [2,5,10,1,0,4,0,8,0,6,3] [] [] t116251 = true := by
  decide +kernel
def t116250 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t116250_ok : checkTreeNode 12 85 11 [2,5,0,1,0,4,0,8,0,6,3] [10] [] t116250 = true := by
  decide +kernel
def t116249 : CertTree := (.branch false t156149 [(2,t156150),(4,t156151),(7,t156152)])
theorem t116249_ok : checkTreeNode 12 85 11 [2,5,0,1,0,4,8,0,10,6,3] [] [] t116249 = true := by
  dsimp only [t116249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156149_ok,t156150_ok,t156151_ok,t156152_ok]
  decide +kernel
def t116248 : CertTree := (.branch false t156145 [(2,t156146),(4,t156147),(8,t156148)])
theorem t116248_ok : checkTreeNode 12 85 11 [2,5,0,1,0,4,8,10,0,6,3] [] [] t116248 = true := by
  dsimp only [t116248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156145_ok,t156146_ok,t156147_ok,t156148_ok]
  decide +kernel
def t116247 : CertTree := (.dual 20 [(1,p 0x5d72d0714830841442083c618830c2),(1,p 0x1754841c420c2c418820c2),(2,p 0x2a4210)] [])
theorem t116247_ok : checkTreeNode 12 85 11 [2,5,0,1,10,4,8,0,0,6,3] [] [] t116247 = true := by
  decide +kernel
def t116246 : CertTree := (.dual 4 [(1,p 0x5d121071a2948),(1,p 0x4c8420294a),(1,p 0x4210)] [])
theorem t116246_ok : checkTreeNode 12 85 11 [2,5,10,1,0,4,8,0,0,6,3] [] [] t116246 = true := by
  decide +kernel
def t116245 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t116245_ok : checkTreeNode 12 85 11 [2,5,0,1,0,4,8,0,0,6,3] [10] [] t116245 = true := by
  decide +kernel
def t116244 : CertTree := (.conflictDup 5 7 8 10)
theorem t116244_ok : checkTreeNode 12 85 11 [2,5,0,1,0,4,10,9,6,8,3] [] [] t116244 = true := by
  decide +kernel
def t116243 : CertTree := (.conflictDup 3 5 9 11)
theorem t116243_ok : checkTreeNode 12 85 11 [2,5,0,1,10,4,0,9,6,8,3] [] [] t116243 = true := by
  decide +kernel
def t116242 : CertTree := (.conflictDup 2 4 9 11)
theorem t116242_ok : checkTreeNode 12 85 11 [2,5,10,1,0,4,0,9,6,8,3] [] [] t116242 = true := by
  decide +kernel
def t116241 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t116241_ok : checkTreeNode 12 85 11 [2,5,0,1,0,4,0,9,6,8,3] [10] [] t116241 = true := by
  decide +kernel
def t116240 : CertTree := (.dual 20 [(2,p 0x1e39482c418820c2),(1,p 0x1a314824418820c2),(1,p 0x162948)] [])
theorem t116240_ok : checkTreeNode 12 85 11 [2,5,0,1,0,4,9,10,6,8,3] [] [] t116240 = true := by
  decide +kernel
def t116239 : CertTree := (.conflictDup 3 5 9 11)
theorem t116239_ok : checkTreeNode 12 85 11 [2,5,0,1,10,4,9,0,6,8,3] [] [] t116239 = true := by
  decide +kernel
def t116238 : CertTree := (.conflictDup 2 4 9 11)
theorem t116238_ok : checkTreeNode 12 85 11 [2,5,10,1,0,4,9,0,6,8,3] [] [] t116238 = true := by
  decide +kernel
def t116237 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t116237_ok : checkTreeNode 12 85 11 [2,5,0,1,0,4,9,0,6,8,3] [10] [] t116237 = true := by
  decide +kernel
def t77142 : CertTree := (.branch false t116267 [(2,t116268),(4,t116269),(6,t116270),(7,t116271)])
theorem t77142_ok : checkTreeNode 12 85 10 [2,7,0,1,0,4,0,0,6,5,3] [] [] t77142 = true := by
  dsimp only [t77142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116267_ok,t116268_ok,t116269_ok,t116270_ok,t116271_ok]
  decide +kernel
def t77141 : CertTree := (.branch false t116262 [(2,t116263),(4,t116264),(6,t116265),(8,t116266)])
theorem t77141_ok : checkTreeNode 12 85 10 [2,7,0,1,0,4,0,6,0,5,3] [] [] t77141 = true := by
  dsimp only [t77141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116262_ok,t116263_ok,t116264_ok,t116265_ok,t116266_ok]
  decide +kernel
def t77140 : CertTree := (.advance 5 7 t116261)
theorem t77140_ok : checkTreeNode 12 85 10 [2,7,0,1,0,4,6,0,0,5,3] [] [] t77140 = true := by
  dsimp only [t77140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116261_ok]
  decide +kernel
def t77139 : CertTree := (.dual 10003 [(612,p 0x1324e61e39482c418820c2),(817,p 0x1320e61e31482c418820c2),(204,p 0x1ce71a3148)] [])
theorem t77139_ok : checkTreeNode 12 85 10 [2,6,0,1,0,4,0,9,5,7,3] [] [] t77139 = true := by
  decide +kernel
def t77138 : CertTree := (.advance 9 11 t116260)
theorem t77138_ok : checkTreeNode 12 85 10 [2,6,0,1,0,4,9,0,5,7,3] [] [] t77138 = true := by
  dsimp only [t77138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116260_ok]
  decide +kernel
def t77137 : CertTree := (.conflictDup 3 5 9 11)
theorem t77137_ok : checkTreeNode 12 85 10 [2,6,0,1,9,4,0,0,5,7,3] [] [] t77137 = true := by
  decide +kernel
def t77136 : CertTree := (.conflictDup 2 4 9 11)
theorem t77136_ok : checkTreeNode 12 85 10 [2,6,9,1,0,4,0,0,5,7,3] [] [] t77136 = true := by
  decide +kernel
def t77135 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t77135_ok : checkTreeNode 12 85 10 [2,6,0,1,0,4,0,0,5,7,3] [9] [] t77135 = true := by
  decide +kernel
def t77134 : CertTree := (.branch false t116255 [(2,t116256),(4,t116257),(6,t116258),(7,t116259)])
theorem t77134_ok : checkTreeNode 12 85 10 [2,5,0,1,0,4,0,0,8,6,3] [] [] t77134 = true := by
  dsimp only [t77134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116255_ok,t116256_ok,t116257_ok,t116258_ok,t116259_ok]
  decide +kernel
def t77133 : CertTree := (.branch false t116250 [(2,t116251),(4,t116252),(6,t116253),(8,t116254)])
theorem t77133_ok : checkTreeNode 12 85 10 [2,5,0,1,0,4,0,8,0,6,3] [] [] t77133 = true := by
  dsimp only [t77133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116250_ok,t116251_ok,t116252_ok,t116253_ok,t116254_ok]
  decide +kernel
def t77132 : CertTree := (.branch false t116245 [(2,t116246),(4,t116247),(7,t116248),(8,t116249)])
theorem t77132_ok : checkTreeNode 12 85 10 [2,5,0,1,0,4,8,0,0,6,3] [] [] t77132 = true := by
  dsimp only [t77132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116245_ok,t116246_ok,t116247_ok,t116248_ok,t116249_ok]
  decide +kernel
def t77131 : CertTree := (.branch false t116241 [(2,t116242),(4,t116243),(6,t116244)])
theorem t77131_ok : checkTreeNode 12 85 10 [2,5,0,1,0,4,0,9,6,8,3] [] [] t77131 = true := by
  dsimp only [t77131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116241_ok,t116242_ok,t116243_ok,t116244_ok]
  decide +kernel
def t77130 : CertTree := (.branch false t116237 [(2,t116238),(4,t116239),(7,t116240)])
theorem t77130_ok : checkTreeNode 12 85 10 [2,5,0,1,0,4,9,0,6,8,3] [] [] t77130 = true := by
  dsimp only [t77130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116237_ok,t116238_ok,t116239_ok,t116240_ok]
  decide +kernel
def t77129 : CertTree := (.conflictDup 3 6 8 10)
theorem t77129_ok : checkTreeNode 12 85 10 [2,5,0,1,9,4,0,0,6,8,3] [] [] t77129 = true := by
  decide +kernel
def t77128 : CertTree := (.conflictDup 0 4 8 11)
theorem t77128_ok : checkTreeNode 12 85 10 [2,5,9,1,0,4,0,0,6,8,3] [] [] t77128 = true := by
  decide +kernel
def t77127 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t77127_ok : checkTreeNode 12 85 10 [2,5,0,1,0,4,0,0,6,8,3] [9] [] t77127 = true := by
  decide +kernel
def t41717 : CertTree := (.advance 0 2 t77142)
theorem t41717_ok : checkTreeNode 12 85 9 [2,7,0,1,0,4,0,0,6,5,3] [] [] t41717 = true := by
  dsimp only [t41717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77142_ok]
  decide +kernel
def t41716 : CertTree := (.advance 0 2 t77141)
theorem t41716_ok : checkTreeNode 12 85 9 [2,7,0,1,0,4,0,6,0,5,3] [] [] t41716 = true := by
  dsimp only [t41716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77141_ok]
  decide +kernel
def t41715 : CertTree := (.advance 0 2 t77140)
theorem t41715_ok : checkTreeNode 12 85 9 [2,7,0,1,0,4,6,0,0,5,3] [] [] t41715 = true := by
  dsimp only [t41715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77140_ok]
  decide +kernel
def t41714 : CertTree := (.branch false t77135 [(2,t77136),(4,t77137),(6,t77138),(7,t77139)])
theorem t41714_ok : checkTreeNode 12 85 9 [2,6,0,1,0,4,0,0,5,7,3] [] [] t41714 = true := by
  dsimp only [t41714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77135_ok,t77136_ok,t77137_ok,t77138_ok,t77139_ok]
  decide +kernel
def t41713 : CertTree := (.advance 9 11 t77134)
theorem t41713_ok : checkTreeNode 12 85 9 [2,5,0,1,0,4,0,0,8,6,3] [] [] t41713 = true := by
  dsimp only [t41713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77134_ok]
  decide +kernel
def t41712 : CertTree := (.advance 9 11 t77133)
theorem t41712_ok : checkTreeNode 12 85 9 [2,5,0,1,0,4,0,8,0,6,3] [] [] t41712 = true := by
  dsimp only [t41712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77133_ok]
  decide +kernel
def t41711 : CertTree := (.advance 9 11 t77132)
theorem t41711_ok : checkTreeNode 12 85 9 [2,5,0,1,0,4,8,0,0,6,3] [] [] t41711 = true := by
  dsimp only [t41711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77132_ok]
  decide +kernel
def t41710 : CertTree := (.conflictDup 3 5 9 11)
theorem t41710_ok : checkTreeNode 12 85 9 [2,5,0,1,8,4,0,0,0,6,3] [] [] t41710 = true := by
  decide +kernel
def t41709 : CertTree := (.conflictDup 2 4 9 11)
theorem t41709_ok : checkTreeNode 12 85 9 [2,5,8,1,0,4,0,0,0,6,3] [] [] t41709 = true := by
  decide +kernel
def t41708 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t41708_ok : checkTreeNode 12 85 9 [2,5,0,1,0,4,0,0,0,6,3] [8] [] t41708 = true := by
  decide +kernel
def t41707 : CertTree := (.branch false t77127 [(2,t77128),(4,t77129),(6,t77130),(7,t77131)])
theorem t41707_ok : checkTreeNode 12 85 9 [2,5,0,1,0,4,0,0,6,8,3] [] [] t41707 = true := by
  dsimp only [t41707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77127_ok,t77128_ok,t77129_ok,t77130_ok,t77131_ok]
  decide +kernel
def t41706 : CertTree := (.dual 7 [(1,p 0x172d4916a41320e61e39482c418820c2)] [])
theorem t41706_ok : checkTreeNode 12 85 9 [2,5,0,1,0,4,0,8,6,0,3] [] [] t41706 = true := by
  decide +kernel
def t41705 : CertTree := (.dual 13 [(1,p 0x172d492e4a0e25061e39482c418820c2),(1,p 0x172d49264a0e21061e394824418820c2)] [])
theorem t41705_ok : checkTreeNode 12 85 9 [2,5,0,1,0,4,8,0,6,0,3] [] [] t41705 = true := by
  decide +kernel
def t41704 : CertTree := (.dual 9998 [(833,p 0x172d492eb92730839441c834618830c2),(3334,p 0x5294)] [])
theorem t41704_ok : checkTreeNode 12 85 9 [2,5,0,1,8,4,0,0,6,0,3] [] [] t41704 = true := by
  decide +kernel
def t41703 : CertTree := (.dual 48 [(2,p 0x172d492eb9273111ca40c51852882942),(1,p 0x5cb524ba641cc3c62902946),(2,p 0x2e5a925d120e61e3148),(3,p 0x2e5a924511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t41703_ok : checkTreeNode 12 85 9 [2,5,8,1,0,4,0,0,6,0,3] [] [] t41703 = true := by
  decide +kernel
def t41702 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t41702_ok : checkTreeNode 12 85 9 [2,5,0,1,0,4,0,0,6,0,3] [8] [] t41702 = true := by
  decide +kernel
def t20644 : CertTree := (.dual 40 [(1,p 0x2e59cc4c929069a3082),(4,p 0x2641cc3c62905922082)] [])
theorem t20644_ok : checkTreeNode 12 85 8 [2,0,0,1,0,4,0,7,6,5,3] [] [] t20644 = true := by
  decide +kernel
def t20643 : CertTree := (.conflictDup 5 7 8 10)
theorem t20643_ok : checkTreeNode 12 85 8 [2,0,0,1,0,4,7,0,6,5,3] [] [] t20643 = true := by
  decide +kernel
def t20642 : CertTree := (.conflictDup 3 5 9 11)
theorem t20642_ok : checkTreeNode 12 85 8 [2,0,0,1,7,4,0,0,6,5,3] [] [] t20642 = true := by
  decide +kernel
def t20641 : CertTree := (.conflictDup 2 4 9 11)
theorem t20641_ok : checkTreeNode 12 85 8 [2,0,7,1,0,4,0,0,6,5,3] [] [] t20641 = true := by
  decide +kernel
def t20640 : CertTree := (.advance 9 11 t41717)
theorem t20640_ok : checkTreeNode 12 85 8 [2,7,0,1,0,4,0,0,6,5,3] [] [] t20640 = true := by
  dsimp only [t20640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41717_ok]
  decide +kernel
def t20639 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t20639_ok : checkTreeNode 12 85 8 [2,0,0,1,0,4,0,0,6,5,3] [7] [] t20639 = true := by
  decide +kernel
def t20638 : CertTree := (.dual 40 [(1,p 0x2e59cc4c929069a3082),(4,p 0x2641cc3c62905922082)] [])
theorem t20638_ok : checkTreeNode 12 85 8 [2,0,0,1,0,4,0,6,7,5,3] [] [] t20638 = true := by
  decide +kernel
def t20637 : CertTree := (.dual 9999 [(417,p 0xb96940b49c5a4c4482907962882),(416,p 0xb96940b49c5a4c4482906962082),(834,p 0x48a1082),(1041,p 0xa1082)] [])
theorem t20637_ok : checkTreeNode 12 85 8 [2,0,0,1,0,4,7,6,0,5,3] [] [] t20637 = true := by
  decide +kernel
def t20636 : CertTree := (.conflictDup 3 5 9 11)
theorem t20636_ok : checkTreeNode 12 85 8 [2,0,0,1,7,4,0,6,0,5,3] [] [] t20636 = true := by
  decide +kernel
def t20635 : CertTree := (.conflictDup 2 4 9 11)
theorem t20635_ok : checkTreeNode 12 85 8 [2,0,7,1,0,4,0,6,0,5,3] [] [] t20635 = true := by
  decide +kernel
def t20634 : CertTree := (.advance 9 11 t41716)
theorem t20634_ok : checkTreeNode 12 85 8 [2,7,0,1,0,4,0,6,0,5,3] [] [] t20634 = true := by
  dsimp only [t20634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41716_ok]
  decide +kernel
def t20633 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t20633_ok : checkTreeNode 12 85 8 [2,0,0,1,0,4,0,6,0,5,3] [7] [] t20633 = true := by
  decide +kernel
def t20632 : CertTree := (.dual 10 [(1,p 0x5ca41c4a0c3c72906922082),(1,p 0x42102c529048a1082),(1,p 0xa1082)] [])
theorem t20632_ok : checkTreeNode 12 85 8 [2,0,0,1,0,4,6,0,7,5,3] [] [] t20632 = true := by
  decide +kernel
def t20631 : CertTree := (.dual 9999 [(417,p 0xb96940b49c5a4c4482907962882),(416,p 0xb96940b49c5a4c4482906962082),(834,p 0x48a1082),(1041,p 0xa1082)] [])
theorem t20631_ok : checkTreeNode 12 85 8 [2,0,0,1,0,4,6,7,0,5,3] [] [] t20631 = true := by
  decide +kernel
def t20630 : CertTree := (.conflictDup 3 5 9 11)
theorem t20630_ok : checkTreeNode 12 85 8 [2,0,0,1,7,4,6,0,0,5,3] [] [] t20630 = true := by
  decide +kernel
def t20629 : CertTree := (.conflictDup 2 4 9 11)
theorem t20629_ok : checkTreeNode 12 85 8 [2,0,7,1,0,4,6,0,0,5,3] [] [] t20629 = true := by
  decide +kernel
def t20628 : CertTree := (.advance 9 11 t41715)
theorem t20628_ok : checkTreeNode 12 85 8 [2,7,0,1,0,4,6,0,0,5,3] [] [] t20628 = true := by
  dsimp only [t20628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41715_ok]
  decide +kernel
def t20627 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t20627_ok : checkTreeNode 12 85 8 [2,0,0,1,0,4,6,0,0,5,3] [7] [] t20627 = true := by
  decide +kernel
def t20626 : CertTree := (.dual 10003 [(357,p 0x2e49cc4462905922082),(1072,p 0x2641cc3c62905922082),(357,p 0x18a50a1082),(357,p 0x14a50a1082)] [])
theorem t20626_ok : checkTreeNode 12 85 8 [2,0,0,1,0,4,0,7,5,6,3] [] [] t20626 = true := by
  decide +kernel
def t20625 : CertTree := (.conflictDup 5 7 8 10)
theorem t20625_ok : checkTreeNode 12 85 8 [2,0,0,1,0,4,7,0,5,6,3] [] [] t20625 = true := by
  decide +kernel
def t20624 : CertTree := (.conflictDup 4 6 8 10)
theorem t20624_ok : checkTreeNode 12 85 8 [2,0,0,1,7,4,0,0,5,6,3] [] [] t20624 = true := by
  decide +kernel
def t20623 : CertTree := (.dual 10001 [(60,p 0x5d320e61e39481ca3162882),(181,p 0x5d320e61e39481ca3122082),(964,p 0x5d320e61e314814a3122082),(60,p 0x55320e61e314814a3122082),(181,p 0x4d120e61e314814a3122082),(120,p 0x2288e730d14a4122082),(121,p 0x8a239cc14a50e1882)] [])
theorem t20623_ok : checkTreeNode 12 85 8 [2,0,7,1,0,4,0,0,5,6,3] [] [] t20623 = true := by
  decide +kernel
def t20622 : CertTree := (.conflictDup 0 2 9 11)
theorem t20622_ok : checkTreeNode 12 85 8 [2,7,0,1,0,4,0,0,5,6,3] [] [] t20622 = true := by
  decide +kernel
def t20621 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t20621_ok : checkTreeNode 12 85 8 [2,0,0,1,0,4,0,0,5,6,3] [7] [] t20621 = true := by
  decide +kernel
def t20620 : CertTree := (.advance 0 2 t41714)
theorem t20620_ok : checkTreeNode 12 85 8 [2,6,0,1,0,4,0,0,5,7,3] [] [] t20620 = true := by
  dsimp only [t20620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41714_ok]
  decide +kernel
def t20619 : CertTree := (.dual 7 [(1,p 0x172d4916a41320e61e39482c418820c2)] [])
theorem t20619_ok : checkTreeNode 12 85 8 [2,6,0,1,0,4,0,7,5,0,3] [] [] t20619 = true := by
  decide +kernel
def t20618 : CertTree := (.dual 7 [(1,p 0x172d492e4a0e21061e39482c418820c2)] [])
theorem t20618_ok : checkTreeNode 12 85 8 [2,6,0,1,0,4,7,0,5,0,3] [] [] t20618 = true := by
  decide +kernel
def t20617 : CertTree := (.conflictDup 0 2 3 5)
theorem t20617_ok : checkTreeNode 12 85 8 [2,6,0,1,7,4,0,0,5,0,3] [] [] t20617 = true := by
  decide +kernel
def t20616 : CertTree := (.conflictDup 0 2 2 4)
theorem t20616_ok : checkTreeNode 12 85 8 [2,6,7,1,0,4,0,0,5,0,3] [] [] t20616 = true := by
  decide +kernel
def t20615 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t20615_ok : checkTreeNode 12 85 8 [2,6,0,1,0,4,0,0,5,0,3] [7] [] t20615 = true := by
  decide +kernel
def t20614 : CertTree := (.branch false t41708 [(2,t41709),(4,t41710),(6,t41711),(7,t41712),(8,t41713)])
theorem t20614_ok : checkTreeNode 12 85 8 [2,5,0,1,0,4,0,0,0,6,3] [] [] t20614 = true := by
  dsimp only [t20614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41708_ok,t41709_ok,t41710_ok,t41711_ok,t41712_ok,t41713_ok]
  decide +kernel
def t20613 : CertTree := (.branch false t41702 [(2,t41703),(4,t41704),(6,t41705),(7,t41706),(9,t41707)])
theorem t20613_ok : checkTreeNode 12 85 8 [2,5,0,1,0,4,0,0,6,0,3] [] [] t20613 = true := by
  dsimp only [t20613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41702_ok,t41703_ok,t41704_ok,t41705_ok,t41706_ok,t41707_ok]
  decide +kernel
def t9575 : CertTree := (.branch false t20639 [(1,t20640),(2,t20641),(4,t20642),(6,t20643),(7,t20644)])
theorem t9575_ok : checkTreeNode 12 85 7 [2,0,0,1,0,4,0,0,6,5,3] [] [] t9575 = true := by
  dsimp only [t9575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20639_ok,t20640_ok,t20641_ok,t20642_ok,t20643_ok,t20644_ok]
  decide +kernel
def t9574 : CertTree := (.branch false t20633 [(1,t20634),(2,t20635),(4,t20636),(6,t20637),(8,t20638)])
theorem t9574_ok : checkTreeNode 12 85 7 [2,0,0,1,0,4,0,6,0,5,3] [] [] t9574 = true := by
  dsimp only [t9574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20633_ok,t20634_ok,t20635_ok,t20636_ok,t20637_ok,t20638_ok]
  decide +kernel
def t9573 : CertTree := (.branch false t20627 [(1,t20628),(2,t20629),(4,t20630),(7,t20631),(8,t20632)])
theorem t9573_ok : checkTreeNode 12 85 7 [2,0,0,1,0,4,6,0,0,5,3] [] [] t9573 = true := by
  dsimp only [t9573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20627_ok,t20628_ok,t20629_ok,t20630_ok,t20631_ok,t20632_ok]
  decide +kernel
def t9572 : CertTree := (.dual 9998 [(294,p 0x175d728e614728839079a3082),(294,p 0x175d524e612728739069a3082),(294,p 0xba688e730739438e1882),(294,p 0xba678e730739438e1882),(883,p 0x4c842038a1082)] [])
theorem t9572_ok : checkTreeNode 12 85 7 [2,0,0,1,6,4,0,0,0,5,3] [] [] t9572 = true := by
  decide +kernel
def t9571 : CertTree := (.dual 10001 [(60,p 0x175d320e61e39481ca3162882),(181,p 0x175d320e61e39481ca3122082),(964,p 0x175d320e61e314814a3122082),(60,p 0x1755320e61e314814a3122082),(181,p 0x174d120e61e314814a3122082),(120,p 0xba288e730d14a4122082),(121,p 0x268a239cc14a50e1882)] [])
theorem t9571_ok : checkTreeNode 12 85 7 [2,0,6,1,0,4,0,0,0,5,3] [] [] t9571 = true := by
  decide +kernel
def t9570 : CertTree := (.conflictDup 0 2 9 11)
theorem t9570_ok : checkTreeNode 12 85 7 [2,6,0,1,0,4,0,0,0,5,3] [] [] t9570 = true := by
  decide +kernel
def t9569 : CertTree := (.dual 48 [(2,p 0x2ebae49cc4472906962882),(1,p 0x2eba641cc3c62905922082),(2,p 0x2eba241cc3c62904922082),(3,p 0x2e8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t9569_ok : checkTreeNode 12 85 7 [2,0,0,1,0,4,0,0,0,5,3] [6] [] t9569 = true := by
  decide +kernel
def t9568 : CertTree := (.branch false t20621 [(1,t20622),(2,t20623),(4,t20624),(6,t20625),(7,t20626)])
theorem t9568_ok : checkTreeNode 12 85 7 [2,0,0,1,0,4,0,0,5,6,3] [] [] t9568 = true := by
  dsimp only [t9568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20621_ok,t20622_ok,t20623_ok,t20624_ok,t20625_ok,t20626_ok]
  decide +kernel
def t9567 : CertTree := (.dual 10005 [(34,p 0x2e5a922d482e59cc4c929069a3082),(1208,p 0x2e5a922d482649cc3c62905922082),(134,p 0x2e5a922d482641cc3c62905922082),(201,p 0xb96a48a52039ce34629038a1082),(604,p 0x529414a50a1082)] [])
theorem t9567_ok : checkTreeNode 12 85 7 [2,0,0,1,0,4,0,6,5,0,3] [] [] t9567 = true := by
  decide +kernel
def t9566 : CertTree := (.dual 10003 [(1143,p 0x2e5a925c941c4a0c3c72905922082),(286,p 0x172d4926420e3c72905922082),(1428,p 0xa5281084)] [])
theorem t9566_ok : checkTreeNode 12 85 7 [2,0,0,1,0,4,6,0,5,0,3] [] [] t9566 = true := by
  decide +kernel
def t9565 : CertTree := (.dual 9998 [(294,p 0x2e5a925d728e614728839079a3082),(294,p 0x2e5a925d524e612728739069a3082),(294,p 0x172d492688e730739438e1882),(294,p 0x172d492678e730739438e1882),(883,p 0x16a50842038a1082),(882,p 0x5294)] [])
theorem t9565_ok : checkTreeNode 12 85 7 [2,0,0,1,6,4,0,0,5,0,3] [] [] t9565 = true := by
  decide +kernel
def t9564 : CertTree := (.dual 10001 [(385,p 0x2e5a925d324e61e394818a3122082),(769,p 0x2e5a925d324e61e314818a3122082),(769,p 0x5cb52489e39cc18a50e1882)] [])
theorem t9564_ok : checkTreeNode 12 85 7 [2,0,6,1,0,4,0,0,5,0,3] [] [] t9564 = true := by
  decide +kernel
def t9563 : CertTree := (.branch false t20615 [(2,t20616),(4,t20617),(6,t20618),(7,t20619),(9,t20620)])
theorem t9563_ok : checkTreeNode 12 85 7 [2,6,0,1,0,4,0,0,5,0,3] [] [] t9563 = true := by
  dsimp only [t9563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20615_ok,t20616_ok,t20617_ok,t20618_ok,t20619_ok,t20620_ok]
  decide +kernel
def t9562 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc4472906962882),(1,p 0x5cb524ba641cc3c62905922082),(2,p 0x5cb524ba241cc3c62904922082),(3,p 0x5cb5248a239cc34529038e1882),(1,p 0x2d4a2239ce14a50a1082)] [])
theorem t9562_ok : checkTreeNode 12 85 7 [2,0,0,1,0,4,0,0,5,0,3] [6] [] t9562 = true := by
  decide +kernel
def t9561 : CertTree := (.advance 0 2 t20614)
theorem t9561_ok : checkTreeNode 12 85 7 [2,5,0,1,0,4,0,0,0,6,3] [] [] t9561 = true := by
  dsimp only [t9561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20614_ok]
  decide +kernel
def t9560 : CertTree := (.advance 0 2 t20613)
theorem t9560_ok : checkTreeNode 12 85 7 [2,5,0,1,0,4,0,0,6,0,3] [] [] t9560 = true := by
  dsimp only [t9560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20613_ok]
  decide +kernel
def t9559 : CertTree := (.dual 10004 [(556,p 0x2eb96941728e622414834618830c2),(555,p 0x2eb96941320e61a314824418820c2),(1667,p 0x5294)] [])
theorem t9559_ok : checkTreeNode 12 85 7 [2,5,0,1,0,4,0,6,0,0,3] [] [] t9559 = true := by
  decide +kernel
def t9558 : CertTree := (.dual 10003 [(556,p 0x2ebae4a0e25061e394824418820c2),(1111,p 0x2eba64a0e21061e394824418820c2),(2222,p 0x5294)] [])
theorem t9558_ok : checkTreeNode 12 85 7 [2,5,0,1,0,4,6,0,0,0,3] [] [] t9558 = true := by
  decide +kernel
def t9557 : CertTree := (.conflictDup 0 2 3 5)
theorem t9557_ok : checkTreeNode 12 85 7 [2,5,0,1,6,4,0,0,0,0,3] [] [] t9557 = true := by
  decide +kernel
def t9556 : CertTree := (.conflictDup 0 2 2 4)
theorem t9556_ok : checkTreeNode 12 85 7 [2,5,6,1,0,4,0,0,0,0,3] [] [] t9556 = true := by
  decide +kernel
def t9555 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394834518828c2),(1,p 0x5d75d320e61e31482c418820c2),(2,p 0x5d75d120e61e314824418820c2),(3,p 0x5d74511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t9555_ok : checkTreeNode 12 85 7 [2,5,0,1,0,4,0,0,0,0,3] [6] [] t9555 = true := by
  decide +kernel
def t3816 : CertTree := (.branch false t9569 [(1,t9570),(2,t9571),(4,t9572),(6,t9573),(7,t9574),(8,t9575)])
theorem t3816_ok : checkTreeNode 12 85 6 [2,0,0,1,0,4,0,0,0,5,3] [] [] t3816 = true := by
  dsimp only [t3816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9569_ok,t9570_ok,t9571_ok,t9572_ok,t9573_ok,t9574_ok,t9575_ok]
  decide +kernel
def t3815 : CertTree := (.branch false t9562 [(1,t9563),(2,t9564),(4,t9565),(6,t9566),(7,t9567),(9,t9568)])
theorem t3815_ok : checkTreeNode 12 85 6 [2,0,0,1,0,4,0,0,5,0,3] [] [] t3815 = true := by
  dsimp only [t3815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9562_ok,t9563_ok,t9564_ok,t9565_ok,t9566_ok,t9567_ok,t9568_ok]
  decide +kernel
def t3814 : CertTree := (.dual 10004 [(556,p 0x5d72d282e59cc44829069a3082),(555,p 0x5d72d282241cc3462904922082),(1111,p 0xa5281084)] [])
theorem t3814_ok : checkTreeNode 12 85 6 [2,0,0,1,0,4,0,5,0,0,3] [] [] t3814 = true := by
  decide +kernel
def t3813 : CertTree := (.dual 10003 [(714,p 0x5d75c941c4a0c3c72905922082),(715,p 0x5d754941c420c3c72905922082),(1428,p 0xa5281084)] [])
theorem t3813_ok : checkTreeNode 12 85 6 [2,0,0,1,0,4,5,0,0,0,3] [] [] t3813 = true := by
  decide +kernel
def t3812 : CertTree := (.dual 9999 [(279,p 0x5d75d728e612728939079e3882),(199,p 0x5d75d724e610728839069a3082),(20,p 0x5d75d324e610728839069a3082),(199,p 0x5d75d324e61072873906962882),(598,p 0x5d744739c48a1082),(836,p 0x5d321080a1082)] [])
theorem t3812_ok : checkTreeNode 12 85 6 [2,0,0,1,5,4,0,0,0,0,3] [] [] t3812 = true := by
  decide +kernel
def t3811 : CertTree := (.dual 10002 [(417,p 0x5d75d320e61e314818a3122082),(416,p 0x5d75d320e61e314814a3122082),(417,p 0x5d755320e61e314814a3122082),(417,p 0x5d74d120e61a314814a3122082),(625,p 0xb52839ce)] [])
theorem t3811_ok : checkTreeNode 12 85 6 [2,0,5,1,0,4,0,0,0,0,3] [] [] t3811 = true := by
  decide +kernel
def t3810 : CertTree := (.branch false t9555 [(2,t9556),(4,t9557),(6,t9558),(7,t9559),(8,t9560),(9,t9561)])
theorem t3810_ok : checkTreeNode 12 85 6 [2,5,0,1,0,4,0,0,0,0,3] [] [] t3810 = true := by
  dsimp only [t3810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9555_ok,t9556_ok,t9557_ok,t9558_ok,t9559_ok,t9560_ok,t9561_ok]
  decide +kernel
def t3809 : CertTree := (.dual 48 [(2,p 0xbaebae49cc4472906962882),(1,p 0xbaeba641cc3c62905922082),(2,p 0xbaeba241cc3c62904922082),(3,p 0xbae8a239cc34529038e1882),(1,p 0x2d4a2239ce14a50a1082)] [])
theorem t3809_ok : checkTreeNode 12 85 6 [2,0,0,1,0,4,0,0,0,0,3] [5] [] t3809 = true := by
  decide +kernel
def t1236 : CertTree := (.branch false t3809 [(1,t3810),(2,t3811),(4,t3812),(6,t3813),(7,t3814),(8,t3815),(9,t3816)])
theorem t1236_ok : checkTreeNode 12 85 5 [2,0,0,1,0,4,0,0,0,0,3] [] [] t1236 = true := by
  dsimp only [t1236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3809_ok,t3810_ok,t3811_ok,t3812_ok,t3813_ok,t3814_ok,t3815_ok,t3816_ok]
  decide +kernel
end Pure12L85
