import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226642 : CertTree := (.conflictDup 1 4 6 10)
theorem t226642_ok : checkTreeNode 11 72 16 [1,6,13,10,8,4,15,3,2,9] [] [] t226642 = true := by
  decide +kernel
def t226641 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t226641_ok : checkTreeNode 11 72 16 [1,6,13,10,8,4,0,3,2,9] [15] [] t226641 = true := by
  decide +kernel
def t226640 : CertTree := (.conflictDup 1 4 6 10)
theorem t226640_ok : checkTreeNode 11 72 16 [1,6,10,13,8,4,15,3,2,9] [] [] t226640 = true := by
  decide +kernel
def t226639 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t226639_ok : checkTreeNode 11 72 16 [1,6,10,13,8,4,0,3,2,9] [15] [] t226639 = true := by
  decide +kernel
def t222156 : CertTree := (.conflictDup 2 4 6 9)
theorem t222156_ok : checkTreeNode 11 72 15 [1,9,12,7,13,4,14,3,2,6] [] [] t222156 = true := by
  decide +kernel
def t222155 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t222155_ok : checkTreeNode 11 72 15 [1,9,12,7,13,4,0,3,2,6] [14] [] t222155 = true := by
  decide +kernel
def t222154 : CertTree := (.conflictDup 1 4 6 10)
theorem t222154_ok : checkTreeNode 11 72 15 [1,6,12,9,11,4,14,3,2,8] [] [] t222154 = true := by
  decide +kernel
def t222153 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t222153_ok : checkTreeNode 11 72 15 [1,6,12,9,11,4,0,3,2,8] [14] [] t222153 = true := by
  decide +kernel
def t222152 : CertTree := (.conflictDup 0 4 6 10)
theorem t222152_ok : checkTreeNode 11 72 15 [1,6,11,9,12,4,14,3,2,8] [] [] t222152 = true := by
  decide +kernel
def t222151 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t222151_ok : checkTreeNode 11 72 15 [1,6,11,9,12,4,0,3,2,8] [14] [] t222151 = true := by
  decide +kernel
def t222150 : CertTree := (.branch false t226641 [(6,t226642)])
theorem t222150_ok : checkTreeNode 11 72 15 [1,6,13,10,8,4,0,3,2,9] [] [] t222150 = true := by
  dsimp only [t222150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226641_ok,t226642_ok]
  decide +kernel
def t222149 : CertTree := (.branch false t226639 [(6,t226640)])
theorem t222149_ok : checkTreeNode 11 72 15 [1,6,10,13,8,4,0,3,2,9] [] [] t222149 = true := by
  dsimp only [t222149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226639_ok,t226640_ok]
  decide +kernel
def t211754 : CertTree := (.conflictDup 4 6 6 8)
theorem t211754_ok : checkTreeNode 11 72 14 [1,9,0,7,12,4,13,3,2,6] [] [] t211754 = true := by
  decide +kernel
def t211753 : CertTree := (.conflictDup 0 3 3 6)
theorem t211753_ok : checkTreeNode 11 72 14 [1,9,13,7,12,4,0,3,2,6] [] [] t211753 = true := by
  decide +kernel
def t211752 : CertTree := (.dual 5 [(1,p 0x2641cc24318818c2)] [])
theorem t211752_ok : checkTreeNode 11 72 14 [1,9,0,7,12,4,0,3,2,6] [13] [] t211752 = true := by
  decide +kernel
def t211751 : CertTree := (.conflictDup 1 4 5 10)
theorem t211751_ok : checkTreeNode 11 72 14 [1,9,12,7,0,4,13,3,2,6] [] [] t211751 = true := by
  decide +kernel
def t211750 : CertTree := (.branch false t222155 [(6,t222156)])
theorem t211750_ok : checkTreeNode 11 72 14 [1,9,12,7,13,4,0,3,2,6] [] [] t211750 = true := by
  dsimp only [t211750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222155_ok,t222156_ok]
  decide +kernel
def t211749 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t211749_ok : checkTreeNode 11 72 14 [1,9,12,7,0,4,0,3,2,6] [13] [] t211749 = true := by
  decide +kernel
def t211748 : CertTree := (.conflictDup 0 4 6 10)
theorem t211748_ok : checkTreeNode 11 72 14 [1,10,8,6,0,4,13,3,2,7] [] [] t211748 = true := by
  decide +kernel
def t211747 : CertTree := (.conflictDup 0 3 3 5)
theorem t211747_ok : checkTreeNode 11 72 14 [1,10,8,6,13,4,0,3,2,7] [] [] t211747 = true := by
  decide +kernel
def t211746 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t211746_ok : checkTreeNode 11 72 14 [1,10,8,6,0,4,0,3,2,7] [13] [] t211746 = true := by
  decide +kernel
def t211745 : CertTree := (.conflictDup 0 4 6 10)
theorem t211745_ok : checkTreeNode 11 72 14 [1,10,6,8,0,4,13,3,2,7] [] [] t211745 = true := by
  decide +kernel
def t211744 : CertTree := (.conflictDup 0 3 4 6)
theorem t211744_ok : checkTreeNode 11 72 14 [1,10,6,8,13,4,0,3,2,7] [] [] t211744 = true := by
  decide +kernel
def t211743 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t211743_ok : checkTreeNode 11 72 14 [1,10,6,8,0,4,0,3,2,7] [13] [] t211743 = true := by
  decide +kernel
def t211742 : CertTree := (.branch false t222153 [(6,t222154)])
theorem t211742_ok : checkTreeNode 11 72 14 [1,6,12,9,11,4,0,3,2,8] [] [] t211742 = true := by
  dsimp only [t211742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222153_ok,t222154_ok]
  decide +kernel
def t211741 : CertTree := (.branch false t222151 [(6,t222152)])
theorem t211741_ok : checkTreeNode 11 72 14 [1,6,11,9,12,4,0,3,2,8] [] [] t211741 = true := by
  dsimp only [t211741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222151_ok,t222152_ok]
  decide +kernel
def t211740 : CertTree := (.conflictDup 3 5 6 9)
theorem t211740_ok : checkTreeNode 11 72 14 [1,6,0,10,8,4,13,3,2,9] [] [] t211740 = true := by
  decide +kernel
def t211739 : CertTree := (.advance 7 10 t222150)
theorem t211739_ok : checkTreeNode 11 72 14 [1,6,13,10,8,4,0,3,2,9] [] [] t211739 = true := by
  dsimp only [t211739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222150_ok]
  decide +kernel
def t211738 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t211738_ok : checkTreeNode 11 72 14 [1,6,0,10,8,4,0,3,2,9] [13] [] t211738 = true := by
  decide +kernel
def t211737 : CertTree := (.conflictDup 1 3 6 8)
theorem t211737_ok : checkTreeNode 11 72 14 [1,6,10,0,8,4,13,3,2,9] [] [] t211737 = true := by
  decide +kernel
def t211736 : CertTree := (.advance 7 10 t222149)
theorem t211736_ok : checkTreeNode 11 72 14 [1,6,10,13,8,4,0,3,2,9] [] [] t211736 = true := by
  dsimp only [t211736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222149_ok]
  decide +kernel
def t211735 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t211735_ok : checkTreeNode 11 72 14 [1,6,10,0,8,4,0,3,2,9] [13] [] t211735 = true := by
  decide +kernel
def t191199 : CertTree := (.conflictDup 2 4 6 9)
theorem t191199_ok : checkTreeNode 11 72 13 [1,0,10,7,9,4,12,3,2,6] [] [] t191199 = true := by
  decide +kernel
def t191198 : CertTree := (.conflictDup 0 2 4 6)
theorem t191198_ok : checkTreeNode 11 72 13 [1,12,10,7,9,4,0,3,2,6] [] [] t191198 = true := by
  decide +kernel
def t191197 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t191197_ok : checkTreeNode 11 72 13 [1,0,10,7,9,4,0,3,2,6] [12] [] t191197 = true := by
  decide +kernel
def t191196 : CertTree := (.conflictDup 3 5 6 9)
theorem t191196_ok : checkTreeNode 11 72 13 [1,0,9,7,10,4,12,3,2,6] [] [] t191196 = true := by
  decide +kernel
def t191195 : CertTree := (.conflictDup 1 3 3 6)
theorem t191195_ok : checkTreeNode 11 72 13 [1,12,9,7,10,4,0,3,2,6] [] [] t191195 = true := by
  decide +kernel
def t191194 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t191194_ok : checkTreeNode 11 72 13 [1,0,9,7,10,4,0,3,2,6] [12] [] t191194 = true := by
  decide +kernel
def t191193 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t191193_ok : checkTreeNode 11 72 13 [1,9,0,7,0,4,12,3,2,6] [] [] t191193 = true := by
  decide +kernel
def t191192 : CertTree := (.branch false t211752 [(2,t211753),(6,t211754)])
theorem t191192_ok : checkTreeNode 11 72 13 [1,9,0,7,12,4,0,3,2,6] [] [] t191192 = true := by
  dsimp only [t191192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211752_ok,t211753_ok,t211754_ok]
  decide +kernel
def t191191 : CertTree := (.branch false t211749 [(4,t211750),(6,t211751)])
theorem t191191_ok : checkTreeNode 11 72 13 [1,9,12,7,0,4,0,3,2,6] [] [] t191191 = true := by
  dsimp only [t191191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211749_ok,t211750_ok,t211751_ok]
  decide +kernel
def t191190 : CertTree := (.dual 10004 [(78,p 0x1528e626494834618828c2),(310,p 0x1524e61e31482c418820c2),(620,p 0x1524e61a31482c418820c2),(310,p 0x1520e61a31482c418820c2),(232,p 0x39ce34629020c6),(698,p 0x162948)] [])
theorem t191190_ok : checkTreeNode 11 72 13 [1,9,0,7,0,4,0,3,2,6] [12] [] t191190 = true := by
  decide +kernel
def t191189 : CertTree := (.conflictDup 3 6 6 10)
theorem t191189_ok : checkTreeNode 11 72 13 [1,0,7,10,9,4,12,3,2,6] [] [] t191189 = true := by
  decide +kernel
def t191188 : CertTree := (.conflictDup 0 2 4 6)
theorem t191188_ok : checkTreeNode 11 72 13 [1,12,7,10,9,4,0,3,2,6] [] [] t191188 = true := by
  decide +kernel
def t191187 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t191187_ok : checkTreeNode 11 72 13 [1,0,7,10,9,4,0,3,2,6] [12] [] t191187 = true := by
  decide +kernel
def t191186 : CertTree := (.conflictDup 3 6 6 10)
theorem t191186_ok : checkTreeNode 11 72 13 [1,0,7,9,10,4,12,3,2,6] [] [] t191186 = true := by
  decide +kernel
def t191185 : CertTree := (.conflictDup 1 3 3 5)
theorem t191185_ok : checkTreeNode 11 72 13 [1,12,7,9,10,4,0,3,2,6] [] [] t191185 = true := by
  decide +kernel
def t191184 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t191184_ok : checkTreeNode 11 72 13 [1,0,7,9,10,4,0,3,2,6] [12] [] t191184 = true := by
  decide +kernel
def t191183 : CertTree := (.branch false t211746 [(4,t211747),(6,t211748)])
theorem t191183_ok : checkTreeNode 11 72 13 [1,10,8,6,0,4,0,3,2,7] [] [] t191183 = true := by
  dsimp only [t191183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211746_ok,t211747_ok,t211748_ok]
  decide +kernel
def t191182 : CertTree := (.branch false t211743 [(4,t211744),(6,t211745)])
theorem t191182_ok : checkTreeNode 11 72 13 [1,10,6,8,0,4,0,3,2,7] [] [] t191182 = true := by
  dsimp only [t191182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211743_ok,t211744_ok,t211745_ok]
  decide +kernel
def t191181 : CertTree := (.conflictDup 2 4 6 8)
theorem t191181_ok : checkTreeNode 11 72 13 [1,0,6,9,7,4,12,3,2,8] [] [] t191181 = true := by
  decide +kernel
def t191180 : CertTree := (.conflictDup 0 2 7 10)
theorem t191180_ok : checkTreeNode 11 72 13 [1,12,6,9,7,4,0,3,2,8] [] [] t191180 = true := by
  decide +kernel
def t191179 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t191179_ok : checkTreeNode 11 72 13 [1,0,6,9,7,4,0,3,2,8] [12] [] t191179 = true := by
  decide +kernel
def t191178 : CertTree := (.conflictDup 4 6 6 8)
theorem t191178_ok : checkTreeNode 11 72 13 [1,6,0,9,11,4,12,3,2,8] [] [] t191178 = true := by
  decide +kernel
def t191177 : CertTree := (.advance 7 10 t211742)
theorem t191177_ok : checkTreeNode 11 72 13 [1,6,12,9,11,4,0,3,2,8] [] [] t191177 = true := by
  dsimp only [t191177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211742_ok]
  decide +kernel
def t191176 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t191176_ok : checkTreeNode 11 72 13 [1,6,0,9,11,4,0,3,2,8] [12] [] t191176 = true := by
  decide +kernel
def t191175 : CertTree := (.conflictDup 1 3 6 9)
theorem t191175_ok : checkTreeNode 11 72 13 [1,6,11,9,0,4,12,3,2,8] [] [] t191175 = true := by
  decide +kernel
def t191174 : CertTree := (.advance 7 10 t211741)
theorem t191174_ok : checkTreeNode 11 72 13 [1,6,11,9,12,4,0,3,2,8] [] [] t191174 = true := by
  dsimp only [t191174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211741_ok]
  decide +kernel
def t191173 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t191173_ok : checkTreeNode 11 72 13 [1,6,11,9,0,4,0,3,2,8] [12] [] t191173 = true := by
  decide +kernel
def t191172 : CertTree := (.branch false t211738 [(2,t211739),(6,t211740)])
theorem t191172_ok : checkTreeNode 11 72 13 [1,6,0,10,8,4,0,3,2,9] [] [] t191172 = true := by
  dsimp only [t191172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211738_ok,t211739_ok,t211740_ok]
  decide +kernel
def t191171 : CertTree := (.branch false t211735 [(3,t211736),(6,t211737)])
theorem t191171_ok : checkTreeNode 11 72 13 [1,6,10,0,8,4,0,3,2,9] [] [] t191171 = true := by
  dsimp only [t191171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211735_ok,t211736_ok,t211737_ok]
  decide +kernel
def t161642 : CertTree := (.branch false t191197 [(1,t191198),(6,t191199)])
theorem t161642_ok : checkTreeNode 11 72 12 [1,0,10,7,9,4,0,3,2,6] [] [] t161642 = true := by
  dsimp only [t161642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191197_ok,t191198_ok,t191199_ok]
  decide +kernel
def t161641 : CertTree := (.branch false t191194 [(1,t191195),(6,t191196)])
theorem t161641_ok : checkTreeNode 11 72 12 [1,0,9,7,10,4,0,3,2,6] [] [] t161641 = true := by
  dsimp only [t161641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191194_ok,t191195_ok,t191196_ok]
  decide +kernel
def t161640 : CertTree := (.branch false t191190 [(2,t191191),(4,t191192),(6,t191193)])
theorem t161640_ok : checkTreeNode 11 72 12 [1,9,0,7,0,4,0,3,2,6] [] [] t161640 = true := by
  dsimp only [t161640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191190_ok,t191191_ok,t191192_ok,t191193_ok]
  decide +kernel
def t161639 : CertTree := (.branch false t191187 [(1,t191188),(6,t191189)])
theorem t161639_ok : checkTreeNode 11 72 12 [1,0,7,10,9,4,0,3,2,6] [] [] t161639 = true := by
  dsimp only [t161639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191187_ok,t191188_ok,t191189_ok]
  decide +kernel
def t161638 : CertTree := (.branch false t191184 [(1,t191185),(6,t191186)])
theorem t161638_ok : checkTreeNode 11 72 12 [1,0,7,9,10,4,0,3,2,6] [] [] t161638 = true := by
  dsimp only [t161638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191184_ok,t191185_ok,t191186_ok]
  decide +kernel
def t161637 : CertTree := (.advance 7 10 t191183)
theorem t161637_ok : checkTreeNode 11 72 12 [1,10,8,6,0,4,0,3,2,7] [] [] t161637 = true := by
  dsimp only [t161637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191183_ok]
  decide +kernel
def t161636 : CertTree := (.advance 7 10 t191182)
theorem t161636_ok : checkTreeNode 11 72 12 [1,10,6,8,0,4,0,3,2,7] [] [] t161636 = true := by
  dsimp only [t161636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191182_ok]
  decide +kernel
def t161635 : CertTree := (.branch false t191179 [(1,t191180),(6,t191181)])
theorem t161635_ok : checkTreeNode 11 72 12 [1,0,6,9,7,4,0,3,2,8] [] [] t161635 = true := by
  dsimp only [t161635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191179_ok,t191180_ok,t191181_ok]
  decide +kernel
def t161634 : CertTree := (.dual 4 [(1,p 0x1e294824318818c2)] [])
theorem t161634_ok : checkTreeNode 11 72 12 [1,6,0,9,0,4,11,3,2,8] [] [] t161634 = true := by
  decide +kernel
def t161633 : CertTree := (.branch false t191176 [(2,t191177),(6,t191178)])
theorem t161633_ok : checkTreeNode 11 72 12 [1,6,0,9,11,4,0,3,2,8] [] [] t161633 = true := by
  dsimp only [t161633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191176_ok,t191177_ok,t191178_ok]
  decide +kernel
def t161632 : CertTree := (.branch false t191173 [(4,t191174),(6,t191175)])
theorem t161632_ok : checkTreeNode 11 72 12 [1,6,11,9,0,4,0,3,2,8] [] [] t161632 = true := by
  dsimp only [t161632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191173_ok,t191174_ok,t191175_ok]
  decide +kernel
def t161631 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t161631_ok : checkTreeNode 11 72 12 [1,6,0,9,0,4,0,3,2,8] [11] [] t161631 = true := by
  decide +kernel
def t161630 : CertTree := (.advance 4 6 t191172)
theorem t161630_ok : checkTreeNode 11 72 12 [1,6,0,10,8,4,0,3,2,9] [] [] t161630 = true := by
  dsimp only [t161630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191172_ok]
  decide +kernel
def t161629 : CertTree := (.advance 4 6 t191171)
theorem t161629_ok : checkTreeNode 11 72 12 [1,6,10,0,8,4,0,3,2,9] [] [] t161629 = true := by
  dsimp only [t161629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191171_ok]
  decide +kernel
def t161628 : CertTree := (.conflictDup 5 7 7 10)
theorem t161628_ok : checkTreeNode 11 72 12 [1,6,0,8,9,4,11,3,2,10] [] [] t161628 = true := by
  decide +kernel
def t161627 : CertTree := (.conflictDup 1 3 3 5)
theorem t161627_ok : checkTreeNode 11 72 12 [1,6,11,8,9,4,0,3,2,10] [] [] t161627 = true := by
  decide +kernel
def t161626 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t161626_ok : checkTreeNode 11 72 12 [1,6,0,8,9,4,0,3,2,10] [11] [] t161626 = true := by
  decide +kernel
def t125353 : CertTree := (.conflictDup 4 6 6 8)
theorem t125353_ok : checkTreeNode 11 72 11 [1,0,0,7,9,4,10,3,2,6] [] [] t125353 = true := by
  decide +kernel
def t125352 : CertTree := (.advance 7 10 t161642)
theorem t125352_ok : checkTreeNode 11 72 11 [1,0,10,7,9,4,0,3,2,6] [] [] t125352 = true := by
  dsimp only [t125352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161642_ok]
  decide +kernel
def t125351 : CertTree := (.conflictDup 0 2 7 10)
theorem t125351_ok : checkTreeNode 11 72 11 [1,10,0,7,9,4,0,3,2,6] [] [] t125351 = true := by
  decide +kernel
def t125350 : CertTree := (.dual 30 [(1,p 0x1528e61072873906962882),(2,p 0xa9073073945922082),(2,p 0x3c739838e1882),(1,p 0x1ce70a1082)] [])
theorem t125350_ok : checkTreeNode 11 72 11 [1,0,0,7,9,4,0,3,2,6] [10] [] t125350 = true := by
  decide +kernel
def t125349 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t125349_ok : checkTreeNode 11 72 11 [1,0,9,7,0,4,10,3,2,6] [] [] t125349 = true := by
  decide +kernel
def t125348 : CertTree := (.advance 7 10 t161641)
theorem t125348_ok : checkTreeNode 11 72 11 [1,0,9,7,10,4,0,3,2,6] [] [] t125348 = true := by
  dsimp only [t125348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161641_ok]
  decide +kernel
def t125347 : CertTree := (.conflictDup 0 2 7 10)
theorem t125347_ok : checkTreeNode 11 72 11 [1,10,9,7,0,4,0,3,2,6] [] [] t125347 = true := by
  decide +kernel
def t125346 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t125346_ok : checkTreeNode 11 72 11 [1,0,9,7,0,4,0,3,2,6] [10] [] t125346 = true := by
  decide +kernel
def t125345 : CertTree := (.advance 7 10 t161640)
theorem t125345_ok : checkTreeNode 11 72 11 [1,9,0,7,0,4,0,3,2,6] [] [] t125345 = true := by
  dsimp only [t125345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161640_ok]
  decide +kernel
def t125344 : CertTree := (.conflictDup 4 6 6 8)
theorem t125344_ok : checkTreeNode 11 72 11 [1,0,7,0,9,4,10,3,2,6] [] [] t125344 = true := by
  decide +kernel
def t125343 : CertTree := (.advance 7 10 t161639)
theorem t125343_ok : checkTreeNode 11 72 11 [1,0,7,10,9,4,0,3,2,6] [] [] t125343 = true := by
  dsimp only [t125343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161639_ok]
  decide +kernel
def t125342 : CertTree := (.conflictDup 0 2 7 10)
theorem t125342_ok : checkTreeNode 11 72 11 [1,10,7,0,9,4,0,3,2,6] [] [] t125342 = true := by
  decide +kernel
def t125341 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t125341_ok : checkTreeNode 11 72 11 [1,0,7,0,9,4,0,3,2,6] [10] [] t125341 = true := by
  decide +kernel
def t125340 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t125340_ok : checkTreeNode 11 72 11 [1,0,7,9,0,4,10,3,2,6] [] [] t125340 = true := by
  decide +kernel
def t125339 : CertTree := (.advance 7 10 t161638)
theorem t125339_ok : checkTreeNode 11 72 11 [1,0,7,9,10,4,0,3,2,6] [] [] t125339 = true := by
  dsimp only [t125339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161638_ok]
  decide +kernel
def t125338 : CertTree := (.conflictDup 0 2 7 10)
theorem t125338_ok : checkTreeNode 11 72 11 [1,10,7,9,0,4,0,3,2,6] [] [] t125338 = true := by
  decide +kernel
def t125337 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t125337_ok : checkTreeNode 11 72 11 [1,0,7,9,0,4,0,3,2,6] [10] [] t125337 = true := by
  decide +kernel
def t125336 : CertTree := (.conflictDup 2 4 5 7)
theorem t125336_ok : checkTreeNode 11 72 11 [1,0,8,6,0,4,10,3,2,7] [] [] t125336 = true := by
  decide +kernel
def t125335 : CertTree := (.conflictDup 2 4 4 6)
theorem t125335_ok : checkTreeNode 11 72 11 [1,0,8,6,10,4,0,3,2,7] [] [] t125335 = true := by
  decide +kernel
def t125334 : CertTree := (.advance 0 2 t161637)
theorem t125334_ok : checkTreeNode 11 72 11 [1,10,8,6,0,4,0,3,2,7] [] [] t125334 = true := by
  dsimp only [t125334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161637_ok]
  decide +kernel
def t125333 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t125333_ok : checkTreeNode 11 72 11 [1,0,8,6,0,4,0,3,2,7] [10] [] t125333 = true := by
  decide +kernel
def t125332 : CertTree := (.conflictDup 5 7 7 10)
theorem t125332_ok : checkTreeNode 11 72 11 [1,7,0,6,0,4,10,3,2,9] [] [] t125332 = true := by
  decide +kernel
def t125331 : CertTree := (.conflictDup 4 6 7 10)
theorem t125331_ok : checkTreeNode 11 72 11 [1,7,0,6,10,4,0,3,2,9] [] [] t125331 = true := by
  decide +kernel
def t125330 : CertTree := (.dual 10002 [(1667,p 0x1324e61a3148),(3333,p 0x294a)] [])
theorem t125330_ok : checkTreeNode 11 72 11 [1,7,10,6,0,4,0,3,2,9] [] [] t125330 = true := by
  decide +kernel
def t125329 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t125329_ok : checkTreeNode 11 72 11 [1,7,0,6,0,4,0,3,2,9] [10] [] t125329 = true := by
  decide +kernel
def t125328 : CertTree := (.conflictDup 3 5 7 10)
theorem t125328_ok : checkTreeNode 11 72 11 [1,7,0,6,9,4,0,3,2,10] [] [] t125328 = true := by
  decide +kernel
def t125327 : CertTree := (.conflictDup 3 5 6 9)
theorem t125327_ok : checkTreeNode 11 72 11 [1,7,0,6,9,4,10,3,2,0] [] [] t125327 = true := by
  decide +kernel
def t125326 : CertTree := (.dual 4 [(1,p 0x2a529229482639cc)] [])
theorem t125326_ok : checkTreeNode 11 72 11 [1,7,10,6,9,4,0,3,2,0] [] [] t125326 = true := by
  decide +kernel
def t125325 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t125325_ok : checkTreeNode 11 72 11 [1,7,0,6,9,4,0,3,2,0] [10] [] t125325 = true := by
  decide +kernel
def t125324 : CertTree := (.conflictDup 2 4 5 7)
theorem t125324_ok : checkTreeNode 11 72 11 [1,0,6,8,0,4,10,3,2,7] [] [] t125324 = true := by
  decide +kernel
def t125323 : CertTree := (.conflictDup 2 4 4 6)
theorem t125323_ok : checkTreeNode 11 72 11 [1,0,6,8,10,4,0,3,2,7] [] [] t125323 = true := by
  decide +kernel
def t125322 : CertTree := (.advance 0 2 t161636)
theorem t125322_ok : checkTreeNode 11 72 11 [1,10,6,8,0,4,0,3,2,7] [] [] t125322 = true := by
  dsimp only [t125322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161636_ok]
  decide +kernel
def t125321 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t125321_ok : checkTreeNode 11 72 11 [1,0,6,8,0,4,0,3,2,7] [10] [] t125321 = true := by
  decide +kernel
def t125320 : CertTree := (.advance 4 6 t161635)
theorem t125320_ok : checkTreeNode 11 72 11 [1,0,6,9,7,4,0,3,2,8] [] [] t125320 = true := by
  dsimp only [t125320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161635_ok]
  decide +kernel
def t125319 : CertTree := (.branch false t161631 [(2,t161632),(4,t161633),(6,t161634)])
theorem t125319_ok : checkTreeNode 11 72 11 [1,6,0,9,0,4,0,3,2,8] [] [] t125319 = true := by
  dsimp only [t125319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161631_ok,t161632_ok,t161633_ok,t161634_ok]
  decide +kernel
def t125318 : CertTree := (.conflictDup 5 7 7 10)
theorem t125318_ok : checkTreeNode 11 72 11 [1,6,0,0,8,4,10,3,2,9] [] [] t125318 = true := by
  decide +kernel
def t125317 : CertTree := (.advance 8 10 t161630)
theorem t125317_ok : checkTreeNode 11 72 11 [1,6,0,10,8,4,0,3,2,9] [] [] t125317 = true := by
  dsimp only [t125317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161630_ok]
  decide +kernel
def t125316 : CertTree := (.advance 8 10 t161629)
theorem t125316_ok : checkTreeNode 11 72 11 [1,6,10,0,8,4,0,3,2,9] [] [] t125316 = true := by
  dsimp only [t125316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161629_ok]
  decide +kernel
def t125315 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t125315_ok : checkTreeNode 11 72 11 [1,6,0,0,8,4,0,3,2,9] [10] [] t125315 = true := by
  decide +kernel
def t125314 : CertTree := (.conflictDup 4 6 8 10)
theorem t125314_ok : checkTreeNode 11 72 11 [1,6,0,9,8,4,0,3,2,10] [] [] t125314 = true := by
  decide +kernel
def t125313 : CertTree := (.conflictDup 3 5 5 8)
theorem t125313_ok : checkTreeNode 11 72 11 [1,6,0,9,8,4,10,3,2,0] [] [] t125313 = true := by
  decide +kernel
def t125312 : CertTree := (.conflictDup 0 3 3 5)
theorem t125312_ok : checkTreeNode 11 72 11 [1,6,10,9,8,4,0,3,2,0] [] [] t125312 = true := by
  decide +kernel
def t125311 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t125311_ok : checkTreeNode 11 72 11 [1,6,0,9,8,4,0,3,2,0] [10] [] t125311 = true := by
  decide +kernel
def t125310 : CertTree := (.conflictDup 4 6 8 10)
theorem t125310_ok : checkTreeNode 11 72 11 [1,6,9,0,8,4,0,3,2,10] [] [] t125310 = true := by
  decide +kernel
def t125309 : CertTree := (.conflictDup 1 3 6 9)
theorem t125309_ok : checkTreeNode 11 72 11 [1,6,9,0,8,4,10,3,2,0] [] [] t125309 = true := by
  decide +kernel
def t125308 : CertTree := (.dual 7 [(1,p 0x54a52452904c939839ca)] [])
theorem t125308_ok : checkTreeNode 11 72 11 [1,6,9,10,8,4,0,3,2,0] [] [] t125308 = true := by
  decide +kernel
def t125307 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839478c41852082902),(2,p 0xa94a48a520a90730739468a41842082102),(2,p 0x54a52452903c73982908),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t125307_ok : checkTreeNode 11 72 11 [1,6,9,0,8,4,0,3,2,0] [10] [] t125307 = true := by
  decide +kernel
def t125306 : CertTree := (.conflictDup 5 7 7 10)
theorem t125306_ok : checkTreeNode 11 72 11 [1,6,0,8,0,4,10,3,2,9] [] [] t125306 = true := by
  decide +kernel
def t125305 : CertTree := (.conflictDup 4 6 7 10)
theorem t125305_ok : checkTreeNode 11 72 11 [1,6,0,8,10,4,0,3,2,9] [] [] t125305 = true := by
  decide +kernel
def t125304 : CertTree := (.dual 10002 [(1667,p 0x1324e61a3148),(3333,p 0x294a)] [])
theorem t125304_ok : checkTreeNode 11 72 11 [1,6,10,8,0,4,0,3,2,9] [] [] t125304 = true := by
  decide +kernel
def t125303 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t125303_ok : checkTreeNode 11 72 11 [1,6,0,8,0,4,0,3,2,9] [10] [] t125303 = true := by
  decide +kernel
def t125302 : CertTree := (.branch false t161626 [(2,t161627),(6,t161628)])
theorem t125302_ok : checkTreeNode 11 72 11 [1,6,0,8,9,4,0,3,2,10] [] [] t125302 = true := by
  dsimp only [t125302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161626_ok,t161627_ok,t161628_ok]
  decide +kernel
def t125301 : CertTree := (.conflictDup 4 6 6 8)
theorem t125301_ok : checkTreeNode 11 72 11 [1,6,0,8,9,4,10,3,2,0] [] [] t125301 = true := by
  decide +kernel
def t125300 : CertTree := (.conflictDup 0 3 3 5)
theorem t125300_ok : checkTreeNode 11 72 11 [1,6,10,8,9,4,0,3,2,0] [] [] t125300 = true := by
  decide +kernel
def t125299 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t125299_ok : checkTreeNode 11 72 11 [1,6,0,8,9,4,0,3,2,0] [10] [] t125299 = true := by
  decide +kernel
def t86421 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t86421_ok : checkTreeNode 11 72 10 [1,0,0,7,0,4,9,3,2,6] [] [] t86421 = true := by
  decide +kernel
def t86420 : CertTree := (.branch false t125350 [(1,t125351),(2,t125352),(6,t125353)])
theorem t86420_ok : checkTreeNode 11 72 10 [1,0,0,7,9,4,0,3,2,6] [] [] t86420 = true := by
  dsimp only [t86420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125350_ok,t125351_ok,t125352_ok,t125353_ok]
  decide +kernel
def t86419 : CertTree := (.branch false t125346 [(1,t125347),(4,t125348),(6,t125349)])
theorem t86419_ok : checkTreeNode 11 72 10 [1,0,9,7,0,4,0,3,2,6] [] [] t86419 = true := by
  dsimp only [t86419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125346_ok,t125347_ok,t125348_ok,t125349_ok]
  decide +kernel
def t86418 : CertTree := (.advance 0 2 t125345)
theorem t86418_ok : checkTreeNode 11 72 10 [1,9,0,7,0,4,0,3,2,6] [] [] t86418 = true := by
  dsimp only [t86418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125345_ok]
  decide +kernel
def t86417 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t86417_ok : checkTreeNode 11 72 10 [1,0,0,7,0,4,0,3,2,6] [9] [] t86417 = true := by
  decide +kernel
def t86416 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t86416_ok : checkTreeNode 11 72 10 [1,0,7,0,0,4,9,3,2,6] [] [] t86416 = true := by
  decide +kernel
def t86415 : CertTree := (.branch false t125341 [(1,t125342),(3,t125343),(6,t125344)])
theorem t86415_ok : checkTreeNode 11 72 10 [1,0,7,0,9,4,0,3,2,6] [] [] t86415 = true := by
  dsimp only [t86415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125341_ok,t125342_ok,t125343_ok,t125344_ok]
  decide +kernel
def t86414 : CertTree := (.branch false t125337 [(1,t125338),(4,t125339),(6,t125340)])
theorem t86414_ok : checkTreeNode 11 72 10 [1,0,7,9,0,4,0,3,2,6] [] [] t86414 = true := by
  dsimp only [t86414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125337_ok,t125338_ok,t125339_ok,t125340_ok]
  decide +kernel
def t86413 : CertTree := (.dual 5 [(1,p 0x4c83986922106),(3,p 0x162108)] [])
theorem t86413_ok : checkTreeNode 11 72 10 [1,9,7,0,0,4,0,3,2,6] [] [] t86413 = true := by
  decide +kernel
def t86412 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t86412_ok : checkTreeNode 11 72 10 [1,0,7,0,0,4,0,3,2,6] [9] [] t86412 = true := by
  decide +kernel
def t86411 : CertTree := (.branch false t125333 [(1,t125334),(4,t125335),(6,t125336)])
theorem t86411_ok : checkTreeNode 11 72 10 [1,0,8,6,0,4,0,3,2,7] [] [] t86411 = true := by
  dsimp only [t86411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125333_ok,t125334_ok,t125335_ok,t125336_ok]
  decide +kernel
def t86410 : CertTree := (.branch false t125329 [(2,t125330),(4,t125331),(6,t125332)])
theorem t86410_ok : checkTreeNode 11 72 10 [1,7,0,6,0,4,0,3,2,9] [] [] t86410 = true := by
  dsimp only [t86410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125329_ok,t125330_ok,t125331_ok,t125332_ok]
  decide +kernel
def t86409 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t86409_ok : checkTreeNode 11 72 10 [1,7,0,6,0,4,9,3,2,0] [] [] t86409 = true := by
  decide +kernel
def t86408 : CertTree := (.branch false t125325 [(2,t125326),(6,t125327),(9,t125328)])
theorem t86408_ok : checkTreeNode 11 72 10 [1,7,0,6,9,4,0,3,2,0] [] [] t86408 = true := by
  dsimp only [t86408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125325_ok,t125326_ok,t125327_ok,t125328_ok]
  decide +kernel
def t86407 : CertTree := (.dual 6 [(1,p 0x2a529229482649cc3462902946)] [])
theorem t86407_ok : checkTreeNode 11 72 10 [1,7,9,6,0,4,0,3,2,0] [] [] t86407 = true := by
  decide +kernel
def t86406 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t86406_ok : checkTreeNode 11 72 10 [1,7,0,6,0,4,0,3,2,0] [9] [] t86406 = true := by
  decide +kernel
def t86405 : CertTree := (.branch false t125321 [(1,t125322),(4,t125323),(6,t125324)])
theorem t86405_ok : checkTreeNode 11 72 10 [1,0,6,8,0,4,0,3,2,7] [] [] t86405 = true := by
  dsimp only [t86405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125321_ok,t125322_ok,t125323_ok,t125324_ok]
  decide +kernel
def t86404 : CertTree := (.conflictDup 5 7 7 10)
theorem t86404_ok : checkTreeNode 11 72 10 [1,0,6,0,7,4,9,3,2,8] [] [] t86404 = true := by
  decide +kernel
def t86403 : CertTree := (.advance 8 10 t125320)
theorem t86403_ok : checkTreeNode 11 72 10 [1,0,6,9,7,4,0,3,2,8] [] [] t86403 = true := by
  dsimp only [t86403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125320_ok]
  decide +kernel
def t86402 : CertTree := (.conflictDup 0 2 8 10)
theorem t86402_ok : checkTreeNode 11 72 10 [1,9,6,0,7,4,0,3,2,8] [] [] t86402 = true := by
  decide +kernel
def t86401 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t86401_ok : checkTreeNode 11 72 10 [1,0,6,0,7,4,0,3,2,8] [9] [] t86401 = true := by
  decide +kernel
def t86400 : CertTree := (.conflictDup 5 7 7 10)
theorem t86400_ok : checkTreeNode 11 72 10 [1,6,0,0,0,4,9,3,2,8] [] [] t86400 = true := by
  decide +kernel
def t86399 : CertTree := (.conflictDup 4 6 7 10)
theorem t86399_ok : checkTreeNode 11 72 10 [1,6,0,0,9,4,0,3,2,8] [] [] t86399 = true := by
  decide +kernel
def t86398 : CertTree := (.advance 8 10 t125319)
theorem t86398_ok : checkTreeNode 11 72 10 [1,6,0,9,0,4,0,3,2,8] [] [] t86398 = true := by
  dsimp only [t86398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125319_ok]
  decide +kernel
def t86397 : CertTree := (.dual 5 [(1,p 0x4c83986922106),(3,p 0x162108)] [])
theorem t86397_ok : checkTreeNode 11 72 10 [1,6,9,0,0,4,0,3,2,8] [] [] t86397 = true := by
  decide +kernel
def t86396 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t86396_ok : checkTreeNode 11 72 10 [1,6,0,0,0,4,0,3,2,8] [9] [] t86396 = true := by
  decide +kernel
def t86395 : CertTree := (.branch false t125315 [(2,t125316),(3,t125317),(6,t125318)])
theorem t86395_ok : checkTreeNode 11 72 10 [1,6,0,0,8,4,0,3,2,9] [] [] t86395 = true := by
  dsimp only [t86395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125315_ok,t125316_ok,t125317_ok,t125318_ok]
  decide +kernel
def t86394 : CertTree := (.conflictDup 4 6 6 8)
theorem t86394_ok : checkTreeNode 11 72 10 [1,6,0,0,8,4,9,3,2,0] [] [] t86394 = true := by
  decide +kernel
def t86393 : CertTree := (.branch false t125311 [(2,t125312),(6,t125313),(9,t125314)])
theorem t86393_ok : checkTreeNode 11 72 10 [1,6,0,9,8,4,0,3,2,0] [] [] t86393 = true := by
  dsimp only [t86393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125311_ok,t125312_ok,t125313_ok,t125314_ok]
  decide +kernel
def t86392 : CertTree := (.branch false t125307 [(3,t125308),(6,t125309),(9,t125310)])
theorem t86392_ok : checkTreeNode 11 72 10 [1,6,9,0,8,4,0,3,2,0] [] [] t86392 = true := by
  dsimp only [t86392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125307_ok,t125308_ok,t125309_ok,t125310_ok]
  decide +kernel
def t86391 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t86391_ok : checkTreeNode 11 72 10 [1,6,0,0,8,4,0,3,2,0] [9] [] t86391 = true := by
  decide +kernel
def t86390 : CertTree := (.branch false t125303 [(2,t125304),(4,t125305),(6,t125306)])
theorem t86390_ok : checkTreeNode 11 72 10 [1,6,0,8,0,4,0,3,2,9] [] [] t86390 = true := by
  dsimp only [t86390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125303_ok,t125304_ok,t125305_ok,t125306_ok]
  decide +kernel
def t86389 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t86389_ok : checkTreeNode 11 72 10 [1,6,0,8,0,4,9,3,2,0] [] [] t86389 = true := by
  decide +kernel
def t86388 : CertTree := (.branch false t125299 [(2,t125300),(6,t125301),(9,t125302)])
theorem t86388_ok : checkTreeNode 11 72 10 [1,6,0,8,9,4,0,3,2,0] [] [] t86388 = true := by
  dsimp only [t86388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125299_ok,t125300_ok,t125301_ok,t125302_ok]
  decide +kernel
def t86387 : CertTree := (.dual 6 [(1,p 0x2a529229482649cc3462902946)] [])
theorem t86387_ok : checkTreeNode 11 72 10 [1,6,9,8,0,4,0,3,2,0] [] [] t86387 = true := by
  decide +kernel
def t86386 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t86386_ok : checkTreeNode 11 72 10 [1,6,0,8,0,4,0,3,2,0] [9] [] t86386 = true := by
  decide +kernel
def t51921 : CertTree := (.branch false t86417 [(1,t86418),(2,t86419),(4,t86420),(6,t86421)])
theorem t51921_ok : checkTreeNode 11 72 9 [1,0,0,7,0,4,0,3,2,6] [] [] t51921 = true := by
  dsimp only [t51921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86417_ok,t86418_ok,t86419_ok,t86420_ok,t86421_ok]
  decide +kernel
def t51920 : CertTree := (.branch false t86412 [(1,t86413),(3,t86414),(4,t86415),(6,t86416)])
theorem t51920_ok : checkTreeNode 11 72 9 [1,0,7,0,0,4,0,3,2,6] [] [] t51920 = true := by
  dsimp only [t51920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86412_ok,t86413_ok,t86414_ok,t86415_ok,t86416_ok]
  decide +kernel
def t51919 : CertTree := (.conflictDup 4 6 8 10)
theorem t51919_ok : checkTreeNode 11 72 9 [1,0,7,0,6,4,0,3,2,8] [] [] t51919 = true := by
  decide +kernel
def t51918 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f1883162882),(2,p 0x2a5292294814a38d1483122082),(2,p 0x54a524529014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t51918_ok : checkTreeNode 11 72 9 [1,0,7,0,6,4,8,3,2,0] [] [] t51918 = true := by
  decide +kernel
def t51917 : CertTree := (.dual 10003 [(1429,p 0x2a529229482649cc1ce5122082),(714,p 0x2a529229480a1082)] [])
theorem t51917_ok : checkTreeNode 11 72 9 [1,0,7,8,6,4,0,3,2,0] [] [] t51917 = true := by
  decide +kernel
def t51916 : CertTree := (.dual 8 [(1,p 0xa94a48a520992730839468c41842082102),(5,p 0x5294)] [])
theorem t51916_ok : checkTreeNode 11 72 9 [1,8,7,0,6,4,0,3,2,0] [] [] t51916 = true := by
  decide +kernel
def t51915 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t51915_ok : checkTreeNode 11 72 9 [1,0,7,0,6,4,0,3,2,0] [8] [] t51915 = true := by
  decide +kernel
def t51914 : CertTree := (.conflictDup 5 7 7 10)
theorem t51914_ok : checkTreeNode 11 72 9 [1,0,0,6,0,4,8,3,2,7] [] [] t51914 = true := by
  decide +kernel
def t51913 : CertTree := (.conflictDup 4 6 7 10)
theorem t51913_ok : checkTreeNode 11 72 9 [1,0,0,6,8,4,0,3,2,7] [] [] t51913 = true := by
  decide +kernel
def t51912 : CertTree := (.advance 8 10 t86411)
theorem t51912_ok : checkTreeNode 11 72 9 [1,0,8,6,0,4,0,3,2,7] [] [] t51912 = true := by
  dsimp only [t51912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86411_ok]
  decide +kernel
def t51911 : CertTree := (.conflictDup 0 2 8 10)
theorem t51911_ok : checkTreeNode 11 72 9 [1,8,0,6,0,4,0,3,2,7] [] [] t51911 = true := by
  decide +kernel
def t51910 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t51910_ok : checkTreeNode 11 72 9 [1,0,0,6,0,4,0,3,2,7] [8] [] t51910 = true := by
  decide +kernel
def t51909 : CertTree := (.branch false t86406 [(2,t86407),(4,t86408),(6,t86409),(9,t86410)])
theorem t51909_ok : checkTreeNode 11 72 9 [1,7,0,6,0,4,0,3,2,0] [] [] t51909 = true := by
  dsimp only [t51909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86406_ok,t86407_ok,t86408_ok,t86409_ok,t86410_ok]
  decide +kernel
def t51908 : CertTree := (.conflictDup 5 7 7 10)
theorem t51908_ok : checkTreeNode 11 72 9 [1,0,6,0,0,4,8,3,2,7] [] [] t51908 = true := by
  decide +kernel
def t51907 : CertTree := (.conflictDup 4 6 7 10)
theorem t51907_ok : checkTreeNode 11 72 9 [1,0,6,0,8,4,0,3,2,7] [] [] t51907 = true := by
  decide +kernel
def t51906 : CertTree := (.advance 8 10 t86405)
theorem t51906_ok : checkTreeNode 11 72 9 [1,0,6,8,0,4,0,3,2,7] [] [] t51906 = true := by
  dsimp only [t51906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86405_ok]
  decide +kernel
def t51905 : CertTree := (.conflictDup 0 2 8 10)
theorem t51905_ok : checkTreeNode 11 72 9 [1,8,6,0,0,4,0,3,2,7] [] [] t51905 = true := by
  decide +kernel
def t51904 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t51904_ok : checkTreeNode 11 72 9 [1,0,6,0,0,4,0,3,2,7] [8] [] t51904 = true := by
  decide +kernel
def t51903 : CertTree := (.branch false t86401 [(1,t86402),(3,t86403),(6,t86404)])
theorem t51903_ok : checkTreeNode 11 72 9 [1,0,6,0,7,4,0,3,2,8] [] [] t51903 = true := by
  dsimp only [t51903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86401_ok,t86402_ok,t86403_ok,t86404_ok]
  decide +kernel
def t51902 : CertTree := (.conflictDup 4 6 6 8)
theorem t51902_ok : checkTreeNode 11 72 9 [1,0,6,0,7,4,8,3,2,0] [] [] t51902 = true := by
  decide +kernel
def t51901 : CertTree := (.dual 10003 [(1429,p 0x2a529229482649cc1ce5122082),(714,p 0x2a529229480a1082)] [])
theorem t51901_ok : checkTreeNode 11 72 9 [1,0,6,8,7,4,0,3,2,0] [] [] t51901 = true := by
  decide +kernel
def t51900 : CertTree := (.dual 10000 [(769,p 0xa94a48a520a92730939468c41852082902),(2308,p 0x15294914a40739c2108)] [])
theorem t51900_ok : checkTreeNode 11 72 9 [1,8,6,0,7,4,0,3,2,0] [] [] t51900 = true := by
  decide +kernel
def t51899 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t51899_ok : checkTreeNode 11 72 9 [1,0,6,0,7,4,0,3,2,0] [8] [] t51899 = true := by
  decide +kernel
def t51898 : CertTree := (.branch false t86396 [(2,t86397),(3,t86398),(4,t86399),(6,t86400)])
theorem t51898_ok : checkTreeNode 11 72 9 [1,6,0,0,0,4,0,3,2,8] [] [] t51898 = true := by
  dsimp only [t51898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86396_ok,t86397_ok,t86398_ok,t86399_ok,t86400_ok]
  decide +kernel
def t51897 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f34518828c2),(2,p 0xa94a48a520528e3cd2c418820c2),(2,p 0x54a524529034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t51897_ok : checkTreeNode 11 72 9 [1,6,0,0,0,4,8,3,2,0] [] [] t51897 = true := by
  decide +kernel
def t51896 : CertTree := (.branch false t86391 [(2,t86392),(3,t86393),(6,t86394),(9,t86395)])
theorem t51896_ok : checkTreeNode 11 72 9 [1,6,0,0,8,4,0,3,2,0] [] [] t51896 = true := by
  dsimp only [t51896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86391_ok,t86392_ok,t86393_ok,t86394_ok,t86395_ok]
  decide +kernel
def t51895 : CertTree := (.branch false t86386 [(2,t86387),(4,t86388),(6,t86389),(9,t86390)])
theorem t51895_ok : checkTreeNode 11 72 9 [1,6,0,8,0,4,0,3,2,0] [] [] t51895 = true := by
  dsimp only [t51895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86386_ok,t86387_ok,t86388_ok,t86389_ok,t86390_ok]
  decide +kernel
def t51894 : CertTree := (.dual 9999 [(1333,p 0x15294914a41324e61a68841842082102),(2000,p 0x54a52452901ce71a2108)] [])
theorem t51894_ok : checkTreeNode 11 72 9 [1,6,8,0,0,4,0,3,2,0] [] [] t51894 = true := by
  decide +kernel
def t51893 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f34518828c2),(2,p 0x2a529229482a41cc3cd2c418820c2),(2,p 0x2a529229481e39cc34b1c318818c2),(1,p 0x2a52921ce7162108),(9,p 0x5294)] [])
theorem t51893_ok : checkTreeNode 11 72 9 [1,6,0,0,0,4,0,3,2,0] [8] [] t51893 = true := by
  decide +kernel
def t26672 : CertTree := (.conflictDup 5 7 7 10)
theorem t26672_ok : checkTreeNode 11 72 8 [1,0,0,0,0,4,7,3,2,6] [] [] t26672 = true := by
  decide +kernel
def t26671 : CertTree := (.conflictDup 4 6 7 10)
theorem t26671_ok : checkTreeNode 11 72 8 [1,0,0,0,7,4,0,3,2,6] [] [] t26671 = true := by
  decide +kernel
def t26670 : CertTree := (.advance 8 10 t51921)
theorem t26670_ok : checkTreeNode 11 72 8 [1,0,0,7,0,4,0,3,2,6] [] [] t26670 = true := by
  dsimp only [t26670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51921_ok]
  decide +kernel
def t26669 : CertTree := (.advance 8 10 t51920)
theorem t26669_ok : checkTreeNode 11 72 8 [1,0,7,0,0,4,0,3,2,6] [] [] t26669 = true := by
  dsimp only [t26669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51920_ok]
  decide +kernel
def t26668 : CertTree := (.conflictDup 0 2 8 10)
theorem t26668_ok : checkTreeNode 11 72 8 [1,7,0,0,0,4,0,3,2,6] [] [] t26668 = true := by
  decide +kernel
def t26667 : CertTree := (.dual 30 [(1,p 0x54a39889e6962882),(2,p 0x54839879a5922082),(2,p 0x3c739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t26667_ok : checkTreeNode 11 72 8 [1,0,0,0,0,4,0,3,2,6] [7] [] t26667 = true := by
  decide +kernel
def t26666 : CertTree := (.dual 10000 [(909,p 0x2a51cc24e51a6922082),(2273,p 0x1238a1082),(454,p 0x1218c6)] [])
theorem t26666_ok : checkTreeNode 11 72 8 [1,0,0,0,6,4,0,3,2,7] [] [] t26666 = true := by
  decide +kernel
def t26665 : CertTree := (.conflictDup 4 6 6 8)
theorem t26665_ok : checkTreeNode 11 72 8 [1,0,0,0,6,4,7,3,2,0] [] [] t26665 = true := by
  decide +kernel
def t26664 : CertTree := (.dual 20 [(1,p 0x15294914a41528e612728939069a3082),(3,p 0x15294914a40839c48a1082),(2,p 0xa94a48a52038a1082)] [])
theorem t26664_ok : checkTreeNode 11 72 8 [1,0,0,7,6,4,0,3,2,0] [] [] t26664 = true := by
  decide +kernel
def t26663 : CertTree := (.branch false t51915 [(1,t51916),(3,t51917),(6,t51918),(9,t51919)])
theorem t26663_ok : checkTreeNode 11 72 8 [1,0,7,0,6,4,0,3,2,0] [] [] t26663 = true := by
  dsimp only [t26663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51915_ok,t51916_ok,t51917_ok,t51918_ok,t51919_ok]
  decide +kernel
def t26662 : CertTree := (.dual 5000 [(294,p 0x15294914a41524e612728d34418820c2),(294,p 0x15294914a41324e60e728d24318818c2),(1471,p 0x1529491218c6)] [])
theorem t26662_ok : checkTreeNode 11 72 8 [1,7,0,0,6,4,0,3,2,0] [] [] t26662 = true := by
  decide +kernel
def t26661 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc20e51e6962882),(2,p 0x2a529229482a41cc1ce51a5922082),(2,p 0x15294914a40f1ce61638e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t26661_ok : checkTreeNode 11 72 8 [1,0,0,0,6,4,0,3,2,0] [7] [] t26661 = true := by
  decide +kernel
def t26660 : CertTree := (.branch false t51910 [(1,t51911),(2,t51912),(4,t51913),(6,t51914)])
theorem t26660_ok : checkTreeNode 11 72 8 [1,0,0,6,0,4,0,3,2,7] [] [] t26660 = true := by
  dsimp only [t26660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51910_ok,t51911_ok,t51912_ok,t51913_ok,t51914_ok]
  decide +kernel
def t26659 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c4472906962882),(2,p 0xa94a48a520528e3c62905922082),(2,p 0x54a524529034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t26659_ok : checkTreeNode 11 72 8 [1,0,0,6,0,4,7,3,2,0] [] [] t26659 = true := by
  decide +kernel
def t26658 : CertTree := (.dual 20 [(1,p 0x15294914a41528e612728939069a3082),(3,p 0x15294914a40839c48a1082),(2,p 0xa94a48a52038a1082)] [])
theorem t26658_ok : checkTreeNode 11 72 8 [1,0,0,6,7,4,0,3,2,0] [] [] t26658 = true := by
  decide +kernel
def t26657 : CertTree := (.dual 6 [(1,p 0x15294914a41324e61a314818a3122082)] [])
theorem t26657_ok : checkTreeNode 11 72 8 [1,0,7,6,0,4,0,3,2,0] [] [] t26657 = true := by
  decide +kernel
def t26656 : CertTree := (.advance 0 2 t51909)
theorem t26656_ok : checkTreeNode 11 72 8 [1,7,0,6,0,4,0,3,2,0] [] [] t26656 = true := by
  dsimp only [t26656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51909_ok]
  decide +kernel
def t26655 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc4472906962882),(2,p 0x2a529229482a41cc3c62905922082),(2,p 0x2a529229481e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t26655_ok : checkTreeNode 11 72 8 [1,0,0,6,0,4,0,3,2,0] [7] [] t26655 = true := by
  decide +kernel
def t26654 : CertTree := (.branch false t51904 [(1,t51905),(3,t51906),(4,t51907),(6,t51908)])
theorem t26654_ok : checkTreeNode 11 72 8 [1,0,6,0,0,4,0,3,2,7] [] [] t26654 = true := by
  dsimp only [t26654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51904_ok,t51905_ok,t51906_ok,t51907_ok,t51908_ok]
  decide +kernel
def t26653 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t26653_ok : checkTreeNode 11 72 8 [1,0,6,0,0,4,7,3,2,0] [] [] t26653 = true := by
  decide +kernel
def t26652 : CertTree := (.branch false t51899 [(1,t51900),(3,t51901),(6,t51902),(9,t51903)])
theorem t26652_ok : checkTreeNode 11 72 8 [1,0,6,0,7,4,0,3,2,0] [] [] t26652 = true := by
  dsimp only [t26652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51899_ok,t51900_ok,t51901_ok,t51902_ok,t51903_ok]
  decide +kernel
def t26651 : CertTree := (.dual 6 [(1,p 0x15294914a41324e61a314818a3122082)] [])
theorem t26651_ok : checkTreeNode 11 72 8 [1,0,6,7,0,4,0,3,2,0] [] [] t26651 = true := by
  decide +kernel
def t26650 : CertTree := (.dual 10002 [(556,p 0x15294914a41324e62268c41842082102),(1388,p 0x54a52452904473986922106),(1389,p 0x15294914a40739c6922106)] [])
theorem t26650_ok : checkTreeNode 11 72 8 [1,7,6,0,0,4,0,3,2,0] [] [] t26650 = true := by
  decide +kernel
def t26649 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f1883162882),(2,p 0x2a529229482a41cc3cd1483122082),(2,p 0xa94a48a52078e730d14840e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t26649_ok : checkTreeNode 11 72 8 [1,0,6,0,0,4,0,3,2,0] [7] [] t26649 = true := by
  decide +kernel
def t26648 : CertTree := (.branch false t51893 [(2,t51894),(3,t51895),(4,t51896),(6,t51897),(9,t51898)])
theorem t26648_ok : checkTreeNode 11 72 8 [1,6,0,0,0,4,0,3,2,0] [] [] t26648 = true := by
  dsimp only [t26648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51893_ok,t51894_ok,t51895_ok,t51896_ok,t51897_ok,t51898_ok]
  decide +kernel
def t11013 : CertTree := (.branch false t26667 [(1,t26668),(2,t26669),(3,t26670),(4,t26671),(6,t26672)])
theorem t11013_ok : checkTreeNode 11 72 7 [1,0,0,0,0,4,0,3,2,6] [] [] t11013 = true := by
  dsimp only [t11013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26667_ok,t26668_ok,t26669_ok,t26670_ok,t26671_ok,t26672_ok]
  decide +kernel
def t11012 : CertTree := (.dual 30 [(1,p 0x2a5292294814a38a51889e6962882),(2,p 0x15294914a40a51c79a5922082),(2,p 0xa94a48a52069638e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t11012_ok : checkTreeNode 11 72 7 [1,0,0,0,0,4,6,3,2,0] [] [] t11012 = true := by
  decide +kernel
def t11011 : CertTree := (.branch false t26661 [(1,t26662),(2,t26663),(3,t26664),(6,t26665),(9,t26666)])
theorem t11011_ok : checkTreeNode 11 72 7 [1,0,0,0,6,4,0,3,2,0] [] [] t11011 = true := by
  dsimp only [t11011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26661_ok,t26662_ok,t26663_ok,t26664_ok,t26665_ok,t26666_ok]
  decide +kernel
def t11010 : CertTree := (.branch false t26655 [(1,t26656),(2,t26657),(4,t26658),(6,t26659),(9,t26660)])
theorem t11010_ok : checkTreeNode 11 72 7 [1,0,0,6,0,4,0,3,2,0] [] [] t11010 = true := by
  dsimp only [t11010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26655_ok,t26656_ok,t26657_ok,t26658_ok,t26659_ok,t26660_ok]
  decide +kernel
def t11009 : CertTree := (.branch false t26649 [(1,t26650),(3,t26651),(4,t26652),(6,t26653),(9,t26654)])
theorem t11009_ok : checkTreeNode 11 72 7 [1,0,6,0,0,4,0,3,2,0] [] [] t11009 = true := by
  dsimp only [t11009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26649_ok,t26650_ok,t26651_ok,t26652_ok,t26653_ok,t26654_ok]
  decide +kernel
def t11008 : CertTree := (.advance 0 2 t26648)
theorem t11008_ok : checkTreeNode 11 72 7 [1,6,0,0,0,4,0,3,2,0] [] [] t11008 = true := by
  dsimp only [t11008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26648_ok]
  decide +kernel
def t11007 : CertTree := (.dual 30 [(1,p 0x54a524529054a39889e6962882),(2,p 0x54a524529054839879a5922082),(2,p 0x54a52452903c739869638e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t11007_ok : checkTreeNode 11 72 7 [1,0,0,0,0,4,0,3,2,0] [6] [] t11007 = true := by
  decide +kernel
def t3522 : CertTree := (.branch false t11007 [(1,t11008),(2,t11009),(3,t11010),(4,t11011),(6,t11012),(9,t11013)])
theorem t3522_ok : checkTreeNode 11 72 6 [1,0,0,0,0,4,0,3,2,0] [] [] t3522 = true := by
  dsimp only [t3522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11007_ok,t11008_ok,t11009_ok,t11010_ok,t11011_ok,t11012_ok,t11013_ok]
  decide +kernel
def t780 : CertTree := (.dual 10001 [(833,p 0x54a524529029472279a5922082),(834,p 0x54a524529029472279658e1882),(833,p 0x2a529234b10840a1082),(1667,p 0x5294)] [])
theorem t780_ok : checkTreeNode 11 72 5 [1,0,0,0,0,0,4,3,2,0] [] [] t780 = true := by
  decide +kernel
def t779 : CertTree := (.advance 7 9 t3522)
theorem t779_ok : checkTreeNode 11 72 5 [1,0,0,0,0,4,0,3,2,0] [] [] t779 = true := by
  dsimp only [t779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3522_ok]
  decide +kernel
end Pure11L72
