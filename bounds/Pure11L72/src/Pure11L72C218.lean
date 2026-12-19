import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227840 : CertTree := (.conflictDup 1 5 7 9)
theorem t227840_ok : checkTreeNode 11 72 16 [7,1,4,15,3,10,6,14,9,2] [] [] t227840 = true := by
  decide +kernel
def t227839 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t227839_ok : checkTreeNode 11 72 16 [7,1,4,0,3,10,6,14,9,2] [15] [] t227839 = true := by
  decide +kernel
def t224597 : CertTree := (.conflictDup 2 5 7 10)
theorem t224597_ok : checkTreeNode 11 72 15 [5,1,14,4,3,9,13,11,8,2] [] [] t224597 = true := by
  decide +kernel
def t224596 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224596_ok : checkTreeNode 11 72 15 [5,1,0,4,3,9,13,11,8,2] [14] [] t224596 = true := by
  decide +kernel
def t224595 : CertTree := (.conflictDup 2 5 7 9)
theorem t224595_ok : checkTreeNode 11 72 15 [5,1,14,4,3,9,8,10,11,2] [] [] t224595 = true := by
  decide +kernel
def t224594 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224594_ok : checkTreeNode 11 72 15 [5,1,0,4,3,9,8,10,11,2] [14] [] t224594 = true := by
  decide +kernel
def t224593 : CertTree := (.branch false t227839 [(3,t227840)])
theorem t224593_ok : checkTreeNode 11 72 15 [7,1,4,0,3,10,6,14,9,2] [] [] t224593 = true := by
  dsimp only [t224593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227839_ok,t227840_ok]
  decide +kernel
def t224592 : CertTree := (.conflictDup 1 4 4 7)
theorem t224592_ok : checkTreeNode 11 72 15 [7,1,4,14,3,10,6,0,9,2] [] [] t224592 = true := by
  decide +kernel
def t224591 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t224591_ok : checkTreeNode 11 72 15 [7,1,4,0,3,10,6,0,9,2] [14] [] t224591 = true := by
  decide +kernel
def t224590 : CertTree := (.conflictDup 2 4 7 9)
theorem t224590_ok : checkTreeNode 11 72 15 [6,1,4,14,3,13,9,8,10,2] [] [] t224590 = true := by
  decide +kernel
def t224589 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t224589_ok : checkTreeNode 11 72 15 [6,1,4,0,3,13,9,8,10,2] [14] [] t224589 = true := by
  decide +kernel
def t217189 : CertTree := (.conflictDup 0 3 7 10)
theorem t217189_ok : checkTreeNode 11 72 14 [5,1,13,4,3,11,12,9,8,2] [] [] t217189 = true := by
  decide +kernel
def t217188 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t217188_ok : checkTreeNode 11 72 14 [5,1,0,4,3,11,12,9,8,2] [13] [] t217188 = true := by
  decide +kernel
def t217187 : CertTree := (.branch false t224596 [(2,t224597)])
theorem t217187_ok : checkTreeNode 11 72 14 [5,1,0,4,3,9,13,11,8,2] [] [] t217187 = true := by
  dsimp only [t217187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224596_ok,t224597_ok]
  decide +kernel
def t217186 : CertTree := (.conflictDup 1 5 7 10)
theorem t217186_ok : checkTreeNode 11 72 14 [5,1,13,4,3,9,0,11,8,2] [] [] t217186 = true := by
  decide +kernel
def t217185 : CertTree := (.dual 4 [(1,p 0xf1ce61220c4)] [])
theorem t217185_ok : checkTreeNode 11 72 14 [5,1,0,4,3,9,0,11,8,2] [13] [] t217185 = true := by
  decide +kernel
def t217184 : CertTree := (.branch false t224594 [(2,t224595)])
theorem t217184_ok : checkTreeNode 11 72 14 [5,1,0,4,3,9,8,10,11,2] [] [] t217184 = true := by
  dsimp only [t217184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224594_ok,t224595_ok]
  decide +kernel
def t217183 : CertTree := (.conflictDup 5 7 7 10)
theorem t217183_ok : checkTreeNode 11 72 14 [5,1,0,4,3,8,13,9,10,2] [] [] t217183 = true := by
  decide +kernel
def t217182 : CertTree := (.conflictDup 1 5 7 10)
theorem t217182_ok : checkTreeNode 11 72 14 [5,1,13,4,3,8,0,9,10,2] [] [] t217182 = true := by
  decide +kernel
def t217181 : CertTree := (.dual 4 [(1,p 0xf1ce61220c4)] [])
theorem t217181_ok : checkTreeNode 11 72 14 [5,1,0,4,3,8,0,9,10,2] [13] [] t217181 = true := by
  decide +kernel
def t217180 : CertTree := (.conflictDup 4 6 6 8)
theorem t217180_ok : checkTreeNode 11 72 14 [7,1,4,0,3,13,10,6,9,2] [] [] t217180 = true := by
  decide +kernel
def t217179 : CertTree := (.conflictDup 2 4 7 10)
theorem t217179_ok : checkTreeNode 11 72 14 [7,1,4,13,3,0,10,6,9,2] [] [] t217179 = true := by
  decide +kernel
def t217178 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t217178_ok : checkTreeNode 11 72 14 [7,1,4,0,3,0,10,6,9,2] [13] [] t217178 = true := by
  decide +kernel
def t217177 : CertTree := (.conflictDup 5 7 7 9)
theorem t217177_ok : checkTreeNode 11 72 14 [7,1,4,0,3,13,6,10,9,2] [] [] t217177 = true := by
  decide +kernel
def t217176 : CertTree := (.conflictDup 1 5 7 10)
theorem t217176_ok : checkTreeNode 11 72 14 [7,1,4,13,3,0,6,10,9,2] [] [] t217176 = true := by
  decide +kernel
def t217175 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t217175_ok : checkTreeNode 11 72 14 [7,1,4,0,3,0,6,10,9,2] [13] [] t217175 = true := by
  decide +kernel
def t217174 : CertTree := (.branch false t224591 [(3,t224592),(7,t224593)])
theorem t217174_ok : checkTreeNode 11 72 14 [7,1,4,0,3,10,6,0,9,2] [] [] t217174 = true := by
  dsimp only [t217174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224591_ok,t224592_ok,t224593_ok]
  decide +kernel
def t217173 : CertTree := (.branch false t224589 [(3,t224590)])
theorem t217173_ok : checkTreeNode 11 72 14 [6,1,4,0,3,13,9,8,10,2] [] [] t217173 = true := by
  dsimp only [t217173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224589_ok,t224590_ok]
  decide +kernel
def t217172 : CertTree := (.conflictDup 2 5 7 10)
theorem t217172_ok : checkTreeNode 11 72 14 [6,1,4,13,3,0,9,8,10,2] [] [] t217172 = true := by
  decide +kernel
def t217171 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t217171_ok : checkTreeNode 11 72 14 [6,1,4,0,3,0,9,8,10,2] [13] [] t217171 = true := by
  decide +kernel
def t217170 : CertTree := (.conflictDup 5 7 7 10)
theorem t217170_ok : checkTreeNode 11 72 14 [6,1,4,0,3,13,8,9,10,2] [] [] t217170 = true := by
  decide +kernel
def t217169 : CertTree := (.conflictDup 1 5 7 10)
theorem t217169_ok : checkTreeNode 11 72 14 [6,1,4,13,3,0,8,9,10,2] [] [] t217169 = true := by
  decide +kernel
def t217168 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t217168_ok : checkTreeNode 11 72 14 [6,1,4,0,3,0,8,9,10,2] [13] [] t217168 = true := by
  decide +kernel
def t202210 : CertTree := (.conflictDup 3 6 7 10)
theorem t202210_ok : checkTreeNode 11 72 13 [5,1,0,4,3,12,11,9,8,2] [] [] t202210 = true := by
  decide +kernel
def t202209 : CertTree := (.conflictDup 2 5 7 10)
theorem t202209_ok : checkTreeNode 11 72 13 [5,1,12,4,3,0,11,9,8,2] [] [] t202209 = true := by
  decide +kernel
def t202208 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t202208_ok : checkTreeNode 11 72 13 [5,1,0,4,3,0,11,9,8,2] [12] [] t202208 = true := by
  decide +kernel
def t202207 : CertTree := (.branch false t217188 [(2,t217189)])
theorem t202207_ok : checkTreeNode 11 72 13 [5,1,0,4,3,11,12,9,8,2] [] [] t202207 = true := by
  dsimp only [t202207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217188_ok,t217189_ok]
  decide +kernel
def t202206 : CertTree := (.conflictDup 2 5 7 10)
theorem t202206_ok : checkTreeNode 11 72 13 [5,1,12,4,3,11,0,9,8,2] [] [] t202206 = true := by
  decide +kernel
def t202205 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t202205_ok : checkTreeNode 11 72 13 [5,1,0,4,3,11,0,9,8,2] [12] [] t202205 = true := by
  decide +kernel
def t202204 : CertTree := (.conflictDup 5 7 7 10)
theorem t202204_ok : checkTreeNode 11 72 13 [5,1,0,4,3,12,9,11,8,2] [] [] t202204 = true := by
  decide +kernel
def t202203 : CertTree := (.conflictDup 2 5 7 9)
theorem t202203_ok : checkTreeNode 11 72 13 [5,1,12,4,3,0,9,11,8,2] [] [] t202203 = true := by
  decide +kernel
def t202202 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t202202_ok : checkTreeNode 11 72 13 [5,1,0,4,3,0,9,11,8,2] [12] [] t202202 = true := by
  decide +kernel
def t202201 : CertTree := (.conflictDup 5 7 7 9)
theorem t202201_ok : checkTreeNode 11 72 13 [5,1,0,4,3,11,9,12,8,2] [] [] t202201 = true := by
  decide +kernel
def t202200 : CertTree := (.conflictDup 1 5 5 7)
theorem t202200_ok : checkTreeNode 11 72 13 [5,1,12,4,3,11,9,0,8,2] [] [] t202200 = true := by
  decide +kernel
def t202199 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t202199_ok : checkTreeNode 11 72 13 [5,1,0,4,3,11,9,0,8,2] [12] [] t202199 = true := by
  decide +kernel
def t202198 : CertTree := (.branch false t217185 [(2,t217186),(6,t217187)])
theorem t202198_ok : checkTreeNode 11 72 13 [5,1,0,4,3,9,0,11,8,2] [] [] t202198 = true := by
  dsimp only [t202198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217185_ok,t217186_ok,t217187_ok]
  decide +kernel
def t202197 : CertTree := (.conflictDup 3 6 7 10)
theorem t202197_ok : checkTreeNode 11 72 13 [5,1,0,4,3,12,10,8,9,2] [] [] t202197 = true := by
  decide +kernel
def t202196 : CertTree := (.conflictDup 2 5 7 10)
theorem t202196_ok : checkTreeNode 11 72 13 [5,1,12,4,3,0,10,8,9,2] [] [] t202196 = true := by
  decide +kernel
def t202195 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t202195_ok : checkTreeNode 11 72 13 [5,1,0,4,3,0,10,8,9,2] [12] [] t202195 = true := by
  decide +kernel
def t202194 : CertTree := (.conflictDup 3 6 7 9)
theorem t202194_ok : checkTreeNode 11 72 13 [5,1,0,4,3,12,8,10,9,2] [] [] t202194 = true := by
  decide +kernel
def t202193 : CertTree := (.conflictDup 2 5 7 9)
theorem t202193_ok : checkTreeNode 11 72 13 [5,1,12,4,3,0,8,10,9,2] [] [] t202193 = true := by
  decide +kernel
def t202192 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t202192_ok : checkTreeNode 11 72 13 [5,1,0,4,3,0,8,10,9,2] [12] [] t202192 = true := by
  decide +kernel
def t202191 : CertTree := (.conflictDup 4 7 7 9)
theorem t202191_ok : checkTreeNode 11 72 13 [5,1,0,4,3,10,8,12,9,2] [] [] t202191 = true := by
  decide +kernel
def t202190 : CertTree := (.conflictDup 0 3 5 7)
theorem t202190_ok : checkTreeNode 11 72 13 [5,1,12,4,3,10,8,0,9,2] [] [] t202190 = true := by
  decide +kernel
def t202189 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t202189_ok : checkTreeNode 11 72 13 [5,1,0,4,3,10,8,0,9,2] [12] [] t202189 = true := by
  decide +kernel
def t202188 : CertTree := (.advance 8 10 t217184)
theorem t202188_ok : checkTreeNode 11 72 13 [5,1,0,4,3,9,8,10,11,2] [] [] t202188 = true := by
  dsimp only [t202188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217184_ok]
  decide +kernel
def t202187 : CertTree := (.branch false t217181 [(2,t217182),(6,t217183)])
theorem t202187_ok : checkTreeNode 11 72 13 [5,1,0,4,3,8,0,9,10,2] [] [] t202187 = true := by
  dsimp only [t202187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217181_ok,t217182_ok,t217183_ok]
  decide +kernel
def t202186 : CertTree := (.branch false t217178 [(3,t217179),(5,t217180)])
theorem t202186_ok : checkTreeNode 11 72 13 [7,1,4,0,3,0,10,6,9,2] [] [] t202186 = true := by
  dsimp only [t202186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217178_ok,t217179_ok,t217180_ok]
  decide +kernel
def t202185 : CertTree := (.branch false t217175 [(3,t217176),(5,t217177)])
theorem t202185_ok : checkTreeNode 11 72 13 [7,1,4,0,3,0,6,10,9,2] [] [] t202185 = true := by
  dsimp only [t202185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217175_ok,t217176_ok,t217177_ok]
  decide +kernel
def t202184 : CertTree := (.advance 4 6 t217174)
theorem t202184_ok : checkTreeNode 11 72 13 [7,1,4,0,3,10,6,0,9,2] [] [] t202184 = true := by
  dsimp only [t202184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217174_ok]
  decide +kernel
def t202183 : CertTree := (.branch false t217171 [(3,t217172),(5,t217173)])
theorem t202183_ok : checkTreeNode 11 72 13 [6,1,4,0,3,0,9,8,10,2] [] [] t202183 = true := by
  dsimp only [t202183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217171_ok,t217172_ok,t217173_ok]
  decide +kernel
def t202182 : CertTree := (.conflictDup 4 7 7 10)
theorem t202182_ok : checkTreeNode 11 72 13 [6,1,4,0,3,10,9,8,12,2] [] [] t202182 = true := by
  decide +kernel
def t202181 : CertTree := (.conflictDup 1 4 6 8)
theorem t202181_ok : checkTreeNode 11 72 13 [6,1,4,12,3,10,9,8,0,2] [] [] t202181 = true := by
  decide +kernel
def t202180 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t202180_ok : checkTreeNode 11 72 13 [6,1,4,0,3,10,9,8,0,2] [12] [] t202180 = true := by
  decide +kernel
def t202179 : CertTree := (.branch false t217168 [(3,t217169),(5,t217170)])
theorem t202179_ok : checkTreeNode 11 72 13 [6,1,4,0,3,0,8,9,10,2] [] [] t202179 = true := by
  dsimp only [t202179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217168_ok,t217169_ok,t217170_ok]
  decide +kernel
def t202178 : CertTree := (.conflictDup 4 7 7 9)
theorem t202178_ok : checkTreeNode 11 72 13 [6,1,4,0,3,10,8,9,12,2] [] [] t202178 = true := by
  decide +kernel
def t202177 : CertTree := (.conflictDup 1 4 6 8)
theorem t202177_ok : checkTreeNode 11 72 13 [6,1,4,12,3,10,8,9,0,2] [] [] t202177 = true := by
  decide +kernel
def t202176 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t202176_ok : checkTreeNode 11 72 13 [6,1,4,0,3,10,8,9,0,2] [12] [] t202176 = true := by
  decide +kernel
def t175842 : CertTree := (.branch false t202208 [(2,t202209),(5,t202210)])
theorem t175842_ok : checkTreeNode 11 72 12 [5,1,0,4,3,0,11,9,8,2] [] [] t175842 = true := by
  dsimp only [t175842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202208_ok,t202209_ok,t202210_ok]
  decide +kernel
def t175841 : CertTree := (.branch false t202205 [(2,t202206),(6,t202207)])
theorem t175841_ok : checkTreeNode 11 72 12 [5,1,0,4,3,11,0,9,8,2] [] [] t175841 = true := by
  dsimp only [t175841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202205_ok,t202206_ok,t202207_ok]
  decide +kernel
def t175840 : CertTree := (.conflictDup 1 5 7 10)
theorem t175840_ok : checkTreeNode 11 72 12 [5,1,11,4,3,0,0,9,8,2] [] [] t175840 = true := by
  decide +kernel
def t175839 : CertTree := (.dual 16 [(1,p 0x153c631431882c518828c2),(1,p 0x113c631431882c418820c2),(8,p 0x1e318c)] [])
theorem t175839_ok : checkTreeNode 11 72 12 [5,1,0,4,3,0,0,9,8,2] [11] [] t175839 = true := by
  decide +kernel
def t175838 : CertTree := (.branch false t202202 [(2,t202203),(5,t202204)])
theorem t175838_ok : checkTreeNode 11 72 12 [5,1,0,4,3,0,9,11,8,2] [] [] t175838 = true := by
  dsimp only [t175838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202202_ok,t202203_ok,t202204_ok]
  decide +kernel
def t175837 : CertTree := (.branch false t202199 [(2,t202200),(7,t202201)])
theorem t175837_ok : checkTreeNode 11 72 12 [5,1,0,4,3,11,9,0,8,2] [] [] t175837 = true := by
  dsimp only [t175837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202199_ok,t202200_ok,t202201_ok]
  decide +kernel
def t175836 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t175836_ok : checkTreeNode 11 72 12 [5,1,11,4,3,0,9,0,8,2] [] [] t175836 = true := by
  decide +kernel
def t175835 : CertTree := (.dual 10003 [(1429,p 0x2a520e3c731439882c418820c2),(1428,p 0x8420318c)] [])
theorem t175835_ok : checkTreeNode 11 72 12 [5,1,0,4,3,0,9,0,8,2] [11] [] t175835 = true := by
  decide +kernel
def t175834 : CertTree := (.advance 4 6 t202198)
theorem t175834_ok : checkTreeNode 11 72 12 [5,1,0,4,3,9,0,11,8,2] [] [] t175834 = true := by
  dsimp only [t175834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202198_ok]
  decide +kernel
def t175833 : CertTree := (.dual 10000 [(1111,p 0x2a420e2c518828c2),(5556,p 0x4210)] [])
theorem t175833_ok : checkTreeNode 11 72 12 [5,1,0,4,3,9,11,0,8,2] [] [] t175833 = true := by
  decide +kernel
def t175832 : CertTree := (.conflictDup 1 3 4 6)
theorem t175832_ok : checkTreeNode 11 72 12 [5,1,11,4,3,9,0,0,8,2] [] [] t175832 = true := by
  decide +kernel
def t175831 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t175831_ok : checkTreeNode 11 72 12 [5,1,0,4,3,9,0,0,8,2] [11] [] t175831 = true := by
  decide +kernel
def t175830 : CertTree := (.branch false t202195 [(2,t202196),(5,t202197)])
theorem t175830_ok : checkTreeNode 11 72 12 [5,1,0,4,3,0,10,8,9,2] [] [] t175830 = true := by
  dsimp only [t175830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202195_ok,t202196_ok,t202197_ok]
  decide +kernel
def t175829 : CertTree := (.conflictDup 5 7 7 10)
theorem t175829_ok : checkTreeNode 11 72 12 [5,1,0,4,3,11,9,8,10,2] [] [] t175829 = true := by
  decide +kernel
def t175828 : CertTree := (.conflictDup 1 3 8 10)
theorem t175828_ok : checkTreeNode 11 72 12 [5,1,11,4,3,0,9,8,10,2] [] [] t175828 = true := by
  decide +kernel
def t175827 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t175827_ok : checkTreeNode 11 72 12 [5,1,0,4,3,0,9,8,10,2] [11] [] t175827 = true := by
  decide +kernel
def t175826 : CertTree := (.conflictDup 5 7 7 9)
theorem t175826_ok : checkTreeNode 11 72 12 [5,1,0,4,3,9,10,8,11,2] [] [] t175826 = true := by
  decide +kernel
def t175825 : CertTree := (.conflictDup 2 5 6 8)
theorem t175825_ok : checkTreeNode 11 72 12 [5,1,11,4,3,9,10,8,0,2] [] [] t175825 = true := by
  decide +kernel
def t175824 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t175824_ok : checkTreeNode 11 72 12 [5,1,0,4,3,9,10,8,0,2] [11] [] t175824 = true := by
  decide +kernel
def t175823 : CertTree := (.branch false t202192 [(2,t202193),(5,t202194)])
theorem t175823_ok : checkTreeNode 11 72 12 [5,1,0,4,3,0,8,10,9,2] [] [] t175823 = true := by
  dsimp only [t175823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202192_ok,t202193_ok,t202194_ok]
  decide +kernel
def t175822 : CertTree := (.branch false t202189 [(2,t202190),(7,t202191)])
theorem t175822_ok : checkTreeNode 11 72 12 [5,1,0,4,3,10,8,0,9,2] [] [] t175822 = true := by
  dsimp only [t175822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202189_ok,t202190_ok,t202191_ok]
  decide +kernel
def t175821 : CertTree := (.conflictDup 5 7 7 9)
theorem t175821_ok : checkTreeNode 11 72 12 [5,1,0,4,3,11,8,9,10,2] [] [] t175821 = true := by
  decide +kernel
def t175820 : CertTree := (.conflictDup 1 3 8 10)
theorem t175820_ok : checkTreeNode 11 72 12 [5,1,11,4,3,0,8,9,10,2] [] [] t175820 = true := by
  decide +kernel
def t175819 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t175819_ok : checkTreeNode 11 72 12 [5,1,0,4,3,0,8,9,10,2] [11] [] t175819 = true := by
  decide +kernel
def t175818 : CertTree := (.advance 4 6 t202188)
theorem t175818_ok : checkTreeNode 11 72 12 [5,1,0,4,3,9,8,10,11,2] [] [] t175818 = true := by
  dsimp only [t175818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202188_ok]
  decide +kernel
def t175817 : CertTree := (.conflictDup 2 5 6 8)
theorem t175817_ok : checkTreeNode 11 72 12 [5,1,11,4,3,9,8,10,0,2] [] [] t175817 = true := by
  decide +kernel
def t175816 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t175816_ok : checkTreeNode 11 72 12 [5,1,0,4,3,9,8,10,0,2] [11] [] t175816 = true := by
  decide +kernel
def t175815 : CertTree := (.advance 8 10 t202187)
theorem t175815_ok : checkTreeNode 11 72 12 [5,1,0,4,3,8,0,9,10,2] [] [] t175815 = true := by
  dsimp only [t175815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202187_ok]
  decide +kernel
def t175814 : CertTree := (.advance 0 3 t202186)
theorem t175814_ok : checkTreeNode 11 72 12 [7,1,4,0,3,0,10,6,9,2] [] [] t175814 = true := by
  dsimp only [t175814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202186_ok]
  decide +kernel
def t175813 : CertTree := (.conflictDup 4 6 8 10)
theorem t175813_ok : checkTreeNode 11 72 12 [7,1,4,0,3,10,9,6,11,2] [] [] t175813 = true := by
  decide +kernel
def t175812 : CertTree := (.conflictDup 2 4 6 8)
theorem t175812_ok : checkTreeNode 11 72 12 [7,1,4,11,3,10,9,6,0,2] [] [] t175812 = true := by
  decide +kernel
def t175811 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t175811_ok : checkTreeNode 11 72 12 [7,1,4,0,3,10,9,6,0,2] [11] [] t175811 = true := by
  decide +kernel
def t175810 : CertTree := (.advance 0 3 t202185)
theorem t175810_ok : checkTreeNode 11 72 12 [7,1,4,0,3,0,6,10,9,2] [] [] t175810 = true := by
  dsimp only [t175810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202185_ok]
  decide +kernel
def t175809 : CertTree := (.advance 0 3 t202184)
theorem t175809_ok : checkTreeNode 11 72 12 [7,1,4,0,3,10,6,0,9,2] [] [] t175809 = true := by
  dsimp only [t175809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202184_ok]
  decide +kernel
def t175808 : CertTree := (.conflictDup 4 6 8 10)
theorem t175808_ok : checkTreeNode 11 72 12 [7,1,4,0,3,10,6,9,11,2] [] [] t175808 = true := by
  decide +kernel
def t175807 : CertTree := (.conflictDup 2 4 6 8)
theorem t175807_ok : checkTreeNode 11 72 12 [7,1,4,11,3,10,6,9,0,2] [] [] t175807 = true := by
  decide +kernel
def t175806 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t175806_ok : checkTreeNode 11 72 12 [7,1,4,0,3,10,6,9,0,2] [11] [] t175806 = true := by
  decide +kernel
def t175805 : CertTree := (.advance 8 10 t202183)
theorem t175805_ok : checkTreeNode 11 72 12 [6,1,4,0,3,0,9,8,10,2] [] [] t175805 = true := by
  dsimp only [t175805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202183_ok]
  decide +kernel
def t175804 : CertTree := (.branch false t202180 [(3,t202181),(8,t202182)])
theorem t175804_ok : checkTreeNode 11 72 12 [6,1,4,0,3,10,9,8,0,2] [] [] t175804 = true := by
  dsimp only [t175804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202180_ok,t202181_ok,t202182_ok]
  decide +kernel
def t175803 : CertTree := (.advance 8 10 t202179)
theorem t175803_ok : checkTreeNode 11 72 12 [6,1,4,0,3,0,8,9,10,2] [] [] t175803 = true := by
  dsimp only [t175803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202179_ok]
  decide +kernel
def t175802 : CertTree := (.branch false t202176 [(3,t202177),(8,t202178)])
theorem t175802_ok : checkTreeNode 11 72 12 [6,1,4,0,3,10,8,9,0,2] [] [] t175802 = true := by
  dsimp only [t175802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202176_ok,t202177_ok,t202178_ok]
  decide +kernel
def t141302 : CertTree := (.branch false t175839 [(2,t175840),(5,t175841),(6,t175842)])
theorem t141302_ok : checkTreeNode 11 72 11 [5,1,0,4,3,0,0,9,8,2] [] [] t141302 = true := by
  dsimp only [t141302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175839_ok,t175840_ok,t175841_ok,t175842_ok]
  decide +kernel
def t141301 : CertTree := (.branch false t175835 [(2,t175836),(5,t175837),(7,t175838)])
theorem t141301_ok : checkTreeNode 11 72 11 [5,1,0,4,3,0,9,0,8,2] [] [] t141301 = true := by
  dsimp only [t141301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175835_ok,t175836_ok,t175837_ok,t175838_ok]
  decide +kernel
def t141300 : CertTree := (.branch false t175831 [(2,t175832),(6,t175833),(7,t175834)])
theorem t141300_ok : checkTreeNode 11 72 11 [5,1,0,4,3,9,0,0,8,2] [] [] t141300 = true := by
  dsimp only [t141300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175831_ok,t175832_ok,t175833_ok,t175834_ok]
  decide +kernel
def t141299 : CertTree := (.advance 8 10 t175830)
theorem t141299_ok : checkTreeNode 11 72 11 [5,1,0,4,3,0,10,8,9,2] [] [] t141299 = true := by
  dsimp only [t141299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175830_ok]
  decide +kernel
def t141298 : CertTree := (.conflictDup 3 6 7 9)
theorem t141298_ok : checkTreeNode 11 72 11 [5,1,0,4,3,10,0,8,9,2] [] [] t141298 = true := by
  decide +kernel
def t141297 : CertTree := (.conflictDup 1 3 8 10)
theorem t141297_ok : checkTreeNode 11 72 11 [5,1,10,4,3,0,0,8,9,2] [] [] t141297 = true := by
  decide +kernel
def t141296 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t141296_ok : checkTreeNode 11 72 11 [5,1,0,4,3,0,0,8,9,2] [10] [] t141296 = true := by
  decide +kernel
def t141295 : CertTree := (.branch false t175827 [(2,t175828),(5,t175829)])
theorem t141295_ok : checkTreeNode 11 72 11 [5,1,0,4,3,0,9,8,10,2] [] [] t141295 = true := by
  dsimp only [t141295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175827_ok,t175828_ok,t175829_ok]
  decide +kernel
def t141294 : CertTree := (.conflictDup 3 6 6 8)
theorem t141294_ok : checkTreeNode 11 72 11 [5,1,0,4,3,10,9,8,0,2] [] [] t141294 = true := by
  decide +kernel
def t141293 : CertTree := (.conflictDup 2 5 6 8)
theorem t141293_ok : checkTreeNode 11 72 11 [5,1,10,4,3,0,9,8,0,2] [] [] t141293 = true := by
  decide +kernel
def t141292 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t141292_ok : checkTreeNode 11 72 11 [5,1,0,4,3,0,9,8,0,2] [10] [] t141292 = true := by
  decide +kernel
def t141291 : CertTree := (.conflictDup 4 6 8 10)
theorem t141291_ok : checkTreeNode 11 72 11 [5,1,0,4,3,9,0,8,10,2] [] [] t141291 = true := by
  decide +kernel
def t141290 : CertTree := (.branch false t175824 [(2,t175825),(8,t175826)])
theorem t141290_ok : checkTreeNode 11 72 11 [5,1,0,4,3,9,10,8,0,2] [] [] t141290 = true := by
  dsimp only [t141290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175824_ok,t175825_ok,t175826_ok]
  decide +kernel
def t141289 : CertTree := (.conflictDup 0 3 3 6)
theorem t141289_ok : checkTreeNode 11 72 11 [5,1,10,4,3,9,0,8,0,2] [] [] t141289 = true := by
  decide +kernel
def t141288 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t141288_ok : checkTreeNode 11 72 11 [5,1,0,4,3,9,0,8,0,2] [10] [] t141288 = true := by
  decide +kernel
def t141287 : CertTree := (.advance 8 10 t175823)
theorem t141287_ok : checkTreeNode 11 72 11 [5,1,0,4,3,0,8,10,9,2] [] [] t141287 = true := by
  dsimp only [t141287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175823_ok]
  decide +kernel
def t141286 : CertTree := (.advance 8 10 t175822)
theorem t141286_ok : checkTreeNode 11 72 11 [5,1,0,4,3,10,8,0,9,2] [] [] t141286 = true := by
  dsimp only [t141286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175822_ok]
  decide +kernel
def t141285 : CertTree := (.conflictDup 1 3 8 10)
theorem t141285_ok : checkTreeNode 11 72 11 [5,1,10,4,3,0,8,0,9,2] [] [] t141285 = true := by
  decide +kernel
def t141284 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t141284_ok : checkTreeNode 11 72 11 [5,1,0,4,3,0,8,0,9,2] [10] [] t141284 = true := by
  decide +kernel
def t141283 : CertTree := (.branch false t175819 [(2,t175820),(5,t175821)])
theorem t141283_ok : checkTreeNode 11 72 11 [5,1,0,4,3,0,8,9,10,2] [] [] t141283 = true := by
  dsimp only [t141283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175819_ok,t175820_ok,t175821_ok]
  decide +kernel
def t141282 : CertTree := (.conflictDup 3 6 6 8)
theorem t141282_ok : checkTreeNode 11 72 11 [5,1,0,4,3,10,8,9,0,2] [] [] t141282 = true := by
  decide +kernel
def t141281 : CertTree := (.conflictDup 2 5 6 8)
theorem t141281_ok : checkTreeNode 11 72 11 [5,1,10,4,3,0,8,9,0,2] [] [] t141281 = true := by
  decide +kernel
def t141280 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t141280_ok : checkTreeNode 11 72 11 [5,1,0,4,3,0,8,9,0,2] [10] [] t141280 = true := by
  decide +kernel
def t141279 : CertTree := (.conflictDup 4 6 8 10)
theorem t141279_ok : checkTreeNode 11 72 11 [5,1,0,4,3,9,8,0,10,2] [] [] t141279 = true := by
  decide +kernel
def t141278 : CertTree := (.branch false t175816 [(2,t175817),(8,t175818)])
theorem t141278_ok : checkTreeNode 11 72 11 [5,1,0,4,3,9,8,10,0,2] [] [] t141278 = true := by
  dsimp only [t141278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175816_ok,t175817_ok,t175818_ok]
  decide +kernel
def t141277 : CertTree := (.conflictDup 2 5 5 7)
theorem t141277_ok : checkTreeNode 11 72 11 [5,1,10,4,3,9,8,0,0,2] [] [] t141277 = true := by
  decide +kernel
def t141276 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t141276_ok : checkTreeNode 11 72 11 [5,1,0,4,3,9,8,0,0,2] [10] [] t141276 = true := by
  decide +kernel
def t141275 : CertTree := (.advance 4 6 t175815)
theorem t141275_ok : checkTreeNode 11 72 11 [5,1,0,4,3,8,0,9,10,2] [] [] t141275 = true := by
  dsimp only [t141275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175815_ok]
  decide +kernel
def t141274 : CertTree := (.dual 10000 [(909,p 0x54a4a0524e34618828c2),(4546,p 0x4a52)] [])
theorem t141274_ok : checkTreeNode 11 72 11 [5,1,0,4,3,8,10,9,0,2] [] [] t141274 = true := by
  decide +kernel
def t141273 : CertTree := (.conflictDup 1 3 4 6)
theorem t141273_ok : checkTreeNode 11 72 11 [5,1,10,4,3,8,0,9,0,2] [] [] t141273 = true := by
  decide +kernel
def t141272 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t141272_ok : checkTreeNode 11 72 11 [5,1,0,4,3,8,0,9,0,2] [10] [] t141272 = true := by
  decide +kernel
def t141271 : CertTree := (.advance 8 10 t175814)
theorem t141271_ok : checkTreeNode 11 72 11 [7,1,4,0,3,0,10,6,9,2] [] [] t141271 = true := by
  dsimp only [t141271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175814_ok]
  decide +kernel
def t141270 : CertTree := (.dual 4 [(1,p 0x41ce2c420c2104),(2,p 0x39ce)] [])
theorem t141270_ok : checkTreeNode 11 72 11 [7,1,4,0,3,10,0,6,9,2] [] [] t141270 = true := by
  decide +kernel
def t141269 : CertTree := (.conflictDup 2 5 7 10)
theorem t141269_ok : checkTreeNode 11 72 11 [7,1,4,10,3,0,0,6,9,2] [] [] t141269 = true := by
  decide +kernel
def t141268 : CertTree := (.dual 30 [(1,p 0x1554831478c41852082902),(2,p 0x1544731468a41842082102),(2,p 0xf3c63142908),(1,p 0x3c63182108)] [])
theorem t141268_ok : checkTreeNode 11 72 11 [7,1,4,0,3,0,0,6,9,2] [10] [] t141268 = true := by
  decide +kernel
def t141267 : CertTree := (.conflictDup 0 3 8 10)
theorem t141267_ok : checkTreeNode 11 72 11 [7,1,4,0,3,0,9,6,10,2] [] [] t141267 = true := by
  decide +kernel
def t141266 : CertTree := (.branch false t175811 [(3,t175812),(8,t175813)])
theorem t141266_ok : checkTreeNode 11 72 11 [7,1,4,0,3,10,9,6,0,2] [] [] t141266 = true := by
  dsimp only [t141266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175811_ok,t175812_ok,t175813_ok]
  decide +kernel
def t141265 : CertTree := (.conflictDup 1 4 6 8)
theorem t141265_ok : checkTreeNode 11 72 11 [7,1,4,10,3,0,9,6,0,2] [] [] t141265 = true := by
  decide +kernel
def t141264 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t141264_ok : checkTreeNode 11 72 11 [7,1,4,0,3,0,9,6,0,2] [10] [] t141264 = true := by
  decide +kernel
def t141263 : CertTree := (.advance 8 10 t175810)
theorem t141263_ok : checkTreeNode 11 72 11 [7,1,4,0,3,0,6,10,9,2] [] [] t141263 = true := by
  dsimp only [t141263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175810_ok]
  decide +kernel
def t141262 : CertTree := (.advance 8 10 t175809)
theorem t141262_ok : checkTreeNode 11 72 11 [7,1,4,0,3,10,6,0,9,2] [] [] t141262 = true := by
  dsimp only [t141262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175809_ok]
  decide +kernel
def t141261 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t141261_ok : checkTreeNode 11 72 11 [7,1,4,10,3,0,6,0,9,2] [] [] t141261 = true := by
  decide +kernel
def t141260 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t141260_ok : checkTreeNode 11 72 11 [7,1,4,0,3,0,6,0,9,2] [10] [] t141260 = true := by
  decide +kernel
def t141259 : CertTree := (.conflictDup 0 3 8 10)
theorem t141259_ok : checkTreeNode 11 72 11 [7,1,4,0,3,0,6,9,10,2] [] [] t141259 = true := by
  decide +kernel
def t141258 : CertTree := (.branch false t175806 [(3,t175807),(8,t175808)])
theorem t141258_ok : checkTreeNode 11 72 11 [7,1,4,0,3,10,6,9,0,2] [] [] t141258 = true := by
  dsimp only [t141258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175806_ok,t175807_ok,t175808_ok]
  decide +kernel
def t141257 : CertTree := (.conflictDup 1 4 6 8)
theorem t141257_ok : checkTreeNode 11 72 11 [7,1,4,10,3,0,6,9,0,2] [] [] t141257 = true := by
  decide +kernel
def t141256 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t141256_ok : checkTreeNode 11 72 11 [7,1,4,0,3,0,6,9,0,2] [10] [] t141256 = true := by
  decide +kernel
def t141255 : CertTree := (.advance 0 3 t175805)
theorem t141255_ok : checkTreeNode 11 72 11 [6,1,4,0,3,0,9,8,10,2] [] [] t141255 = true := by
  dsimp only [t141255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175805_ok]
  decide +kernel
def t141254 : CertTree := (.advance 0 3 t175804)
theorem t141254_ok : checkTreeNode 11 72 11 [6,1,4,0,3,10,9,8,0,2] [] [] t141254 = true := by
  dsimp only [t141254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175804_ok]
  decide +kernel
def t141253 : CertTree := (.conflictDup 2 5 6 8)
theorem t141253_ok : checkTreeNode 11 72 11 [6,1,4,10,3,0,9,8,0,2] [] [] t141253 = true := by
  decide +kernel
def t141252 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t141252_ok : checkTreeNode 11 72 11 [6,1,4,0,3,0,9,8,0,2] [10] [] t141252 = true := by
  decide +kernel
def t141251 : CertTree := (.advance 0 3 t175803)
theorem t141251_ok : checkTreeNode 11 72 11 [6,1,4,0,3,0,8,9,10,2] [] [] t141251 = true := by
  dsimp only [t141251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175803_ok]
  decide +kernel
def t141250 : CertTree := (.advance 0 3 t175802)
theorem t141250_ok : checkTreeNode 11 72 11 [6,1,4,0,3,10,8,9,0,2] [] [] t141250 = true := by
  dsimp only [t141250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175802_ok]
  decide +kernel
def t141249 : CertTree := (.conflictDup 2 5 6 8)
theorem t141249_ok : checkTreeNode 11 72 11 [6,1,4,10,3,0,8,9,0,2] [] [] t141249 = true := by
  decide +kernel
def t141248 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t141248_ok : checkTreeNode 11 72 11 [6,1,4,0,3,0,8,9,0,2] [10] [] t141248 = true := by
  decide +kernel
def t101905 : CertTree := (.advance 8 10 t141302)
theorem t101905_ok : checkTreeNode 11 72 10 [5,1,0,4,3,0,0,9,8,2] [] [] t101905 = true := by
  dsimp only [t101905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141302_ok]
  decide +kernel
def t101904 : CertTree := (.advance 8 10 t141301)
theorem t101904_ok : checkTreeNode 11 72 10 [5,1,0,4,3,0,9,0,8,2] [] [] t101904 = true := by
  dsimp only [t101904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141301_ok]
  decide +kernel
def t101903 : CertTree := (.advance 8 10 t141300)
theorem t101903_ok : checkTreeNode 11 72 10 [5,1,0,4,3,9,0,0,8,2] [] [] t101903 = true := by
  dsimp only [t101903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141300_ok]
  decide +kernel
def t101902 : CertTree := (.conflictDup 1 3 8 10)
theorem t101902_ok : checkTreeNode 11 72 10 [5,1,9,4,3,0,0,0,8,2] [] [] t101902 = true := by
  decide +kernel
def t101901 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t101901_ok : checkTreeNode 11 72 10 [5,1,0,4,3,0,0,0,8,2] [9] [] t101901 = true := by
  decide +kernel
def t101900 : CertTree := (.branch false t141296 [(2,t141297),(5,t141298),(6,t141299)])
theorem t101900_ok : checkTreeNode 11 72 10 [5,1,0,4,3,0,0,8,9,2] [] [] t101900 = true := by
  dsimp only [t101900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141296_ok,t141297_ok,t141298_ok,t141299_ok]
  decide +kernel
def t101899 : CertTree := (.branch false t141292 [(2,t141293),(5,t141294),(8,t141295)])
theorem t101899_ok : checkTreeNode 11 72 10 [5,1,0,4,3,0,9,8,0,2] [] [] t101899 = true := by
  dsimp only [t101899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141292_ok,t141293_ok,t141294_ok,t141295_ok]
  decide +kernel
def t101898 : CertTree := (.branch false t141288 [(2,t141289),(6,t141290),(8,t141291)])
theorem t101898_ok : checkTreeNode 11 72 10 [5,1,0,4,3,9,0,8,0,2] [] [] t101898 = true := by
  dsimp only [t101898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141288_ok,t141289_ok,t141290_ok,t141291_ok]
  decide +kernel
def t101897 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t101897_ok : checkTreeNode 11 72 10 [5,1,9,4,3,0,0,8,0,2] [] [] t101897 = true := by
  decide +kernel
def t101896 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t101896_ok : checkTreeNode 11 72 10 [5,1,0,4,3,0,0,8,0,2] [9] [] t101896 = true := by
  decide +kernel
def t101895 : CertTree := (.branch false t141284 [(2,t141285),(5,t141286),(7,t141287)])
theorem t101895_ok : checkTreeNode 11 72 10 [5,1,0,4,3,0,8,0,9,2] [] [] t101895 = true := by
  dsimp only [t101895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141284_ok,t141285_ok,t141286_ok,t141287_ok]
  decide +kernel
def t101894 : CertTree := (.branch false t141280 [(2,t141281),(5,t141282),(8,t141283)])
theorem t101894_ok : checkTreeNode 11 72 10 [5,1,0,4,3,0,8,9,0,2] [] [] t101894 = true := by
  dsimp only [t101894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141280_ok,t141281_ok,t141282_ok,t141283_ok]
  decide +kernel
def t101893 : CertTree := (.branch false t141276 [(2,t141277),(7,t141278),(8,t141279)])
theorem t101893_ok : checkTreeNode 11 72 10 [5,1,0,4,3,9,8,0,0,2] [] [] t101893 = true := by
  dsimp only [t101893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141276_ok,t141277_ok,t141278_ok,t141279_ok]
  decide +kernel
def t101892 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t101892_ok : checkTreeNode 11 72 10 [5,1,9,4,3,0,8,0,0,2] [] [] t101892 = true := by
  decide +kernel
def t101891 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t101891_ok : checkTreeNode 11 72 10 [5,1,0,4,3,0,8,0,0,2] [9] [] t101891 = true := by
  decide +kernel
def t101890 : CertTree := (.conflictDup 4 6 8 10)
theorem t101890_ok : checkTreeNode 11 72 10 [5,1,0,4,3,8,0,0,9,2] [] [] t101890 = true := by
  decide +kernel
def t101889 : CertTree := (.branch false t141272 [(2,t141273),(6,t141274),(8,t141275)])
theorem t101889_ok : checkTreeNode 11 72 10 [5,1,0,4,3,8,0,9,0,2] [] [] t101889 = true := by
  dsimp only [t101889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141272_ok,t141273_ok,t141274_ok,t141275_ok]
  decide +kernel
def t101888 : CertTree := (.dual 9998 [(833,p 0x5552907108308414420834618830c2),(2500,p 0x2a4210)] [])
theorem t101888_ok : checkTreeNode 11 72 10 [5,1,0,4,3,8,9,0,0,2] [] [] t101888 = true := by
  decide +kernel
def t101887 : CertTree := (.conflictDup 0 3 3 6)
theorem t101887_ok : checkTreeNode 11 72 10 [5,1,9,4,3,8,0,0,0,2] [] [] t101887 = true := by
  decide +kernel
def t101886 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t101886_ok : checkTreeNode 11 72 10 [5,1,0,4,3,8,0,0,0,2] [9] [] t101886 = true := by
  decide +kernel
def t101885 : CertTree := (.branch false t141268 [(3,t141269),(5,t141270),(6,t141271)])
theorem t101885_ok : checkTreeNode 11 72 10 [7,1,4,0,3,0,0,6,9,2] [] [] t101885 = true := by
  dsimp only [t101885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141268_ok,t141269_ok,t141270_ok,t141271_ok]
  decide +kernel
def t101884 : CertTree := (.branch false t141264 [(3,t141265),(5,t141266),(8,t141267)])
theorem t101884_ok : checkTreeNode 11 72 10 [7,1,4,0,3,0,9,6,0,2] [] [] t101884 = true := by
  dsimp only [t101884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141264_ok,t141265_ok,t141266_ok,t141267_ok]
  decide +kernel
def t101883 : CertTree := (.conflictDup 0 3 4 6)
theorem t101883_ok : checkTreeNode 11 72 10 [7,1,4,0,3,9,0,6,0,2] [] [] t101883 = true := by
  decide +kernel
def t101882 : CertTree := (.conflictDup 0 3 3 5)
theorem t101882_ok : checkTreeNode 11 72 10 [7,1,4,9,3,0,0,6,0,2] [] [] t101882 = true := by
  decide +kernel
def t101881 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t101881_ok : checkTreeNode 11 72 10 [7,1,4,0,3,0,0,6,0,2] [9] [] t101881 = true := by
  decide +kernel
def t101880 : CertTree := (.branch false t141260 [(3,t141261),(5,t141262),(7,t141263)])
theorem t101880_ok : checkTreeNode 11 72 10 [7,1,4,0,3,0,6,0,9,2] [] [] t101880 = true := by
  dsimp only [t101880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141260_ok,t141261_ok,t141262_ok,t141263_ok]
  decide +kernel
def t101879 : CertTree := (.branch false t141256 [(3,t141257),(5,t141258),(8,t141259)])
theorem t101879_ok : checkTreeNode 11 72 10 [7,1,4,0,3,0,6,9,0,2] [] [] t101879 = true := by
  dsimp only [t101879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141256_ok,t141257_ok,t141258_ok,t141259_ok]
  decide +kernel
def t101878 : CertTree := (.conflictDup 0 3 4 6)
theorem t101878_ok : checkTreeNode 11 72 10 [7,1,4,0,3,9,6,0,0,2] [] [] t101878 = true := by
  decide +kernel
def t101877 : CertTree := (.conflictDup 0 3 3 5)
theorem t101877_ok : checkTreeNode 11 72 10 [7,1,4,9,3,0,6,0,0,2] [] [] t101877 = true := by
  decide +kernel
def t101876 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t101876_ok : checkTreeNode 11 72 10 [7,1,4,0,3,0,6,0,0,2] [9] [] t101876 = true := by
  decide +kernel
def t101875 : CertTree := (.conflictDup 0 3 8 10)
theorem t101875_ok : checkTreeNode 11 72 10 [6,1,4,0,3,0,0,8,9,2] [] [] t101875 = true := by
  decide +kernel
def t101874 : CertTree := (.branch false t141252 [(3,t141253),(5,t141254),(8,t141255)])
theorem t101874_ok : checkTreeNode 11 72 10 [6,1,4,0,3,0,9,8,0,2] [] [] t101874 = true := by
  dsimp only [t101874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141252_ok,t141253_ok,t141254_ok,t141255_ok]
  decide +kernel
def t101873 : CertTree := (.dual 10000 [(909,p 0x54a4a0a90730839468c41862082902),(2273,p 0xa4a439ce)] [])
theorem t101873_ok : checkTreeNode 11 72 10 [6,1,4,0,3,9,0,8,0,2] [] [] t101873 = true := by
  decide +kernel
def t101872 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t101872_ok : checkTreeNode 11 72 10 [6,1,4,9,3,0,0,8,0,2] [] [] t101872 = true := by
  decide +kernel
def t101871 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t101871_ok : checkTreeNode 11 72 10 [6,1,4,0,3,0,0,8,0,2] [9] [] t101871 = true := by
  decide +kernel
def t101870 : CertTree := (.conflictDup 0 3 8 10)
theorem t101870_ok : checkTreeNode 11 72 10 [6,1,4,0,3,0,8,0,9,2] [] [] t101870 = true := by
  decide +kernel
def t101869 : CertTree := (.branch false t141248 [(3,t141249),(5,t141250),(8,t141251)])
theorem t101869_ok : checkTreeNode 11 72 10 [6,1,4,0,3,0,8,9,0,2] [] [] t101869 = true := by
  dsimp only [t101869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141248_ok,t141249_ok,t141250_ok,t141251_ok]
  decide +kernel
def t101868 : CertTree := (.dual 10000 [(909,p 0x555290710830841468c41862082902),(2273,p 0x2a4210)] [])
theorem t101868_ok : checkTreeNode 11 72 10 [6,1,4,0,3,9,8,0,0,2] [] [] t101868 = true := by
  decide +kernel
def t101867 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t101867_ok : checkTreeNode 11 72 10 [6,1,4,9,3,0,8,0,0,2] [] [] t101867 = true := by
  decide +kernel
def t101866 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t101866_ok : checkTreeNode 11 72 10 [6,1,4,0,3,0,8,0,0,2] [9] [] t101866 = true := by
  decide +kernel
def t62915 : CertTree := (.branch false t101901 [(2,t101902),(5,t101903),(6,t101904),(7,t101905)])
theorem t62915_ok : checkTreeNode 11 72 9 [5,1,0,4,3,0,0,0,8,2] [] [] t62915 = true := by
  dsimp only [t62915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101901_ok,t101902_ok,t101903_ok,t101904_ok,t101905_ok]
  decide +kernel
def t62914 : CertTree := (.branch false t101896 [(2,t101897),(5,t101898),(6,t101899),(8,t101900)])
theorem t62914_ok : checkTreeNode 11 72 9 [5,1,0,4,3,0,0,8,0,2] [] [] t62914 = true := by
  dsimp only [t62914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101896_ok,t101897_ok,t101898_ok,t101899_ok,t101900_ok]
  decide +kernel
def t62913 : CertTree := (.branch false t101891 [(2,t101892),(5,t101893),(7,t101894),(8,t101895)])
theorem t62913_ok : checkTreeNode 11 72 9 [5,1,0,4,3,0,8,0,0,2] [] [] t62913 = true := by
  dsimp only [t62913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101891_ok,t101892_ok,t101893_ok,t101894_ok,t101895_ok]
  decide +kernel
def t62912 : CertTree := (.branch false t101886 [(2,t101887),(6,t101888),(7,t101889),(8,t101890)])
theorem t62912_ok : checkTreeNode 11 72 9 [5,1,0,4,3,8,0,0,0,2] [] [] t62912 = true := by
  dsimp only [t62912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101886_ok,t101887_ok,t101888_ok,t101889_ok,t101890_ok]
  decide +kernel
def t62911 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873103186),(2,p 0x155554473143188),(2,p 0xaaa79e318a),(1,p 0x29291e318c)] [])
theorem t62911_ok : checkTreeNode 11 72 9 [5,1,8,4,3,0,0,0,0,2] [] [] t62911 = true := by
  decide +kernel
def t62910 : CertTree := (.dual 30 [(1,p 0x15555548314398834518828c2),(2,p 0x1555544731431882c418820c2),(2,p 0xaaa79e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t62910_ok : checkTreeNode 11 72 9 [5,1,0,4,3,0,0,0,0,2] [8] [] t62910 = true := by
  decide +kernel
def t62909 : CertTree := (.branch false t101881 [(3,t101882),(5,t101883),(6,t101884),(8,t101885)])
theorem t62909_ok : checkTreeNode 11 72 9 [7,1,4,0,3,0,0,6,0,2] [] [] t62909 = true := by
  dsimp only [t62909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101881_ok,t101882_ok,t101883_ok,t101884_ok,t101885_ok]
  decide +kernel
def t62908 : CertTree := (.dual 10002 [(1667,p 0x78e628b14830a4107),(2500,p 0xc6305)] [])
theorem t62908_ok : checkTreeNode 11 72 9 [0,1,4,0,3,0,6,8,7,2] [] [] t62908 = true := by
  decide +kernel
def t62907 : CertTree := (.dual 10002 [(1667,p 0xa92838b14830a4107),(1666,p 0x108405),(834,p 0x5)] [])
theorem t62907_ok : checkTreeNode 11 72 9 [0,1,4,0,3,8,6,0,7,2] [] [] t62907 = true := by
  decide +kernel
def t62906 : CertTree := (.dual 30 [(1,p 0x1529072a418a1cc40c618b),(2,p 0xa9483911cc50c6209),(2,p 0xa42078c6287),(1,p 0xc6305),(9,p 0x3)] [])
theorem t62906_ok : checkTreeNode 11 72 9 [0,1,4,8,3,0,6,0,7,2] [] [] t62906 = true := by
  decide +kernel
def t62905 : CertTree := (.conflictDup 0 2 8 10)
theorem t62905_ok : checkTreeNode 11 72 9 [8,1,4,0,3,0,6,0,7,2] [] [] t62905 = true := by
  decide +kernel
def t62904 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f18830a410b),(2,p 0x54a41c88e628d1483084109),(2,p 0x14840f18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t62904_ok : checkTreeNode 11 72 9 [0,1,4,0,3,0,6,0,7,2] [8] [] t62904 = true := by
  decide +kernel
def t62903 : CertTree := (.branch false t101876 [(3,t101877),(5,t101878),(7,t101879),(8,t101880)])
theorem t62903_ok : checkTreeNode 11 72 9 [7,1,4,0,3,0,6,0,0,2] [] [] t62903 = true := by
  dsimp only [t62903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101876_ok,t101877_ok,t101878_ok,t101879_ok,t101880_ok]
  decide +kernel
def t62902 : CertTree := (.dual 10002 [(1667,p 0x2a89e398a2c520c2904),(1666,p 0x2279a318a),(1667,p 0x2239ce)] [])
theorem t62902_ok : checkTreeNode 11 72 9 [6,1,4,0,3,0,0,0,8,2] [] [] t62902 = true := by
  decide +kernel
def t62901 : CertTree := (.branch false t101871 [(3,t101872),(5,t101873),(6,t101874),(8,t101875)])
theorem t62901_ok : checkTreeNode 11 72 9 [6,1,4,0,3,0,0,8,0,2] [] [] t62901 = true := by
  dsimp only [t62901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101871_ok,t101872_ok,t101873_ok,t101874_ok,t101875_ok]
  decide +kernel
def t62900 : CertTree := (.branch false t101866 [(3,t101867),(5,t101868),(7,t101869),(8,t101870)])
theorem t62900_ok : checkTreeNode 11 72 9 [6,1,4,0,3,0,8,0,0,2] [] [] t62900 = true := by
  dsimp only [t62900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101866_ok,t101867_ok,t101868_ok,t101869_ok,t101870_ok]
  decide +kernel
def t62899 : CertTree := (.conflictDup 0 3 4 6)
theorem t62899_ok : checkTreeNode 11 72 9 [6,1,4,0,3,8,0,0,0,2] [] [] t62899 = true := by
  decide +kernel
def t62898 : CertTree := (.conflictDup 0 3 3 5)
theorem t62898_ok : checkTreeNode 11 72 9 [6,1,4,8,3,0,0,0,0,2] [] [] t62898 = true := by
  decide +kernel
def t62897 : CertTree := (.dual 30 [(1,p 0x1555554831478c41852082902),(2,p 0x1555544731468a41842082102),(2,p 0x1554f3c63142908),(1,p 0x52523c63182108)] [])
theorem t62897_ok : checkTreeNode 11 72 9 [6,1,4,0,3,0,0,0,0,2] [8] [] t62897 = true := by
  decide +kernel
def t32113 : CertTree := (.branch false t62910 [(2,t62911),(5,t62912),(6,t62913),(7,t62914),(8,t62915)])
theorem t32113_ok : checkTreeNode 11 72 8 [5,1,0,4,3,0,0,0,0,2] [] [] t32113 = true := by
  dsimp only [t32113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62910_ok,t62911_ok,t62912_ok,t62913_ok,t62914_ok,t62915_ok]
  decide +kernel
def t32112 : CertTree := (.dual 9999 [(500,p 0x2a88e628b14830a4107),(833,p 0x2278c628b14830a4107),(2000,p 0x44d18c5084207)] [])
theorem t32112_ok : checkTreeNode 11 72 8 [0,1,4,0,3,0,0,7,6,2] [] [] t32112 = true := by
  decide +kernel
def t32111 : CertTree := (.dual 10002 [(1667,p 0x54941c78e628b14830a4107),(833,p 0x842068c6285),(833,p 0x21080c6305),(834,p 0xc6305)] [])
theorem t32111_ok : checkTreeNode 11 72 8 [0,1,4,0,3,0,7,0,6,2] [] [] t32111 = true := by
  decide +kernel
def t32110 : CertTree := (.dual 10004 [(286,p 0x55528e610728d18830c410b),(1143,p 0x5511ce60e728b14830a4107),(2571,p 0x88e7385)] [])
theorem t32110_ok : checkTreeNode 11 72 8 [0,1,4,0,3,7,0,0,6,2] [] [] t32110 = true := by
  decide +kernel
def t32109 : CertTree := (.dual 30 [(1,p 0x2aaaa418a1cc40c618b),(2,p 0x155511cc50c6209),(2,p 0xa9e78c6287),(1,p 0x78c6305),(9,p 0x3)] [])
theorem t32109_ok : checkTreeNode 11 72 8 [0,1,4,7,3,0,0,0,6,2] [] [] t32109 = true := by
  decide +kernel
def t32108 : CertTree := (.conflictDup 0 2 8 10)
theorem t32108_ok : checkTreeNode 11 72 8 [7,1,4,0,3,0,0,0,6,2] [] [] t32108 = true := by
  decide +kernel
def t32107 : CertTree := (.dual 30 [(1,p 0xaaaa90628f18830a410b),(2,p 0xaaa88e628d1483084109),(2,p 0x153cf18c50a4207),(1,p 0xf18c6084205),(9,p 0x3)] [])
theorem t32107_ok : checkTreeNode 11 72 8 [0,1,4,0,3,0,0,0,6,2] [7] [] t32107 = true := by
  decide +kernel
def t32106 : CertTree := (.dual 9999 [(500,p 0x2a88e628b14830a4107),(833,p 0x2278c628b14830a4107),(2000,p 0x44d18c5084207)] [])
theorem t32106_ok : checkTreeNode 11 72 8 [0,1,4,0,3,0,0,6,7,2] [] [] t32106 = true := by
  decide +kernel
def t32105 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b14830a4107)] [])
theorem t32105_ok : checkTreeNode 11 72 8 [0,1,4,0,3,0,7,6,0,2] [] [] t32105 = true := by
  decide +kernel
def t32104 : CertTree := (.dual 10001 [(690,p 0xa94941520e610728d18830c410b),(344,p 0xa94941520e610728d14830a4107),(1725,p 0x29290e7387),(172,p 0x149485)] [])
theorem t32104_ok : checkTreeNode 11 72 8 [0,1,4,0,3,7,0,6,0,2] [] [] t32104 = true := by
  decide +kernel
def t32103 : CertTree := (.dual 30 [(1,p 0x54a4a0aaa418a1cc40c618b),(2,p 0x2a52505511cc50c6209),(2,p 0x1529281e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t32103_ok : checkTreeNode 11 72 8 [0,1,4,7,3,0,0,6,0,2] [] [] t32103 = true := by
  decide +kernel
def t32102 : CertTree := (.advance 0 2 t62909)
theorem t32102_ok : checkTreeNode 11 72 8 [7,1,4,0,3,0,0,6,0,2] [] [] t32102 = true := by
  dsimp only [t32102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62909_ok]
  decide +kernel
def t32101 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f18830a410b),(2,p 0x1529282a88e628d1483084109),(2,p 0x2a52503cf18c50a4207),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t32101_ok : checkTreeNode 11 72 8 [0,1,4,0,3,0,0,6,0,2] [7] [] t32101 = true := by
  decide +kernel
def t32100 : CertTree := (.branch false t62904 [(0,t62905),(3,t62906),(5,t62907),(7,t62908)])
theorem t32100_ok : checkTreeNode 11 72 8 [0,1,4,0,3,0,6,0,7,2] [] [] t32100 = true := by
  dsimp only [t32100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62904_ok,t62905_ok,t62906_ok,t62907_ok,t62908_ok]
  decide +kernel
def t32099 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b14830a4107)] [])
theorem t32099_ok : checkTreeNode 11 72 8 [0,1,4,0,3,0,6,7,0,2] [] [] t32099 = true := by
  decide +kernel
def t32098 : CertTree := (.dual 9999 [(154,p 0xaaa520e290614828f1c830e410d),(308,p 0xaaa520e290612828f1c830e410d),(153,p 0xaaa520e290612828f18830c410b),(923,p 0x5512107084207),(308,p 0x152108084207),(923,p 0xa908407)] [])
theorem t32098_ok : checkTreeNode 11 72 8 [0,1,4,0,3,7,6,0,0,2] [] [] t32098 = true := by
  decide +kernel
def t32097 : CertTree := (.dual 30 [(1,p 0x55529072a418a1cc40c618b),(2,p 0x2aa9483911cc50c6209),(2,p 0x54a42078c6287),(1,p 0x29290c6305),(9,p 0x3)] [])
theorem t32097_ok : checkTreeNode 11 72 8 [0,1,4,7,3,0,6,0,0,2] [] [] t32097 = true := by
  decide +kernel
def t32096 : CertTree := (.advance 0 2 t62903)
theorem t32096_ok : checkTreeNode 11 72 8 [7,1,4,0,3,0,6,0,0,2] [] [] t32096 = true := by
  dsimp only [t32096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62903_ok]
  decide +kernel
def t32095 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f18830a410b),(2,p 0x1554a41c88e628d1483084109),(2,p 0xa94840f18c50a4207),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t32095_ok : checkTreeNode 11 72 8 [0,1,4,0,3,0,6,0,0,2] [7] [] t32095 = true := by
  decide +kernel
def t32094 : CertTree := (.branch false t62897 [(3,t62898),(5,t62899),(6,t62900),(7,t62901),(8,t62902)])
theorem t32094_ok : checkTreeNode 11 72 8 [6,1,4,0,3,0,0,0,0,2] [] [] t32094 = true := by
  dsimp only [t32094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62897_ok,t62898_ok,t62899_ok,t62900_ok,t62901_ok,t62902_ok]
  decide +kernel
def t13500 : CertTree := (.dual 10000 [(833,p 0x2a88e628631058a3109),(834,p 0x2268c62863104883105),(2500,p 0x78c6305)] [])
theorem t13500_ok : checkTreeNode 11 72 7 [0,1,0,4,3,0,0,5,6,2] [] [] t13500 = true := by
  decide +kernel
def t13499 : CertTree := (.dual 10000 [(1111,p 0xa94940a49c890628731058a310b),(370,p 0x1525280c6305),(741,p 0x29290c6305),(371,p 0x149485)] [])
theorem t13499_ok : checkTreeNode 11 72 7 [0,1,0,4,3,0,6,5,0,2] [] [] t13499 = true := by
  decide +kernel
def t13498 : CertTree := (.dual 9997 [(833,p 0xa94941528e610728839068c310d),(1111,p 0xa929405)] [])
theorem t13498_ok : checkTreeNode 11 72 7 [0,1,0,4,3,6,0,5,0,2] [] [] t13498 = true := by
  decide +kernel
def t13497 : CertTree := (.conflictDup 1 3 3 5)
theorem t13497_ok : checkTreeNode 11 72 7 [0,1,6,4,3,0,0,5,0,2] [] [] t13497 = true := by
  decide +kernel
def t13496 : CertTree := (.conflictDup 0 2 3 5)
theorem t13496_ok : checkTreeNode 11 72 7 [6,1,0,4,3,0,0,5,0,2] [] [] t13496 = true := by
  decide +kernel
def t13495 : CertTree := (.dual 30 [(1,p 0x1529282aa90628731068a310b),(2,p 0x1529282a88e62863105883109),(2,p 0xa94940f3c63143863107),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t13495_ok : checkTreeNode 11 72 7 [0,1,0,4,3,0,0,5,0,2] [6] [] t13495 = true := by
  decide +kernel
def t13494 : CertTree := (.advance 3 5 t32113)
theorem t13494_ok : checkTreeNode 11 72 7 [5,1,0,4,3,0,0,0,0,2] [] [] t13494 = true := by
  dsimp only [t13494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32113_ok]
  decide +kernel
def t13493 : CertTree := (.branch false t32107 [(0,t32108),(3,t32109),(5,t32110),(6,t32111),(7,t32112)])
theorem t13493_ok : checkTreeNode 11 72 7 [0,1,4,0,3,0,0,0,6,2] [] [] t13493 = true := by
  dsimp only [t13493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32107_ok,t32108_ok,t32109_ok,t32110_ok,t32111_ok,t32112_ok]
  decide +kernel
def t13492 : CertTree := (.branch false t32101 [(0,t32102),(3,t32103),(5,t32104),(6,t32105),(8,t32106)])
theorem t13492_ok : checkTreeNode 11 72 7 [0,1,4,0,3,0,0,6,0,2] [] [] t13492 = true := by
  dsimp only [t13492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32101_ok,t32102_ok,t32103_ok,t32104_ok,t32105_ok,t32106_ok]
  decide +kernel
def t13491 : CertTree := (.branch false t32095 [(0,t32096),(3,t32097),(5,t32098),(7,t32099),(8,t32100)])
theorem t13491_ok : checkTreeNode 11 72 7 [0,1,4,0,3,0,6,0,0,2] [] [] t13491 = true := by
  dsimp only [t13491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32095_ok,t32096_ok,t32097_ok,t32098_ok,t32099_ok,t32100_ok]
  decide +kernel
def t13490 : CertTree := (.dual 11 [(1,p 0x1555524e610728d18830c410b),(2,p 0x2a88e7387)] [])
theorem t13490_ok : checkTreeNode 11 72 7 [0,1,4,0,3,6,0,0,0,2] [] [] t13490 = true := by
  decide +kernel
def t13489 : CertTree := (.dual 30 [(1,p 0xaaaaaa418a1cc40c618b),(2,p 0x5555511cc50c6209),(2,p 0x2aa9e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t13489_ok : checkTreeNode 11 72 7 [0,1,4,6,3,0,0,0,0,2] [] [] t13489 = true := by
  decide +kernel
def t13488 : CertTree := (.advance 0 2 t32094)
theorem t13488_ok : checkTreeNode 11 72 7 [6,1,4,0,3,0,0,0,0,2] [] [] t13488 = true := by
  dsimp only [t13488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32094_ok]
  decide +kernel
def t13487 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628f18830a410b),(2,p 0x2aaaa88e628d1483084109),(2,p 0x5553cf18c50a4207),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t13487_ok : checkTreeNode 11 72 7 [0,1,4,0,3,0,0,0,0,2] [6] [] t13487 = true := by
  decide +kernel
def t4376 : CertTree := (.conflictDup 3 5 8 10)
theorem t4376_ok : checkTreeNode 11 72 6 [0,1,0,4,3,0,0,0,5,2] [] [] t4376 = true := by
  decide +kernel
def t4375 : CertTree := (.branch false t13495 [(0,t13496),(2,t13497),(5,t13498),(6,t13499),(8,t13500)])
theorem t4375_ok : checkTreeNode 11 72 6 [0,1,0,4,3,0,0,5,0,2] [] [] t4375 = true := by
  dsimp only [t4375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13495_ok,t13496_ok,t13497_ok,t13498_ok,t13499_ok,t13500_ok]
  decide +kernel
def t4374 : CertTree := (.dual 8 [(1,p 0x1554a41c890628731058a3109),(2,p 0x129485)] [])
theorem t4374_ok : checkTreeNode 11 72 6 [0,1,0,4,3,0,5,0,0,2] [] [] t4374 = true := by
  decide +kernel
def t4373 : CertTree := (.dual 9999 [(909,p 0x1555520e610728739068c310b),(1818,p 0x2a88e7385),(909,p 0x9908405)] [])
theorem t4373_ok : checkTreeNode 11 72 6 [0,1,0,4,3,5,0,0,0,2] [] [] t4373 = true := by
  decide +kernel
def t4372 : CertTree := (.dual 30 [(1,p 0xaaaaaa418a1cc40c618b),(2,p 0x5555511cc50c6209),(2,p 0x2aa9e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t4372_ok : checkTreeNode 11 72 6 [0,1,5,4,3,0,0,0,0,2] [] [] t4372 = true := by
  decide +kernel
def t4371 : CertTree := (.advance 0 2 t13494)
theorem t4371_ok : checkTreeNode 11 72 6 [5,1,0,4,3,0,0,0,0,2] [] [] t4371 = true := by
  dsimp only [t4371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13494_ok]
  decide +kernel
def t4370 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628731068a310b),(2,p 0x2aaaa88e62863105883109),(2,p 0x1554f3c63143863107),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t4370_ok : checkTreeNode 11 72 6 [0,1,0,4,3,0,0,0,0,2] [5] [] t4370 = true := by
  decide +kernel
def t4369 : CertTree := (.branch false t13487 [(0,t13488),(3,t13489),(5,t13490),(6,t13491),(7,t13492),(8,t13493)])
theorem t4369_ok : checkTreeNode 11 72 6 [0,1,4,0,3,0,0,0,0,2] [] [] t4369 = true := by
  dsimp only [t4369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13487_ok,t13488_ok,t13489_ok,t13490_ok,t13491_ok,t13492_ok,t13493_ok]
  decide +kernel
def t1099 : CertTree := (.branch false t4370 [(0,t4371),(2,t4372),(5,t4373),(6,t4374),(7,t4375),(8,t4376)])
theorem t1099_ok : checkTreeNode 11 72 5 [0,1,0,4,3,0,0,0,0,2] [] [] t1099 = true := by
  dsimp only [t1099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4370_ok,t4371_ok,t4372_ok,t4373_ok,t4374_ok,t4375_ok,t4376_ok]
  decide +kernel
def t1098 : CertTree := (.advance 1 3 t4369)
theorem t1098_ok : checkTreeNode 11 72 5 [0,1,4,0,3,0,0,0,0,2] [] [] t1098 = true := by
  dsimp only [t1098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4369_ok]
  decide +kernel
end Pure11L72
