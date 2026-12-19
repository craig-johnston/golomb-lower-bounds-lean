import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208418 : CertTree := (.conflictDup 5 8 8 11)
theorem t208418_ok : checkTreeNode 12 85 16 [1,8,4,0,2,14,5,6,15,7,3] [] [] t208418 = true := by
  decide +kernel
def t208417 : CertTree := (.conflictDup 2 4 5 7)
theorem t208417_ok : checkTreeNode 12 85 16 [1,8,4,15,2,14,5,6,0,7,3] [] [] t208417 = true := by
  decide +kernel
def t208416 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208416_ok : checkTreeNode 12 85 16 [1,8,4,0,2,14,5,6,0,7,3] [15] [] t208416 = true := by
  decide +kernel
def t202235 : CertTree := (.conflictDup 5 7 8 11)
theorem t202235_ok : checkTreeNode 12 85 15 [1,7,4,0,2,14,5,13,10,6,3] [] [] t202235 = true := by
  decide +kernel
def t202234 : CertTree := (.conflictDup 3 5 8 10)
theorem t202234_ok : checkTreeNode 12 85 15 [1,7,4,14,2,0,5,13,10,6,3] [] [] t202234 = true := by
  decide +kernel
def t202233 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t202233_ok : checkTreeNode 12 85 15 [1,7,4,0,2,0,5,13,10,6,3] [14] [] t202233 = true := by
  decide +kernel
def t202232 : CertTree := (.conflictDup 5 7 8 10)
theorem t202232_ok : checkTreeNode 12 85 15 [1,7,4,0,2,14,5,10,13,6,3] [] [] t202232 = true := by
  decide +kernel
def t202231 : CertTree := (.conflictDup 0 5 6 9)
theorem t202231_ok : checkTreeNode 12 85 15 [1,7,4,14,2,0,5,10,13,6,3] [] [] t202231 = true := by
  decide +kernel
def t202230 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t202230_ok : checkTreeNode 12 85 15 [1,7,4,0,2,0,5,10,13,6,3] [14] [] t202230 = true := by
  decide +kernel
def t202229 : CertTree := (.dual 9 [(1,p 0x44831468a41852082902),(1,p 0x1a318a)] [])
theorem t202229_ok : checkTreeNode 12 85 15 [1,8,4,0,2,0,5,6,14,7,3] [] [] t202229 = true := by
  decide +kernel
def t202228 : CertTree := (.branch false t208416 [(3,t208417),(8,t208418)])
theorem t202228_ok : checkTreeNode 12 85 15 [1,8,4,0,2,14,5,6,0,7,3] [] [] t202228 = true := by
  dsimp only [t202228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208416_ok,t208417_ok,t208418_ok]
  decide +kernel
def t202227 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062863103186),(1,p 0x318c)] [])
theorem t202227_ok : checkTreeNode 12 85 15 [1,8,4,14,2,0,5,6,0,7,3] [] [] t202227 = true := by
  decide +kernel
def t202226 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t202226_ok : checkTreeNode 12 85 15 [1,8,4,0,2,0,5,6,0,7,3] [14] [] t202226 = true := by
  decide +kernel
def t202225 : CertTree := (.conflictDup 4 7 7 9)
theorem t202225_ok : checkTreeNode 12 85 15 [1,6,4,0,2,14,5,13,8,9,3] [] [] t202225 = true := by
  decide +kernel
def t202224 : CertTree := (.conflictDup 2 5 8 11)
theorem t202224_ok : checkTreeNode 12 85 15 [1,6,4,14,2,0,5,13,8,9,3] [] [] t202224 = true := by
  decide +kernel
def t202223 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t202223_ok : checkTreeNode 12 85 15 [1,6,4,0,2,0,5,13,8,9,3] [14] [] t202223 = true := by
  decide +kernel
def t188191 : CertTree := (.branch false t202233 [(3,t202234),(5,t202235)])
theorem t188191_ok : checkTreeNode 12 85 14 [1,7,4,0,2,0,5,13,10,6,3] [] [] t188191 = true := by
  dsimp only [t188191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202233_ok,t202234_ok,t202235_ok]
  decide +kernel
def t188190 : CertTree := (.dual 2 [(1,p 0x44841c2908)] [])
theorem t188190_ok : checkTreeNode 12 85 14 [1,7,4,0,2,13,5,0,10,6,3] [] [] t188190 = true := by
  decide +kernel
def t188189 : CertTree := (.conflictDup 2 5 8 11)
theorem t188189_ok : checkTreeNode 12 85 14 [1,7,4,13,2,0,5,0,10,6,3] [] [] t188189 = true := by
  decide +kernel
def t188188 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t188188_ok : checkTreeNode 12 85 14 [1,7,4,0,2,0,5,0,10,6,3] [13] [] t188188 = true := by
  decide +kernel
def t188187 : CertTree := (.branch false t202230 [(3,t202231),(5,t202232)])
theorem t188187_ok : checkTreeNode 12 85 14 [1,7,4,0,2,0,5,10,13,6,3] [] [] t188187 = true := by
  dsimp only [t188187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202230_ok,t202231_ok,t202232_ok]
  decide +kernel
def t188186 : CertTree := (.conflictDup 4 6 6 8)
theorem t188186_ok : checkTreeNode 12 85 14 [1,7,4,0,2,13,5,10,0,6,3] [] [] t188186 = true := by
  decide +kernel
def t188185 : CertTree := (.conflictDup 3 5 6 8)
theorem t188185_ok : checkTreeNode 12 85 14 [1,7,4,13,2,0,5,10,0,6,3] [] [] t188185 = true := by
  decide +kernel
def t188184 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t188184_ok : checkTreeNode 12 85 14 [1,7,4,0,2,0,5,10,0,6,3] [13] [] t188184 = true := by
  decide +kernel
def t188183 : CertTree := (.branch false t202226 [(3,t202227),(5,t202228),(8,t202229)])
theorem t188183_ok : checkTreeNode 12 85 14 [1,8,4,0,2,0,5,6,0,7,3] [] [] t188183 = true := by
  dsimp only [t188183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202226_ok,t202227_ok,t202228_ok,t202229_ok]
  decide +kernel
def t188182 : CertTree := (.branch false t202223 [(3,t202224),(5,t202225)])
theorem t188182_ok : checkTreeNode 12 85 14 [1,6,4,0,2,0,5,13,8,9,3] [] [] t188182 = true := by
  dsimp only [t188182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202223_ok,t202224_ok,t202225_ok]
  decide +kernel
def t188181 : CertTree := (.conflictDup 4 7 8 11)
theorem t188181_ok : checkTreeNode 12 85 14 [1,6,4,0,2,13,5,0,8,9,3] [] [] t188181 = true := by
  decide +kernel
def t188180 : CertTree := (.conflictDup 2 4 8 10)
theorem t188180_ok : checkTreeNode 12 85 14 [1,6,4,13,2,0,5,0,8,9,3] [] [] t188180 = true := by
  decide +kernel
def t188179 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t188179_ok : checkTreeNode 12 85 14 [1,6,4,0,2,0,5,0,8,9,3] [13] [] t188179 = true := by
  decide +kernel
def t188178 : CertTree := (.conflictDup 5 7 7 9)
theorem t188178_ok : checkTreeNode 12 85 14 [1,11,4,0,2,5,13,10,8,6,3] [] [] t188178 = true := by
  decide +kernel
def t188177 : CertTree := (.conflictDup 2 4 8 11)
theorem t188177_ok : checkTreeNode 12 85 14 [1,11,4,13,2,5,0,10,8,6,3] [] [] t188177 = true := by
  decide +kernel
def t188176 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t188176_ok : checkTreeNode 12 85 14 [1,11,4,0,2,5,0,10,8,6,3] [13] [] t188176 = true := by
  decide +kernel
def t188175 : CertTree := (.conflictDup 6 8 8 11)
theorem t188175_ok : checkTreeNode 12 85 14 [1,10,4,0,2,5,13,8,12,6,3] [] [] t188175 = true := by
  decide +kernel
def t188174 : CertTree := (.conflictDup 1 5 7 11)
theorem t188174_ok : checkTreeNode 12 85 14 [1,10,4,13,2,5,0,8,12,6,3] [] [] t188174 = true := by
  decide +kernel
def t188173 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t188173_ok : checkTreeNode 12 85 14 [1,10,4,0,2,5,0,8,12,6,3] [13] [] t188173 = true := by
  decide +kernel
def t188172 : CertTree := (.conflictDup 4 7 8 10)
theorem t188172_ok : checkTreeNode 12 85 14 [1,10,4,0,2,5,12,8,13,6,3] [] [] t188172 = true := by
  decide +kernel
def t188171 : CertTree := (.conflictDup 3 6 6 8)
theorem t188171_ok : checkTreeNode 12 85 14 [1,10,4,13,2,5,12,8,0,6,3] [] [] t188171 = true := by
  decide +kernel
def t188170 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t188170_ok : checkTreeNode 12 85 14 [1,10,4,0,2,5,12,8,0,6,3] [13] [] t188170 = true := by
  decide +kernel
def t188169 : CertTree := (.conflictDup 5 7 8 11)
theorem t188169_ok : checkTreeNode 12 85 14 [1,5,4,0,2,13,8,12,7,11,3] [] [] t188169 = true := by
  decide +kernel
def t188168 : CertTree := (.conflictDup 2 5 7 9)
theorem t188168_ok : checkTreeNode 12 85 14 [1,5,4,13,2,0,8,12,7,11,3] [] [] t188168 = true := by
  decide +kernel
def t188167 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t188167_ok : checkTreeNode 12 85 14 [1,5,4,0,2,0,8,12,7,11,3] [13] [] t188167 = true := by
  decide +kernel
def t161016 : CertTree := (.branch false t188188 [(3,t188189),(5,t188190),(7,t188191)])
theorem t161016_ok : checkTreeNode 12 85 13 [1,7,4,0,2,0,5,0,10,6,3] [] [] t161016 = true := by
  dsimp only [t161016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188188_ok,t188189_ok,t188190_ok,t188191_ok]
  decide +kernel
def t161015 : CertTree := (.branch false t188184 [(3,t188185),(5,t188186),(8,t188187)])
theorem t161015_ok : checkTreeNode 12 85 13 [1,7,4,0,2,0,5,10,0,6,3] [] [] t161015 = true := by
  dsimp only [t161015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188184_ok,t188185_ok,t188186_ok,t188187_ok]
  decide +kernel
def t161014 : CertTree := (.advance 0 3 t188183)
theorem t161014_ok : checkTreeNode 12 85 13 [1,8,4,0,2,0,5,6,0,7,3] [] [] t161014 = true := by
  dsimp only [t161014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188183_ok]
  decide +kernel
def t161013 : CertTree := (.branch false t188179 [(3,t188180),(5,t188181),(7,t188182)])
theorem t161013_ok : checkTreeNode 12 85 13 [1,6,4,0,2,0,5,0,8,9,3] [] [] t161013 = true := by
  dsimp only [t161013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188179_ok,t188180_ok,t188181_ok,t188182_ok]
  decide +kernel
def t161012 : CertTree := (.branch false t188176 [(3,t188177),(6,t188178)])
theorem t161012_ok : checkTreeNode 12 85 13 [1,11,4,0,2,5,0,10,8,6,3] [] [] t161012 = true := by
  dsimp only [t161012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188176_ok,t188177_ok,t188178_ok]
  decide +kernel
def t161011 : CertTree := (.branch false t188173 [(3,t188174),(6,t188175)])
theorem t161011_ok : checkTreeNode 12 85 13 [1,10,4,0,2,5,0,8,12,6,3] [] [] t161011 = true := by
  dsimp only [t161011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188173_ok,t188174_ok,t188175_ok]
  decide +kernel
def t161010 : CertTree := (.branch false t188170 [(3,t188171),(8,t188172)])
theorem t161010_ok : checkTreeNode 12 85 13 [1,10,4,0,2,5,12,8,0,6,3] [] [] t161010 = true := by
  dsimp only [t161010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188170_ok,t188171_ok,t188172_ok]
  decide +kernel
def t161009 : CertTree := (.conflictDup 1 3 3 5)
theorem t161009_ok : checkTreeNode 12 85 13 [1,10,4,12,2,5,0,8,0,6,3] [] [] t161009 = true := by
  decide +kernel
def t161008 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t161008_ok : checkTreeNode 12 85 13 [1,10,4,0,2,5,0,8,0,6,3] [12] [] t161008 = true := by
  decide +kernel
def t161007 : CertTree := (.branch false t188167 [(3,t188168),(5,t188169)])
theorem t161007_ok : checkTreeNode 12 85 13 [1,5,4,0,2,0,8,12,7,11,3] [] [] t161007 = true := by
  dsimp only [t161007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188167_ok,t188168_ok,t188169_ok]
  decide +kernel
def t161006 : CertTree := (.conflictDup 4 6 9 11)
theorem t161006_ok : checkTreeNode 12 85 13 [1,5,4,0,2,12,8,0,7,11,3] [] [] t161006 = true := by
  decide +kernel
def t161005 : CertTree := (.conflictDup 3 5 9 11)
theorem t161005_ok : checkTreeNode 12 85 13 [1,5,4,12,2,0,8,0,7,11,3] [] [] t161005 = true := by
  decide +kernel
def t161004 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t161004_ok : checkTreeNode 12 85 13 [1,5,4,0,2,0,8,0,7,11,3] [12] [] t161004 = true := by
  decide +kernel
def t161003 : CertTree := (.conflictDup 6 8 8 10)
theorem t161003_ok : checkTreeNode 12 85 13 [1,5,4,0,2,0,7,12,8,11,3] [] [] t161003 = true := by
  decide +kernel
def t161002 : CertTree := (.conflictDup 4 6 9 11)
theorem t161002_ok : checkTreeNode 12 85 13 [1,5,4,0,2,12,7,0,8,11,3] [] [] t161002 = true := by
  decide +kernel
def t161001 : CertTree := (.conflictDup 3 5 9 11)
theorem t161001_ok : checkTreeNode 12 85 13 [1,5,4,12,2,0,7,0,8,11,3] [] [] t161001 = true := by
  decide +kernel
def t161000 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t161000_ok : checkTreeNode 12 85 13 [1,5,4,0,2,0,7,0,8,11,3] [12] [] t161000 = true := by
  decide +kernel
def t122757 : CertTree := (.advance 0 3 t161016)
theorem t122757_ok : checkTreeNode 12 85 12 [1,7,4,0,2,0,5,0,10,6,3] [] [] t122757 = true := by
  dsimp only [t122757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161016_ok]
  decide +kernel
def t122756 : CertTree := (.advance 0 3 t161015)
theorem t122756_ok : checkTreeNode 12 85 12 [1,7,4,0,2,0,5,10,0,6,3] [] [] t122756 = true := by
  dsimp only [t122756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161015_ok]
  decide +kernel
def t122755 : CertTree := (.advance 1 3 t161014)
theorem t122755_ok : checkTreeNode 12 85 12 [1,8,4,0,2,0,5,6,0,7,3] [] [] t122755 = true := by
  dsimp only [t122755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161014_ok]
  decide +kernel
def t122754 : CertTree := (.advance 9 11 t161013)
theorem t122754_ok : checkTreeNode 12 85 12 [1,6,4,0,2,0,5,0,8,9,3] [] [] t122754 = true := by
  dsimp only [t122754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161013_ok]
  decide +kernel
def t122753 : CertTree := (.conflictDup 4 7 7 9)
theorem t122753_ok : checkTreeNode 12 85 12 [1,0,4,0,2,5,11,10,8,6,3] [] [] t122753 = true := by
  decide +kernel
def t122752 : CertTree := (.conflictDup 2 5 8 11)
theorem t122752_ok : checkTreeNode 12 85 12 [1,0,4,11,2,5,0,10,8,6,3] [] [] t122752 = true := by
  decide +kernel
def t122751 : CertTree := (.advance 0 2 t161012)
theorem t122751_ok : checkTreeNode 12 85 12 [1,11,4,0,2,5,0,10,8,6,3] [] [] t122751 = true := by
  dsimp only [t122751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161012_ok]
  decide +kernel
def t122750 : CertTree := (.dual 48 [(2,p 0x1724e610728f1883162882),(1,p 0x1320e60e728d1483122082),(2,p 0x1120e60e728d1083122082),(3,p 0x2239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t122750_ok : checkTreeNode 12 85 12 [1,0,4,0,2,5,0,10,8,6,3] [11] [] t122750 = true := by
  decide +kernel
def t122749 : CertTree := (.branch false t161008 [(3,t161009),(6,t161010),(8,t161011)])
theorem t122749_ok : checkTreeNode 12 85 12 [1,10,4,0,2,5,0,8,0,6,3] [] [] t122749 = true := by
  dsimp only [t122749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161008_ok,t161009_ok,t161010_ok,t161011_ok]
  decide +kernel
def t122748 : CertTree := (.branch false t161004 [(3,t161005),(5,t161006),(7,t161007)])
theorem t122748_ok : checkTreeNode 12 85 12 [1,5,4,0,2,0,8,0,7,11,3] [] [] t122748 = true := by
  dsimp only [t122748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161004_ok,t161005_ok,t161006_ok,t161007_ok]
  decide +kernel
def t122747 : CertTree := (.dual 9 [(1,p 0x5cb5245a9044831468a41852082902),(2,p 0xa528318c)] [])
theorem t122747_ok : checkTreeNode 12 85 12 [1,5,4,0,2,0,8,11,7,0,3] [] [] t122747 = true := by
  decide +kernel
def t122746 : CertTree := (.dual 10000 [(1111,p 0x2e5a924c941c68a41852082902),(5556,p 0xa5284210)] [])
theorem t122746_ok : checkTreeNode 12 85 12 [1,5,4,0,2,11,8,0,7,0,3] [] [] t122746 = true := by
  decide +kernel
def t122745 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t122745_ok : checkTreeNode 12 85 12 [1,5,4,11,2,0,8,0,7,0,3] [] [] t122745 = true := by
  decide +kernel
def t122744 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t122744_ok : checkTreeNode 12 85 12 [1,5,4,0,2,0,8,0,7,0,3] [11] [] t122744 = true := by
  decide +kernel
def t122743 : CertTree := (.branch false t161000 [(3,t161001),(5,t161002),(7,t161003)])
theorem t122743_ok : checkTreeNode 12 85 12 [1,5,4,0,2,0,7,0,8,11,3] [] [] t122743 = true := by
  dsimp only [t122743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161000_ok,t161001_ok,t161002_ok,t161003_ok]
  decide +kernel
def t122742 : CertTree := (.dual 9 [(1,p 0x5cb5245a9044831468a41852082902),(2,p 0xa528318c)] [])
theorem t122742_ok : checkTreeNode 12 85 12 [1,5,4,0,2,0,7,11,8,0,3] [] [] t122742 = true := by
  decide +kernel
def t122741 : CertTree := (.dual 10005 [(667,p 0xb96a4972d0712830941478e41872083102),(2000,p 0xb5284210),(333,p 0x5a94)] [])
theorem t122741_ok : checkTreeNode 12 85 12 [1,5,4,0,2,11,7,0,8,0,3] [] [] t122741 = true := by
  decide +kernel
def t122740 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t122740_ok : checkTreeNode 12 85 12 [1,5,4,11,2,0,7,0,8,0,3] [] [] t122740 = true := by
  decide +kernel
def t122739 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t122739_ok : checkTreeNode 12 85 12 [1,5,4,0,2,0,7,0,8,0,3] [11] [] t122739 = true := by
  decide +kernel
def t85719 : CertTree := (.advance 1 3 t122757)
theorem t85719_ok : checkTreeNode 12 85 11 [1,7,4,0,2,0,5,0,10,6,3] [] [] t85719 = true := by
  dsimp only [t85719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122757_ok]
  decide +kernel
def t85718 : CertTree := (.advance 1 3 t122756)
theorem t85718_ok : checkTreeNode 12 85 11 [1,7,4,0,2,0,5,10,0,6,3] [] [] t85718 = true := by
  dsimp only [t85718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122756_ok]
  decide +kernel
def t85717 : CertTree := (.conflictDup 0 3 4 6)
theorem t85717_ok : checkTreeNode 12 85 11 [1,7,4,0,2,10,5,0,0,6,3] [] [] t85717 = true := by
  decide +kernel
def t85716 : CertTree := (.conflictDup 0 3 3 5)
theorem t85716_ok : checkTreeNode 12 85 11 [1,7,4,10,2,0,5,0,0,6,3] [] [] t85716 = true := by
  decide +kernel
def t85715 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t85715_ok : checkTreeNode 12 85 11 [1,7,4,0,2,0,5,0,0,6,3] [10] [] t85715 = true := by
  decide +kernel
def t85714 : CertTree := (.advance 6 8 t122755)
theorem t85714_ok : checkTreeNode 12 85 11 [1,8,4,0,2,0,5,6,0,7,3] [] [] t85714 = true := by
  dsimp only [t85714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122755_ok]
  decide +kernel
def t85713 : CertTree := (.advance 0 3 t122754)
theorem t85713_ok : checkTreeNode 12 85 11 [1,6,4,0,2,0,5,0,8,9,3] [] [] t85713 = true := by
  dsimp only [t85713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122754_ok]
  decide +kernel
def t85712 : CertTree := (.branch false t122750 [(1,t122751),(3,t122752),(6,t122753)])
theorem t85712_ok : checkTreeNode 12 85 11 [1,0,4,0,2,5,0,10,8,6,3] [] [] t85712 = true := by
  dsimp only [t85712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122750_ok,t122751_ok,t122752_ok,t122753_ok]
  decide +kernel
def t85711 : CertTree := (.conflictDup 4 7 8 11)
theorem t85711_ok : checkTreeNode 12 85 11 [1,0,4,0,2,5,10,0,8,6,3] [] [] t85711 = true := by
  decide +kernel
def t85710 : CertTree := (.conflictDup 3 6 8 11)
theorem t85710_ok : checkTreeNode 12 85 11 [1,0,4,10,2,5,0,0,8,6,3] [] [] t85710 = true := by
  decide +kernel
def t85709 : CertTree := (.conflictDup 1 3 8 10)
theorem t85709_ok : checkTreeNode 12 85 11 [1,10,4,0,2,5,0,0,8,6,3] [] [] t85709 = true := by
  decide +kernel
def t85708 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t85708_ok : checkTreeNode 12 85 11 [1,0,4,0,2,5,0,0,8,6,3] [10] [] t85708 = true := by
  decide +kernel
def t85707 : CertTree := (.dual 6 [(1,p 0x1120e610728d18830e1882)] [])
theorem t85707_ok : checkTreeNode 12 85 11 [1,0,4,0,2,5,0,8,10,6,3] [] [] t85707 = true := by
  decide +kernel
def t85706 : CertTree := (.dual 33 [(1,p 0x5cb4a05a4e2d261692911c831a3082),(3,p 0xb96940d18830e1882)] [])
theorem t85706_ok : checkTreeNode 12 85 11 [1,0,4,0,2,5,10,8,0,6,3] [] [] t85706 = true := by
  decide +kernel
def t85705 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t85705_ok : checkTreeNode 12 85 11 [1,0,4,10,2,5,0,8,0,6,3] [] [] t85705 = true := by
  decide +kernel
def t85704 : CertTree := (.advance 0 2 t122749)
theorem t85704_ok : checkTreeNode 12 85 11 [1,10,4,0,2,5,0,8,0,6,3] [] [] t85704 = true := by
  dsimp only [t85704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122749_ok]
  decide +kernel
def t85703 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t85703_ok : checkTreeNode 12 85 11 [1,0,4,0,2,5,0,8,0,6,3] [10] [] t85703 = true := by
  decide +kernel
def t85702 : CertTree := (.branch false t122744 [(3,t122745),(5,t122746),(7,t122747),(9,t122748)])
theorem t85702_ok : checkTreeNode 12 85 11 [1,5,4,0,2,0,8,0,7,0,3] [] [] t85702 = true := by
  dsimp only [t85702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122744_ok,t122745_ok,t122746_ok,t122747_ok,t122748_ok]
  decide +kernel
def t85701 : CertTree := (.branch false t122739 [(3,t122740),(5,t122741),(7,t122742),(9,t122743)])
theorem t85701_ok : checkTreeNode 12 85 11 [1,5,4,0,2,0,7,0,8,0,3] [] [] t85701 = true := by
  dsimp only [t85701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122739_ok,t122740_ok,t122741_ok,t122742_ok,t122743_ok]
  decide +kernel
def t49778 : CertTree := (.branch false t85715 [(3,t85716),(5,t85717),(7,t85718),(8,t85719)])
theorem t49778_ok : checkTreeNode 12 85 10 [1,7,4,0,2,0,5,0,0,6,3] [] [] t49778 = true := by
  dsimp only [t49778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85715_ok,t85716_ok,t85717_ok,t85718_ok,t85719_ok]
  decide +kernel
def t49777 : CertTree := (.advance 9 11 t85714)
theorem t49777_ok : checkTreeNode 12 85 10 [1,8,4,0,2,0,5,6,0,7,3] [] [] t49777 = true := by
  dsimp only [t49777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85714_ok]
  decide +kernel
def t49776 : CertTree := (.advance 1 3 t85713)
theorem t49776_ok : checkTreeNode 12 85 10 [1,6,4,0,2,0,5,0,8,9,3] [] [] t49776 = true := by
  dsimp only [t49776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85713_ok]
  decide +kernel
def t49775 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831468a41852082902),(1,p 0xa528318c)] [])
theorem t49775_ok : checkTreeNode 12 85 10 [1,6,4,0,2,0,5,9,8,0,3] [] [] t49775 = true := by
  decide +kernel
def t49774 : CertTree := (.conflictDup 0 3 4 6)
theorem t49774_ok : checkTreeNode 12 85 10 [1,6,4,0,2,9,5,0,8,0,3] [] [] t49774 = true := by
  decide +kernel
def t49773 : CertTree := (.conflictDup 0 3 3 5)
theorem t49773_ok : checkTreeNode 12 85 10 [1,6,4,9,2,0,5,0,8,0,3] [] [] t49773 = true := by
  decide +kernel
def t49772 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t49772_ok : checkTreeNode 12 85 10 [1,6,4,0,2,0,5,0,8,0,3] [9] [] t49772 = true := by
  decide +kernel
def t49771 : CertTree := (.branch false t85708 [(1,t85709),(3,t85710),(6,t85711),(7,t85712)])
theorem t49771_ok : checkTreeNode 12 85 10 [1,0,4,0,2,5,0,0,8,6,3] [] [] t49771 = true := by
  dsimp only [t49771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85708_ok,t85709_ok,t85710_ok,t85711_ok,t85712_ok]
  decide +kernel
def t49770 : CertTree := (.branch false t85703 [(1,t85704),(3,t85705),(6,t85706),(8,t85707)])
theorem t49770_ok : checkTreeNode 12 85 10 [1,0,4,0,2,5,0,8,0,6,3] [] [] t49770 = true := by
  dsimp only [t49770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85703_ok,t85704_ok,t85705_ok,t85706_ok,t85707_ok]
  decide +kernel
def t49769 : CertTree := (.dual 16 [(1,p 0x1320e610728d18830e1882),(2,p 0x111ce60e728d14830e1882),(1,p 0x1ce70e1882)] [])
theorem t49769_ok : checkTreeNode 12 85 10 [1,0,4,0,2,5,0,9,6,8,3] [] [] t49769 = true := by
  decide +kernel
def t49768 : CertTree := (.conflictDup 5 7 8 10)
theorem t49768_ok : checkTreeNode 12 85 10 [1,0,4,0,2,5,9,0,6,8,3] [] [] t49768 = true := by
  decide +kernel
def t49767 : CertTree := (.conflictDup 3 5 9 11)
theorem t49767_ok : checkTreeNode 12 85 10 [1,0,4,9,2,5,0,0,6,8,3] [] [] t49767 = true := by
  decide +kernel
def t49766 : CertTree := (.conflictDup 0 3 8 10)
theorem t49766_ok : checkTreeNode 12 85 10 [1,9,4,0,2,5,0,0,6,8,3] [] [] t49766 = true := by
  decide +kernel
def t49765 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t49765_ok : checkTreeNode 12 85 10 [1,0,4,0,2,5,0,0,6,8,3] [9] [] t49765 = true := by
  decide +kernel
def t49764 : CertTree := (.dual 10003 [(571,p 0x1320e610728d1883162882),(858,p 0x1320e610728d14830e1882),(1000,p 0xa1082)] [])
theorem t49764_ok : checkTreeNode 12 85 10 [1,0,4,0,2,5,0,6,9,8,3] [] [] t49764 = true := by
  decide +kernel
def t49763 : CertTree := (.dual 10005 [(667,p 0x5cb4a05a4e2d261692911c831a3082),(1333,p 0xa1082)] [])
theorem t49763_ok : checkTreeNode 12 85 10 [1,0,4,0,2,5,9,6,0,8,3] [] [] t49763 = true := by
  decide +kernel
def t49762 : CertTree := (.conflictDup 3 5 9 11)
theorem t49762_ok : checkTreeNode 12 85 10 [1,0,4,9,2,5,0,6,0,8,3] [] [] t49762 = true := by
  decide +kernel
def t49761 : CertTree := (.dual 10 [(1,p 0x5cb4a0990730839468c41852082902),(3,p 0x94a439ce)] [])
theorem t49761_ok : checkTreeNode 12 85 10 [1,9,4,0,2,5,0,6,0,8,3] [] [] t49761 = true := by
  decide +kernel
def t49760 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t49760_ok : checkTreeNode 12 85 10 [1,0,4,0,2,5,0,6,0,8,3] [9] [] t49760 = true := by
  decide +kernel
def t49759 : CertTree := (.advance 0 3 t85702)
theorem t49759_ok : checkTreeNode 12 85 10 [1,5,4,0,2,0,8,0,7,0,3] [] [] t49759 = true := by
  dsimp only [t49759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85702_ok]
  decide +kernel
def t49758 : CertTree := (.advance 0 3 t85701)
theorem t49758_ok : checkTreeNode 12 85 10 [1,5,4,0,2,0,7,0,8,0,3] [] [] t49758 = true := by
  dsimp only [t49758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85701_ok]
  decide +kernel
def t25792 : CertTree := (.dual 10000 [(833,p 0x88e628b14830e1882),(1667,p 0x78c628b14830e1882)] [])
theorem t25792_ok : checkTreeNode 12 85 9 [1,0,4,0,2,0,5,7,8,6,3] [] [] t25792 = true := by
  decide +kernel
def t25791 : CertTree := (.dual 10009 [(125,p 0x5cb4a05a4e2d2616929120831e3882),(188,p 0x5cb4a05a4e2d2614929120831e3882),(125,p 0x5cb4a05a4e2d261492911c831a3082),(1250,p 0x5a5214840e1882)] [])
theorem t25791_ok : checkTreeNode 12 85 9 [1,0,4,0,2,8,5,7,0,6,3] [] [] t25791 = true := by
  decide +kernel
def t25790 : CertTree := (.conflictDup 2 4 6 8)
theorem t25790_ok : checkTreeNode 12 85 9 [1,0,4,8,2,0,5,7,0,6,3] [] [] t25790 = true := by
  decide +kernel
def t25789 : CertTree := (.conflictDup 0 2 9 11)
theorem t25789_ok : checkTreeNode 12 85 9 [1,8,4,0,2,0,5,7,0,6,3] [] [] t25789 = true := by
  decide +kernel
def t25788 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t25788_ok : checkTreeNode 12 85 9 [1,0,4,0,2,0,5,7,0,6,3] [8] [] t25788 = true := by
  decide +kernel
def t25787 : CertTree := (.advance 9 11 t49778)
theorem t25787_ok : checkTreeNode 12 85 9 [1,7,4,0,2,0,5,0,0,6,3] [] [] t25787 = true := by
  dsimp only [t25787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49778_ok]
  decide +kernel
def t25786 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t25786_ok : checkTreeNode 12 85 9 [1,0,4,0,2,0,5,6,8,7,3] [] [] t25786 = true := by
  decide +kernel
def t25785 : CertTree := (.conflictDup 4 6 9 11)
theorem t25785_ok : checkTreeNode 12 85 9 [1,0,4,0,2,8,5,6,0,7,3] [] [] t25785 = true := by
  decide +kernel
def t25784 : CertTree := (.conflictDup 3 5 9 11)
theorem t25784_ok : checkTreeNode 12 85 9 [1,0,4,8,2,0,5,6,0,7,3] [] [] t25784 = true := by
  decide +kernel
def t25783 : CertTree := (.advance 0 2 t49777)
theorem t25783_ok : checkTreeNode 12 85 9 [1,8,4,0,2,0,5,6,0,7,3] [] [] t25783 = true := by
  dsimp only [t25783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49777_ok]
  decide +kernel
def t25782 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t25782_ok : checkTreeNode 12 85 9 [1,0,4,0,2,0,5,6,0,7,3] [8] [] t25782 = true := by
  decide +kernel
def t25781 : CertTree := (.conflictDup 0 3 9 11)
theorem t25781_ok : checkTreeNode 12 85 9 [1,6,4,0,2,0,5,0,0,8,3] [] [] t25781 = true := by
  decide +kernel
def t25780 : CertTree := (.branch false t49772 [(3,t49773),(5,t49774),(7,t49775),(9,t49776)])
theorem t25780_ok : checkTreeNode 12 85 9 [1,6,4,0,2,0,5,0,8,0,3] [] [] t25780 = true := by
  dsimp only [t25780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49772_ok,t49773_ok,t49774_ok,t49775_ok,t49776_ok]
  decide +kernel
def t25779 : CertTree := (.dual 9 [(1,p 0x175cb4a0524e44831468a41852082902),(1,p 0x1725291a318a)] [])
theorem t25779_ok : checkTreeNode 12 85 9 [1,6,4,0,2,0,5,8,0,0,3] [] [] t25779 = true := by
  decide +kernel
def t25778 : CertTree := (.conflictDup 1 3 4 6)
theorem t25778_ok : checkTreeNode 12 85 9 [1,6,4,0,2,8,5,0,0,0,3] [] [] t25778 = true := by
  decide +kernel
def t25777 : CertTree := (.conflictDup 1 3 3 5)
theorem t25777_ok : checkTreeNode 12 85 9 [1,6,4,8,2,0,5,0,0,0,3] [] [] t25777 = true := by
  decide +kernel
def t25776 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t25776_ok : checkTreeNode 12 85 9 [1,6,4,0,2,0,5,0,0,0,3] [8] [] t25776 = true := by
  decide +kernel
def t25775 : CertTree := (.advance 9 11 t49771)
theorem t25775_ok : checkTreeNode 12 85 9 [1,0,4,0,2,5,0,0,8,6,3] [] [] t25775 = true := by
  dsimp only [t25775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49771_ok]
  decide +kernel
def t25774 : CertTree := (.advance 9 11 t49770)
theorem t25774_ok : checkTreeNode 12 85 9 [1,0,4,0,2,5,0,8,0,6,3] [] [] t25774 = true := by
  dsimp only [t25774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49770_ok]
  decide +kernel
def t25773 : CertTree := (.dual 10009 [(125,p 0xbae5a0e2d0616829120831e3882),(188,p 0xbae5a0e2d0614829120831e3882),(125,p 0xbae5a0e2d061482911c831a3082),(1250,p 0xba2420e14840e1882)] [])
theorem t25773_ok : checkTreeNode 12 85 9 [1,0,4,0,2,5,8,0,0,6,3] [] [] t25773 = true := by
  decide +kernel
def t25772 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t25772_ok : checkTreeNode 12 85 9 [1,0,4,8,2,5,0,0,0,6,3] [] [] t25772 = true := by
  decide +kernel
def t25771 : CertTree := (.conflictDup 0 2 9 11)
theorem t25771_ok : checkTreeNode 12 85 9 [1,8,4,0,2,5,0,0,0,6,3] [] [] t25771 = true := by
  decide +kernel
def t25770 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t25770_ok : checkTreeNode 12 85 9 [1,0,4,0,2,5,0,0,0,6,3] [8] [] t25770 = true := by
  decide +kernel
def t25769 : CertTree := (.branch false t49765 [(1,t49766),(3,t49767),(6,t49768),(7,t49769)])
theorem t25769_ok : checkTreeNode 12 85 9 [1,0,4,0,2,5,0,0,6,8,3] [] [] t25769 = true := by
  dsimp only [t25769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49765_ok,t49766_ok,t49767_ok,t49768_ok,t49769_ok]
  decide +kernel
def t25768 : CertTree := (.dual 10002 [(543,p 0x172d4916a41324e612728d1883162882),(399,p 0x172d4916a41320e610728d18830e1882),(435,p 0x172d4916a4111ce60e728d14830e1882),(580,p 0x2e52921ce70e1882)] [])
theorem t25768_ok : checkTreeNode 12 85 9 [1,0,4,0,2,5,0,8,6,0,3] [] [] t25768 = true := by
  decide +kernel
def t25767 : CertTree := (.dual 10007 [(455,p 0x172d492e5a0e2d061482911c831e3882),(1136,p 0x172d4922420e14840e1882)] [])
theorem t25767_ok : checkTreeNode 12 85 9 [1,0,4,0,2,5,8,0,6,0,3] [] [] t25767 = true := by
  decide +kernel
def t25766 : CertTree := (.dual 48 [(2,p 0xb96a4975c939841ca1ce4162882),(1,p 0x5cb524ba641cc1ce5122082),(2,p 0x5cb524ba241cc1ce5122082),(3,p 0x2e5a924511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t25766_ok : checkTreeNode 12 85 9 [1,0,4,8,2,5,0,0,6,0,3] [] [] t25766 = true := by
  decide +kernel
def t25765 : CertTree := (.dual 10000 [(769,p 0x172d492ea92730939478c41862083102),(1539,p 0x1729492239ce)] [])
theorem t25765_ok : checkTreeNode 12 85 9 [1,8,4,0,2,5,0,0,6,0,3] [] [] t25765 = true := by
  decide +kernel
def t25764 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t25764_ok : checkTreeNode 12 85 9 [1,0,4,0,2,5,0,0,6,0,3] [8] [] t25764 = true := by
  decide +kernel
def t25763 : CertTree := (.branch false t49760 [(1,t49761),(3,t49762),(6,t49763),(8,t49764)])
theorem t25763_ok : checkTreeNode 12 85 9 [1,0,4,0,2,5,0,6,0,8,3] [] [] t25763 = true := by
  dsimp only [t25763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49760_ok,t49761_ok,t49762_ok,t49763_ok,t49764_ok]
  decide +kernel
def t25762 : CertTree := (.dual 40 [(3,p 0x172d4916a41324e610728d1883162882),(2,p 0x172d4916a41324e610728d14830e1882),(4,p 0x294a0a1082)] [])
theorem t25762_ok : checkTreeNode 12 85 9 [1,0,4,0,2,5,0,6,8,0,3] [] [] t25762 = true := by
  decide +kernel
def t25761 : CertTree := (.dual 9998 [(294,p 0x175cb4a05a4e29261492911c831a3082),(294,p 0x175cb4a0524e252612928f18831a3082),(588,p 0xbae4a5018840e1882),(883,p 0x1725290a1082),(882,p 0x5294)] [])
theorem t25761_ok : checkTreeNode 12 85 9 [1,0,4,0,2,5,8,6,0,0,3] [] [] t25761 = true := by
  decide +kernel
def t25760 : CertTree := (.dual 48 [(2,p 0xbae5a505c939841ca1ce4162882),(1,p 0x5d72d282641cc1ce5122082),(2,p 0x5d72d282241cc1ce5122082),(3,p 0xb9694911ce60e1882),(1,p 0x5a941ce70a1082)] [])
theorem t25760_ok : checkTreeNode 12 85 9 [1,0,4,8,2,5,0,6,0,0,3] [] [] t25760 = true := by
  decide +kernel
def t25759 : CertTree := (.dual 10001 [(357,p 0x175cb4a0b92730939478c41862083102),(536,p 0x175cb4a0990730839468c41852082902),(357,p 0x174c94a039ce),(1607,p 0x5c94a439ce)] [])
theorem t25759_ok : checkTreeNode 12 85 9 [1,8,4,0,2,5,0,6,0,0,3] [] [] t25759 = true := by
  decide +kernel
def t25758 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f1883162882),(1,p 0x2eb96941320e60e728d1483122082),(2,p 0x2eb96941120e60e728d1083122082),(3,p 0x172d292239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t25758_ok : checkTreeNode 12 85 9 [1,0,4,0,2,5,0,6,0,0,3] [8] [] t25758 = true := by
  decide +kernel
def t25757 : CertTree := (.dual 1 [(1,p 0x113c63182108)] [])
theorem t25757_ok : checkTreeNode 12 85 9 [1,5,4,0,2,0,0,0,7,8,3] [] [] t25757 = true := by
  decide +kernel
def t25756 : CertTree := (.dual 10001 [(769,p 0x172d4916a41344831468a41852082902),(385,p 0x172d4916a4133c731458a41852082902),(1538,p 0xb52879a318a),(1154,p 0x39ce)] [])
theorem t25756_ok : checkTreeNode 12 85 9 [1,5,4,0,2,0,0,8,7,0,3] [] [] t25756 = true := by
  decide +kernel
def t25755 : CertTree := (.advance 1 3 t49759)
theorem t25755_ok : checkTreeNode 12 85 9 [1,5,4,0,2,0,8,0,7,0,3] [] [] t25755 = true := by
  dsimp only [t25755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49759_ok]
  decide +kernel
def t25754 : CertTree := (.conflictDup 0 3 4 6)
theorem t25754_ok : checkTreeNode 12 85 9 [1,5,4,0,2,8,0,0,7,0,3] [] [] t25754 = true := by
  decide +kernel
def t25753 : CertTree := (.conflictDup 0 3 3 5)
theorem t25753_ok : checkTreeNode 12 85 9 [1,5,4,8,2,0,0,0,7,0,3] [] [] t25753 = true := by
  decide +kernel
def t25752 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e5a925d144731468841842082102),(3,p 0x2e5a924513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t25752_ok : checkTreeNode 12 85 9 [1,5,4,0,2,0,0,0,7,0,3] [8] [] t25752 = true := by
  decide +kernel
def t25751 : CertTree := (.dual 10003 [(435,p 0xbae4a0e44831468a41852082902),(435,p 0xba6420e3c731458a41852082902),(2608,p 0x2642103463142108),(2609,p 0x264210)] [])
theorem t25751_ok : checkTreeNode 12 85 9 [1,5,4,0,2,0,7,0,0,8,3] [] [] t25751 = true := by
  decide +kernel
def t25750 : CertTree := (.advance 1 3 t49758)
theorem t25750_ok : checkTreeNode 12 85 9 [1,5,4,0,2,0,7,0,8,0,3] [] [] t25750 = true := by
  dsimp only [t25750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49758_ok]
  decide +kernel
def t25749 : CertTree := (.dual 10000 [(1111,p 0x175cb4a04a4e44831468a41852082902),(1667,p 0x5c94a4318c),(555,p 0x94a4318c)] [])
theorem t25749_ok : checkTreeNode 12 85 9 [1,5,4,0,2,0,7,8,0,0,3] [] [] t25749 = true := by
  decide +kernel
def t25748 : CertTree := (.conflictDup 0 3 4 6)
theorem t25748_ok : checkTreeNode 12 85 9 [1,5,4,0,2,8,7,0,0,0,3] [] [] t25748 = true := by
  decide +kernel
def t25747 : CertTree := (.conflictDup 0 3 3 5)
theorem t25747_ok : checkTreeNode 12 85 9 [1,5,4,8,2,0,7,0,0,0,3] [] [] t25747 = true := by
  decide +kernel
def t25746 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t25746_ok : checkTreeNode 12 85 9 [1,5,4,0,2,0,7,0,0,0,3] [8] [] t25746 = true := by
  decide +kernel
def t12652 : CertTree := (.dual 4 [(1,p 0x4c941c78e628b14830e1882)] [])
theorem t12652_ok : checkTreeNode 12 85 8 [1,0,4,0,2,0,5,0,7,6,3] [] [] t12652 = true := by
  decide +kernel
def t12651 : CertTree := (.branch false t25788 [(1,t25789),(3,t25790),(5,t25791),(8,t25792)])
theorem t12651_ok : checkTreeNode 12 85 8 [1,0,4,0,2,0,5,7,0,6,3] [] [] t12651 = true := by
  dsimp only [t12651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25788_ok,t25789_ok,t25790_ok,t25791_ok,t25792_ok]
  decide +kernel
def t12650 : CertTree := (.conflictDup 4 6 9 11)
theorem t12650_ok : checkTreeNode 12 85 8 [1,0,4,0,2,7,5,0,0,6,3] [] [] t12650 = true := by
  decide +kernel
def t12649 : CertTree := (.conflictDup 3 5 9 11)
theorem t12649_ok : checkTreeNode 12 85 8 [1,0,4,7,2,0,5,0,0,6,3] [] [] t12649 = true := by
  decide +kernel
def t12648 : CertTree := (.advance 0 2 t25787)
theorem t12648_ok : checkTreeNode 12 85 8 [1,7,4,0,2,0,5,0,0,6,3] [] [] t12648 = true := by
  dsimp only [t12648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25787_ok]
  decide +kernel
def t12647 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t12647_ok : checkTreeNode 12 85 8 [1,0,4,0,2,0,5,0,0,6,3] [7] [] t12647 = true := by
  decide +kernel
def t12646 : CertTree := (.branch false t25782 [(1,t25783),(3,t25784),(5,t25785),(8,t25786)])
theorem t12646_ok : checkTreeNode 12 85 8 [1,0,4,0,2,0,5,6,0,7,3] [] [] t12646 = true := by
  dsimp only [t12646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25782_ok,t25783_ok,t25784_ok,t25785_ok,t25786_ok]
  decide +kernel
def t12645 : CertTree := (.dual 10002 [(93,p 0x172d4916a40b51c992628f1883162882),(561,p 0x172d4916a40b51c990628f1883162882),(94,p 0x172d4916a40b51c990628f1483162882),(327,p 0x172d491e398a14840e1882),(514,p 0x172d491a318a14840e1882),(93,p 0x172d491a318a14840a1082),(94,p 0x1729490a1082),(280,p 0x1084)] [])
theorem t12645_ok : checkTreeNode 12 85 8 [1,0,4,0,2,0,5,6,7,0,3] [] [] t12645 = true := by
  decide +kernel
def t12644 : CertTree := (.dual 40 [(1,p 0x175cb4a05a4e2d2614929120831e3882),(2,p 0x5d72d2812938d1483122082),(4,p 0x2e5a5214840e1882)] [])
theorem t12644_ok : checkTreeNode 12 85 8 [1,0,4,0,2,7,5,6,0,0,3] [] [] t12644 = true := by
  decide +kernel
def t12643 : CertTree := (.conflictDup 2 4 6 8)
theorem t12643_ok : checkTreeNode 12 85 8 [1,0,4,7,2,0,5,6,0,0,3] [] [] t12643 = true := by
  decide +kernel
def t12642 : CertTree := (.conflictDup 1 3 6 8)
theorem t12642_ok : checkTreeNode 12 85 8 [1,7,4,0,2,0,5,6,0,0,3] [] [] t12642 = true := by
  decide +kernel
def t12641 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f1883162882),(1,p 0x2eb96940949c88e628d1483122082),(2,p 0x175cb4a088e628d1083122082),(3,p 0x172d291e318a14840e1882),(1,p 0xb528318c10840a1082)] [])
theorem t12641_ok : checkTreeNode 12 85 8 [1,0,4,0,2,0,5,6,0,0,3] [7] [] t12641 = true := by
  decide +kernel
def t12640 : CertTree := (.branch false t25776 [(3,t25777),(5,t25778),(7,t25779),(8,t25780),(9,t25781)])
theorem t12640_ok : checkTreeNode 12 85 8 [1,6,4,0,2,0,5,0,0,0,3] [] [] t12640 = true := by
  dsimp only [t12640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25776_ok,t25777_ok,t25778_ok,t25779_ok,t25780_ok,t25781_ok]
  decide +kernel
def t12639 : CertTree := (.branch false t25770 [(1,t25771),(3,t25772),(6,t25773),(7,t25774),(8,t25775)])
theorem t12639_ok : checkTreeNode 12 85 8 [1,0,4,0,2,5,0,0,0,6,3] [] [] t12639 = true := by
  dsimp only [t12639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25770_ok,t25771_ok,t25772_ok,t25773_ok,t25774_ok,t25775_ok]
  decide +kernel
def t12638 : CertTree := (.branch false t25764 [(1,t25765),(3,t25766),(6,t25767),(7,t25768),(9,t25769)])
theorem t12638_ok : checkTreeNode 12 85 8 [1,0,4,0,2,5,0,0,6,0,3] [] [] t12638 = true := by
  dsimp only [t12638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25764_ok,t25765_ok,t25766_ok,t25767_ok,t25768_ok,t25769_ok]
  decide +kernel
def t12637 : CertTree := (.branch false t25758 [(1,t25759),(3,t25760),(6,t25761),(8,t25762),(9,t25763)])
theorem t12637_ok : checkTreeNode 12 85 8 [1,0,4,0,2,5,0,6,0,0,3] [] [] t12637 = true := by
  dsimp only [t12637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25758_ok,t25759_ok,t25760_ok,t25761_ok,t25762_ok,t25763_ok]
  decide +kernel
def t12636 : CertTree := (.conflictDup 0 3 9 11)
theorem t12636_ok : checkTreeNode 12 85 8 [1,5,4,0,2,0,0,0,0,7,3] [] [] t12636 = true := by
  decide +kernel
def t12635 : CertTree := (.branch false t25752 [(3,t25753),(5,t25754),(6,t25755),(7,t25756),(9,t25757)])
theorem t12635_ok : checkTreeNode 12 85 8 [1,5,4,0,2,0,0,0,7,0,3] [] [] t12635 = true := by
  dsimp only [t12635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25752_ok,t25753_ok,t25754_ok,t25755_ok,t25756_ok,t25757_ok]
  decide +kernel
def t12634 : CertTree := (.dual 9 [(1,p 0x2eb96941344831468a41852082902),(2,p 0x1525291e318c)] [])
theorem t12634_ok : checkTreeNode 12 85 8 [1,5,4,0,2,0,0,7,0,0,3] [] [] t12634 = true := by
  decide +kernel
def t12633 : CertTree := (.branch false t25746 [(3,t25747),(5,t25748),(7,t25749),(8,t25750),(9,t25751)])
theorem t12633_ok : checkTreeNode 12 85 8 [1,5,4,0,2,0,7,0,0,0,3] [] [] t12633 = true := by
  dsimp only [t12633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25746_ok,t25747_ok,t25748_ok,t25749_ok,t25750_ok,t25751_ok]
  decide +kernel
def t12632 : CertTree := (.conflictDup 1 3 4 6)
theorem t12632_ok : checkTreeNode 12 85 8 [1,5,4,0,2,7,0,0,0,0,3] [] [] t12632 = true := by
  decide +kernel
def t12631 : CertTree := (.conflictDup 1 3 3 5)
theorem t12631_ok : checkTreeNode 12 85 8 [1,5,4,7,2,0,0,0,0,0,3] [] [] t12631 = true := by
  decide +kernel
def t12630 : CertTree := (.dual 48 [(2,p 0x5d75d74c831478c41852082902),(1,p 0x5d75d344731468a41842082102),(2,p 0x5d75d144731468841842082102),(3,p 0x5d74513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t12630_ok : checkTreeNode 12 85 8 [1,5,4,0,2,0,0,0,0,0,3] [7] [] t12630 = true := by
  decide +kernel
def t5446 : CertTree := (.branch false t12647 [(1,t12648),(3,t12649),(5,t12650),(7,t12651),(8,t12652)])
theorem t5446_ok : checkTreeNode 12 85 7 [1,0,4,0,2,0,5,0,0,6,3] [] [] t5446 = true := by
  dsimp only [t5446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12647_ok,t12648_ok,t12649_ok,t12650_ok,t12651_ok,t12652_ok]
  decide +kernel
def t5445 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c78e628b14830e1882)] [])
theorem t5445_ok : checkTreeNode 12 85 7 [1,0,4,0,2,0,5,0,6,0,3] [] [] t5445 = true := by
  decide +kernel
def t5444 : CertTree := (.branch false t12641 [(1,t12642),(3,t12643),(5,t12644),(8,t12645),(9,t12646)])
theorem t5444_ok : checkTreeNode 12 85 7 [1,0,4,0,2,0,5,6,0,0,3] [] [] t5444 = true := by
  dsimp only [t5444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12641_ok,t12642_ok,t12643_ok,t12644_ok,t12645_ok,t12646_ok]
  decide +kernel
def t5443 : CertTree := (.dual 10006 [(417,p 0x2ebae5a0e2d0614829120831e3882),(1250,p 0x2eba2420e14840e1882)] [])
theorem t5443_ok : checkTreeNode 12 85 7 [1,0,4,0,2,6,5,0,0,0,3] [] [] t5443 = true := by
  decide +kernel
def t5442 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398818c3162882),(1,p 0x175d7250722398a18c4122082),(2,p 0x175d7210722398a18c4122082),(3,p 0xbae890838f18c50e1882),(1,p 0xb528421018c60a1082)] [])
theorem t5442_ok : checkTreeNode 12 85 7 [1,0,4,6,2,0,5,0,0,0,3] [] [] t5442 = true := by
  decide +kernel
def t5441 : CertTree := (.advance 0 2 t12640)
theorem t5441_ok : checkTreeNode 12 85 7 [1,6,4,0,2,0,5,0,0,0,3] [] [] t5441 = true := by
  dsimp only [t5441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12640_ok]
  decide +kernel
def t5440 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f1883162882),(1,p 0x5d75c941c88e628d1483122082),(2,p 0x5d75c841c88e628d1083122082),(3,p 0x175d121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t5440_ok : checkTreeNode 12 85 7 [1,0,4,0,2,0,5,0,0,0,3] [6] [] t5440 = true := by
  decide +kernel
def t5439 : CertTree := (.advance 4 6 t12639)
theorem t5439_ok : checkTreeNode 12 85 7 [1,0,4,0,2,5,0,0,0,6,3] [] [] t5439 = true := by
  dsimp only [t5439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12639_ok]
  decide +kernel
def t5438 : CertTree := (.advance 4 6 t12638)
theorem t5438_ok : checkTreeNode 12 85 7 [1,0,4,0,2,5,0,0,6,0,3] [] [] t5438 = true := by
  dsimp only [t5438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12638_ok]
  decide +kernel
def t5437 : CertTree := (.advance 4 6 t12637)
theorem t5437_ok : checkTreeNode 12 85 7 [1,0,4,0,2,5,0,6,0,0,3] [] [] t5437 = true := by
  dsimp only [t5437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12637_ok]
  decide +kernel
def t5436 : CertTree := (.dual 9998 [(294,p 0x2ebae5a0e29061482911c831a3082),(294,p 0x2ebae520e250612828f18831a3082),(294,p 0x2eba6420e18840e1882),(294,p 0xbae4a1018840e1882),(883,p 0x5d321080a1082),(882,p 0x5294)] [])
theorem t5436_ok : checkTreeNode 12 85 7 [1,0,4,0,2,5,6,0,0,0,3] [] [] t5436 = true := by
  decide +kernel
def t5435 : CertTree := (.dual 48 [(2,p 0x175d75c939841ca1ce4162882),(1,p 0xbaeba641cc1ce5122082),(2,p 0xbaeba241cc1ce5122082),(3,p 0x5d74511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t5435_ok : checkTreeNode 12 85 7 [1,0,4,6,2,5,0,0,0,0,3] [] [] t5435 = true := by
  decide +kernel
def t5434 : CertTree := (.conflictDup 0 2 4 6)
theorem t5434_ok : checkTreeNode 12 85 7 [1,6,4,0,2,5,0,0,0,0,3] [] [] t5434 = true := by
  decide +kernel
def t5433 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f1883162882),(1,p 0x5d75d320e60e728d1483122082),(2,p 0x5d75d120e60e728d1083122082),(3,p 0xbae8a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t5433_ok : checkTreeNode 12 85 7 [1,0,4,0,2,5,0,0,0,0,3] [6] [] t5433 = true := by
  decide +kernel
def t5432 : CertTree := (.branch false t12630 [(3,t12631),(5,t12632),(6,t12633),(7,t12634),(8,t12635),(9,t12636)])
theorem t5432_ok : checkTreeNode 12 85 7 [1,5,4,0,2,0,0,0,0,0,3] [] [] t5432 = true := by
  dsimp only [t5432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12630_ok,t12631_ok,t12632_ok,t12633_ok,t12634_ok,t12635_ok,t12636_ok]
  decide +kernel
def t1968 : CertTree := (.branch false t5440 [(1,t5441),(3,t5442),(5,t5443),(7,t5444),(8,t5445),(9,t5446)])
theorem t1968_ok : checkTreeNode 12 85 6 [1,0,4,0,2,0,5,0,0,0,3] [] [] t1968 = true := by
  dsimp only [t1968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5440_ok,t5441_ok,t5442_ok,t5443_ok,t5444_ok,t5445_ok,t5446_ok]
  decide +kernel
def t1967 : CertTree := (.branch false t5433 [(1,t5434),(3,t5435),(6,t5436),(7,t5437),(8,t5438),(9,t5439)])
theorem t1967_ok : checkTreeNode 12 85 6 [1,0,4,0,2,5,0,0,0,0,3] [] [] t1967 = true := by
  dsimp only [t1967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5433_ok,t5434_ok,t5435_ok,t5436_ok,t5437_ok,t5438_ok,t5439_ok]
  decide +kernel
def t1966 : CertTree := (.dual 48 [(2,p 0x5d75d74c8314398818c3162882),(1,p 0x2ebae9a2398a18c4122082),(2,p 0x2ebae8a2398a18c4122082),(3,p 0x175d144f18c50e1882),(1,p 0x5a9444f18c60a1082)] [])
theorem t1966_ok : checkTreeNode 12 85 6 [1,0,4,5,2,0,0,0,0,0,3] [] [] t1966 = true := by
  decide +kernel
def t1965 : CertTree := (.advance 0 2 t5432)
theorem t1965_ok : checkTreeNode 12 85 6 [1,5,4,0,2,0,0,0,0,0,3] [] [] t1965 = true := by
  dsimp only [t1965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5432_ok]
  decide +kernel
end Pure12L85
