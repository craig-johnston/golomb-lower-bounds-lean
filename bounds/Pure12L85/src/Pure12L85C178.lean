import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t202265 : CertTree := (.conflictDup 5 7 8 10)
theorem t202265_ok : checkTreeNode 12 85 15 [1,6,11,0,2,10,9,4,14,5,3] [] [] t202265 = true := by
  decide +kernel
def t202264 : CertTree := (.conflictDup 2 4 4 8)
theorem t202264_ok : checkTreeNode 12 85 15 [1,6,11,14,2,10,9,4,0,5,3] [] [] t202264 = true := by
  decide +kernel
def t202263 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t202263_ok : checkTreeNode 12 85 15 [1,6,11,0,2,10,9,4,0,5,3] [14] [] t202263 = true := by
  decide +kernel
def t202262 : CertTree := (.conflictDup 5 7 8 11)
theorem t202262_ok : checkTreeNode 12 85 15 [1,6,0,10,2,9,13,4,14,5,3] [] [] t202262 = true := by
  decide +kernel
def t202261 : CertTree := (.conflictDup 2 5 5 8)
theorem t202261_ok : checkTreeNode 12 85 15 [1,6,14,10,2,9,13,4,0,5,3] [] [] t202261 = true := by
  decide +kernel
def t202260 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202260_ok : checkTreeNode 12 85 15 [1,6,0,10,2,9,13,4,0,5,3] [14] [] t202260 = true := by
  decide +kernel
def t202259 : CertTree := (.conflictDup 1 3 8 10)
theorem t202259_ok : checkTreeNode 12 85 15 [1,6,13,10,2,9,0,4,14,5,3] [] [] t202259 = true := by
  decide +kernel
def t202258 : CertTree := (.conflictDup 2 4 5 7)
theorem t202258_ok : checkTreeNode 12 85 15 [1,6,13,10,2,9,14,4,0,5,3] [] [] t202258 = true := by
  decide +kernel
def t202257 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t202257_ok : checkTreeNode 12 85 15 [1,6,13,10,2,9,0,4,0,5,3] [14] [] t202257 = true := by
  decide +kernel
def t202256 : CertTree := (.conflictDup 5 7 7 10)
theorem t202256_ok : checkTreeNode 12 85 15 [1,6,0,9,2,10,13,4,14,5,3] [] [] t202256 = true := by
  decide +kernel
def t202255 : CertTree := (.conflictDup 2 4 5 7)
theorem t202255_ok : checkTreeNode 12 85 15 [1,6,14,9,2,10,13,4,0,5,3] [] [] t202255 = true := by
  decide +kernel
def t202254 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202254_ok : checkTreeNode 12 85 15 [1,6,0,9,2,10,13,4,0,5,3] [14] [] t202254 = true := by
  decide +kernel
def t188252 : CertTree := (.conflictDup 4 7 8 11)
theorem t188252_ok : checkTreeNode 12 85 14 [1,9,6,0,2,12,7,4,13,5,3] [] [] t188252 = true := by
  decide +kernel
def t188251 : CertTree := (.conflictDup 2 4 5 7)
theorem t188251_ok : checkTreeNode 12 85 14 [1,9,6,13,2,12,7,4,0,5,3] [] [] t188251 = true := by
  decide +kernel
def t188250 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t188250_ok : checkTreeNode 12 85 14 [1,9,6,0,2,12,7,4,0,5,3] [13] [] t188250 = true := by
  decide +kernel
def t188249 : CertTree := (.branch false t202263 [(3,t202264),(8,t202265)])
theorem t188249_ok : checkTreeNode 12 85 14 [1,6,11,0,2,10,9,4,0,5,3] [] [] t188249 = true := by
  dsimp only [t188249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202263_ok,t202264_ok,t202265_ok]
  decide +kernel
def t188248 : CertTree := (.conflictDup 3 6 8 11)
theorem t188248_ok : checkTreeNode 12 85 14 [1,6,0,10,2,9,0,4,13,5,3] [] [] t188248 = true := by
  decide +kernel
def t188247 : CertTree := (.branch false t202260 [(2,t202261),(8,t202262)])
theorem t188247_ok : checkTreeNode 12 85 14 [1,6,0,10,2,9,13,4,0,5,3] [] [] t188247 = true := by
  dsimp only [t188247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202260_ok,t202261_ok,t202262_ok]
  decide +kernel
def t188246 : CertTree := (.branch false t202257 [(6,t202258),(8,t202259)])
theorem t188246_ok : checkTreeNode 12 85 14 [1,6,13,10,2,9,0,4,0,5,3] [] [] t188246 = true := by
  dsimp only [t188246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202257_ok,t202258_ok,t202259_ok]
  decide +kernel
def t188245 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t188245_ok : checkTreeNode 12 85 14 [1,6,0,10,2,9,0,4,0,5,3] [13] [] t188245 = true := by
  decide +kernel
def t188244 : CertTree := (.conflictDup 3 6 8 11)
theorem t188244_ok : checkTreeNode 12 85 14 [1,6,0,9,2,10,0,4,13,5,3] [] [] t188244 = true := by
  decide +kernel
def t188243 : CertTree := (.branch false t202254 [(2,t202255),(8,t202256)])
theorem t188243_ok : checkTreeNode 12 85 14 [1,6,0,9,2,10,13,4,0,5,3] [] [] t188243 = true := by
  dsimp only [t188243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202254_ok,t202255_ok,t202256_ok]
  decide +kernel
def t188242 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8),(1,p 0x4a52)] [])
theorem t188242_ok : checkTreeNode 12 85 14 [1,6,13,9,2,10,0,4,0,5,3] [] [] t188242 = true := by
  decide +kernel
def t188241 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t188241_ok : checkTreeNode 12 85 14 [1,6,0,9,2,10,0,4,0,5,3] [13] [] t188241 = true := by
  decide +kernel
def t161123 : CertTree := (.conflictDup 0 3 7 9)
theorem t161123_ok : checkTreeNode 12 85 13 [1,9,6,0,2,0,7,4,12,5,3] [] [] t161123 = true := by
  decide +kernel
def t161122 : CertTree := (.branch false t188250 [(3,t188251),(8,t188252)])
theorem t161122_ok : checkTreeNode 12 85 13 [1,9,6,0,2,12,7,4,0,5,3] [] [] t161122 = true := by
  dsimp only [t161122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188250_ok,t188251_ok,t188252_ok]
  decide +kernel
def t161121 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873103186)] [])
theorem t161121_ok : checkTreeNode 12 85 13 [1,9,6,12,2,0,7,4,0,5,3] [] [] t161121 = true := by
  decide +kernel
def t161120 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t161120_ok : checkTreeNode 12 85 13 [1,9,6,0,2,0,7,4,0,5,3] [12] [] t161120 = true := by
  decide +kernel
def t161119 : CertTree := (.conflictDup 0 3 8 10)
theorem t161119_ok : checkTreeNode 12 85 13 [1,10,6,0,2,7,0,4,12,5,3] [] [] t161119 = true := by
  decide +kernel
def t161118 : CertTree := (.conflictDup 1 3 6 8)
theorem t161118_ok : checkTreeNode 12 85 13 [1,10,6,0,2,7,12,4,0,5,3] [] [] t161118 = true := by
  decide +kernel
def t161117 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8)] [])
theorem t161117_ok : checkTreeNode 12 85 13 [1,10,6,12,2,7,0,4,0,5,3] [] [] t161117 = true := by
  decide +kernel
def t161116 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t161116_ok : checkTreeNode 12 85 13 [1,10,6,0,2,7,0,4,0,5,3] [12] [] t161116 = true := by
  decide +kernel
def t161115 : CertTree := (.advance 6 8 t188249)
theorem t161115_ok : checkTreeNode 12 85 13 [1,6,11,0,2,10,9,4,0,5,3] [] [] t161115 = true := by
  dsimp only [t161115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188249_ok]
  decide +kernel
def t161114 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(2,p 0x1218c6)] [])
theorem t161114_ok : checkTreeNode 12 85 13 [1,6,0,0,2,9,12,4,10,5,3] [] [] t161114 = true := by
  decide +kernel
def t161113 : CertTree := (.conflictDup 3 5 7 9)
theorem t161113_ok : checkTreeNode 12 85 13 [1,6,0,12,2,9,0,4,10,5,3] [] [] t161113 = true := by
  decide +kernel
def t161112 : CertTree := (.conflictDup 1 3 8 11)
theorem t161112_ok : checkTreeNode 12 85 13 [1,6,12,0,2,9,0,4,10,5,3] [] [] t161112 = true := by
  decide +kernel
def t161111 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t161111_ok : checkTreeNode 12 85 13 [1,6,0,0,2,9,0,4,10,5,3] [12] [] t161111 = true := by
  decide +kernel
def t161110 : CertTree := (.conflictDup 4 7 7 10)
theorem t161110_ok : checkTreeNode 12 85 13 [1,6,0,0,2,9,10,4,12,5,3] [] [] t161110 = true := by
  decide +kernel
def t161109 : CertTree := (.conflictDup 3 5 6 8)
theorem t161109_ok : checkTreeNode 12 85 13 [1,6,0,12,2,9,10,4,0,5,3] [] [] t161109 = true := by
  decide +kernel
def t161108 : CertTree := (.conflictDup 0 3 5 7)
theorem t161108_ok : checkTreeNode 12 85 13 [1,6,12,0,2,9,10,4,0,5,3] [] [] t161108 = true := by
  decide +kernel
def t161107 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t161107_ok : checkTreeNode 12 85 13 [1,6,0,0,2,9,10,4,0,5,3] [12] [] t161107 = true := by
  decide +kernel
def t161106 : CertTree := (.branch false t188245 [(2,t188246),(6,t188247),(8,t188248)])
theorem t161106_ok : checkTreeNode 12 85 13 [1,6,0,10,2,9,0,4,0,5,3] [] [] t161106 = true := by
  dsimp only [t161106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188245_ok,t188246_ok,t188247_ok,t188248_ok]
  decide +kernel
def t161105 : CertTree := (.conflictDup 0 3 8 10)
theorem t161105_ok : checkTreeNode 12 85 13 [1,6,10,0,2,9,0,4,12,5,3] [] [] t161105 = true := by
  decide +kernel
def t161104 : CertTree := (.conflictDup 1 3 6 8)
theorem t161104_ok : checkTreeNode 12 85 13 [1,6,10,0,2,9,12,4,0,5,3] [] [] t161104 = true := by
  decide +kernel
def t161103 : CertTree := (.dual 10003 [(455,p 0x2e5a5054839841ca),(909,p 0x2e5a504c839841ca)] [])
theorem t161103_ok : checkTreeNode 12 85 13 [1,6,10,12,2,9,0,4,0,5,3] [] [] t161103 = true := by
  decide +kernel
def t161102 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t161102_ok : checkTreeNode 12 85 13 [1,6,10,0,2,9,0,4,0,5,3] [12] [] t161102 = true := by
  decide +kernel
def t161101 : CertTree := (.dual 10 [(1,p 0x44831439882c518828c2),(1,p 0x34631418c6)] [])
theorem t161101_ok : checkTreeNode 12 85 13 [1,6,0,9,2,0,12,4,10,5,3] [] [] t161101 = true := by
  decide +kernel
def t161100 : CertTree := (.conflictDup 4 6 7 9)
theorem t161100_ok : checkTreeNode 12 85 13 [1,6,0,9,2,12,0,4,10,5,3] [] [] t161100 = true := by
  decide +kernel
def t161099 : CertTree := (.conflictDup 1 3 8 11)
theorem t161099_ok : checkTreeNode 12 85 13 [1,6,12,9,2,0,0,4,10,5,3] [] [] t161099 = true := by
  decide +kernel
def t161098 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t161098_ok : checkTreeNode 12 85 13 [1,6,0,9,2,0,0,4,10,5,3] [12] [] t161098 = true := by
  decide +kernel
def t161097 : CertTree := (.branch false t188241 [(2,t188242),(6,t188243),(8,t188244)])
theorem t161097_ok : checkTreeNode 12 85 13 [1,6,0,9,2,10,0,4,0,5,3] [] [] t161097 = true := by
  dsimp only [t161097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188241_ok,t188242_ok,t188243_ok,t188244_ok]
  decide +kernel
def t161096 : CertTree := (.conflictDup 5 7 7 10)
theorem t161096_ok : checkTreeNode 12 85 13 [1,6,9,0,2,11,10,4,12,5,3] [] [] t161096 = true := by
  decide +kernel
def t161095 : CertTree := (.conflictDup 3 5 6 8)
theorem t161095_ok : checkTreeNode 12 85 13 [1,6,9,12,2,11,10,4,0,5,3] [] [] t161095 = true := by
  decide +kernel
def t161094 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t161094_ok : checkTreeNode 12 85 13 [1,6,9,0,2,11,10,4,0,5,3] [12] [] t161094 = true := by
  decide +kernel
def t122873 : CertTree := (.branch false t161120 [(3,t161121),(5,t161122),(8,t161123)])
theorem t122873_ok : checkTreeNode 12 85 12 [1,9,6,0,2,0,7,4,0,5,3] [] [] t122873 = true := by
  dsimp only [t122873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161120_ok,t161121_ok,t161122_ok,t161123_ok]
  decide +kernel
def t122872 : CertTree := (.branch false t161116 [(3,t161117),(6,t161118),(8,t161119)])
theorem t122872_ok : checkTreeNode 12 85 12 [1,10,6,0,2,7,0,4,0,5,3] [] [] t122872 = true := by
  dsimp only [t122872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161116_ok,t161117_ok,t161118_ok,t161119_ok]
  decide +kernel
def t122871 : CertTree := (.conflictDup 5 7 8 11)
theorem t122871_ok : checkTreeNode 12 85 12 [1,6,0,0,2,10,9,4,11,5,3] [] [] t122871 = true := by
  decide +kernel
def t122870 : CertTree := (.conflictDup 3 5 6 8)
theorem t122870_ok : checkTreeNode 12 85 12 [1,6,0,11,2,10,9,4,0,5,3] [] [] t122870 = true := by
  decide +kernel
def t122869 : CertTree := (.advance 4 6 t161115)
theorem t122869_ok : checkTreeNode 12 85 12 [1,6,11,0,2,10,9,4,0,5,3] [] [] t122869 = true := by
  dsimp only [t122869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161115_ok]
  decide +kernel
def t122868 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t122868_ok : checkTreeNode 12 85 12 [1,6,0,0,2,10,9,4,0,5,3] [11] [] t122868 = true := by
  decide +kernel
def t122867 : CertTree := (.conflictDup 1 3 8 10)
theorem t122867_ok : checkTreeNode 12 85 12 [1,6,10,0,2,0,9,4,11,5,3] [] [] t122867 = true := by
  decide +kernel
def t122866 : CertTree := (.conflictDup 4 6 6 8)
theorem t122866_ok : checkTreeNode 12 85 12 [1,6,10,0,2,11,9,4,0,5,3] [] [] t122866 = true := by
  decide +kernel
def t122865 : CertTree := (.conflictDup 3 5 6 8)
theorem t122865_ok : checkTreeNode 12 85 12 [1,6,10,11,2,0,9,4,0,5,3] [] [] t122865 = true := by
  decide +kernel
def t122864 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t122864_ok : checkTreeNode 12 85 12 [1,6,10,0,2,0,9,4,0,5,3] [11] [] t122864 = true := by
  decide +kernel
def t122863 : CertTree := (.branch false t161111 [(2,t161112),(3,t161113),(6,t161114)])
theorem t122863_ok : checkTreeNode 12 85 12 [1,6,0,0,2,9,0,4,10,5,3] [] [] t122863 = true := by
  dsimp only [t122863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161111_ok,t161112_ok,t161113_ok,t161114_ok]
  decide +kernel
def t122862 : CertTree := (.branch false t161107 [(2,t161108),(3,t161109),(8,t161110)])
theorem t122862_ok : checkTreeNode 12 85 12 [1,6,0,0,2,9,10,4,0,5,3] [] [] t122862 = true := by
  dsimp only [t122862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161107_ok,t161108_ok,t161109_ok,t161110_ok]
  decide +kernel
def t122861 : CertTree := (.advance 3 5 t161106)
theorem t122861_ok : checkTreeNode 12 85 12 [1,6,0,10,2,9,0,4,0,5,3] [] [] t122861 = true := by
  dsimp only [t122861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161106_ok]
  decide +kernel
def t122860 : CertTree := (.branch false t161102 [(3,t161103),(6,t161104),(8,t161105)])
theorem t122860_ok : checkTreeNode 12 85 12 [1,6,10,0,2,9,0,4,0,5,3] [] [] t122860 = true := by
  dsimp only [t122860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161102_ok,t161103_ok,t161104_ok,t161105_ok]
  decide +kernel
def t122859 : CertTree := (.branch false t161098 [(2,t161099),(5,t161100),(6,t161101)])
theorem t122859_ok : checkTreeNode 12 85 12 [1,6,0,9,2,0,0,4,10,5,3] [] [] t122859 = true := by
  dsimp only [t122859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161098_ok,t161099_ok,t161100_ok,t161101_ok]
  decide +kernel
def t122858 : CertTree := (.advance 4 6 t161097)
theorem t122858_ok : checkTreeNode 12 85 12 [1,6,0,9,2,10,0,4,0,5,3] [] [] t122858 = true := by
  dsimp only [t122858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161097_ok]
  decide +kernel
def t122857 : CertTree := (.conflictDup 0 3 8 10)
theorem t122857_ok : checkTreeNode 12 85 12 [1,6,9,0,2,0,10,4,11,5,3] [] [] t122857 = true := by
  decide +kernel
def t122856 : CertTree := (.branch false t161094 [(3,t161095),(8,t161096)])
theorem t122856_ok : checkTreeNode 12 85 12 [1,6,9,0,2,11,10,4,0,5,3] [] [] t122856 = true := by
  dsimp only [t122856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161094_ok,t161095_ok,t161096_ok]
  decide +kernel
def t122855 : CertTree := (.dual 10003 [(455,p 0x5cb4a0524e4483143188),(909,p 0x5cb4a04a4e4483143188),(454,p 0x318c)] [])
theorem t122855_ok : checkTreeNode 12 85 12 [1,6,9,11,2,0,10,4,0,5,3] [] [] t122855 = true := by
  decide +kernel
def t122854 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t122854_ok : checkTreeNode 12 85 12 [1,6,9,0,2,0,10,4,0,5,3] [11] [] t122854 = true := by
  decide +kernel
def t122853 : CertTree := (.conflictDup 0 3 8 10)
theorem t122853_ok : checkTreeNode 12 85 12 [1,6,9,0,2,10,0,4,11,5,3] [] [] t122853 = true := by
  decide +kernel
def t122852 : CertTree := (.conflictDup 1 3 6 8)
theorem t122852_ok : checkTreeNode 12 85 12 [1,6,9,0,2,10,11,4,0,5,3] [] [] t122852 = true := by
  decide +kernel
def t122851 : CertTree := (.dual 9998 [(385,p 0x5cb4a0990730839439c8),(1153,p 0x2e5a5044839841ca),(385,p 0x4a52)] [])
theorem t122851_ok : checkTreeNode 12 85 12 [1,6,9,11,2,10,0,4,0,5,3] [] [] t122851 = true := by
  decide +kernel
def t122850 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t122850_ok : checkTreeNode 12 85 12 [1,6,9,0,2,10,0,4,0,5,3] [11] [] t122850 = true := by
  decide +kernel
def t85855 : CertTree := (.advance 6 8 t122873)
theorem t85855_ok : checkTreeNode 12 85 11 [1,9,6,0,2,0,7,4,0,5,3] [] [] t85855 = true := by
  dsimp only [t85855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122873_ok]
  decide +kernel
def t85854 : CertTree := (.dual 6 [(1,p 0x1120e610728d18830e1882)] [])
theorem t85854_ok : checkTreeNode 12 85 11 [1,0,6,0,2,7,0,4,10,5,3] [] [] t85854 = true := by
  decide +kernel
def t85853 : CertTree := (.dual 21 [(1,p 0x5cb4a05a4e2d2616929120831a3082),(1,p 0xb96940d14830e1882)] [])
theorem t85853_ok : checkTreeNode 12 85 11 [1,0,6,0,2,7,10,4,0,5,3] [] [] t85853 = true := by
  decide +kernel
def t85852 : CertTree := (.dual 10000 [(345,p 0x172d282e41cc20e5162882),(345,p 0x172d282a41cc20e5162882),(689,p 0x172d282241cc20e50e1882),(1724,p 0x1084)] [])
theorem t85852_ok : checkTreeNode 12 85 11 [1,0,6,10,2,7,0,4,0,5,3] [] [] t85852 = true := by
  decide +kernel
def t85851 : CertTree := (.advance 0 2 t122872)
theorem t85851_ok : checkTreeNode 12 85 11 [1,10,6,0,2,7,0,4,0,5,3] [] [] t85851 = true := by
  dsimp only [t85851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122872_ok]
  decide +kernel
def t85850 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t85850_ok : checkTreeNode 12 85 11 [1,0,6,0,2,7,0,4,0,5,3] [10] [] t85850 = true := by
  decide +kernel
def t85849 : CertTree := (.dual 9999 [(588,p 0x890628d2c518828c2),(1177,p 0x78c628b1c318818c2),(1176,p 0xd18c51618c6)] [])
theorem t85849_ok : checkTreeNode 12 85 11 [1,6,0,0,2,0,9,4,10,5,3] [] [] t85849 = true := by
  decide +kernel
def t85848 : CertTree := (.branch false t122868 [(2,t122869),(3,t122870),(8,t122871)])
theorem t85848_ok : checkTreeNode 12 85 11 [1,6,0,0,2,10,9,4,0,5,3] [] [] t85848 = true := by
  dsimp only [t85848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122868_ok,t122869_ok,t122870_ok,t122871_ok]
  decide +kernel
def t85847 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t85847_ok : checkTreeNode 12 85 11 [1,6,0,10,2,0,9,4,0,5,3] [] [] t85847 = true := by
  decide +kernel
def t85846 : CertTree := (.branch false t122864 [(3,t122865),(5,t122866),(8,t122867)])
theorem t85846_ok : checkTreeNode 12 85 11 [1,6,10,0,2,0,9,4,0,5,3] [] [] t85846 = true := by
  dsimp only [t85846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122864_ok,t122865_ok,t122866_ok,t122867_ok]
  decide +kernel
def t85845 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t85845_ok : checkTreeNode 12 85 11 [1,6,0,0,2,0,9,4,0,5,3] [10] [] t85845 = true := by
  decide +kernel
def t85844 : CertTree := (.advance 4 6 t122863)
theorem t85844_ok : checkTreeNode 12 85 11 [1,6,0,0,2,9,0,4,10,5,3] [] [] t85844 = true := by
  dsimp only [t85844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122863_ok]
  decide +kernel
def t85843 : CertTree := (.advance 4 6 t122862)
theorem t85843_ok : checkTreeNode 12 85 11 [1,6,0,0,2,9,10,4,0,5,3] [] [] t85843 = true := by
  dsimp only [t85843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122862_ok]
  decide +kernel
def t85842 : CertTree := (.advance 4 6 t122861)
theorem t85842_ok : checkTreeNode 12 85 11 [1,6,0,10,2,9,0,4,0,5,3] [] [] t85842 = true := by
  dsimp only [t85842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122861_ok]
  decide +kernel
def t85841 : CertTree := (.advance 4 6 t122860)
theorem t85841_ok : checkTreeNode 12 85 11 [1,6,10,0,2,9,0,4,0,5,3] [] [] t85841 = true := by
  dsimp only [t85841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122860_ok]
  decide +kernel
def t85840 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t85840_ok : checkTreeNode 12 85 11 [1,6,0,0,2,9,0,4,0,5,3] [10] [] t85840 = true := by
  decide +kernel
def t85839 : CertTree := (.advance 3 5 t122859)
theorem t85839_ok : checkTreeNode 12 85 11 [1,6,0,9,2,0,0,4,10,5,3] [] [] t85839 = true := by
  dsimp only [t85839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122859_ok]
  decide +kernel
def t85838 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t85838_ok : checkTreeNode 12 85 11 [1,6,0,9,2,0,10,4,0,5,3] [] [] t85838 = true := by
  decide +kernel
def t85837 : CertTree := (.advance 3 5 t122858)
theorem t85837_ok : checkTreeNode 12 85 11 [1,6,0,9,2,10,0,4,0,5,3] [] [] t85837 = true := by
  dsimp only [t85837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122858_ok]
  decide +kernel
def t85836 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t85836_ok : checkTreeNode 12 85 11 [1,6,10,9,2,0,0,4,0,5,3] [] [] t85836 = true := by
  decide +kernel
def t85835 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t85835_ok : checkTreeNode 12 85 11 [1,6,0,9,2,0,0,4,0,5,3] [10] [] t85835 = true := by
  decide +kernel
def t85834 : CertTree := (.conflictDup 1 3 8 10)
theorem t85834_ok : checkTreeNode 12 85 11 [1,6,9,0,2,0,0,4,10,5,3] [] [] t85834 = true := by
  decide +kernel
def t85833 : CertTree := (.branch false t122854 [(3,t122855),(5,t122856),(8,t122857)])
theorem t85833_ok : checkTreeNode 12 85 11 [1,6,9,0,2,0,10,4,0,5,3] [] [] t85833 = true := by
  dsimp only [t85833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122854_ok,t122855_ok,t122856_ok,t122857_ok]
  decide +kernel
def t85832 : CertTree := (.branch false t122850 [(3,t122851),(6,t122852),(8,t122853)])
theorem t85832_ok : checkTreeNode 12 85 11 [1,6,9,0,2,10,0,4,0,5,3] [] [] t85832 = true := by
  dsimp only [t85832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122850_ok,t122851_ok,t122852_ok,t122853_ok]
  decide +kernel
def t85831 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t85831_ok : checkTreeNode 12 85 11 [1,6,9,10,2,0,0,4,0,5,3] [] [] t85831 = true := by
  decide +kernel
def t85830 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t85830_ok : checkTreeNode 12 85 11 [1,6,9,0,2,0,0,4,0,5,3] [10] [] t85830 = true := by
  decide +kernel
def t49988 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t49988_ok : checkTreeNode 12 85 10 [1,0,7,0,2,0,6,4,9,5,3] [] [] t49988 = true := by
  decide +kernel
def t49987 : CertTree := (.dual 10005 [(667,p 0x5cb4a05a4e2d261692911c831a3082),(1333,p 0xa1082)] [])
theorem t49987_ok : checkTreeNode 12 85 10 [1,0,7,0,2,9,6,4,0,5,3] [] [] t49987 = true := by
  decide +kernel
def t49986 : CertTree := (.dual 20 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0xe1882)] [])
theorem t49986_ok : checkTreeNode 12 85 10 [1,0,7,9,2,0,6,4,0,5,3] [] [] t49986 = true := by
  decide +kernel
def t49985 : CertTree := (.conflictDup 0 2 6 8)
theorem t49985_ok : checkTreeNode 12 85 10 [1,9,7,0,2,0,6,4,0,5,3] [] [] t49985 = true := by
  decide +kernel
def t49984 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t49984_ok : checkTreeNode 12 85 10 [1,0,7,0,2,0,6,4,0,5,3] [9] [] t49984 = true := by
  decide +kernel
def t49983 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t49983_ok : checkTreeNode 12 85 10 [1,0,6,0,2,0,7,4,9,5,3] [] [] t49983 = true := by
  decide +kernel
def t49982 : CertTree := (.conflictDup 4 6 6 8)
theorem t49982_ok : checkTreeNode 12 85 10 [1,0,6,0,2,9,7,4,0,5,3] [] [] t49982 = true := by
  decide +kernel
def t49981 : CertTree := (.conflictDup 3 5 6 8)
theorem t49981_ok : checkTreeNode 12 85 10 [1,0,6,9,2,0,7,4,0,5,3] [] [] t49981 = true := by
  decide +kernel
def t49980 : CertTree := (.advance 0 2 t85855)
theorem t49980_ok : checkTreeNode 12 85 10 [1,9,6,0,2,0,7,4,0,5,3] [] [] t49980 = true := by
  dsimp only [t49980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85855_ok]
  decide +kernel
def t49979 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t49979_ok : checkTreeNode 12 85 10 [1,0,6,0,2,0,7,4,0,5,3] [9] [] t49979 = true := by
  decide +kernel
def t49978 : CertTree := (.branch false t85850 [(1,t85851),(3,t85852),(6,t85853),(8,t85854)])
theorem t49978_ok : checkTreeNode 12 85 10 [1,0,6,0,2,7,0,4,0,5,3] [] [] t49978 = true := by
  dsimp only [t49978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85850_ok,t85851_ok,t85852_ok,t85853_ok,t85854_ok]
  decide +kernel
def t49977 : CertTree := (.dual 10000 [(588,p 0x2678c628d2c318818c2),(588,p 0x2278c628b1c318818c2),(1177,p 0x2268c628b1c318818c2),(1765,p 0x44d18c51618c6)] [])
theorem t49977_ok : checkTreeNode 12 85 10 [1,6,0,0,2,0,0,4,9,5,3] [] [] t49977 = true := by
  decide +kernel
def t49976 : CertTree := (.branch false t85845 [(2,t85846),(3,t85847),(5,t85848),(8,t85849)])
theorem t49976_ok : checkTreeNode 12 85 10 [1,6,0,0,2,0,9,4,0,5,3] [] [] t49976 = true := by
  dsimp only [t49976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85845_ok,t85846_ok,t85847_ok,t85848_ok,t85849_ok]
  decide +kernel
def t49975 : CertTree := (.branch false t85840 [(2,t85841),(3,t85842),(6,t85843),(8,t85844)])
theorem t49975_ok : checkTreeNode 12 85 10 [1,6,0,0,2,9,0,4,0,5,3] [] [] t49975 = true := by
  dsimp only [t49975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85840_ok,t85841_ok,t85842_ok,t85843_ok,t85844_ok]
  decide +kernel
def t49974 : CertTree := (.branch false t85835 [(2,t85836),(5,t85837),(6,t85838),(8,t85839)])
theorem t49974_ok : checkTreeNode 12 85 10 [1,6,0,9,2,0,0,4,0,5,3] [] [] t49974 = true := by
  dsimp only [t49974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85835_ok,t85836_ok,t85837_ok,t85838_ok,t85839_ok]
  decide +kernel
def t49973 : CertTree := (.branch false t85830 [(3,t85831),(5,t85832),(6,t85833),(8,t85834)])
theorem t49973_ok : checkTreeNode 12 85 10 [1,6,9,0,2,0,0,4,0,5,3] [] [] t49973 = true := by
  dsimp only [t49973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85830_ok,t85831_ok,t85832_ok,t85833_ok,t85834_ok]
  decide +kernel
def t49972 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t49972_ok : checkTreeNode 12 85 10 [1,6,0,0,2,0,0,4,0,5,3] [9] [] t49972 = true := by
  decide +kernel
def t25940 : CertTree := (.branch false t49984 [(1,t49985),(3,t49986),(5,t49987),(8,t49988)])
theorem t25940_ok : checkTreeNode 12 85 9 [1,0,7,0,2,0,6,4,0,5,3] [] [] t25940 = true := by
  dsimp only [t25940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49984_ok,t49985_ok,t49986_ok,t49987_ok,t49988_ok]
  decide +kernel
def t25939 : CertTree := (.branch false t49979 [(1,t49980),(3,t49981),(5,t49982),(8,t49983)])
theorem t25939_ok : checkTreeNode 12 85 9 [1,0,6,0,2,0,7,4,0,5,3] [] [] t25939 = true := by
  dsimp only [t25939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49979_ok,t49980_ok,t49981_ok,t49982_ok,t49983_ok]
  decide +kernel
def t25938 : CertTree := (.advance 4 6 t49978)
theorem t25938_ok : checkTreeNode 12 85 9 [1,0,6,0,2,7,0,4,0,5,3] [] [] t25938 = true := by
  dsimp only [t25938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49978_ok]
  decide +kernel
def t25937 : CertTree := (.branch false t49972 [(2,t49973),(3,t49974),(5,t49975),(6,t49976),(8,t49977)])
theorem t25937_ok : checkTreeNode 12 85 9 [1,6,0,0,2,0,0,4,0,5,3] [] [] t25937 = true := by
  dsimp only [t25937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49972_ok,t49973_ok,t49974_ok,t49975_ok,t49976_ok,t49977_ok]
  decide +kernel
def t25936 : CertTree := (.dual 9999 [(263,p 0x2e59cc28e52269a3082),(1053,p 0x2239cc1ce51a58e1882),(526,p 0x111ce61638e1882)] [])
theorem t25936_ok : checkTreeNode 12 85 9 [1,0,0,0,2,5,0,4,8,6,3] [] [] t25936 = true := by
  decide +kernel
def t25935 : CertTree := (.dual 9998 [(294,p 0xb96940b49c524c29252279a3082),(294,p 0xb96940a49c4a4c25251e69a3082),(588,p 0x1725281a38e1882),(883,p 0x94a438a1082)] [])
theorem t25935_ok : checkTreeNode 12 85 9 [1,0,0,0,2,5,8,4,0,6,3] [] [] t25935 = true := by
  decide +kernel
def t25934 : CertTree := (.dual 9998 [(636,p 0xb96941728e610728839069a3082),(273,p 0xb96941120e60e72873906922082),(91,p 0xb94940739c48a1082),(909,p 0x25290a1082)] [])
theorem t25934_ok : checkTreeNode 12 85 9 [1,0,0,8,2,5,0,4,0,6,3] [] [] t25934 = true := by
  decide +kernel
def t25933 : CertTree := (.dual 10002 [(1667,p 0xb96941120e610728d18830e1882),(1666,p 0xa1082)] [])
theorem t25933_ok : checkTreeNode 12 85 9 [1,0,8,0,2,5,0,4,0,6,3] [] [] t25933 = true := by
  decide +kernel
def t25932 : CertTree := (.conflictDup 0 2 9 11)
theorem t25932_ok : checkTreeNode 12 85 9 [1,8,0,0,2,5,0,4,0,6,3] [] [] t25932 = true := by
  decide +kernel
def t25931 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t25931_ok : checkTreeNode 12 85 9 [1,0,0,0,2,5,0,4,0,6,3] [8] [] t25931 = true := by
  decide +kernel
def t12784 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t12784_ok : checkTreeNode 12 85 8 [1,0,0,0,2,0,6,4,7,5,3] [] [] t12784 = true := by
  decide +kernel
def t12783 : CertTree := (.dual 10000 [(526,p 0xb96940b49c524c29252269a3082),(527,p 0x172d281a58e1882),(1052,p 0x38a1082),(263,p 0xa1082)] [])
theorem t12783_ok : checkTreeNode 12 85 8 [1,0,0,0,2,7,6,4,0,5,3] [] [] t12783 = true := by
  decide +kernel
def t12782 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t12782_ok : checkTreeNode 12 85 8 [1,0,0,7,2,0,6,4,0,5,3] [] [] t12782 = true := by
  decide +kernel
def t12781 : CertTree := (.advance 9 11 t25940)
theorem t12781_ok : checkTreeNode 12 85 8 [1,0,7,0,2,0,6,4,0,5,3] [] [] t12781 = true := by
  dsimp only [t12781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25940_ok]
  decide +kernel
def t12780 : CertTree := (.conflictDup 0 2 9 11)
theorem t12780_ok : checkTreeNode 12 85 8 [1,7,0,0,2,0,6,4,0,5,3] [] [] t12780 = true := by
  decide +kernel
def t12779 : CertTree := (.dual 48 [(2,p 0x172d2816939320c51e6962882),(1,p 0x172d281293911cc51a5922082),(2,p 0xb9694111cc51a4922082),(3,p 0x16948f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t12779_ok : checkTreeNode 12 85 8 [1,0,0,0,2,0,6,4,0,5,3] [7] [] t12779 = true := by
  decide +kernel
def t12778 : CertTree := (.dual 10001 [(417,p 0x2e992628d1883162882),(416,p 0x2278e628d14830e1882),(625,p 0x2278c628b14830e1882),(625,p 0x89e318a14840e1882)] [])
theorem t12778_ok : checkTreeNode 12 85 8 [1,0,6,0,2,0,0,4,7,5,3] [] [] t12778 = true := by
  decide +kernel
def t12777 : CertTree := (.advance 9 11 t25939)
theorem t12777_ok : checkTreeNode 12 85 8 [1,0,6,0,2,0,7,4,0,5,3] [] [] t12777 = true := by
  dsimp only [t12777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25939_ok]
  decide +kernel
def t12776 : CertTree := (.advance 9 11 t25938)
theorem t12776_ok : checkTreeNode 12 85 8 [1,0,6,0,2,7,0,4,0,5,3] [] [] t12776 = true := by
  dsimp only [t12776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25938_ok]
  decide +kernel
def t12775 : CertTree := (.dual 10002 [(531,p 0xb9694174c8314398818c3162882),(439,p 0xb969413447314398818c3162882),(151,p 0x5ca4a079a318a18c40a1082),(19,p 0x5c94a079a318a18c40a1082),(15,p 0x5494a079a318a18c40a1082),(19,p 0xa4a479a318a18c40a1082),(351,p 0x14948f18c60a1082),(215,p 0xf18c60a1082),(317,p 0x1ce70a1082),(34,p 0xa1082)] [])
theorem t12775_ok : checkTreeNode 12 85 8 [1,0,6,7,2,0,0,4,0,5,3] [] [] t12775 = true := by
  decide +kernel
def t12774 : CertTree := (.conflictDup 0 2 9 11)
theorem t12774_ok : checkTreeNode 12 85 8 [1,7,6,0,2,0,0,4,0,5,3] [] [] t12774 = true := by
  decide +kernel
def t12773 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t12773_ok : checkTreeNode 12 85 8 [1,0,6,0,2,0,0,4,0,5,3] [7] [] t12773 = true := by
  decide +kernel
def t12772 : CertTree := (.advance 9 11 t25937)
theorem t12772_ok : checkTreeNode 12 85 8 [1,6,0,0,2,0,0,4,0,5,3] [] [] t12772 = true := by
  dsimp only [t12772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25937_ok]
  decide +kernel
def t12771 : CertTree := (.branch false t25931 [(1,t25932),(2,t25933),(3,t25934),(6,t25935),(8,t25936)])
theorem t12771_ok : checkTreeNode 12 85 8 [1,0,0,0,2,5,0,4,0,6,3] [] [] t12771 = true := by
  dsimp only [t12771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25931_ok,t25932_ok,t25933_ok,t25934_ok,t25935_ok,t25936_ok]
  decide +kernel
def t5514 : CertTree := (.dual 10001 [(1667,p 0x4cf1cc51658e1882),(1666,p 0x3cd18c51638a1082)] [])
theorem t5514_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,0,4,6,5,3] [] [] t5514 = true := by
  decide +kernel
def t5513 : CertTree := (.branch false t12779 [(1,t12780),(2,t12781),(3,t12782),(5,t12783),(8,t12784)])
theorem t5513_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,6,4,0,5,3] [] [] t5513 = true := by
  dsimp only [t5513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12779_ok,t12780_ok,t12781_ok,t12782_ok,t12783_ok,t12784_ok]
  decide +kernel
def t5512 : CertTree := (.conflictDup 4 6 9 11)
theorem t5512_ok : checkTreeNode 12 85 7 [1,0,0,0,2,6,0,4,0,5,3] [] [] t5512 = true := by
  decide +kernel
def t5511 : CertTree := (.conflictDup 3 5 9 11)
theorem t5511_ok : checkTreeNode 12 85 7 [1,0,0,6,2,0,0,4,0,5,3] [] [] t5511 = true := by
  decide +kernel
def t5510 : CertTree := (.branch false t12773 [(1,t12774),(3,t12775),(5,t12776),(6,t12777),(8,t12778)])
theorem t5510_ok : checkTreeNode 12 85 7 [1,0,6,0,2,0,0,4,0,5,3] [] [] t5510 = true := by
  dsimp only [t5510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12773_ok,t12774_ok,t12775_ok,t12776_ok,t12777_ok,t12778_ok]
  decide +kernel
def t5509 : CertTree := (.advance 0 2 t12772)
theorem t5509_ok : checkTreeNode 12 85 7 [1,6,0,0,2,0,0,4,0,5,3] [] [] t5509 = true := by
  dsimp only [t5509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12772_ok]
  decide +kernel
def t5508 : CertTree := (.dual 48 [(2,p 0x2e5a505d320c51e6962882),(1,p 0x2e5a504d11cc51a5922082),(2,p 0x2e5a504511cc51a4922082),(3,p 0x5a5244f18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t5508_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,0,4,0,5,3] [6] [] t5508 = true := by
  decide +kernel
def t5507 : CertTree := (.advance 4 6 t12771)
theorem t5507_ok : checkTreeNode 12 85 7 [1,0,0,0,2,5,0,4,0,6,3] [] [] t5507 = true := by
  dsimp only [t5507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12771_ok]
  decide +kernel
def t5506 : CertTree := (.dual 9998 [(476,p 0x2e5a922d482e59cc2ce52269a3082),(238,p 0x2e5a922d482649cc20e51a69a3082),(476,p 0x2d4a1238a1082),(953,p 0xb52838a1082)] [])
theorem t5506_ok : checkTreeNode 12 85 7 [1,0,0,0,2,5,0,4,6,0,3] [] [] t5506 = true := by
  decide +kernel
def t5505 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e25261e6962882),(1,p 0xbae5a5025271a5922082),(2,p 0x5d72d281a4922082),(3,p 0x172d291638e1882),(1,p 0x5a9410840a1082)] [])
theorem t5505_ok : checkTreeNode 12 85 7 [1,0,0,0,2,5,6,4,0,0,3] [] [] t5505 = true := by
  decide +kernel
def t5504 : CertTree := (.dual 9998 [(476,p 0x2eb9694172ce616728839069a3082),(238,p 0x175cb4a0992730839469a3082),(476,p 0x174c94a038a1082),(953,p 0xb52838a1082)] [])
theorem t5504_ok : checkTreeNode 12 85 7 [1,0,0,6,2,5,0,4,0,0,3] [] [] t5504 = true := by
  decide +kernel
def t5503 : CertTree := (.dual 10002 [(319,p 0x2eb96941524e612728f18831a3082),(107,p 0x2eb96941320e610728d1883162882),(957,p 0x2eb96941120e610728d14830e1882),(319,p 0x1725290a1082),(745,p 0x294a0a1082)] [])
theorem t5503_ok : checkTreeNode 12 85 7 [1,0,6,0,2,5,0,4,0,0,3] [] [] t5503 = true := by
  decide +kernel
def t5502 : CertTree := (.conflictDup 0 2 4 6)
theorem t5502_ok : checkTreeNode 12 85 7 [1,6,0,0,2,5,0,4,0,0,3] [] [] t5502 = true := by
  decide +kernel
def t5501 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc20e51e6962882),(1,p 0x5d72d282641cc1ce51a5922082),(2,p 0x5d72d282241cc1ce51a4922082),(3,p 0xb9694911ce61638e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t5501_ok : checkTreeNode 12 85 7 [1,0,0,0,2,5,0,4,0,0,3] [6] [] t5501 = true := by
  decide +kernel
def t1996 : CertTree := (.dual 48 [(2,p 0xb96a4975d320c51e6962882),(1,p 0xb96a4974d11cc51a5922082),(2,p 0xb96a4974511cc51a4922082),(3,p 0xb96a49144f18c51638e1882),(1,p 0xb52889e318c10840a1082)] [])
theorem t1996_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,0,0,4,0,3] [5] [] t1996 = true := by
  decide +kernel
def t1995 : CertTree := (.branch false t5508 [(1,t5509),(2,t5510),(3,t5511),(5,t5512),(6,t5513),(8,t5514)])
theorem t1995_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,0,4,0,5,3] [] [] t1995 = true := by
  dsimp only [t1995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5508_ok,t5509_ok,t5510_ok,t5511_ok,t5512_ok,t5513_ok,t5514_ok]
  decide +kernel
def t1994 : CertTree := (.dual 10002 [(612,p 0x5cb5245a905d324c51a6962882),(204,p 0x5cb5245a9055324c51a6962882),(613,p 0x5cb5245a9044d18c51a38e1882)] [])
theorem t1994_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,0,4,5,0,3] [] [] t1994 = true := by
  decide +kernel
def t1993 : CertTree := (.dual 10000 [(310,p 0x5d72d2816939324c5226962882),(266,p 0x5d72d2816939324c5225962882),(311,p 0x5d72d2816939320c51e5962882),(55,p 0x5d72d2814939120c51658e1882),(11,p 0x2ea92941120c51638e1882),(78,p 0x2e4a5234631438e1882),(1164,p 0xb52838a1082)] [])
theorem t1993_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,5,4,0,0,3] [] [] t1993 = true := by
  decide +kernel
def t1992 : CertTree := (.branch false t5501 [(1,t5502),(2,t5503),(3,t5504),(6,t5505),(8,t5506),(9,t5507)])
theorem t1992_ok : checkTreeNode 12 85 6 [1,0,0,0,2,5,0,4,0,0,3] [] [] t1992 = true := by
  dsimp only [t1992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5501_ok,t5502_ok,t5503_ok,t5504_ok,t5505_ok,t5506_ok,t5507_ok]
  decide +kernel
end Pure12L85
