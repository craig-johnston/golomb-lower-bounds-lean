import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208961 : CertTree := (.conflictDup 2 4 8 10)
theorem t208961_ok : checkTreeNode 12 85 16 [1,3,6,15,12,5,8,11,7,14,2] [] [] t208961 = true := by
  decide +kernel
def t208960 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t208960_ok : checkTreeNode 12 85 16 [1,3,6,0,12,5,8,11,7,14,2] [15] [] t208960 = true := by
  decide +kernel
def t204205 : CertTree := (.branch false t208960 [(3,t208961)])
theorem t204205_ok : checkTreeNode 12 85 15 [1,3,6,0,12,5,8,11,7,14,2] [] [] t204205 = true := by
  dsimp only [t204205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208960_ok,t208961_ok]
  decide +kernel
def t204204 : CertTree := (.conflictDup 3 5 6 9)
theorem t204204_ok : checkTreeNode 12 85 15 [1,3,6,14,12,5,8,11,7,0,2] [] [] t204204 = true := by
  decide +kernel
def t204203 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t204203_ok : checkTreeNode 12 85 15 [1,3,6,0,12,5,8,11,7,0,2] [14] [] t204203 = true := by
  decide +kernel
def t204202 : CertTree := (.conflictDup 4 6 9 11)
theorem t204202_ok : checkTreeNode 12 85 15 [1,3,6,0,11,5,8,12,7,14,2] [] [] t204202 = true := by
  decide +kernel
def t204201 : CertTree := (.conflictDup 2 4 6 8)
theorem t204201_ok : checkTreeNode 12 85 15 [1,3,6,14,11,5,8,12,7,0,2] [] [] t204201 = true := by
  decide +kernel
def t204200 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t204200_ok : checkTreeNode 12 85 15 [1,3,6,0,11,5,8,12,7,0,2] [14] [] t204200 = true := by
  decide +kernel
def t204199 : CertTree := (.conflictDup 6 8 8 11)
theorem t204199_ok : checkTreeNode 12 85 15 [1,3,6,0,8,5,12,11,7,14,2] [] [] t204199 = true := by
  decide +kernel
def t204198 : CertTree := (.conflictDup 1 4 6 8)
theorem t204198_ok : checkTreeNode 12 85 15 [1,3,6,14,8,5,12,11,7,0,2] [] [] t204198 = true := by
  decide +kernel
def t204197 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t204197_ok : checkTreeNode 12 85 15 [1,3,6,0,8,5,12,11,7,0,2] [14] [] t204197 = true := by
  decide +kernel
def t192732 : CertTree := (.conflictDup 7 9 9 11)
theorem t192732_ok : checkTreeNode 12 85 14 [1,3,6,0,12,5,11,8,7,13,2] [] [] t192732 = true := by
  decide +kernel
def t192731 : CertTree := (.conflictDup 2 4 6 8)
theorem t192731_ok : checkTreeNode 12 85 14 [1,3,6,13,12,5,11,8,7,0,2] [] [] t192731 = true := by
  decide +kernel
def t192730 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t192730_ok : checkTreeNode 12 85 14 [1,3,6,0,12,5,11,8,7,0,2] [13] [] t192730 = true := by
  decide +kernel
def t192729 : CertTree := (.conflictDup 7 9 9 11)
theorem t192729_ok : checkTreeNode 12 85 14 [1,3,6,0,11,5,12,8,7,13,2] [] [] t192729 = true := by
  decide +kernel
def t192728 : CertTree := (.dual 6 [(1,p 0x5cb5245a90)] [])
theorem t192728_ok : checkTreeNode 12 85 14 [1,3,6,13,11,5,12,8,7,0,2] [] [] t192728 = true := by
  decide +kernel
def t192727 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t192727_ok : checkTreeNode 12 85 14 [1,3,6,0,11,5,12,8,7,0,2] [13] [] t192727 = true := by
  decide +kernel
def t192726 : CertTree := (.branch false t204203 [(3,t204204),(9,t204205)])
theorem t192726_ok : checkTreeNode 12 85 14 [1,3,6,0,12,5,8,11,7,0,2] [] [] t192726 = true := by
  dsimp only [t192726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204203_ok,t204204_ok,t204205_ok]
  decide +kernel
def t192725 : CertTree := (.branch false t204200 [(3,t204201),(9,t204202)])
theorem t192725_ok : checkTreeNode 12 85 14 [1,3,6,0,11,5,8,12,7,0,2] [] [] t192725 = true := by
  dsimp only [t192725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204200_ok,t204201_ok,t204202_ok]
  decide +kernel
def t192724 : CertTree := (.branch false t204197 [(3,t204198),(9,t204199)])
theorem t192724_ok : checkTreeNode 12 85 14 [1,3,6,0,8,5,12,11,7,0,2] [] [] t192724 = true := by
  dsimp only [t192724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204197_ok,t204198_ok,t204199_ok]
  decide +kernel
def t192723 : CertTree := (.conflictDup 7 9 9 11)
theorem t192723_ok : checkTreeNode 12 85 14 [1,3,6,0,12,5,11,7,8,13,2] [] [] t192723 = true := by
  decide +kernel
def t192722 : CertTree := (.conflictDup 2 5 5 9)
theorem t192722_ok : checkTreeNode 12 85 14 [1,3,6,13,12,5,11,7,8,0,2] [] [] t192722 = true := by
  decide +kernel
def t192721 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t192721_ok : checkTreeNode 12 85 14 [1,3,6,0,12,5,11,7,8,0,2] [13] [] t192721 = true := by
  decide +kernel
def t192720 : CertTree := (.conflictDup 7 9 9 11)
theorem t192720_ok : checkTreeNode 12 85 14 [1,3,6,0,11,5,12,7,8,13,2] [] [] t192720 = true := by
  decide +kernel
def t192719 : CertTree := (.conflictDup 2 4 6 8)
theorem t192719_ok : checkTreeNode 12 85 14 [1,3,6,13,11,5,12,7,8,0,2] [] [] t192719 = true := by
  decide +kernel
def t192718 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t192718_ok : checkTreeNode 12 85 14 [1,3,6,0,11,5,12,7,8,0,2] [13] [] t192718 = true := by
  decide +kernel
def t192717 : CertTree := (.conflictDup 7 9 9 11)
theorem t192717_ok : checkTreeNode 12 85 14 [1,3,6,12,11,5,0,7,8,13,2] [] [] t192717 = true := by
  decide +kernel
def t192716 : CertTree := (.conflictDup 3 6 6 9)
theorem t192716_ok : checkTreeNode 12 85 14 [1,3,6,12,11,5,13,7,8,0,2] [] [] t192716 = true := by
  decide +kernel
def t192715 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t192715_ok : checkTreeNode 12 85 14 [1,3,6,12,11,5,0,7,8,0,2] [13] [] t192715 = true := by
  decide +kernel
def t169277 : CertTree := (.conflictDup 6 8 8 10)
theorem t169277_ok : checkTreeNode 12 85 13 [1,3,6,0,0,5,11,8,7,12,2] [] [] t169277 = true := by
  decide +kernel
def t169276 : CertTree := (.branch false t192730 [(3,t192731),(9,t192732)])
theorem t169276_ok : checkTreeNode 12 85 13 [1,3,6,0,12,5,11,8,7,0,2] [] [] t169276 = true := by
  dsimp only [t169276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192730_ok,t192731_ok,t192732_ok]
  decide +kernel
def t169275 : CertTree := (.dual 4 [(1,p 0x172d491a2948)] [])
theorem t169275_ok : checkTreeNode 12 85 13 [1,3,6,12,0,5,11,8,7,0,2] [] [] t169275 = true := by
  decide +kernel
def t169274 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d472278c41852082902),(1,p 0x2e5a922d481e68a41842082102),(2,p 0x2e5a922d481e68841842082102),(3,p 0x172d491a2908),(1,p 0x2d4a162108)] [])
theorem t169274_ok : checkTreeNode 12 85 13 [1,3,6,0,0,5,11,8,7,0,2] [12] [] t169274 = true := by
  decide +kernel
def t169273 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t169273_ok : checkTreeNode 12 85 13 [1,3,6,0,11,5,0,8,7,12,2] [] [] t169273 = true := by
  decide +kernel
def t169272 : CertTree := (.branch false t192727 [(3,t192728),(9,t192729)])
theorem t169272_ok : checkTreeNode 12 85 13 [1,3,6,0,11,5,12,8,7,0,2] [] [] t169272 = true := by
  dsimp only [t169272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192727_ok,t192728_ok,t192729_ok]
  decide +kernel
def t169271 : CertTree := (.dual 10000 [(714,p 0x5cb5245a904c939841ca),(1429,p 0x172d492239cc)] [])
theorem t169271_ok : checkTreeNode 12 85 13 [1,3,6,12,11,5,0,8,7,0,2] [] [] t169271 = true := by
  decide +kernel
def t169270 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t169270_ok : checkTreeNode 12 85 13 [1,3,6,0,11,5,0,8,7,0,2] [12] [] t169270 = true := by
  decide +kernel
def t169269 : CertTree := (.conflictDup 6 8 8 10)
theorem t169269_ok : checkTreeNode 12 85 13 [1,3,6,0,0,5,8,11,7,12,2] [] [] t169269 = true := by
  decide +kernel
def t169268 : CertTree := (.advance 5 7 t192726)
theorem t169268_ok : checkTreeNode 12 85 13 [1,3,6,0,12,5,8,11,7,0,2] [] [] t169268 = true := by
  dsimp only [t169268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192726_ok]
  decide +kernel
def t169267 : CertTree := (.conflictDup 2 4 7 9)
theorem t169267_ok : checkTreeNode 12 85 13 [1,3,6,12,0,5,8,11,7,0,2] [] [] t169267 = true := by
  decide +kernel
def t169266 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d472278c41852082902),(1,p 0x2e5a922d481e68a41842082102),(2,p 0x2e5a922d481e68841842082102),(3,p 0x172d491a2908),(1,p 0x2d4a162108)] [])
theorem t169266_ok : checkTreeNode 12 85 13 [1,3,6,0,0,5,8,11,7,0,2] [12] [] t169266 = true := by
  decide +kernel
def t169265 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t169265_ok : checkTreeNode 12 85 13 [1,3,6,0,11,5,8,0,7,12,2] [] [] t169265 = true := by
  decide +kernel
def t169264 : CertTree := (.advance 5 7 t192725)
theorem t169264_ok : checkTreeNode 12 85 13 [1,3,6,0,11,5,8,12,7,0,2] [] [] t169264 = true := by
  dsimp only [t169264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192725_ok]
  decide +kernel
def t169263 : CertTree := (.dual 10001 [(1667,p 0x2e5a924c941c420c),(1666,p 0xb5284210)] [])
theorem t169263_ok : checkTreeNode 12 85 13 [1,3,6,12,11,5,8,0,7,0,2] [] [] t169263 = true := by
  decide +kernel
def t169262 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t169262_ok : checkTreeNode 12 85 13 [1,3,6,0,11,5,8,0,7,0,2] [12] [] t169262 = true := by
  decide +kernel
def t169261 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t169261_ok : checkTreeNode 12 85 13 [1,3,6,0,8,5,0,11,7,12,2] [] [] t169261 = true := by
  decide +kernel
def t169260 : CertTree := (.advance 4 6 t192724)
theorem t169260_ok : checkTreeNode 12 85 13 [1,3,6,0,8,5,12,11,7,0,2] [] [] t169260 = true := by
  dsimp only [t169260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192724_ok]
  decide +kernel
def t169259 : CertTree := (.conflictDup 2 4 7 9)
theorem t169259_ok : checkTreeNode 12 85 13 [1,3,6,12,8,5,0,11,7,0,2] [] [] t169259 = true := by
  decide +kernel
def t169258 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t169258_ok : checkTreeNode 12 85 13 [1,3,6,0,8,5,0,11,7,0,2] [12] [] t169258 = true := by
  decide +kernel
def t169257 : CertTree := (.dual 10000 [(3333,p 0x6922106),(3334,p 0x162108)] [])
theorem t169257_ok : checkTreeNode 12 85 13 [1,3,6,0,0,5,11,7,8,12,2] [] [] t169257 = true := by
  decide +kernel
def t169256 : CertTree := (.branch false t192721 [(3,t192722),(9,t192723)])
theorem t169256_ok : checkTreeNode 12 85 13 [1,3,6,0,12,5,11,7,8,0,2] [] [] t169256 = true := by
  dsimp only [t169256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192721_ok,t192722_ok,t192723_ok]
  decide +kernel
def t169255 : CertTree := (.conflictDup 2 4 6 8)
theorem t169255_ok : checkTreeNode 12 85 13 [1,3,6,12,0,5,11,7,8,0,2] [] [] t169255 = true := by
  decide +kernel
def t169254 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d472278c41852082902),(1,p 0x2e5a922d481e68a41842082102),(2,p 0x2e5a922d481e68841842082102),(3,p 0x172d491a2908),(1,p 0x2d4a162108)] [])
theorem t169254_ok : checkTreeNode 12 85 13 [1,3,6,0,0,5,11,7,8,0,2] [12] [] t169254 = true := by
  decide +kernel
def t169253 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t169253_ok : checkTreeNode 12 85 13 [1,3,6,0,11,5,0,7,8,12,2] [] [] t169253 = true := by
  decide +kernel
def t169252 : CertTree := (.branch false t192718 [(3,t192719),(9,t192720)])
theorem t169252_ok : checkTreeNode 12 85 13 [1,3,6,0,11,5,12,7,8,0,2] [] [] t169252 = true := by
  dsimp only [t169252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192718_ok,t192719_ok,t192720_ok]
  decide +kernel
def t169251 : CertTree := (.branch false t192715 [(6,t192716),(9,t192717)])
theorem t169251_ok : checkTreeNode 12 85 13 [1,3,6,12,11,5,0,7,8,0,2] [] [] t169251 = true := by
  dsimp only [t169251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192715_ok,t192716_ok,t192717_ok]
  decide +kernel
def t169250 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t169250_ok : checkTreeNode 12 85 13 [1,3,6,0,11,5,0,7,8,0,2] [12] [] t169250 = true := by
  decide +kernel
def t133986 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t133986_ok : checkTreeNode 12 85 12 [1,3,6,0,0,5,0,8,7,11,2] [] [] t133986 = true := by
  decide +kernel
def t133985 : CertTree := (.branch false t169274 [(3,t169275),(4,t169276),(9,t169277)])
theorem t133985_ok : checkTreeNode 12 85 12 [1,3,6,0,0,5,11,8,7,0,2] [] [] t133985 = true := by
  dsimp only [t133985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169274_ok,t169275_ok,t169276_ok,t169277_ok]
  decide +kernel
def t133984 : CertTree := (.branch false t169270 [(3,t169271),(6,t169272),(9,t169273)])
theorem t133984_ok : checkTreeNode 12 85 12 [1,3,6,0,11,5,0,8,7,0,2] [] [] t133984 = true := by
  dsimp only [t133984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169270_ok,t169271_ok,t169272_ok,t169273_ok]
  decide +kernel
def t133983 : CertTree := (.dual 9998 [(333,p 0xb96a48b520992731118a40c51862883142),(1334,p 0xb96a49120e61a2948),(666,p 0xb96a4911ce61a2948)] [])
theorem t133983_ok : checkTreeNode 12 85 12 [1,3,6,11,0,5,0,8,7,0,2] [] [] t133983 = true := by
  decide +kernel
def t133982 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t133982_ok : checkTreeNode 12 85 12 [1,3,6,0,0,5,0,8,7,0,2] [11] [] t133982 = true := by
  decide +kernel
def t133981 : CertTree := (.conflictDup 5 7 9 11)
theorem t133981_ok : checkTreeNode 12 85 12 [1,3,6,0,0,5,8,0,7,11,2] [] [] t133981 = true := by
  decide +kernel
def t133980 : CertTree := (.branch false t169266 [(3,t169267),(4,t169268),(9,t169269)])
theorem t133980_ok : checkTreeNode 12 85 12 [1,3,6,0,0,5,8,11,7,0,2] [] [] t133980 = true := by
  dsimp only [t133980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169266_ok,t169267_ok,t169268_ok,t169269_ok]
  decide +kernel
def t133979 : CertTree := (.branch false t169262 [(3,t169263),(7,t169264),(9,t169265)])
theorem t133979_ok : checkTreeNode 12 85 12 [1,3,6,0,11,5,8,0,7,0,2] [] [] t133979 = true := by
  dsimp only [t133979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169262_ok,t169263_ok,t169264_ok,t169265_ok]
  decide +kernel
def t133978 : CertTree := (.dual 8 [(1,p 0x2e5a924c941c420c3c62902946),(1,p 0x2e5a924c841c314a)] [])
theorem t133978_ok : checkTreeNode 12 85 12 [1,3,6,11,0,5,8,0,7,0,2] [] [] t133978 = true := by
  decide +kernel
def t133977 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t133977_ok : checkTreeNode 12 85 12 [1,3,6,0,0,5,8,0,7,0,2] [11] [] t133977 = true := by
  decide +kernel
def t133976 : CertTree := (.conflictDup 4 6 9 11)
theorem t133976_ok : checkTreeNode 12 85 12 [1,3,6,0,8,5,0,0,7,11,2] [] [] t133976 = true := by
  decide +kernel
def t133975 : CertTree := (.branch false t169258 [(3,t169259),(6,t169260),(9,t169261)])
theorem t133975_ok : checkTreeNode 12 85 12 [1,3,6,0,8,5,0,11,7,0,2] [] [] t133975 = true := by
  dsimp only [t133975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169258_ok,t169259_ok,t169260_ok,t169261_ok]
  decide +kernel
def t133974 : CertTree := (.dual 20 [(1,p 0xb96a497250712830841478c41862083102),(7,p 0x16a5084202108)] [])
theorem t133974_ok : checkTreeNode 12 85 12 [1,3,6,0,8,5,11,0,7,0,2] [] [] t133974 = true := by
  decide +kernel
def t133973 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t133973_ok : checkTreeNode 12 85 12 [1,3,6,11,8,5,0,0,7,0,2] [] [] t133973 = true := by
  decide +kernel
def t133972 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t133972_ok : checkTreeNode 12 85 12 [1,3,6,0,8,5,0,0,7,0,2] [11] [] t133972 = true := by
  decide +kernel
def t133971 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t133971_ok : checkTreeNode 12 85 12 [1,3,6,0,0,5,0,7,8,11,2] [] [] t133971 = true := by
  decide +kernel
def t133970 : CertTree := (.branch false t169254 [(3,t169255),(4,t169256),(9,t169257)])
theorem t133970_ok : checkTreeNode 12 85 12 [1,3,6,0,0,5,11,7,8,0,2] [] [] t133970 = true := by
  dsimp only [t133970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169254_ok,t169255_ok,t169256_ok,t169257_ok]
  decide +kernel
def t133969 : CertTree := (.branch false t169250 [(3,t169251),(6,t169252),(9,t169253)])
theorem t133969_ok : checkTreeNode 12 85 12 [1,3,6,0,11,5,0,7,8,0,2] [] [] t133969 = true := by
  dsimp only [t133969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169250_ok,t169251_ok,t169252_ok,t169253_ok]
  decide +kernel
def t133968 : CertTree := (.dual 9998 [(333,p 0xb96a48b520992731118a40c51862883142),(1334,p 0xb96a49120e61a2948),(666,p 0xb96a4911ce61a2948)] [])
theorem t133968_ok : checkTreeNode 12 85 12 [1,3,6,11,0,5,0,7,8,0,2] [] [] t133968 = true := by
  decide +kernel
def t133967 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t133967_ok : checkTreeNode 12 85 12 [1,3,6,0,0,5,0,7,8,0,2] [11] [] t133967 = true := by
  decide +kernel
def t95602 : CertTree := (.branch false t133982 [(3,t133983),(4,t133984),(6,t133985),(9,t133986)])
theorem t95602_ok : checkTreeNode 12 85 11 [1,3,6,0,0,5,0,8,7,0,2] [] [] t95602 = true := by
  dsimp only [t95602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133982_ok,t133983_ok,t133984_ok,t133985_ok,t133986_ok]
  decide +kernel
def t95601 : CertTree := (.branch false t133977 [(3,t133978),(4,t133979),(7,t133980),(9,t133981)])
theorem t95601_ok : checkTreeNode 12 85 11 [1,3,6,0,0,5,8,0,7,0,2] [] [] t95601 = true := by
  dsimp only [t95601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133977_ok,t133978_ok,t133979_ok,t133980_ok,t133981_ok]
  decide +kernel
def t95600 : CertTree := (.branch false t133972 [(3,t133973),(6,t133974),(7,t133975),(9,t133976)])
theorem t95600_ok : checkTreeNode 12 85 11 [1,3,6,0,8,5,0,0,7,0,2] [] [] t95600 = true := by
  dsimp only [t95600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133972_ok,t133973_ok,t133974_ok,t133975_ok,t133976_ok]
  decide +kernel
def t95599 : CertTree := (.branch false t133967 [(3,t133968),(4,t133969),(6,t133970),(9,t133971)])
theorem t95599_ok : checkTreeNode 12 85 11 [1,3,6,0,0,5,0,7,8,0,2] [] [] t95599 = true := by
  dsimp only [t95599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133967_ok,t133968_ok,t133969_ok,t133970_ok,t133971_ok]
  decide +kernel
def t58343 : CertTree := (.advance 0 3 t95602)
theorem t58343_ok : checkTreeNode 12 85 10 [1,3,6,0,0,5,0,8,7,0,2] [] [] t58343 = true := by
  dsimp only [t58343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95602_ok]
  decide +kernel
def t58342 : CertTree := (.advance 0 3 t95601)
theorem t58342_ok : checkTreeNode 12 85 10 [1,3,6,0,0,5,8,0,7,0,2] [] [] t58342 = true := by
  dsimp only [t58342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95601_ok]
  decide +kernel
def t58341 : CertTree := (.advance 0 3 t95600)
theorem t58341_ok : checkTreeNode 12 85 10 [1,3,6,0,8,5,0,0,7,0,2] [] [] t58341 = true := by
  dsimp only [t58341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95600_ok]
  decide +kernel
def t58340 : CertTree := (.advance 0 3 t95599)
theorem t58340_ok : checkTreeNode 12 85 10 [1,3,6,0,0,5,0,7,8,0,2] [] [] t58340 = true := by
  dsimp only [t58340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95599_ok]
  decide +kernel
def t31004 : CertTree := (.conflictDup 0 3 9 11)
theorem t31004_ok : checkTreeNode 12 85 9 [1,3,6,0,0,5,0,0,7,8,2] [] [] t31004 = true := by
  decide +kernel
def t31003 : CertTree := (.advance 1 3 t58343)
theorem t31003_ok : checkTreeNode 12 85 9 [1,3,6,0,0,5,0,8,7,0,2] [] [] t31003 = true := by
  dsimp only [t31003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58343_ok]
  decide +kernel
def t31002 : CertTree := (.advance 1 3 t58342)
theorem t31002_ok : checkTreeNode 12 85 9 [1,3,6,0,0,5,8,0,7,0,2] [] [] t31002 = true := by
  dsimp only [t31002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58342_ok]
  decide +kernel
def t31001 : CertTree := (.advance 1 3 t58341)
theorem t31001_ok : checkTreeNode 12 85 9 [1,3,6,0,8,5,0,0,7,0,2] [] [] t31001 = true := by
  dsimp only [t31001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58341_ok]
  decide +kernel
def t31000 : CertTree := (.dual 10000 [(714,p 0x172d492e992730f18a40a51852882942),(1429,p 0x2e5a924d11ce61a2948)] [])
theorem t31000_ok : checkTreeNode 12 85 9 [1,3,6,8,0,5,0,0,7,0,2] [] [] t31000 = true := by
  decide +kernel
def t30999 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e62278c41852082902),(1,p 0x2e5a925d320e61e68a41842082102),(2,p 0x2e5a925d120e61e68841842082102),(3,p 0x2e5a924511ce61a2908),(1,p 0x16a5111ce7162108)] [])
theorem t30999_ok : checkTreeNode 12 85 9 [1,3,6,0,0,5,0,0,7,0,2] [8] [] t30999 = true := by
  decide +kernel
def t30998 : CertTree := (.conflictDup 0 3 9 11)
theorem t30998_ok : checkTreeNode 12 85 9 [1,3,6,0,0,5,0,7,0,8,2] [] [] t30998 = true := by
  decide +kernel
def t30997 : CertTree := (.advance 1 3 t58340)
theorem t30997_ok : checkTreeNode 12 85 9 [1,3,6,0,0,5,0,7,8,0,2] [] [] t30997 = true := by
  dsimp only [t30997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58340_ok]
  decide +kernel
def t30996 : CertTree := (.dual 2 [(1,p 0x174c94a06922106)] [])
theorem t30996_ok : checkTreeNode 12 85 9 [1,3,6,0,0,5,8,7,0,0,2] [] [] t30996 = true := by
  decide +kernel
def t30995 : CertTree := (.dual 10005 [(556,p 0x175cb4a0992730839468c41862083102),(2222,p 0x2e4a523c73982108),(1111,p 0xb92948739c2108),(2222,p 0x4a52)] [])
theorem t30995_ok : checkTreeNode 12 85 9 [1,3,6,0,8,5,0,7,0,0,2] [] [] t30995 = true := by
  decide +kernel
def t30994 : CertTree := (.dual 10 [(1,p 0x2eb92941120e61a3148),(1,p 0x2eb9294111ce61a2948),(1,p 0xb9294911ce61a2948)] [])
theorem t30994_ok : checkTreeNode 12 85 9 [1,3,6,8,0,5,0,7,0,0,2] [] [] t30994 = true := by
  decide +kernel
def t30993 : CertTree := (.dual 48 [(2,p 0x2eb96941724e62278c41852082902),(1,p 0x2eb96941320e61e68a41842082102),(2,p 0x2eb96941120e61e68841842082102),(3,p 0xb9694911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t30993_ok : checkTreeNode 12 85 9 [1,3,6,0,0,5,0,7,0,0,2] [8] [] t30993 = true := by
  decide +kernel
def t15532 : CertTree := (.conflictDup 1 3 9 11)
theorem t15532_ok : checkTreeNode 12 85 8 [1,3,6,0,0,5,0,0,0,7,2] [] [] t15532 = true := by
  decide +kernel
def t15531 : CertTree := (.branch false t30999 [(3,t31000),(4,t31001),(6,t31002),(7,t31003),(9,t31004)])
theorem t15531_ok : checkTreeNode 12 85 8 [1,3,6,0,0,5,0,0,7,0,2] [] [] t15531 = true := by
  dsimp only [t15531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30999_ok,t31000_ok,t31001_ok,t31002_ok,t31003_ok,t31004_ok]
  decide +kernel
def t15530 : CertTree := (.branch false t30993 [(3,t30994),(4,t30995),(6,t30996),(8,t30997),(9,t30998)])
theorem t15530_ok : checkTreeNode 12 85 8 [1,3,6,0,0,5,0,7,0,0,2] [] [] t15530 = true := by
  dsimp only [t15530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30993_ok,t30994_ok,t30995_ok,t30996_ok,t30997_ok,t30998_ok]
  decide +kernel
def t15529 : CertTree := (.dual 1 [(1,p 0x5532108162108)] [])
theorem t15529_ok : checkTreeNode 12 85 8 [1,3,6,0,0,5,7,0,0,0,2] [] [] t15529 = true := by
  decide +kernel
def t15528 : CertTree := (.dual 20 [(1,p 0x2ebae990730839478c41862083102),(7,p 0x5d344739c2108),(5,p 0x9a239ce)] [])
theorem t15528_ok : checkTreeNode 12 85 8 [1,3,6,0,7,5,0,0,0,0,2] [] [] t15528 = true := by
  decide +kernel
def t15527 : CertTree := (.dual 8 [(1,p 0xbae9a641cc3462902946),(1,p 0x5d74511ce61a2948)] [])
theorem t15527_ok : checkTreeNode 12 85 8 [1,3,6,7,0,5,0,0,0,0,2] [] [] t15527 = true := by
  decide +kernel
def t15526 : CertTree := (.dual 48 [(2,p 0x5d75d724e62278c41852082902),(1,p 0x5d75d320e61e68a41842082102),(2,p 0x5d75d120e61e68841842082102),(3,p 0x5d74511ce61a2908),(1,p 0x16a5111ce7162108)] [])
theorem t15526_ok : checkTreeNode 12 85 8 [1,3,6,0,0,5,0,0,0,0,2] [7] [] t15526 = true := by
  decide +kernel
def t7218 : CertTree := (.branch false t15526 [(3,t15527),(4,t15528),(6,t15529),(7,t15530),(8,t15531),(9,t15532)])
theorem t7218_ok : checkTreeNode 12 85 7 [1,3,6,0,0,5,0,0,0,0,2] [] [] t7218 = true := by
  dsimp only [t7218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15526_ok,t15527_ok,t15528_ok,t15529_ok,t15530_ok,t15531_ok,t15532_ok]
  decide +kernel
end Pure12L85
