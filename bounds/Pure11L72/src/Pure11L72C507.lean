import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230097 : CertTree := (.conflictDup 2 5 6 9)
theorem t230097_ok : checkTreeNode 11 72 18 [1,5,8,10,12,3,4,17,9,2] [16] [] t230097 = true := by
  decide +kernel
def t230096 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230096_ok : checkTreeNode 11 72 18 [1,5,8,10,12,3,4,0,9,2] [17,16] [] t230096 = true := by
  decide +kernel
def t229236 : CertTree := (.conflictDup 3 6 7 9)
theorem t229236_ok : checkTreeNode 11 72 17 [1,5,8,10,12,3,4,16,9,2] [] [] t229236 = true := by
  decide +kernel
def t229235 : CertTree := (.branch false t230096 [(7,t230097)])
theorem t229235_ok : checkTreeNode 11 72 17 [1,5,8,10,12,3,4,0,9,2] [16] [] t229235 = true := by
  dsimp only [t229235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230096_ok,t230097_ok]
  decide +kernel
def t227169 : CertTree := (.conflictDup 3 6 7 9)
theorem t227169_ok : checkTreeNode 11 72 16 [1,5,13,11,9,3,4,15,8,2] [14] [] t227169 = true := by
  decide +kernel
def t227168 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227168_ok : checkTreeNode 11 72 16 [1,5,13,11,9,3,4,0,8,2] [15,14] [] t227168 = true := by
  decide +kernel
def t227167 : CertTree := (.branch false t229235 [(7,t229236)])
theorem t227167_ok : checkTreeNode 11 72 16 [1,5,8,10,12,3,4,0,9,2] [] [] t227167 = true := by
  dsimp only [t227167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229235_ok,t229236_ok]
  decide +kernel
def t227166 : CertTree := (.conflictDup 2 4 6 9)
theorem t227166_ok : checkTreeNode 11 72 16 [1,9,14,12,4,3,15,5,6,2] [] [] t227166 = true := by
  decide +kernel
def t227165 : CertTree := (.dual 1 [] [])
theorem t227165_ok : checkTreeNode 11 72 16 [1,9,14,12,4,3,0,5,6,2] [15] [] t227165 = true := by
  decide +kernel
def t223266 : CertTree := (.conflictDup 2 4 7 10)
theorem t223266_ok : checkTreeNode 11 72 15 [1,5,13,11,9,3,4,14,8,2] [] [] t223266 = true := by
  decide +kernel
def t223265 : CertTree := (.branch false t227168 [(7,t227169)])
theorem t223265_ok : checkTreeNode 11 72 15 [1,5,13,11,9,3,4,0,8,2] [14] [] t223265 = true := by
  dsimp only [t223265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227168_ok,t227169_ok]
  decide +kernel
def t223264 : CertTree := (.conflictDup 3 6 7 10)
theorem t223264_ok : checkTreeNode 11 72 15 [1,5,11,9,12,3,4,14,8,2] [13] [] t223264 = true := by
  decide +kernel
def t223263 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t223263_ok : checkTreeNode 11 72 15 [1,5,11,9,12,3,4,0,8,2] [14,13] [] t223263 = true := by
  decide +kernel
def t223262 : CertTree := (.conflictDup 3 7 7 9)
theorem t223262_ok : checkTreeNode 11 72 15 [1,5,13,9,8,3,4,14,10,2] [] [] t223262 = true := by
  decide +kernel
def t223261 : CertTree := (.dual 2 [(1,p 0x22420e)] [])
theorem t223261_ok : checkTreeNode 11 72 15 [1,5,13,9,8,3,4,0,10,2] [14] [] t223261 = true := by
  decide +kernel
def t223260 : CertTree := (.advance 4 6 t227167)
theorem t223260_ok : checkTreeNode 11 72 15 [1,5,8,10,12,3,4,0,9,2] [] [] t223260 = true := by
  dsimp only [t223260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227167_ok]
  decide +kernel
def t223259 : CertTree := (.conflictDup 3 6 6 8)
theorem t223259_ok : checkTreeNode 11 72 15 [1,9,0,12,4,3,14,5,6,2] [] [] t223259 = true := by
  decide +kernel
def t223258 : CertTree := (.branch false t227165 [(6,t227166)])
theorem t223258_ok : checkTreeNode 11 72 15 [1,9,14,12,4,3,0,5,6,2] [] [] t223258 = true := by
  dsimp only [t223258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227165_ok,t227166_ok]
  decide +kernel
def t223257 : CertTree := (.dual 1 [] [])
theorem t223257_ok : checkTreeNode 11 72 15 [1,9,0,12,4,3,0,5,6,2] [14] [] t223257 = true := by
  decide +kernel
def t223256 : CertTree := (.conflictDup 0 3 5 8)
theorem t223256_ok : checkTreeNode 11 72 15 [1,9,12,0,4,3,14,5,6,2] [] [] t223256 = true := by
  decide +kernel
def t223255 : CertTree := (.conflictDup 1 3 3 6)
theorem t223255_ok : checkTreeNode 11 72 15 [1,9,12,14,4,3,0,5,6,2] [] [] t223255 = true := by
  decide +kernel
def t223254 : CertTree := (.dual 1 [] [])
theorem t223254_ok : checkTreeNode 11 72 15 [1,9,12,0,4,3,0,5,6,2] [14] [] t223254 = true := by
  decide +kernel
def t214031 : CertTree := (.conflictDup 3 6 6 10)
theorem t214031_ok : checkTreeNode 11 72 14 [1,5,0,13,9,3,4,11,8,2] [] [] t214031 = true := by
  decide +kernel
def t214030 : CertTree := (.conflictDup 0 3 7 9)
theorem t214030_ok : checkTreeNode 11 72 14 [1,5,13,0,9,3,4,11,8,2] [] [] t214030 = true := by
  decide +kernel
def t214029 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t214029_ok : checkTreeNode 11 72 14 [1,5,0,0,9,3,4,11,8,2] [13] [] t214029 = true := by
  decide +kernel
def t214028 : CertTree := (.conflictDup 3 6 7 10)
theorem t214028_ok : checkTreeNode 11 72 14 [1,5,0,11,9,3,4,13,8,2] [] [] t214028 = true := by
  decide +kernel
def t214027 : CertTree := (.branch false t223265 [(7,t223266)])
theorem t214027_ok : checkTreeNode 11 72 14 [1,5,13,11,9,3,4,0,8,2] [] [] t214027 = true := by
  dsimp only [t214027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223265_ok,t223266_ok]
  decide +kernel
def t214026 : CertTree := (.dual 10 [(1,p 0xa94838a418420a2c418820c2),(3,p 0x18c6)] [])
theorem t214026_ok : checkTreeNode 11 72 14 [1,5,0,11,9,3,4,0,8,2] [13] [] t214026 = true := by
  decide +kernel
def t214025 : CertTree := (.conflictDup 3 6 7 10)
theorem t214025_ok : checkTreeNode 11 72 14 [1,5,0,9,11,3,4,13,8,2] [12] [] t214025 = true := by
  decide +kernel
def t214024 : CertTree := (.conflictDup 1 3 4 7)
theorem t214024_ok : checkTreeNode 11 72 14 [1,5,13,9,11,3,4,0,8,2] [12] [] t214024 = true := by
  decide +kernel
def t214023 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t214023_ok : checkTreeNode 11 72 14 [1,5,0,9,11,3,4,0,8,2] [13,12] [] t214023 = true := by
  decide +kernel
def t214022 : CertTree := (.conflictDup 3 5 7 9)
theorem t214022_ok : checkTreeNode 11 72 14 [1,5,11,9,12,3,4,13,8,2] [] [] t214022 = true := by
  decide +kernel
def t214021 : CertTree := (.branch false t223263 [(7,t223264)])
theorem t214021_ok : checkTreeNode 11 72 14 [1,5,11,9,12,3,4,0,8,2] [13] [] t214021 = true := by
  dsimp only [t214021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223263_ok,t223264_ok]
  decide +kernel
def t214020 : CertTree := (.conflictDup 1 4 6 9)
theorem t214020_ok : checkTreeNode 11 72 14 [1,5,11,9,0,3,4,13,8,2] [12] [] t214020 = true := by
  decide +kernel
def t214019 : CertTree := (.conflictDup 2 4 4 7)
theorem t214019_ok : checkTreeNode 11 72 14 [1,5,11,9,13,3,4,0,8,2] [12] [] t214019 = true := by
  decide +kernel
def t214018 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t214018_ok : checkTreeNode 11 72 14 [1,5,11,9,0,3,4,0,8,2] [13,12] [] t214018 = true := by
  decide +kernel
def t214017 : CertTree := (.conflictDup 3 5 6 10)
theorem t214017_ok : checkTreeNode 11 72 14 [1,5,0,10,13,3,4,8,9,2] [] [] t214017 = true := by
  decide +kernel
def t214016 : CertTree := (.conflictDup 0 3 7 10)
theorem t214016_ok : checkTreeNode 11 72 14 [1,5,13,10,0,3,4,8,9,2] [] [] t214016 = true := by
  decide +kernel
def t214015 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t214015_ok : checkTreeNode 11 72 14 [1,5,0,10,0,3,4,8,9,2] [13] [] t214015 = true := by
  decide +kernel
def t214014 : CertTree := (.conflictDup 3 5 6 8)
theorem t214014_ok : checkTreeNode 11 72 14 [1,5,0,9,8,3,4,13,10,2] [] [] t214014 = true := by
  decide +kernel
def t214013 : CertTree := (.branch false t223261 [(7,t223262)])
theorem t214013_ok : checkTreeNode 11 72 14 [1,5,13,9,8,3,4,0,10,2] [] [] t214013 = true := by
  dsimp only [t214013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223261_ok,t223262_ok]
  decide +kernel
def t214012 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t214012_ok : checkTreeNode 11 72 14 [1,5,0,9,8,3,4,0,10,2] [13] [] t214012 = true := by
  decide +kernel
def t214011 : CertTree := (.conflictDup 0 4 7 10)
theorem t214011_ok : checkTreeNode 11 72 14 [1,5,10,8,0,3,4,13,9,2] [12] [] t214011 = true := by
  decide +kernel
def t214010 : CertTree := (.conflictDup 0 3 4 6)
theorem t214010_ok : checkTreeNode 11 72 14 [1,5,10,8,13,3,4,0,9,2] [12] [] t214010 = true := by
  decide +kernel
def t214009 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t214009_ok : checkTreeNode 11 72 14 [1,5,10,8,0,3,4,0,9,2] [13,12] [] t214009 = true := by
  decide +kernel
def t214008 : CertTree := (.advance 0 3 t223260)
theorem t214008_ok : checkTreeNode 11 72 14 [1,5,8,10,12,3,4,0,9,2] [] [] t214008 = true := by
  dsimp only [t214008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223260_ok]
  decide +kernel
def t214007 : CertTree := (.branch false t223257 [(2,t223258),(6,t223259)])
theorem t214007_ok : checkTreeNode 11 72 14 [1,9,0,12,4,3,0,5,6,2] [] [] t214007 = true := by
  dsimp only [t214007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223257_ok,t223258_ok,t223259_ok]
  decide +kernel
def t214006 : CertTree := (.branch false t223254 [(3,t223255),(6,t223256)])
theorem t214006_ok : checkTreeNode 11 72 14 [1,9,12,0,4,3,0,5,6,2] [] [] t214006 = true := by
  dsimp only [t214006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223254_ok,t223255_ok,t223256_ok]
  decide +kernel
def t195527 : CertTree := (.conflictDup 4 7 7 10)
theorem t195527_ok : checkTreeNode 11 72 13 [1,5,0,11,12,3,4,9,8,2] [] [] t195527 = true := by
  decide +kernel
def t195526 : CertTree := (.conflictDup 1 3 7 9)
theorem t195526_ok : checkTreeNode 11 72 13 [1,5,12,11,0,3,4,9,8,2] [] [] t195526 = true := by
  decide +kernel
def t195525 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t195525_ok : checkTreeNode 11 72 13 [1,5,0,11,0,3,4,9,8,2] [12] [] t195525 = true := by
  decide +kernel
def t195524 : CertTree := (.branch false t214029 [(2,t214030),(3,t214031)])
theorem t195524_ok : checkTreeNode 11 72 13 [1,5,0,0,9,3,4,11,8,2] [] [] t195524 = true := by
  dsimp only [t195524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214029_ok,t214030_ok,t214031_ok]
  decide +kernel
def t195523 : CertTree := (.branch false t214026 [(2,t214027),(7,t214028)])
theorem t195523_ok : checkTreeNode 11 72 13 [1,5,0,11,9,3,4,0,8,2] [] [] t195523 = true := by
  dsimp only [t195523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214026_ok,t214027_ok,t214028_ok]
  decide +kernel
def t195522 : CertTree := (.conflictDup 3 5 7 10)
theorem t195522_ok : checkTreeNode 11 72 13 [1,5,0,9,12,3,4,11,8,2] [] [] t195522 = true := by
  decide +kernel
def t195521 : CertTree := (.conflictDup 2 4 7 10)
theorem t195521_ok : checkTreeNode 11 72 13 [1,5,12,9,0,3,4,11,8,2] [] [] t195521 = true := by
  decide +kernel
def t195520 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t195520_ok : checkTreeNode 11 72 13 [1,5,0,9,0,3,4,11,8,2] [12] [] t195520 = true := by
  decide +kernel
def t195519 : CertTree := (.conflictDup 3 5 7 9)
theorem t195519_ok : checkTreeNode 11 72 13 [1,5,0,9,11,3,4,12,8,2] [] [] t195519 = true := by
  decide +kernel
def t195518 : CertTree := (.conflictDup 0 3 4 7)
theorem t195518_ok : checkTreeNode 11 72 13 [1,5,12,9,11,3,4,0,8,2] [] [] t195518 = true := by
  decide +kernel
def t195517 : CertTree := (.branch false t214023 [(2,t214024),(7,t214025)])
theorem t195517_ok : checkTreeNode 11 72 13 [1,5,0,9,11,3,4,0,8,2] [12] [] t195517 = true := by
  dsimp only [t195517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214023_ok,t214024_ok,t214025_ok]
  decide +kernel
def t195516 : CertTree := (.conflictDup 2 4 7 9)
theorem t195516_ok : checkTreeNode 11 72 13 [1,5,11,9,0,3,4,12,8,2] [] [] t195516 = true := by
  decide +kernel
def t195515 : CertTree := (.branch false t214021 [(7,t214022)])
theorem t195515_ok : checkTreeNode 11 72 13 [1,5,11,9,12,3,4,0,8,2] [] [] t195515 = true := by
  dsimp only [t195515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214021_ok,t214022_ok]
  decide +kernel
def t195514 : CertTree := (.branch false t214018 [(4,t214019),(7,t214020)])
theorem t195514_ok : checkTreeNode 11 72 13 [1,5,11,9,0,3,4,0,8,2] [12] [] t195514 = true := by
  dsimp only [t195514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214018_ok,t214019_ok,t214020_ok]
  decide +kernel
def t195513 : CertTree := (.conflictDup 2 4 7 9)
theorem t195513_ok : checkTreeNode 11 72 13 [1,5,9,11,0,3,4,12,8,2] [] [] t195513 = true := by
  decide +kernel
def t195512 : CertTree := (.conflictDup 0 3 4 6)
theorem t195512_ok : checkTreeNode 11 72 13 [1,5,9,11,12,3,4,0,8,2] [] [] t195512 = true := by
  decide +kernel
def t195511 : CertTree := (.dual 11 [(1,p 0x2a520e25061e3148),(3,p 0x8420314a)] [])
theorem t195511_ok : checkTreeNode 11 72 13 [1,5,9,11,0,3,4,0,8,2] [12] [] t195511 = true := by
  decide +kernel
def t195510 : CertTree := (.branch false t214015 [(2,t214016),(4,t214017)])
theorem t195510_ok : checkTreeNode 11 72 13 [1,5,0,10,0,3,4,8,9,2] [] [] t195510 = true := by
  dsimp only [t195510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214015_ok,t214016_ok,t214017_ok]
  decide +kernel
def t195509 : CertTree := (.conflictDup 3 6 7 9)
theorem t195509_ok : checkTreeNode 11 72 13 [1,5,0,10,8,3,4,9,12,2] [] [] t195509 = true := by
  decide +kernel
def t195508 : CertTree := (.conflictDup 0 3 3 5)
theorem t195508_ok : checkTreeNode 11 72 13 [1,5,12,10,8,3,4,9,0,2] [] [] t195508 = true := by
  decide +kernel
def t195507 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t195507_ok : checkTreeNode 11 72 13 [1,5,0,10,8,3,4,9,0,2] [12] [] t195507 = true := by
  decide +kernel
def t195506 : CertTree := (.branch false t214012 [(2,t214013),(7,t214014)])
theorem t195506_ok : checkTreeNode 11 72 13 [1,5,0,9,8,3,4,0,10,2] [] [] t195506 = true := by
  dsimp only [t195506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214012_ok,t214013_ok,t214014_ok]
  decide +kernel
def t195505 : CertTree := (.conflictDup 4 7 7 9)
theorem t195505_ok : checkTreeNode 11 72 13 [1,5,0,8,12,3,4,10,9,2] [] [] t195505 = true := by
  decide +kernel
def t195504 : CertTree := (.conflictDup 1 4 6 10)
theorem t195504_ok : checkTreeNode 11 72 13 [1,5,12,8,0,3,4,10,9,2] [] [] t195504 = true := by
  decide +kernel
def t195503 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t195503_ok : checkTreeNode 11 72 13 [1,5,0,8,0,3,4,10,9,2] [12] [] t195503 = true := by
  decide +kernel
def t195502 : CertTree := (.conflictDup 3 6 7 9)
theorem t195502_ok : checkTreeNode 11 72 13 [1,5,0,8,10,3,4,12,9,2] [] [] t195502 = true := by
  decide +kernel
def t195501 : CertTree := (.conflictDup 1 3 4 7)
theorem t195501_ok : checkTreeNode 11 72 13 [1,5,12,8,10,3,4,0,9,2] [] [] t195501 = true := by
  decide +kernel
def t195500 : CertTree := (.dual 10 [(1,p 0xa94838a418420a2c418820c2),(3,p 0x18c6)] [])
theorem t195500_ok : checkTreeNode 11 72 13 [1,5,0,8,10,3,4,0,9,2] [12] [] t195500 = true := by
  decide +kernel
def t195499 : CertTree := (.conflictDup 1 4 7 10)
theorem t195499_ok : checkTreeNode 11 72 13 [1,5,10,8,0,3,4,12,9,2] [] [] t195499 = true := by
  decide +kernel
def t195498 : CertTree := (.conflictDup 1 3 4 6)
theorem t195498_ok : checkTreeNode 11 72 13 [1,5,10,8,12,3,4,0,9,2] [] [] t195498 = true := by
  decide +kernel
def t195497 : CertTree := (.branch false t214009 [(4,t214010),(7,t214011)])
theorem t195497_ok : checkTreeNode 11 72 13 [1,5,10,8,0,3,4,0,9,2] [12] [] t195497 = true := by
  dsimp only [t195497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214009_ok,t214010_ok,t214011_ok]
  decide +kernel
def t195496 : CertTree := (.conflictDup 1 4 7 10)
theorem t195496_ok : checkTreeNode 11 72 13 [1,5,8,10,0,3,4,12,9,2] [] [] t195496 = true := by
  decide +kernel
def t195495 : CertTree := (.advance 1 3 t214008)
theorem t195495_ok : checkTreeNode 11 72 13 [1,5,8,10,12,3,4,0,9,2] [] [] t195495 = true := by
  dsimp only [t195495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214008_ok]
  decide +kernel
def t195494 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t195494_ok : checkTreeNode 11 72 13 [1,5,8,10,0,3,4,0,9,2] [12] [] t195494 = true := by
  decide +kernel
def t195493 : CertTree := (.conflictDup 2 5 6 9)
theorem t195493_ok : checkTreeNode 11 72 13 [1,0,9,10,4,3,12,5,6,2] [] [] t195493 = true := by
  decide +kernel
def t195492 : CertTree := (.conflictDup 0 2 7 10)
theorem t195492_ok : checkTreeNode 11 72 13 [1,12,9,10,4,3,0,5,6,2] [] [] t195492 = true := by
  decide +kernel
def t195491 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t195491_ok : checkTreeNode 11 72 13 [1,0,9,10,4,3,0,5,6,2] [12] [] t195491 = true := by
  decide +kernel
def t195490 : CertTree := (.dual 1 [(1,p 0x1218c6)] [])
theorem t195490_ok : checkTreeNode 11 72 13 [1,9,0,0,4,3,12,5,6,2] [] [] t195490 = true := by
  decide +kernel
def t195489 : CertTree := (.advance 7 10 t214007)
theorem t195489_ok : checkTreeNode 11 72 13 [1,9,0,12,4,3,0,5,6,2] [] [] t195489 = true := by
  dsimp only [t195489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214007_ok]
  decide +kernel
def t195488 : CertTree := (.advance 7 10 t214006)
theorem t195488_ok : checkTreeNode 11 72 13 [1,9,12,0,4,3,0,5,6,2] [] [] t195488 = true := by
  dsimp only [t195488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214006_ok]
  decide +kernel
def t195487 : CertTree := (.dual 1 [(1,p 0x1218c6)] [])
theorem t195487_ok : checkTreeNode 11 72 13 [1,9,0,0,4,3,0,5,6,2] [12] [] t195487 = true := by
  decide +kernel
def t195486 : CertTree := (.conflictDup 1 3 7 10)
theorem t195486_ok : checkTreeNode 11 72 13 [1,8,11,6,4,3,0,5,12,2] [] [] t195486 = true := by
  decide +kernel
def t195485 : CertTree := (.conflictDup 2 4 6 8)
theorem t195485_ok : checkTreeNode 11 72 13 [1,8,11,6,4,3,12,5,0,2] [] [] t195485 = true := by
  decide +kernel
def t195484 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t195484_ok : checkTreeNode 11 72 13 [1,8,11,6,4,3,0,5,0,2] [12] [] t195484 = true := by
  decide +kernel
def t166796 : CertTree := (.dual 9999 [(1667,p 0xd1c318818c2),(1666,p 0xb1c318818c2)] [])
theorem t166796_ok : checkTreeNode 11 72 12 [1,5,0,0,11,3,4,9,8,2] [] [] t166796 = true := by
  decide +kernel
def t166795 : CertTree := (.branch false t195525 [(2,t195526),(4,t195527)])
theorem t166795_ok : checkTreeNode 11 72 12 [1,5,0,11,0,3,4,9,8,2] [] [] t166795 = true := by
  dsimp only [t166795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195525_ok,t195526_ok,t195527_ok]
  decide +kernel
def t166794 : CertTree := (.conflictDup 0 3 7 9)
theorem t166794_ok : checkTreeNode 11 72 12 [1,5,11,0,0,3,4,9,8,2] [] [] t166794 = true := by
  decide +kernel
def t166793 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t166793_ok : checkTreeNode 11 72 12 [1,5,0,0,0,3,4,9,8,2] [11] [] t166793 = true := by
  decide +kernel
def t166792 : CertTree := (.advance 4 6 t195524)
theorem t166792_ok : checkTreeNode 11 72 12 [1,5,0,0,9,3,4,11,8,2] [] [] t166792 = true := by
  dsimp only [t166792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195524_ok]
  decide +kernel
def t166791 : CertTree := (.advance 4 6 t195523)
theorem t166791_ok : checkTreeNode 11 72 12 [1,5,0,11,9,3,4,0,8,2] [] [] t166791 = true := by
  dsimp only [t166791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195523_ok]
  decide +kernel
def t166790 : CertTree := (.conflictDup 1 3 4 7)
theorem t166790_ok : checkTreeNode 11 72 12 [1,5,11,0,9,3,4,0,8,2] [] [] t166790 = true := by
  decide +kernel
def t166789 : CertTree := (.dual 10003 [(1429,p 0x15290710830b24318818c2),(4285,p 0x1218c6)] [])
theorem t166789_ok : checkTreeNode 11 72 12 [1,5,0,0,9,3,4,0,8,2] [11] [] t166789 = true := by
  decide +kernel
def t166788 : CertTree := (.branch false t195520 [(2,t195521),(4,t195522)])
theorem t166788_ok : checkTreeNode 11 72 12 [1,5,0,9,0,3,4,11,8,2] [] [] t166788 = true := by
  dsimp only [t166788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195520_ok,t195521_ok,t195522_ok]
  decide +kernel
def t166787 : CertTree := (.branch false t195517 [(2,t195518),(7,t195519)])
theorem t166787_ok : checkTreeNode 11 72 12 [1,5,0,9,11,3,4,0,8,2] [] [] t166787 = true := by
  dsimp only [t166787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195517_ok,t195518_ok,t195519_ok]
  decide +kernel
def t166786 : CertTree := (.branch false t195514 [(4,t195515),(7,t195516)])
theorem t166786_ok : checkTreeNode 11 72 12 [1,5,11,9,0,3,4,0,8,2] [] [] t166786 = true := by
  dsimp only [t166786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195514_ok,t195515_ok,t195516_ok]
  decide +kernel
def t166785 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394824418820c2),(3,p 0x529418c6)] [])
theorem t166785_ok : checkTreeNode 11 72 12 [1,5,0,9,0,3,4,0,8,2] [11] [] t166785 = true := by
  decide +kernel
def t166784 : CertTree := (.conflictDup 0 3 6 8)
theorem t166784_ok : checkTreeNode 11 72 12 [1,5,9,0,0,3,4,11,8,2] [] [] t166784 = true := by
  decide +kernel
def t166783 : CertTree := (.conflictDup 1 3 4 6)
theorem t166783_ok : checkTreeNode 11 72 12 [1,5,9,0,11,3,4,0,8,2] [] [] t166783 = true := by
  decide +kernel
def t166782 : CertTree := (.branch false t195511 [(4,t195512),(7,t195513)])
theorem t166782_ok : checkTreeNode 11 72 12 [1,5,9,11,0,3,4,0,8,2] [] [] t166782 = true := by
  dsimp only [t166782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195511_ok,t195512_ok,t195513_ok]
  decide +kernel
def t166781 : CertTree := (.dual 2 [(1,p 0x1121071a2108)] [])
theorem t166781_ok : checkTreeNode 11 72 12 [1,5,9,0,0,3,4,0,8,2] [11] [] t166781 = true := by
  decide +kernel
def t166780 : CertTree := (.advance 6 8 t195510)
theorem t166780_ok : checkTreeNode 11 72 12 [1,5,0,10,0,3,4,8,9,2] [] [] t166780 = true := by
  dsimp only [t166780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195510_ok]
  decide +kernel
def t166779 : CertTree := (.conflictDup 4 6 8 10)
theorem t166779_ok : checkTreeNode 11 72 12 [1,5,0,9,10,3,4,8,11,2] [] [] t166779 = true := by
  decide +kernel
def t166778 : CertTree := (.conflictDup 1 4 4 8)
theorem t166778_ok : checkTreeNode 11 72 12 [1,5,11,9,10,3,4,8,0,2] [] [] t166778 = true := by
  decide +kernel
def t166777 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t166777_ok : checkTreeNode 11 72 12 [1,5,0,9,10,3,4,8,0,2] [11] [] t166777 = true := by
  decide +kernel
def t166776 : CertTree := (.branch false t195507 [(2,t195508),(8,t195509)])
theorem t166776_ok : checkTreeNode 11 72 12 [1,5,0,10,8,3,4,9,0,2] [] [] t166776 = true := by
  dsimp only [t166776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195507_ok,t195508_ok,t195509_ok]
  decide +kernel
def t166775 : CertTree := (.advance 8 10 t195506)
theorem t166775_ok : checkTreeNode 11 72 12 [1,5,0,9,8,3,4,0,10,2] [] [] t166775 = true := by
  dsimp only [t166775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195506_ok]
  decide +kernel
def t166774 : CertTree := (.branch false t195503 [(2,t195504),(4,t195505)])
theorem t166774_ok : checkTreeNode 11 72 12 [1,5,0,8,0,3,4,10,9,2] [] [] t166774 = true := by
  dsimp only [t166774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195503_ok,t195504_ok,t195505_ok]
  decide +kernel
def t166773 : CertTree := (.branch false t195500 [(2,t195501),(7,t195502)])
theorem t166773_ok : checkTreeNode 11 72 12 [1,5,0,8,10,3,4,0,9,2] [] [] t166773 = true := by
  dsimp only [t166773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195500_ok,t195501_ok,t195502_ok]
  decide +kernel
def t166772 : CertTree := (.branch false t195497 [(4,t195498),(7,t195499)])
theorem t166772_ok : checkTreeNode 11 72 12 [1,5,10,8,0,3,4,0,9,2] [] [] t166772 = true := by
  dsimp only [t166772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195497_ok,t195498_ok,t195499_ok]
  decide +kernel
def t166771 : CertTree := (.conflictDup 3 5 7 9)
theorem t166771_ok : checkTreeNode 11 72 12 [1,5,0,8,11,3,4,9,10,2] [] [] t166771 = true := by
  decide +kernel
def t166770 : CertTree := (.conflictDup 2 4 7 9)
theorem t166770_ok : checkTreeNode 11 72 12 [1,5,11,8,0,3,4,9,10,2] [] [] t166770 = true := by
  decide +kernel
def t166769 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t166769_ok : checkTreeNode 11 72 12 [1,5,0,8,0,3,4,9,10,2] [11] [] t166769 = true := by
  decide +kernel
def t166768 : CertTree := (.conflictDup 0 4 7 10)
theorem t166768_ok : checkTreeNode 11 72 12 [1,5,9,8,0,3,4,11,10,2] [] [] t166768 = true := by
  decide +kernel
def t166767 : CertTree := (.conflictDup 1 3 4 6)
theorem t166767_ok : checkTreeNode 11 72 12 [1,5,9,8,11,3,4,0,10,2] [] [] t166767 = true := by
  decide +kernel
def t166766 : CertTree := (.dual 2 [(1,p 0x44841c314a)] [])
theorem t166766_ok : checkTreeNode 11 72 12 [1,5,9,8,0,3,4,0,10,2] [11] [] t166766 = true := by
  decide +kernel
def t166765 : CertTree := (.branch false t195494 [(4,t195495),(7,t195496)])
theorem t166765_ok : checkTreeNode 11 72 12 [1,5,8,10,0,3,4,0,9,2] [] [] t166765 = true := by
  dsimp only [t166765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195494_ok,t195495_ok,t195496_ok]
  decide +kernel
def t166764 : CertTree := (.conflictDup 1 3 8 10)
theorem t166764_ok : checkTreeNode 11 72 12 [1,5,8,10,9,3,4,0,11,2] [] [] t166764 = true := by
  decide +kernel
def t166763 : CertTree := (.conflictDup 2 4 5 8)
theorem t166763_ok : checkTreeNode 11 72 12 [1,5,8,10,9,3,4,11,0,2] [] [] t166763 = true := by
  decide +kernel
def t166762 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a),(2,p 0x1554a41c420c),(2,p 0x2a5210),(1,p 0x5252)] [])
theorem t166762_ok : checkTreeNode 11 72 12 [1,5,8,10,9,3,4,0,0,2] [11] [] t166762 = true := by
  decide +kernel
def t166761 : CertTree := (.conflictDup 0 4 7 10)
theorem t166761_ok : checkTreeNode 11 72 12 [1,5,8,9,0,3,4,11,10,2] [] [] t166761 = true := by
  decide +kernel
def t166760 : CertTree := (.conflictDup 0 3 4 6)
theorem t166760_ok : checkTreeNode 11 72 12 [1,5,8,9,11,3,4,0,10,2] [] [] t166760 = true := by
  decide +kernel
def t166759 : CertTree := (.dual 9998 [(833,p 0x2a520e29061e3948),(2500,p 0x8420314a)] [])
theorem t166759_ok : checkTreeNode 11 72 12 [1,5,8,9,0,3,4,0,10,2] [11] [] t166759 = true := by
  decide +kernel
def t166758 : CertTree := (.branch false t195491 [(1,t195492),(6,t195493)])
theorem t166758_ok : checkTreeNode 11 72 12 [1,0,9,10,4,3,0,5,6,2] [] [] t166758 = true := by
  dsimp only [t166758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195491_ok,t195492_ok,t195493_ok]
  decide +kernel
def t166757 : CertTree := (.branch false t195487 [(2,t195488),(3,t195489),(6,t195490)])
theorem t166757_ok : checkTreeNode 11 72 12 [1,9,0,0,4,3,0,5,6,2] [] [] t166757 = true := by
  dsimp only [t166757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195487_ok,t195488_ok,t195489_ok,t195490_ok]
  decide +kernel
def t166756 : CertTree := (.conflictDup 3 6 8 10)
theorem t166756_ok : checkTreeNode 11 72 12 [1,8,0,6,4,3,0,5,11,2] [] [] t166756 = true := by
  decide +kernel
def t166755 : CertTree := (.dual 13 [(1,p 0x2a5250292714930a49452483c618830c2),(1,p 0x4a52)] [])
theorem t166755_ok : checkTreeNode 11 72 12 [1,8,0,6,4,3,11,5,0,2] [] [] t166755 = true := by
  decide +kernel
def t166754 : CertTree := (.branch false t195484 [(6,t195485),(8,t195486)])
theorem t166754_ok : checkTreeNode 11 72 12 [1,8,11,6,4,3,0,5,0,2] [] [] t166754 = true := by
  dsimp only [t166754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195484_ok,t195485_ok,t195486_ok]
  decide +kernel
def t166753 : CertTree := (.dual 9998 [(571,p 0x54a4a0a94730a39439c834618830c2),(858,p 0x2a52503c739839ca1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t166753_ok : checkTreeNode 11 72 12 [1,8,0,6,4,3,0,5,0,2] [11] [] t166753 = true := by
  decide +kernel
def t166752 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t166752_ok : checkTreeNode 11 72 12 [1,9,6,0,4,3,5,0,11,2] [] [] t166752 = true := by
  decide +kernel
def t166751 : CertTree := (.conflictDup 0 3 6 8)
theorem t166751_ok : checkTreeNode 11 72 12 [1,9,6,0,4,3,5,11,0,2] [] [] t166751 = true := by
  decide +kernel
def t166750 : CertTree := (.conflictDup 1 3 3 5)
theorem t166750_ok : checkTreeNode 11 72 12 [1,9,6,11,4,3,5,0,0,2] [] [] t166750 = true := by
  decide +kernel
def t166749 : CertTree := (.dual 10005 [(556,p 0x555290714830841478e41862082102),(1111,p 0x154c841c420c24420c2104)] [])
theorem t166749_ok : checkTreeNode 11 72 12 [1,9,6,0,4,3,5,0,0,2] [11] [] t166749 = true := by
  decide +kernel
def t166748 : CertTree := (.conflictDup 4 7 7 10)
theorem t166748_ok : checkTreeNode 11 72 12 [1,0,0,5,4,3,11,10,6,2] [] [] t166748 = true := by
  decide +kernel
def t166747 : CertTree := (.conflictDup 2 4 7 9)
theorem t166747_ok : checkTreeNode 11 72 12 [1,0,11,5,4,3,0,10,6,2] [] [] t166747 = true := by
  decide +kernel
def t166746 : CertTree := (.conflictDup 0 2 3 6)
theorem t166746_ok : checkTreeNode 11 72 12 [1,11,0,5,4,3,0,10,6,2] [] [] t166746 = true := by
  decide +kernel
def t166745 : CertTree := (.dual 10005 [(556,p 0x1528e614728739069a3082),(555,p 0x78e730739438e1882),(556,p 0x3c739838e1882)] [])
theorem t166745_ok : checkTreeNode 11 72 12 [1,0,0,5,4,3,0,10,6,2] [11] [] t166745 = true := by
  decide +kernel
def t166744 : CertTree := (.conflictDup 2 5 7 10)
theorem t166744_ok : checkTreeNode 11 72 12 [1,0,10,5,4,3,0,11,6,2] [] [] t166744 = true := by
  decide +kernel
def t166743 : CertTree := (.dual 10005 [(556,p 0xa94838a418520a2104162882),(2777,p 0x21080a1082)] [])
theorem t166743_ok : checkTreeNode 11 72 12 [1,0,10,5,4,3,11,0,6,2] [] [] t166743 = true := by
  decide +kernel
def t166742 : CertTree := (.conflictDup 0 2 3 6)
theorem t166742_ok : checkTreeNode 11 72 12 [1,11,10,5,4,3,0,0,6,2] [] [] t166742 = true := by
  decide +kernel
def t166741 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t166741_ok : checkTreeNode 11 72 12 [1,0,10,5,4,3,0,0,6,2] [11] [] t166741 = true := by
  decide +kernel
def t166740 : CertTree := (.conflictDup 5 7 7 9)
theorem t166740_ok : checkTreeNode 11 72 12 [1,0,0,5,4,3,11,6,8,2] [] [] t166740 = true := by
  decide +kernel
def t166739 : CertTree := (.conflictDup 2 4 7 10)
theorem t166739_ok : checkTreeNode 11 72 12 [1,0,11,5,4,3,0,6,8,2] [] [] t166739 = true := by
  decide +kernel
def t166738 : CertTree := (.conflictDup 0 2 3 6)
theorem t166738_ok : checkTreeNode 11 72 12 [1,11,0,5,4,3,0,6,8,2] [] [] t166738 = true := by
  decide +kernel
def t166737 : CertTree := (.dual 8 [(1,p 0xa9073073945922082),(1,p 0x739c38a1082)] [])
theorem t166737_ok : checkTreeNode 11 72 12 [1,0,0,5,4,3,0,6,8,2] [11] [] t166737 = true := by
  decide +kernel
def t130255 : CertTree := (.branch false t166793 [(2,t166794),(3,t166795),(4,t166796)])
theorem t130255_ok : checkTreeNode 11 72 11 [1,5,0,0,0,3,4,9,8,2] [] [] t130255 = true := by
  dsimp only [t130255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166793_ok,t166794_ok,t166795_ok,t166796_ok]
  decide +kernel
def t130254 : CertTree := (.branch false t166789 [(2,t166790),(3,t166791),(7,t166792)])
theorem t130254_ok : checkTreeNode 11 72 11 [1,5,0,0,9,3,4,0,8,2] [] [] t130254 = true := by
  dsimp only [t130254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166789_ok,t166790_ok,t166791_ok,t166792_ok]
  decide +kernel
def t130253 : CertTree := (.branch false t166785 [(2,t166786),(4,t166787),(7,t166788)])
theorem t130253_ok : checkTreeNode 11 72 11 [1,5,0,9,0,3,4,0,8,2] [] [] t130253 = true := by
  dsimp only [t130253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166785_ok,t166786_ok,t166787_ok,t166788_ok]
  decide +kernel
def t130252 : CertTree := (.branch false t166781 [(3,t166782),(4,t166783),(7,t166784)])
theorem t130252_ok : checkTreeNode 11 72 11 [1,5,9,0,0,3,4,0,8,2] [] [] t130252 = true := by
  dsimp only [t130252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166781_ok,t166782_ok,t166783_ok,t166784_ok]
  decide +kernel
def t130251 : CertTree := (.conflictDup 4 7 7 9)
theorem t130251_ok : checkTreeNode 11 72 11 [1,5,0,0,10,3,4,8,9,2] [] [] t130251 = true := by
  decide +kernel
def t130250 : CertTree := (.advance 8 10 t166780)
theorem t130250_ok : checkTreeNode 11 72 11 [1,5,0,10,0,3,4,8,9,2] [] [] t130250 = true := by
  dsimp only [t130250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166780_ok]
  decide +kernel
def t130249 : CertTree := (.conflictDup 1 3 5 8)
theorem t130249_ok : checkTreeNode 11 72 11 [1,5,10,0,0,3,4,8,9,2] [] [] t130249 = true := by
  decide +kernel
def t130248 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t130248_ok : checkTreeNode 11 72 11 [1,5,0,0,0,3,4,8,9,2] [10] [] t130248 = true := by
  decide +kernel
def t130247 : CertTree := (.conflictDup 6 8 8 10)
theorem t130247_ok : checkTreeNode 11 72 11 [1,5,0,9,0,3,4,8,10,2] [] [] t130247 = true := by
  decide +kernel
def t130246 : CertTree := (.branch false t166777 [(2,t166778),(8,t166779)])
theorem t130246_ok : checkTreeNode 11 72 11 [1,5,0,9,10,3,4,8,0,2] [] [] t130246 = true := by
  dsimp only [t130246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166777_ok,t166778_ok,t166779_ok]
  decide +kernel
def t130245 : CertTree := (.conflictDup 1 3 5 8)
theorem t130245_ok : checkTreeNode 11 72 11 [1,5,10,9,0,3,4,8,0,2] [] [] t130245 = true := by
  decide +kernel
def t130244 : CertTree := (.dual 5000 [(156,p 0x54a4a0524e292622394834518828c2),(469,p 0x54a4a0524e292622394824418820c2)] [])
theorem t130244_ok : checkTreeNode 11 72 11 [1,5,0,9,0,3,4,8,0,2] [10] [] t130244 = true := by
  decide +kernel
def t130243 : CertTree := (.dual 2 [(2,p 0x1218c6)] [])
theorem t130243_ok : checkTreeNode 11 72 11 [1,5,0,0,8,3,4,9,10,2] [] [] t130243 = true := by
  decide +kernel
def t130242 : CertTree := (.advance 4 6 t166776)
theorem t130242_ok : checkTreeNode 11 72 11 [1,5,0,10,8,3,4,9,0,2] [] [] t130242 = true := by
  dsimp only [t130242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166776_ok]
  decide +kernel
def t130241 : CertTree := (.conflictDup 0 3 5 8)
theorem t130241_ok : checkTreeNode 11 72 11 [1,5,10,0,8,3,4,9,0,2] [] [] t130241 = true := by
  decide +kernel
def t130240 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t130240_ok : checkTreeNode 11 72 11 [1,5,0,0,8,3,4,9,0,2] [10] [] t130240 = true := by
  decide +kernel
def t130239 : CertTree := (.advance 4 6 t166775)
theorem t130239_ok : checkTreeNode 11 72 11 [1,5,0,9,8,3,4,0,10,2] [] [] t130239 = true := by
  dsimp only [t130239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166775_ok]
  decide +kernel
def t130238 : CertTree := (.conflictDup 3 5 5 8)
theorem t130238_ok : checkTreeNode 11 72 11 [1,5,0,9,8,3,4,10,0,2] [] [] t130238 = true := by
  decide +kernel
def t130237 : CertTree := (.conflictDup 1 3 4 7)
theorem t130237_ok : checkTreeNode 11 72 11 [1,5,10,9,8,3,4,0,0,2] [] [] t130237 = true := by
  decide +kernel
def t130236 : CertTree := (.dual 20 [(1,p 0x555290714830a41442083c718838c2),(5,p 0x54842018c6)] [])
theorem t130236_ok : checkTreeNode 11 72 11 [1,5,0,9,8,3,4,0,0,2] [10] [] t130236 = true := by
  decide +kernel
def t130235 : CertTree := (.advance 8 10 t166774)
theorem t130235_ok : checkTreeNode 11 72 11 [1,5,0,8,0,3,4,10,9,2] [] [] t130235 = true := by
  dsimp only [t130235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166774_ok]
  decide +kernel
def t130234 : CertTree := (.advance 8 10 t166773)
theorem t130234_ok : checkTreeNode 11 72 11 [1,5,0,8,10,3,4,0,9,2] [] [] t130234 = true := by
  dsimp only [t130234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166773_ok]
  decide +kernel
def t130233 : CertTree := (.advance 8 10 t166772)
theorem t130233_ok : checkTreeNode 11 72 11 [1,5,10,8,0,3,4,0,9,2] [] [] t130233 = true := by
  dsimp only [t130233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166772_ok]
  decide +kernel
def t130232 : CertTree := (.dual 8 [(1,p 0x2a520e25061e39482c418820c2),(1,p 0x529418c6)] [])
theorem t130232_ok : checkTreeNode 11 72 11 [1,5,0,8,0,3,4,0,9,2] [10] [] t130232 = true := by
  decide +kernel
def t130231 : CertTree := (.branch false t166769 [(2,t166770),(4,t166771)])
theorem t130231_ok : checkTreeNode 11 72 11 [1,5,0,8,0,3,4,9,10,2] [] [] t130231 = true := by
  dsimp only [t130231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166769_ok,t166770_ok,t166771_ok]
  decide +kernel
def t130230 : CertTree := (.conflictDup 4 6 6 8)
theorem t130230_ok : checkTreeNode 11 72 11 [1,5,0,8,10,3,4,9,0,2] [] [] t130230 = true := by
  decide +kernel
def t130229 : CertTree := (.conflictDup 0 3 5 8)
theorem t130229_ok : checkTreeNode 11 72 11 [1,5,10,8,0,3,4,9,0,2] [] [] t130229 = true := by
  decide +kernel
def t130228 : CertTree := (.dual 5000 [(156,p 0x54a4a0524e292622394834518828c2),(469,p 0x54a4a0524e292622394824418820c2)] [])
theorem t130228_ok : checkTreeNode 11 72 11 [1,5,0,8,0,3,4,9,0,2] [10] [] t130228 = true := by
  decide +kernel
def t130227 : CertTree := (.conflictDup 4 6 8 10)
theorem t130227_ok : checkTreeNode 11 72 11 [1,5,0,8,9,3,4,0,10,2] [] [] t130227 = true := by
  decide +kernel
def t130226 : CertTree := (.conflictDup 3 5 5 8)
theorem t130226_ok : checkTreeNode 11 72 11 [1,5,0,8,9,3,4,10,0,2] [] [] t130226 = true := by
  decide +kernel
def t130225 : CertTree := (.conflictDup 0 3 4 7)
theorem t130225_ok : checkTreeNode 11 72 11 [1,5,10,8,9,3,4,0,0,2] [] [] t130225 = true := by
  decide +kernel
def t130224 : CertTree := (.dual 20 [(1,p 0x555290714830a41442083c718838c2),(5,p 0x54842018c6)] [])
theorem t130224_ok : checkTreeNode 11 72 11 [1,5,0,8,9,3,4,0,0,2] [10] [] t130224 = true := by
  decide +kernel
def t130223 : CertTree := (.branch false t166766 [(4,t166767),(7,t166768)])
theorem t130223_ok : checkTreeNode 11 72 11 [1,5,9,8,0,3,4,0,10,2] [] [] t130223 = true := by
  dsimp only [t130223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166766_ok,t166767_ok,t166768_ok]
  decide +kernel
def t130222 : CertTree := (.conflictDup 1 3 6 8)
theorem t130222_ok : checkTreeNode 11 72 11 [1,5,9,8,0,3,4,10,0,2] [] [] t130222 = true := by
  decide +kernel
def t130221 : CertTree := (.conflictDup 2 4 4 7)
theorem t130221_ok : checkTreeNode 11 72 11 [1,5,9,8,10,3,4,0,0,2] [] [] t130221 = true := by
  decide +kernel
def t130220 : CertTree := (.dual 9999 [(667,p 0x2aa94838941878e520528c2944),(666,p 0x1554a41c420c3c72902946),(1334,p 0x4a52)] [])
theorem t130220_ok : checkTreeNode 11 72 11 [1,5,9,8,0,3,4,0,0,2] [10] [] t130220 = true := by
  decide +kernel
def t130219 : CertTree := (.conflictDup 0 3 6 8)
theorem t130219_ok : checkTreeNode 11 72 11 [1,5,8,0,0,3,4,10,9,2] [] [] t130219 = true := by
  decide +kernel
def t130218 : CertTree := (.conflictDup 1 3 4 6)
theorem t130218_ok : checkTreeNode 11 72 11 [1,5,8,0,10,3,4,0,9,2] [] [] t130218 = true := by
  decide +kernel
def t130217 : CertTree := (.advance 8 10 t166765)
theorem t130217_ok : checkTreeNode 11 72 11 [1,5,8,10,0,3,4,0,9,2] [] [] t130217 = true := by
  dsimp only [t130217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166765_ok]
  decide +kernel
def t130216 : CertTree := (.dual 8 [(1,p 0x2a520e21061e68a41842082102),(1,p 0x21081a2108)] [])
theorem t130216_ok : checkTreeNode 11 72 11 [1,5,8,0,0,3,4,0,9,2] [10] [] t130216 = true := by
  decide +kernel
def t130215 : CertTree := (.conflictDup 4 6 8 10)
theorem t130215_ok : checkTreeNode 11 72 11 [1,5,8,0,9,3,4,0,10,2] [] [] t130215 = true := by
  decide +kernel
def t130214 : CertTree := (.conflictDup 0 3 6 8)
theorem t130214_ok : checkTreeNode 11 72 11 [1,5,8,0,9,3,4,10,0,2] [] [] t130214 = true := by
  decide +kernel
def t130213 : CertTree := (.branch false t166762 [(7,t166763),(8,t166764)])
theorem t130213_ok : checkTreeNode 11 72 11 [1,5,8,10,9,3,4,0,0,2] [] [] t130213 = true := by
  dsimp only [t130213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166762_ok,t166763_ok,t166764_ok]
  decide +kernel
def t130212 : CertTree := (.dual 2 [(1,p 0x152108122106)] [])
theorem t130212_ok : checkTreeNode 11 72 11 [1,5,8,0,9,3,4,0,0,2] [10] [] t130212 = true := by
  decide +kernel
def t130211 : CertTree := (.branch false t166759 [(4,t166760),(7,t166761)])
theorem t130211_ok : checkTreeNode 11 72 11 [1,5,8,9,0,3,4,0,10,2] [] [] t130211 = true := by
  dsimp only [t130211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166759_ok,t166760_ok,t166761_ok]
  decide +kernel
def t130210 : CertTree := (.conflictDup 0 3 6 8)
theorem t130210_ok : checkTreeNode 11 72 11 [1,5,8,9,0,3,4,10,0,2] [] [] t130210 = true := by
  decide +kernel
def t130209 : CertTree := (.conflictDup 2 4 4 7)
theorem t130209_ok : checkTreeNode 11 72 11 [1,5,8,9,10,3,4,0,0,2] [] [] t130209 = true := by
  decide +kernel
def t130208 : CertTree := (.dual 10005 [(556,p 0x2aa94838a41888e520728c3144),(1111,p 0x2a9908388418394a)] [])
theorem t130208_ok : checkTreeNode 11 72 11 [1,5,8,9,0,3,4,0,0,2] [10] [] t130208 = true := by
  decide +kernel
def t130207 : CertTree := (.conflictDup 5 7 7 10)
theorem t130207_ok : checkTreeNode 11 72 11 [1,0,9,0,4,3,10,5,6,2] [] [] t130207 = true := by
  decide +kernel
def t130206 : CertTree := (.advance 7 9 t166758)
theorem t130206_ok : checkTreeNode 11 72 11 [1,0,9,10,4,3,0,5,6,2] [] [] t130206 = true := by
  dsimp only [t130206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166758_ok]
  decide +kernel
def t130205 : CertTree := (.conflictDup 0 2 7 9)
theorem t130205_ok : checkTreeNode 11 72 11 [1,10,9,0,4,3,0,5,6,2] [] [] t130205 = true := by
  decide +kernel
def t130204 : CertTree := (.dual 10004 [(385,p 0x1528e614728f1883162882),(769,p 0x111ce60e728d14830e1882),(1923,p 0x39ce10840a1082)] [])
theorem t130204_ok : checkTreeNode 11 72 11 [1,0,9,0,4,3,0,5,6,2] [10] [] t130204 = true := by
  decide +kernel
def t130203 : CertTree := (.advance 7 9 t166757)
theorem t130203_ok : checkTreeNode 11 72 11 [1,9,0,0,4,3,0,5,6,2] [] [] t130203 = true := by
  dsimp only [t130203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166757_ok]
  decide +kernel
def t130202 : CertTree := (.branch false t166753 [(2,t166754),(6,t166755),(8,t166756)])
theorem t130202_ok : checkTreeNode 11 72 11 [1,8,0,6,4,3,0,5,0,2] [] [] t130202 = true := by
  dsimp only [t130202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166753_ok,t166754_ok,t166755_ok,t166756_ok]
  decide +kernel
def t130201 : CertTree := (.conflictDup 0 3 7 9)
theorem t130201_ok : checkTreeNode 11 72 11 [1,8,6,0,4,3,0,5,10,2] [] [] t130201 = true := by
  decide +kernel
def t130200 : CertTree := (.conflictDup 0 3 6 8)
theorem t130200_ok : checkTreeNode 11 72 11 [1,8,6,0,4,3,10,5,0,2] [] [] t130200 = true := by
  decide +kernel
def t130199 : CertTree := (.conflictDup 1 3 3 5)
theorem t130199_ok : checkTreeNode 11 72 11 [1,8,6,10,4,3,0,5,0,2] [] [] t130199 = true := by
  decide +kernel
def t130198 : CertTree := (.dual 5 [(1,p 0x1529282241cc1ce51a2906)] [])
theorem t130198_ok : checkTreeNode 11 72 11 [1,8,6,0,4,3,0,5,0,2] [10] [] t130198 = true := by
  decide +kernel
def t130197 : CertTree := (.dual 5000 [(156,p 0xd18830e1882),(625,p 0xd14830e1882),(469,p 0x14840e1882)] [])
theorem t130197_ok : checkTreeNode 11 72 11 [1,0,6,0,4,3,5,10,9,2] [] [] t130197 = true := by
  decide +kernel
def t130196 : CertTree := (.dual 10000 [(714,p 0x54a41c520c2105122082),(1429,p 0x1121070e1882)] [])
theorem t130196_ok : checkTreeNode 11 72 11 [1,0,6,10,4,3,5,0,9,2] [] [] t130196 = true := by
  decide +kernel
def t130195 : CertTree := (.conflictDup 0 2 8 10)
theorem t130195_ok : checkTreeNode 11 72 11 [1,10,6,0,4,3,5,0,9,2] [] [] t130195 = true := by
  decide +kernel
def t130194 : CertTree := (.dual 10006 [(556,p 0x2a520e290614828f1c831a3082),(1111,p 0x521014840e1882)] [])
theorem t130194_ok : checkTreeNode 11 72 11 [1,0,6,0,4,3,5,0,9,2] [10] [] t130194 = true := by
  decide +kernel
def t130193 : CertTree := (.conflictDup 4 7 8 10)
theorem t130193_ok : checkTreeNode 11 72 11 [1,0,6,0,4,3,5,9,10,2] [] [] t130193 = true := by
  decide +kernel
def t130192 : CertTree := (.conflictDup 3 5 6 8)
theorem t130192_ok : checkTreeNode 11 72 11 [1,0,6,10,4,3,5,9,0,2] [] [] t130192 = true := by
  decide +kernel
def t130191 : CertTree := (.conflictDup 0 3 5 8)
theorem t130191_ok : checkTreeNode 11 72 11 [1,10,6,0,4,3,5,9,0,2] [] [] t130191 = true := by
  decide +kernel
def t130190 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t130190_ok : checkTreeNode 11 72 11 [1,0,6,0,4,3,5,9,0,2] [10] [] t130190 = true := by
  decide +kernel
def t130189 : CertTree := (.branch false t166749 [(3,t166750),(7,t166751),(8,t166752)])
theorem t130189_ok : checkTreeNode 11 72 11 [1,9,6,0,4,3,5,0,0,2] [] [] t130189 = true := by
  dsimp only [t130189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166749_ok,t166750_ok,t166751_ok,t166752_ok]
  decide +kernel
def t130188 : CertTree := (.branch false t166745 [(1,t166746),(2,t166747),(6,t166748)])
theorem t130188_ok : checkTreeNode 11 72 11 [1,0,0,5,4,3,0,10,6,2] [] [] t130188 = true := by
  dsimp only [t130188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166745_ok,t166746_ok,t166747_ok,t166748_ok]
  decide +kernel
def t130187 : CertTree := (.dual 10005 [(385,p 0x2a520e290614828a41079a3082),(1153,p 0x942048a1082),(770,p 0x842048a1082),(1154,p 0x842038a1082)] [])
theorem t130187_ok : checkTreeNode 11 72 11 [1,0,0,5,4,3,10,0,6,2] [] [] t130187 = true := by
  decide +kernel
def t130186 : CertTree := (.branch false t166741 [(1,t166742),(6,t166743),(7,t166744)])
theorem t130186_ok : checkTreeNode 11 72 11 [1,0,10,5,4,3,0,0,6,2] [] [] t130186 = true := by
  dsimp only [t130186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166741_ok,t166742_ok,t166743_ok,t166744_ok]
  decide +kernel
def t130185 : CertTree := (.dual 1 [(1,p 0x44739c18c6)] [])
theorem t130185_ok : checkTreeNode 11 72 11 [1,10,0,5,4,3,0,0,6,2] [] [] t130185 = true := by
  decide +kernel
def t130184 : CertTree := (.dual 10005 [(556,p 0x55528e614728739069a3082),(555,p 0x2a78e730739438e1882),(556,p 0x153c739838e1882)] [])
theorem t130184_ok : checkTreeNode 11 72 11 [1,0,0,5,4,3,0,0,6,2] [10] [] t130184 = true := by
  decide +kernel
def t130183 : CertTree := (.branch false t166737 [(1,t166738),(2,t166739),(6,t166740)])
theorem t130183_ok : checkTreeNode 11 72 11 [1,0,0,5,4,3,0,6,8,2] [] [] t130183 = true := by
  dsimp only [t130183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166737_ok,t166738_ok,t166739_ok,t166740_ok]
  decide +kernel
def t130182 : CertTree := (.conflictDup 3 6 8 10)
theorem t130182_ok : checkTreeNode 11 72 11 [1,0,8,5,4,3,0,6,10,2] [] [] t130182 = true := by
  decide +kernel
def t130181 : CertTree := (.conflictDup 2 4 5 7)
theorem t130181_ok : checkTreeNode 11 72 11 [1,0,8,5,4,3,10,6,0,2] [] [] t130181 = true := by
  decide +kernel
def t130180 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t130180_ok : checkTreeNode 11 72 11 [1,10,8,5,4,3,0,6,0,2] [] [] t130180 = true := by
  decide +kernel
def t130179 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t130179_ok : checkTreeNode 11 72 11 [1,0,8,5,4,3,0,6,0,2] [10] [] t130179 = true := by
  decide +kernel
def t90610 : CertTree := (.advance 8 10 t130255)
theorem t90610_ok : checkTreeNode 11 72 10 [1,5,0,0,0,3,4,9,8,2] [] [] t90610 = true := by
  dsimp only [t90610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130255_ok]
  decide +kernel
def t90609 : CertTree := (.advance 8 10 t130254)
theorem t90609_ok : checkTreeNode 11 72 10 [1,5,0,0,9,3,4,0,8,2] [] [] t90609 = true := by
  dsimp only [t90609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130254_ok]
  decide +kernel
def t90608 : CertTree := (.advance 8 10 t130253)
theorem t90608_ok : checkTreeNode 11 72 10 [1,5,0,9,0,3,4,0,8,2] [] [] t90608 = true := by
  dsimp only [t90608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130253_ok]
  decide +kernel
def t90607 : CertTree := (.advance 8 10 t130252)
theorem t90607_ok : checkTreeNode 11 72 10 [1,5,9,0,0,3,4,0,8,2] [] [] t90607 = true := by
  dsimp only [t90607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130252_ok]
  decide +kernel
def t90606 : CertTree := (.dual 1 [(1,p 0x842059218c6)] [])
theorem t90606_ok : checkTreeNode 11 72 10 [1,5,0,0,0,3,4,0,8,2] [9] [] t90606 = true := by
  decide +kernel
def t90605 : CertTree := (.branch false t130248 [(2,t130249),(3,t130250),(4,t130251)])
theorem t90605_ok : checkTreeNode 11 72 10 [1,5,0,0,0,3,4,8,9,2] [] [] t90605 = true := by
  dsimp only [t90605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130248_ok,t130249_ok,t130250_ok,t130251_ok]
  decide +kernel
def t90604 : CertTree := (.conflictDup 4 6 6 8)
theorem t90604_ok : checkTreeNode 11 72 10 [1,5,0,0,9,3,4,8,0,2] [] [] t90604 = true := by
  decide +kernel
def t90603 : CertTree := (.branch false t130244 [(2,t130245),(4,t130246),(8,t130247)])
theorem t90603_ok : checkTreeNode 11 72 10 [1,5,0,9,0,3,4,8,0,2] [] [] t90603 = true := by
  dsimp only [t90603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130244_ok,t130245_ok,t130246_ok,t130247_ok]
  decide +kernel
def t90602 : CertTree := (.conflictDup 0 3 5 8)
theorem t90602_ok : checkTreeNode 11 72 10 [1,5,9,0,0,3,4,8,0,2] [] [] t90602 = true := by
  decide +kernel
def t90601 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t90601_ok : checkTreeNode 11 72 10 [1,5,0,0,0,3,4,8,0,2] [9] [] t90601 = true := by
  decide +kernel
def t90600 : CertTree := (.conflictDup 4 6 8 10)
theorem t90600_ok : checkTreeNode 11 72 10 [1,5,0,0,8,3,4,0,9,2] [] [] t90600 = true := by
  decide +kernel
def t90599 : CertTree := (.branch false t130240 [(2,t130241),(3,t130242),(8,t130243)])
theorem t90599_ok : checkTreeNode 11 72 10 [1,5,0,0,8,3,4,9,0,2] [] [] t90599 = true := by
  dsimp only [t90599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130240_ok,t130241_ok,t130242_ok,t130243_ok]
  decide +kernel
def t90598 : CertTree := (.branch false t130236 [(2,t130237),(7,t130238),(8,t130239)])
theorem t90598_ok : checkTreeNode 11 72 10 [1,5,0,9,8,3,4,0,0,2] [] [] t90598 = true := by
  dsimp only [t90598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130236_ok,t130237_ok,t130238_ok,t130239_ok]
  decide +kernel
def t90597 : CertTree := (.conflictDup 0 3 4 7)
theorem t90597_ok : checkTreeNode 11 72 10 [1,5,9,0,8,3,4,0,0,2] [] [] t90597 = true := by
  decide +kernel
def t90596 : CertTree := (.dual 10000 [(3333,p 0x55121071083091c318818c2),(1667,p 0xa4a42108)] [])
theorem t90596_ok : checkTreeNode 11 72 10 [1,5,0,0,8,3,4,0,0,2] [9] [] t90596 = true := by
  decide +kernel
def t90595 : CertTree := (.branch false t130232 [(2,t130233),(4,t130234),(7,t130235)])
theorem t90595_ok : checkTreeNode 11 72 10 [1,5,0,8,0,3,4,0,9,2] [] [] t90595 = true := by
  dsimp only [t90595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130232_ok,t130233_ok,t130234_ok,t130235_ok]
  decide +kernel
def t90594 : CertTree := (.branch false t130228 [(2,t130229),(4,t130230),(8,t130231)])
theorem t90594_ok : checkTreeNode 11 72 10 [1,5,0,8,0,3,4,9,0,2] [] [] t90594 = true := by
  dsimp only [t90594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130228_ok,t130229_ok,t130230_ok,t130231_ok]
  decide +kernel
def t90593 : CertTree := (.branch false t130224 [(2,t130225),(7,t130226),(8,t130227)])
theorem t90593_ok : checkTreeNode 11 72 10 [1,5,0,8,9,3,4,0,0,2] [] [] t90593 = true := by
  dsimp only [t90593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130224_ok,t130225_ok,t130226_ok,t130227_ok]
  decide +kernel
def t90592 : CertTree := (.branch false t130220 [(4,t130221),(7,t130222),(8,t130223)])
theorem t90592_ok : checkTreeNode 11 72 10 [1,5,9,8,0,3,4,0,0,2] [] [] t90592 = true := by
  dsimp only [t90592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130220_ok,t130221_ok,t130222_ok,t130223_ok]
  decide +kernel
def t90591 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t90591_ok : checkTreeNode 11 72 10 [1,5,0,8,0,3,4,0,0,2] [9] [] t90591 = true := by
  decide +kernel
def t90590 : CertTree := (.branch false t130216 [(3,t130217),(4,t130218),(7,t130219)])
theorem t90590_ok : checkTreeNode 11 72 10 [1,5,8,0,0,3,4,0,9,2] [] [] t90590 = true := by
  dsimp only [t90590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130216_ok,t130217_ok,t130218_ok,t130219_ok]
  decide +kernel
def t90589 : CertTree := (.conflictDup 1 3 6 8)
theorem t90589_ok : checkTreeNode 11 72 10 [1,5,8,0,0,3,4,9,0,2] [] [] t90589 = true := by
  decide +kernel
def t90588 : CertTree := (.branch false t130212 [(3,t130213),(7,t130214),(8,t130215)])
theorem t90588_ok : checkTreeNode 11 72 10 [1,5,8,0,9,3,4,0,0,2] [] [] t90588 = true := by
  dsimp only [t90588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130212_ok,t130213_ok,t130214_ok,t130215_ok]
  decide +kernel
def t90587 : CertTree := (.branch false t130208 [(4,t130209),(7,t130210),(8,t130211)])
theorem t90587_ok : checkTreeNode 11 72 10 [1,5,8,9,0,3,4,0,0,2] [] [] t90587 = true := by
  dsimp only [t90587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130208_ok,t130209_ok,t130210_ok,t130211_ok]
  decide +kernel
def t90586 : CertTree := (.dual 8 [(1,p 0xaaa520e21061e68a41842082102),(1,p 0x1521081a2108)] [])
theorem t90586_ok : checkTreeNode 11 72 10 [1,5,8,0,0,3,4,0,0,2] [9] [] t90586 = true := by
  decide +kernel
def t90585 : CertTree := (.dual 30 [(1,p 0x1e6962882),(2,p 0x1a5922082),(2,p 0x1638e1882),(1,p 0x10840a1082)] [])
theorem t90585_ok : checkTreeNode 11 72 10 [1,0,0,0,4,3,9,5,6,2] [] [] t90585 = true := by
  decide +kernel
def t90584 : CertTree := (.conflictDup 3 5 7 10)
theorem t90584_ok : checkTreeNode 11 72 10 [1,0,0,9,4,3,0,5,6,2] [] [] t90584 = true := by
  decide +kernel
def t90583 : CertTree := (.branch false t130204 [(1,t130205),(3,t130206),(6,t130207)])
theorem t90583_ok : checkTreeNode 11 72 10 [1,0,9,0,4,3,0,5,6,2] [] [] t90583 = true := by
  dsimp only [t90583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130204_ok,t130205_ok,t130206_ok,t130207_ok]
  decide +kernel
def t90582 : CertTree := (.advance 0 2 t130203)
theorem t90582_ok : checkTreeNode 11 72 10 [1,9,0,0,4,3,0,5,6,2] [] [] t90582 = true := by
  dsimp only [t90582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130203_ok]
  decide +kernel
def t90581 : CertTree := (.dual 10005 [(556,p 0x2a51cc28e51e69a3082),(555,p 0x1e39cc1ce51a38e1882),(556,p 0xf1ce61638e1882)] [])
theorem t90581_ok : checkTreeNode 11 72 10 [1,0,0,0,4,3,0,5,6,2] [9] [] t90581 = true := by
  decide +kernel
def t90580 : CertTree := (.conflictDup 2 4 7 9)
theorem t90580_ok : checkTreeNode 11 72 10 [1,0,8,6,4,3,0,5,9,2] [] [] t90580 = true := by
  decide +kernel
def t90579 : CertTree := (.conflictDup 2 4 6 8)
theorem t90579_ok : checkTreeNode 11 72 10 [1,0,8,6,4,3,9,5,0,2] [] [] t90579 = true := by
  decide +kernel
def t90578 : CertTree := (.conflictDup 0 2 3 5)
theorem t90578_ok : checkTreeNode 11 72 10 [1,9,8,6,4,3,0,5,0,2] [] [] t90578 = true := by
  decide +kernel
def t90577 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t90577_ok : checkTreeNode 11 72 10 [1,0,8,6,4,3,0,5,0,2] [9] [] t90577 = true := by
  decide +kernel
def t90576 : CertTree := (.advance 3 5 t130202)
theorem t90576_ok : checkTreeNode 11 72 10 [1,8,0,6,4,3,0,5,0,2] [] [] t90576 = true := by
  dsimp only [t90576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130202_ok]
  decide +kernel
def t90575 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t90575_ok : checkTreeNode 11 72 10 [1,0,6,0,4,3,9,5,8,2] [] [] t90575 = true := by
  decide +kernel
def t90574 : CertTree := (.conflictDup 2 4 7 10)
theorem t90574_ok : checkTreeNode 11 72 10 [1,0,6,9,4,3,0,5,8,2] [] [] t90574 = true := by
  decide +kernel
def t90573 : CertTree := (.conflictDup 0 2 8 10)
theorem t90573_ok : checkTreeNode 11 72 10 [1,9,6,0,4,3,0,5,8,2] [] [] t90573 = true := by
  decide +kernel
def t90572 : CertTree := (.dual 10000 [(714,p 0x1528e610728d1883122082),(1429,p 0x78e730b10830e1882)] [])
theorem t90572_ok : checkTreeNode 11 72 10 [1,0,6,0,4,3,0,5,8,2] [9] [] t90572 = true := by
  decide +kernel
def t90571 : CertTree := (.conflictDup 2 4 7 9)
theorem t90571_ok : checkTreeNode 11 72 10 [1,0,6,8,4,3,0,5,9,2] [] [] t90571 = true := by
  decide +kernel
def t90570 : CertTree := (.conflictDup 2 4 6 8)
theorem t90570_ok : checkTreeNode 11 72 10 [1,0,6,8,4,3,9,5,0,2] [] [] t90570 = true := by
  decide +kernel
def t90569 : CertTree := (.conflictDup 1 3 3 6)
theorem t90569_ok : checkTreeNode 11 72 10 [1,9,6,8,4,3,0,5,0,2] [] [] t90569 = true := by
  decide +kernel
def t90568 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t90568_ok : checkTreeNode 11 72 10 [1,0,6,8,4,3,0,5,0,2] [9] [] t90568 = true := by
  decide +kernel
def t90567 : CertTree := (.branch false t130198 [(3,t130199),(6,t130200),(8,t130201)])
theorem t90567_ok : checkTreeNode 11 72 10 [1,8,6,0,4,3,0,5,0,2] [] [] t90567 = true := by
  dsimp only [t90567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130198_ok,t130199_ok,t130200_ok,t130201_ok]
  decide +kernel
def t90566 : CertTree := (.branch false t130194 [(1,t130195),(3,t130196),(7,t130197)])
theorem t90566_ok : checkTreeNode 11 72 10 [1,0,6,0,4,3,5,0,9,2] [] [] t90566 = true := by
  dsimp only [t90566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130194_ok,t130195_ok,t130196_ok,t130197_ok]
  decide +kernel
def t90565 : CertTree := (.branch false t130190 [(1,t130191),(3,t130192),(8,t130193)])
theorem t90565_ok : checkTreeNode 11 72 10 [1,0,6,0,4,3,5,9,0,2] [] [] t90565 = true := by
  dsimp only [t90565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130190_ok,t130191_ok,t130192_ok,t130193_ok]
  decide +kernel
def t90564 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t90564_ok : checkTreeNode 11 72 10 [1,0,6,9,4,3,5,0,0,2] [] [] t90564 = true := by
  decide +kernel
def t90563 : CertTree := (.advance 0 2 t130189)
theorem t90563_ok : checkTreeNode 11 72 10 [1,9,6,0,4,3,5,0,0,2] [] [] t90563 = true := by
  dsimp only [t90563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130189_ok]
  decide +kernel
def t90562 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t90562_ok : checkTreeNode 11 72 10 [1,0,6,0,4,3,5,0,0,2] [9] [] t90562 = true := by
  decide +kernel
def t90561 : CertTree := (.branch false t130184 [(1,t130185),(2,t130186),(6,t130187),(7,t130188)])
theorem t90561_ok : checkTreeNode 11 72 10 [1,0,0,5,4,3,0,0,6,2] [] [] t90561 = true := by
  dsimp only [t90561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130184_ok,t130185_ok,t130186_ok,t130187_ok,t130188_ok]
  decide +kernel
def t90560 : CertTree := (.advance 8 10 t130183)
theorem t90560_ok : checkTreeNode 11 72 10 [1,0,0,5,4,3,0,6,8,2] [] [] t90560 = true := by
  dsimp only [t90560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130183_ok]
  decide +kernel
def t90559 : CertTree := (.branch false t130179 [(1,t130180),(6,t130181),(8,t130182)])
theorem t90559_ok : checkTreeNode 11 72 10 [1,0,8,5,4,3,0,6,0,2] [] [] t90559 = true := by
  dsimp only [t90559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130179_ok,t130180_ok,t130181_ok,t130182_ok]
  decide +kernel
def t54625 : CertTree := (.branch false t90606 [(2,t90607),(3,t90608),(4,t90609),(7,t90610)])
theorem t54625_ok : checkTreeNode 11 72 9 [1,5,0,0,0,3,4,0,8,2] [] [] t54625 = true := by
  dsimp only [t54625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90606_ok,t90607_ok,t90608_ok,t90609_ok,t90610_ok]
  decide +kernel
def t54624 : CertTree := (.branch false t90601 [(2,t90602),(3,t90603),(4,t90604),(8,t90605)])
theorem t54624_ok : checkTreeNode 11 72 9 [1,5,0,0,0,3,4,8,0,2] [] [] t54624 = true := by
  dsimp only [t54624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90601_ok,t90602_ok,t90603_ok,t90604_ok,t90605_ok]
  decide +kernel
def t54623 : CertTree := (.branch false t90596 [(2,t90597),(3,t90598),(7,t90599),(8,t90600)])
theorem t54623_ok : checkTreeNode 11 72 9 [1,5,0,0,8,3,4,0,0,2] [] [] t54623 = true := by
  dsimp only [t54623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90596_ok,t90597_ok,t90598_ok,t90599_ok,t90600_ok]
  decide +kernel
def t54622 : CertTree := (.branch false t90591 [(2,t90592),(4,t90593),(7,t90594),(8,t90595)])
theorem t54622_ok : checkTreeNode 11 72 9 [1,5,0,8,0,3,4,0,0,2] [] [] t54622 = true := by
  dsimp only [t54622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90591_ok,t90592_ok,t90593_ok,t90594_ok,t90595_ok]
  decide +kernel
def t54621 : CertTree := (.branch false t90586 [(3,t90587),(4,t90588),(7,t90589),(8,t90590)])
theorem t54621_ok : checkTreeNode 11 72 9 [1,5,8,0,0,3,4,0,0,2] [] [] t54621 = true := by
  dsimp only [t54621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90586_ok,t90587_ok,t90588_ok,t90589_ok,t90590_ok]
  decide +kernel
def t54620 : CertTree := (.dual 9999 [(714,p 0x1554a41c520c44f2c418820c2),(1429,p 0xaa2420e3c91c318818c2),(714,p 0x94a418c6)] [])
theorem t54620_ok : checkTreeNode 11 72 9 [1,5,0,0,0,3,4,0,0,2] [8] [] t54620 = true := by
  decide +kernel
def t54619 : CertTree := (.branch false t90581 [(1,t90582),(2,t90583),(3,t90584),(6,t90585)])
theorem t54619_ok : checkTreeNode 11 72 9 [1,0,0,0,4,3,0,5,6,2] [] [] t54619 = true := by
  dsimp only [t54619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90581_ok,t90582_ok,t90583_ok,t90584_ok,t90585_ok]
  decide +kernel
def t54618 : CertTree := (.conflictDup 3 5 8 10)
theorem t54618_ok : checkTreeNode 11 72 9 [1,0,0,6,4,3,0,5,8,2] [] [] t54618 = true := by
  decide +kernel
def t54617 : CertTree := (.conflictDup 3 6 6 8)
theorem t54617_ok : checkTreeNode 11 72 9 [1,0,0,6,4,3,8,5,0,2] [] [] t54617 = true := by
  decide +kernel
def t54616 : CertTree := (.branch false t90577 [(1,t90578),(6,t90579),(8,t90580)])
theorem t54616_ok : checkTreeNode 11 72 9 [1,0,8,6,4,3,0,5,0,2] [] [] t54616 = true := by
  dsimp only [t54616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90577_ok,t90578_ok,t90579_ok,t90580_ok]
  decide +kernel
def t54615 : CertTree := (.advance 0 2 t90576)
theorem t54615_ok : checkTreeNode 11 72 9 [1,8,0,6,4,3,0,5,0,2] [] [] t54615 = true := by
  dsimp only [t54615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90576_ok]
  decide +kernel
def t54614 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t54614_ok : checkTreeNode 11 72 9 [1,0,0,6,4,3,0,5,0,2] [8] [] t54614 = true := by
  decide +kernel
def t54613 : CertTree := (.branch false t90572 [(1,t90573),(3,t90574),(6,t90575)])
theorem t54613_ok : checkTreeNode 11 72 9 [1,0,6,0,4,3,0,5,8,2] [] [] t54613 = true := by
  dsimp only [t54613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90572_ok,t90573_ok,t90574_ok,t90575_ok]
  decide +kernel
def t54612 : CertTree := (.dual 4 [(1,p 0xa94940d10830e1882)] [])
theorem t54612_ok : checkTreeNode 11 72 9 [1,0,6,0,4,3,8,5,0,2] [] [] t54612 = true := by
  decide +kernel
def t54611 : CertTree := (.branch false t90568 [(1,t90569),(6,t90570),(8,t90571)])
theorem t54611_ok : checkTreeNode 11 72 9 [1,0,6,8,4,3,0,5,0,2] [] [] t54611 = true := by
  dsimp only [t54611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90568_ok,t90569_ok,t90570_ok,t90571_ok]
  decide +kernel
def t54610 : CertTree := (.advance 0 2 t90567)
theorem t54610_ok : checkTreeNode 11 72 9 [1,8,6,0,4,3,0,5,0,2] [] [] t54610 = true := by
  dsimp only [t54610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90567_ok]
  decide +kernel
def t54609 : CertTree := (.dual 10005 [(556,p 0xa94941528e614728f18831a3082),(555,p 0x2a52503c739839ca18840e1882),(556,p 0x1529281e39cc14840e1882)] [])
theorem t54609_ok : checkTreeNode 11 72 9 [1,0,6,0,4,3,0,5,0,2] [8] [] t54609 = true := by
  decide +kernel
def t54608 : CertTree := (.branch false t90562 [(1,t90563),(3,t90564),(7,t90565),(8,t90566)])
theorem t54608_ok : checkTreeNode 11 72 9 [1,0,6,0,4,3,5,0,0,2] [] [] t54608 = true := by
  dsimp only [t54608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90562_ok,t90563_ok,t90564_ok,t90565_ok,t90566_ok]
  decide +kernel
def t54607 : CertTree := (.advance 3 5 t90561)
theorem t54607_ok : checkTreeNode 11 72 9 [1,0,0,5,4,3,0,0,6,2] [] [] t54607 = true := by
  dsimp only [t54607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90561_ok]
  decide +kernel
def t54606 : CertTree := (.advance 3 5 t90560)
theorem t54606_ok : checkTreeNode 11 72 9 [1,0,0,5,4,3,0,6,8,2] [] [] t54606 = true := by
  dsimp only [t54606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90560_ok]
  decide +kernel
def t54605 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t54605_ok : checkTreeNode 11 72 9 [1,0,0,5,4,3,8,6,0,2] [] [] t54605 = true := by
  decide +kernel
def t54604 : CertTree := (.advance 3 5 t90559)
theorem t54604_ok : checkTreeNode 11 72 9 [1,0,8,5,4,3,0,6,0,2] [] [] t54604 = true := by
  dsimp only [t54604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90559_ok]
  decide +kernel
def t54603 : CertTree := (.conflictDup 0 2 3 5)
theorem t54603_ok : checkTreeNode 11 72 9 [1,8,0,5,4,3,0,6,0,2] [] [] t54603 = true := by
  decide +kernel
def t54602 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t54602_ok : checkTreeNode 11 72 9 [1,0,0,5,4,3,0,6,0,2] [8] [] t54602 = true := by
  decide +kernel
def t28109 : CertTree := (.branch false t54620 [(2,t54621),(3,t54622),(4,t54623),(7,t54624),(8,t54625)])
theorem t28109_ok : checkTreeNode 11 72 8 [1,5,0,0,0,3,4,0,0,2] [] [] t28109 = true := by
  dsimp only [t28109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54620_ok,t54621_ok,t54622_ok,t54623_ok,t54624_ok,t54625_ok]
  decide +kernel
def t28108 : CertTree := (.advance 8 10 t54619)
theorem t28108_ok : checkTreeNode 11 72 8 [1,0,0,0,4,3,0,5,6,2] [] [] t28108 = true := by
  dsimp only [t28108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54619_ok]
  decide +kernel
def t28107 : CertTree := (.branch false t54614 [(1,t54615),(2,t54616),(6,t54617),(8,t54618)])
theorem t28107_ok : checkTreeNode 11 72 8 [1,0,0,6,4,3,0,5,0,2] [] [] t28107 = true := by
  dsimp only [t28107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54614_ok,t54615_ok,t54616_ok,t54617_ok,t54618_ok]
  decide +kernel
def t28106 : CertTree := (.branch false t54609 [(1,t54610),(3,t54611),(6,t54612),(8,t54613)])
theorem t28106_ok : checkTreeNode 11 72 8 [1,0,6,0,4,3,0,5,0,2] [] [] t28106 = true := by
  dsimp only [t28106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54609_ok,t54610_ok,t54611_ok,t54612_ok,t54613_ok]
  decide +kernel
def t28105 : CertTree := (.advance 5 7 t54608)
theorem t28105_ok : checkTreeNode 11 72 8 [1,0,6,0,4,3,5,0,0,2] [] [] t28105 = true := by
  dsimp only [t28105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54608_ok]
  decide +kernel
def t28104 : CertTree := (.advance 8 10 t54607)
theorem t28104_ok : checkTreeNode 11 72 8 [1,0,0,5,4,3,0,0,6,2] [] [] t28104 = true := by
  dsimp only [t28104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54607_ok]
  decide +kernel
def t28103 : CertTree := (.branch false t54602 [(1,t54603),(2,t54604),(6,t54605),(8,t54606)])
theorem t28103_ok : checkTreeNode 11 72 8 [1,0,0,5,4,3,0,6,0,2] [] [] t28103 = true := by
  dsimp only [t28103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54602_ok,t54603_ok,t54604_ok,t54605_ok,t54606_ok]
  decide +kernel
def t11671 : CertTree := (.advance 5 7 t28109)
theorem t11671_ok : checkTreeNode 11 72 7 [1,5,0,0,0,3,4,0,0,2] [] [] t11671 = true := by
  dsimp only [t11671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28109_ok]
  decide +kernel
def t11670 : CertTree := (.advance 4 6 t28108)
theorem t11670_ok : checkTreeNode 11 72 7 [1,0,0,0,4,3,0,5,6,2] [] [] t11670 = true := by
  dsimp only [t11670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28108_ok]
  decide +kernel
def t11669 : CertTree := (.dual 9999 [(625,p 0xa94940a49c524c2925227962882),(937,p 0x1529281638e1882)] [])
theorem t11669_ok : checkTreeNode 11 72 7 [1,0,0,0,4,3,6,5,0,2] [] [] t11669 = true := by
  decide +kernel
def t11668 : CertTree := (.advance 4 6 t28107)
theorem t11668_ok : checkTreeNode 11 72 7 [1,0,0,6,4,3,0,5,0,2] [] [] t11668 = true := by
  dsimp only [t11668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28107_ok]
  decide +kernel
def t11667 : CertTree := (.advance 4 6 t28106)
theorem t11667_ok : checkTreeNode 11 72 7 [1,0,6,0,4,3,0,5,0,2] [] [] t11667 = true := by
  dsimp only [t11667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28106_ok]
  decide +kernel
def t11666 : CertTree := (.conflictDup 0 2 4 6)
theorem t11666_ok : checkTreeNode 11 72 7 [1,6,0,0,4,3,0,5,0,2] [] [] t11666 = true := by
  decide +kernel
def t11665 : CertTree := (.dual 10005 [(556,p 0x1529282a51cc28e51e69a3082),(555,p 0x1529281e39cc1ce51a38e1882),(556,p 0xa94940f1ce61638e1882)] [])
theorem t11665_ok : checkTreeNode 11 72 7 [1,0,0,0,4,3,0,5,0,2] [6] [] t11665 = true := by
  decide +kernel
def t11664 : CertTree := (.conflictDup 5 7 8 10)
theorem t11664_ok : checkTreeNode 11 72 7 [1,0,0,0,4,3,5,0,6,2] [] [] t11664 = true := by
  decide +kernel
def t11663 : CertTree := (.dual 9999 [(625,p 0xa94940a49c524c2925227962882),(937,p 0x1529281638e1882)] [])
theorem t11663_ok : checkTreeNode 11 72 7 [1,0,0,0,4,3,5,6,0,2] [] [] t11663 = true := by
  decide +kernel
def t11662 : CertTree := (.dual 9998 [(294,p 0xaaa520e290614828841079e3882),(294,p 0xaaa520e29061482884107962882),(1177,p 0x1544841c38a1082),(882,p 0xa4a438a1082)] [])
theorem t11662_ok : checkTreeNode 11 72 7 [1,0,0,6,4,3,5,0,0,2] [] [] t11662 = true := by
  decide +kernel
def t11661 : CertTree := (.advance 4 6 t28105)
theorem t11661_ok : checkTreeNode 11 72 7 [1,0,6,0,4,3,5,0,0,2] [] [] t11661 = true := by
  dsimp only [t11661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28105_ok]
  decide +kernel
def t11660 : CertTree := (.conflictDup 0 2 4 6)
theorem t11660_ok : checkTreeNode 11 72 7 [1,6,0,0,4,3,5,0,0,2] [] [] t11660 = true := by
  decide +kernel
def t11659 : CertTree := (.dual 30 [(1,p 0x1554a41c520c21051e6962882),(2,p 0xaaa520e21061a5922082),(2,p 0x1529081638e1882),(1,p 0x525210840a1082)] [])
theorem t11659_ok : checkTreeNode 11 72 7 [1,0,0,0,4,3,5,0,0,2] [6] [] t11659 = true := by
  decide +kernel
def t11658 : CertTree := (.advance 4 6 t28104)
theorem t11658_ok : checkTreeNode 11 72 7 [1,0,0,5,4,3,0,0,6,2] [] [] t11658 = true := by
  dsimp only [t11658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28104_ok]
  decide +kernel
def t11657 : CertTree := (.advance 4 6 t28103)
theorem t11657_ok : checkTreeNode 11 72 7 [1,0,0,5,4,3,0,6,0,2] [] [] t11657 = true := by
  dsimp only [t11657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28103_ok]
  decide +kernel
def t11656 : CertTree := (.conflictDup 3 5 5 7)
theorem t11656_ok : checkTreeNode 11 72 7 [1,0,0,5,4,3,6,0,0,2] [] [] t11656 = true := by
  decide +kernel
def t11655 : CertTree := (.dual 4 [(1,p 0x2aaa239cc1ce50e1882)] [])
theorem t11655_ok : checkTreeNode 11 72 7 [1,0,6,5,4,3,0,0,0,2] [] [] t11655 = true := by
  decide +kernel
def t11654 : CertTree := (.conflictDup 0 2 4 6)
theorem t11654_ok : checkTreeNode 11 72 7 [1,6,0,5,4,3,0,0,0,2] [] [] t11654 = true := by
  decide +kernel
def t11653 : CertTree := (.dual 30 [(1,p 0x1555528e61072873906962882),(2,p 0xaaaa9073073945922082),(2,p 0x5553c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t11653_ok : checkTreeNode 11 72 7 [1,0,0,5,4,3,0,0,0,2] [6] [] t11653 = true := by
  decide +kernel
def t3690 : CertTree := (.advance 0 2 t11671)
theorem t3690_ok : checkTreeNode 11 72 6 [1,5,0,0,0,3,4,0,0,2] [] [] t3690 = true := by
  dsimp only [t3690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11671_ok]
  decide +kernel
def t3689 : CertTree := (.dual 10002 [(1364,p 0x2aa94838841879a5922082),(454,p 0x54842069238a1082),(455,p 0x525214a50a1082)] [])
theorem t3689_ok : checkTreeNode 11 72 6 [1,0,0,0,0,3,4,0,0,2] [5] [] t3689 = true := by
  decide +kernel
def t3688 : CertTree := (.conflictDup 4 6 8 10)
theorem t3688_ok : checkTreeNode 11 72 6 [1,0,0,0,4,3,0,0,5,2] [] [] t3688 = true := by
  decide +kernel
def t3687 : CertTree := (.branch false t11665 [(1,t11666),(2,t11667),(3,t11668),(6,t11669),(8,t11670)])
theorem t3687_ok : checkTreeNode 11 72 6 [1,0,0,0,4,3,0,5,0,2] [] [] t3687 = true := by
  dsimp only [t3687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11665_ok,t11666_ok,t11667_ok,t11668_ok,t11669_ok,t11670_ok]
  decide +kernel
def t3686 : CertTree := (.branch false t11659 [(1,t11660),(2,t11661),(3,t11662),(7,t11663),(8,t11664)])
theorem t3686_ok : checkTreeNode 11 72 6 [1,0,0,0,4,3,5,0,0,2] [] [] t3686 = true := by
  dsimp only [t3686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11659_ok,t11660_ok,t11661_ok,t11662_ok,t11663_ok,t11664_ok]
  decide +kernel
def t3685 : CertTree := (.branch false t11653 [(1,t11654),(2,t11655),(6,t11656),(7,t11657),(8,t11658)])
theorem t3685_ok : checkTreeNode 11 72 6 [1,0,0,5,4,3,0,0,0,2] [] [] t3685 = true := by
  dsimp only [t3685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11653_ok,t11654_ok,t11655_ok,t11656_ok,t11657_ok,t11658_ok]
  decide +kernel
end Pure11L72
