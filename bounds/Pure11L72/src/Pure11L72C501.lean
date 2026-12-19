import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229190 : CertTree := (.conflictDup 2 6 6 9)
theorem t229190_ok : checkTreeNode 11 72 17 [1,14,10,9,3,5,16,7,4,2] [] [] t229190 = true := by
  decide +kernel
def t229189 : CertTree := (.dual 1 [] [])
theorem t229189_ok : checkTreeNode 11 72 17 [1,14,10,9,3,5,0,7,4,2] [16] [] t229189 = true := by
  decide +kernel
def t229188 : CertTree := (.conflictDup 1 3 7 10)
theorem t229188_ok : checkTreeNode 11 72 17 [1,9,13,11,3,5,7,16,4,2] [] [] t229188 = true := by
  decide +kernel
def t229187 : CertTree := (.dual 1 [] [])
theorem t229187_ok : checkTreeNode 11 72 17 [1,9,13,11,3,5,7,0,4,2] [16] [] t229187 = true := by
  decide +kernel
def t227079 : CertTree := (.branch false t229189 [(6,t229190)])
theorem t227079_ok : checkTreeNode 11 72 16 [1,14,10,9,3,5,0,7,4,2] [] [] t227079 = true := by
  dsimp only [t227079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229189_ok,t229190_ok]
  decide +kernel
def t227078 : CertTree := (.branch false t229187 [(7,t229188)])
theorem t227078_ok : checkTreeNode 11 72 16 [1,9,13,11,3,5,7,0,4,2] [] [] t227078 = true := by
  dsimp only [t227078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229187_ok,t229188_ok]
  decide +kernel
def t223109 : CertTree := (.conflictDup 2 6 6 10)
theorem t223109_ok : checkTreeNode 11 72 15 [1,0,10,9,3,5,14,7,4,2] [] [] t223109 = true := by
  decide +kernel
def t223108 : CertTree := (.advance 0 2 t227079)
theorem t223108_ok : checkTreeNode 11 72 15 [1,14,10,9,3,5,0,7,4,2] [] [] t223108 = true := by
  dsimp only [t223108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227079_ok]
  decide +kernel
def t223107 : CertTree := (.dual 3 [(1,p 0x111ce60a1082)] [])
theorem t223107_ok : checkTreeNode 11 72 15 [1,0,10,9,3,5,0,7,4,2] [14] [] t223107 = true := by
  decide +kernel
def t223106 : CertTree := (.conflictDup 0 3 7 10)
theorem t223106_ok : checkTreeNode 11 72 15 [1,10,9,13,3,5,7,14,4,2] [] [] t223106 = true := by
  decide +kernel
def t223105 : CertTree := (.dual 12 [(1,p 0xa94838a418520a)] [])
theorem t223105_ok : checkTreeNode 11 72 15 [1,10,9,13,3,5,7,0,4,2] [14] [] t223105 = true := by
  decide +kernel
def t223104 : CertTree := (.advance 4 7 t227078)
theorem t223104_ok : checkTreeNode 11 72 15 [1,9,13,11,3,5,7,0,4,2] [] [] t223104 = true := by
  dsimp only [t223104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227078_ok]
  decide +kernel
def t223103 : CertTree := (.conflictDup 0 3 6 10)
theorem t223103_ok : checkTreeNode 11 72 15 [1,9,14,5,3,13,7,11,4,2] [12] [] t223103 = true := by
  decide +kernel
def t223102 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t223102_ok : checkTreeNode 11 72 15 [1,9,0,5,3,13,7,11,4,2] [14,12] [] t223102 = true := by
  decide +kernel
def t213732 : CertTree := (.branch false t223107 [(1,t223108),(6,t223109)])
theorem t213732_ok : checkTreeNode 11 72 14 [1,0,10,9,3,5,0,7,4,2] [] [] t213732 = true := by
  dsimp only [t213732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223107_ok,t223108_ok,t223109_ok]
  decide +kernel
def t213731 : CertTree := (.conflictDup 1 3 7 10)
theorem t213731_ok : checkTreeNode 11 72 14 [1,10,9,0,3,5,7,13,4,2] [] [] t213731 = true := by
  decide +kernel
def t213730 : CertTree := (.branch false t223105 [(7,t223106)])
theorem t213730_ok : checkTreeNode 11 72 14 [1,10,9,13,3,5,7,0,4,2] [] [] t213730 = true := by
  dsimp only [t213730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223105_ok,t223106_ok]
  decide +kernel
def t213729 : CertTree := (.dual 12 [(1,p 0x15290714830a41478e41852082902)] [])
theorem t213729_ok : checkTreeNode 11 72 14 [1,10,9,0,3,5,7,0,4,2] [13] [] t213729 = true := by
  decide +kernel
def t213728 : CertTree := (.conflictDup 3 6 7 10)
theorem t213728_ok : checkTreeNode 11 72 14 [1,9,0,11,3,5,7,13,4,2] [] [] t213728 = true := by
  decide +kernel
def t213727 : CertTree := (.advance 3 5 t223104)
theorem t213727_ok : checkTreeNode 11 72 14 [1,9,13,11,3,5,7,0,4,2] [] [] t213727 = true := by
  dsimp only [t213727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223104_ok]
  decide +kernel
def t213726 : CertTree := (.dual 10 [(1,p 0xa94838a418420a2c418820c2),(3,p 0x18c6)] [])
theorem t213726_ok : checkTreeNode 11 72 14 [1,9,0,11,3,5,7,0,4,2] [13] [] t213726 = true := by
  decide +kernel
def t213725 : CertTree := (.conflictDup 1 3 6 8)
theorem t213725_ok : checkTreeNode 11 72 14 [1,9,11,0,3,5,7,13,4,2] [] [] t213725 = true := by
  decide +kernel
def t213724 : CertTree := (.conflictDup 0 3 3 6)
theorem t213724_ok : checkTreeNode 11 72 14 [1,9,11,13,3,5,7,0,4,2] [] [] t213724 = true := by
  decide +kernel
def t213723 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t213723_ok : checkTreeNode 11 72 14 [1,9,11,0,3,5,7,0,4,2] [13] [] t213723 = true := by
  decide +kernel
def t213722 : CertTree := (.conflictDup 4 7 7 9)
theorem t213722_ok : checkTreeNode 11 72 14 [1,11,0,7,3,5,9,13,4,2] [] [] t213722 = true := by
  decide +kernel
def t213721 : CertTree := (.conflictDup 1 3 3 7)
theorem t213721_ok : checkTreeNode 11 72 14 [1,11,13,7,3,5,9,0,4,2] [] [] t213721 = true := by
  decide +kernel
def t213720 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t213720_ok : checkTreeNode 11 72 14 [1,11,0,7,3,5,9,0,4,2] [13] [] t213720 = true := by
  decide +kernel
def t213719 : CertTree := (.conflictDup 2 5 7 10)
theorem t213719_ok : checkTreeNode 11 72 14 [1,11,9,7,3,5,0,13,4,2] [] [] t213719 = true := by
  decide +kernel
def t213718 : CertTree := (.conflictDup 0 3 4 7)
theorem t213718_ok : checkTreeNode 11 72 14 [1,11,9,7,3,5,13,0,4,2] [] [] t213718 = true := by
  decide +kernel
def t213717 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t213717_ok : checkTreeNode 11 72 14 [1,11,9,7,3,5,0,0,4,2] [13] [] t213717 = true := by
  decide +kernel
def t213716 : CertTree := (.conflictDup 4 7 7 10)
theorem t213716_ok : checkTreeNode 11 72 14 [1,10,0,5,3,9,7,13,4,2] [] [] t213716 = true := by
  decide +kernel
def t213715 : CertTree := (.conflictDup 0 3 3 7)
theorem t213715_ok : checkTreeNode 11 72 14 [1,10,13,5,3,9,7,0,4,2] [] [] t213715 = true := by
  decide +kernel
def t213714 : CertTree := (.dual 14 [(1,p 0x15290714830a4144a083c618830c2)] [])
theorem t213714_ok : checkTreeNode 11 72 14 [1,10,0,5,3,9,7,0,4,2] [13] [] t213714 = true := by
  decide +kernel
def t213713 : CertTree := (.branch false t223102 [(2,t223103)])
theorem t213713_ok : checkTreeNode 11 72 14 [1,9,0,5,3,13,7,11,4,2] [12] [] t213713 = true := by
  dsimp only [t213713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223102_ok,t223103_ok]
  decide +kernel
def t213712 : CertTree := (.conflictDup 1 3 6 9)
theorem t213712_ok : checkTreeNode 11 72 14 [1,9,13,5,3,0,7,11,4,2] [12] [] t213712 = true := by
  decide +kernel
def t213711 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t213711_ok : checkTreeNode 11 72 14 [1,9,0,5,3,0,7,11,4,2] [13,12] [] t213711 = true := by
  decide +kernel
def t213710 : CertTree := (.conflictDup 3 6 7 10)
theorem t213710_ok : checkTreeNode 11 72 14 [1,9,0,5,3,11,7,13,4,2] [12] [] t213710 = true := by
  decide +kernel
def t213709 : CertTree := (.conflictDup 2 4 5 7)
theorem t213709_ok : checkTreeNode 11 72 14 [1,9,13,5,3,11,7,0,4,2] [12] [] t213709 = true := by
  decide +kernel
def t213708 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t213708_ok : checkTreeNode 11 72 14 [1,9,0,5,3,11,7,0,4,2] [13,12] [] t213708 = true := by
  decide +kernel
def t213707 : CertTree := (.conflictDup 4 6 7 9)
theorem t213707_ok : checkTreeNode 11 72 14 [1,9,0,5,3,13,7,12,4,2] [11] [] t213707 = true := by
  decide +kernel
def t213706 : CertTree := (.conflictDup 2 4 7 10)
theorem t213706_ok : checkTreeNode 11 72 14 [1,9,13,5,3,0,7,12,4,2] [11] [] t213706 = true := by
  decide +kernel
def t213705 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t213705_ok : checkTreeNode 11 72 14 [1,9,0,5,3,0,7,12,4,2] [13,11] [] t213705 = true := by
  decide +kernel
def t213704 : CertTree := (.conflictDup 5 7 7 10)
theorem t213704_ok : checkTreeNode 11 72 14 [1,9,0,5,3,12,7,13,4,2] [11] [] t213704 = true := by
  decide +kernel
def t213703 : CertTree := (.conflictDup 1 3 4 7)
theorem t213703_ok : checkTreeNode 11 72 14 [1,9,13,5,3,12,7,0,4,2] [11] [] t213703 = true := by
  decide +kernel
def t213702 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t213702_ok : checkTreeNode 11 72 14 [1,9,0,5,3,12,7,0,4,2] [13,11] [] t213702 = true := by
  decide +kernel
def t213701 : CertTree := (.conflictDup 4 7 7 10)
theorem t213701_ok : checkTreeNode 11 72 14 [1,11,0,5,3,7,9,13,4,2] [] [] t213701 = true := by
  decide +kernel
def t213700 : CertTree := (.conflictDup 1 3 3 7)
theorem t213700_ok : checkTreeNode 11 72 14 [1,11,13,5,3,7,9,0,4,2] [] [] t213700 = true := by
  decide +kernel
def t213699 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t213699_ok : checkTreeNode 11 72 14 [1,11,0,5,3,7,9,0,4,2] [13] [] t213699 = true := by
  decide +kernel
def t213698 : CertTree := (.conflictDup 2 5 7 9)
theorem t213698_ok : checkTreeNode 11 72 14 [1,11,9,5,3,7,0,13,4,2] [] [] t213698 = true := by
  decide +kernel
def t213697 : CertTree := (.conflictDup 1 3 5 7)
theorem t213697_ok : checkTreeNode 11 72 14 [1,11,9,5,3,7,13,0,4,2] [] [] t213697 = true := by
  decide +kernel
def t213696 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t213696_ok : checkTreeNode 11 72 14 [1,11,9,5,3,7,0,0,4,2] [13] [] t213696 = true := by
  decide +kernel
def t213695 : CertTree := (.conflictDup 1 3 7 9)
theorem t213695_ok : checkTreeNode 11 72 14 [1,10,7,5,3,0,9,13,4,2] [] [] t213695 = true := by
  decide +kernel
def t213694 : CertTree := (.conflictDup 1 4 5 7)
theorem t213694_ok : checkTreeNode 11 72 14 [1,10,7,5,3,13,9,0,4,2] [] [] t213694 = true := by
  decide +kernel
def t213693 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t213693_ok : checkTreeNode 11 72 14 [1,10,7,5,3,0,9,0,4,2] [13] [] t213693 = true := by
  decide +kernel
def t195015 : CertTree := (.advance 7 10 t213732)
theorem t195015_ok : checkTreeNode 11 72 13 [1,0,10,9,3,5,0,7,4,2] [] [] t195015 = true := by
  dsimp only [t195015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213732_ok]
  decide +kernel
def t195014 : CertTree := (.branch false t213729 [(3,t213730),(7,t213731)])
theorem t195014_ok : checkTreeNode 11 72 13 [1,10,9,0,3,5,7,0,4,2] [] [] t195014 = true := by
  dsimp only [t195014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213729_ok,t213730_ok,t213731_ok]
  decide +kernel
def t195013 : CertTree := (.branch false t213726 [(2,t213727),(7,t213728)])
theorem t195013_ok : checkTreeNode 11 72 13 [1,9,0,11,3,5,7,0,4,2] [] [] t195013 = true := by
  dsimp only [t195013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213726_ok,t213727_ok,t213728_ok]
  decide +kernel
def t195012 : CertTree := (.branch false t213723 [(3,t213724),(7,t213725)])
theorem t195012_ok : checkTreeNode 11 72 13 [1,9,11,0,3,5,7,0,4,2] [] [] t195012 = true := by
  dsimp only [t195012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213723_ok,t213724_ok,t213725_ok]
  decide +kernel
def t195011 : CertTree := (.conflictDup 2 4 7 10)
theorem t195011_ok : checkTreeNode 11 72 13 [1,0,11,7,3,5,9,12,4,2] [] [] t195011 = true := by
  decide +kernel
def t195010 : CertTree := (.conflictDup 0 3 3 7)
theorem t195010_ok : checkTreeNode 11 72 13 [1,12,11,7,3,5,9,0,4,2] [] [] t195010 = true := by
  decide +kernel
def t195009 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t195009_ok : checkTreeNode 11 72 13 [1,0,11,7,3,5,9,0,4,2] [12] [] t195009 = true := by
  decide +kernel
def t195008 : CertTree := (.branch false t213720 [(2,t213721),(7,t213722)])
theorem t195008_ok : checkTreeNode 11 72 13 [1,11,0,7,3,5,9,0,4,2] [] [] t195008 = true := by
  dsimp only [t195008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213720_ok,t213721_ok,t213722_ok]
  decide +kernel
def t195007 : CertTree := (.branch false t213717 [(6,t213718),(7,t213719)])
theorem t195007_ok : checkTreeNode 11 72 13 [1,11,9,7,3,5,0,0,4,2] [] [] t195007 = true := by
  dsimp only [t195007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213717_ok,t213718_ok,t213719_ok]
  decide +kernel
def t195006 : CertTree := (.conflictDup 1 3 5 7)
theorem t195006_ok : checkTreeNode 11 72 13 [1,10,7,0,3,5,12,9,4,2] [] [] t195006 = true := by
  decide +kernel
def t195005 : CertTree := (.conflictDup 3 5 7 10)
theorem t195005_ok : checkTreeNode 11 72 13 [1,10,7,12,3,5,0,9,4,2] [] [] t195005 = true := by
  decide +kernel
def t195004 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t195004_ok : checkTreeNode 11 72 13 [1,10,7,0,3,5,0,9,4,2] [12] [] t195004 = true := by
  decide +kernel
def t195003 : CertTree := (.conflictDup 2 4 7 10)
theorem t195003_ok : checkTreeNode 11 72 13 [1,9,7,11,3,5,0,12,4,2] [] [] t195003 = true := by
  decide +kernel
def t195002 : CertTree := (.conflictDup 0 3 5 7)
theorem t195002_ok : checkTreeNode 11 72 13 [1,9,7,11,3,5,12,0,4,2] [] [] t195002 = true := by
  decide +kernel
def t195001 : CertTree := (.dual 9999 [(3333,p 0xa9e39cc)] [])
theorem t195001_ok : checkTreeNode 11 72 13 [1,9,7,11,3,5,0,0,4,2] [12] [] t195001 = true := by
  decide +kernel
def t195000 : CertTree := (.conflictDup 3 6 6 9)
theorem t195000_ok : checkTreeNode 11 72 13 [1,0,10,5,3,12,9,7,4,2] [] [] t195000 = true := by
  decide +kernel
def t194999 : CertTree := (.conflictDup 0 2 7 10)
theorem t194999_ok : checkTreeNode 11 72 13 [1,12,10,5,3,0,9,7,4,2] [] [] t194999 = true := by
  decide +kernel
def t194998 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t194998_ok : checkTreeNode 11 72 13 [1,0,10,5,3,0,9,7,4,2] [12] [] t194998 = true := by
  decide +kernel
def t194997 : CertTree := (.conflictDup 4 6 7 10)
theorem t194997_ok : checkTreeNode 11 72 13 [1,10,0,5,3,12,7,9,4,2] [] [] t194997 = true := by
  decide +kernel
def t194996 : CertTree := (.conflictDup 1 3 6 10)
theorem t194996_ok : checkTreeNode 11 72 13 [1,10,12,5,3,0,7,9,4,2] [] [] t194996 = true := by
  decide +kernel
def t194995 : CertTree := (.dual 5 [(1,p 0x3c731431882c318818c2)] [])
theorem t194995_ok : checkTreeNode 11 72 13 [1,10,0,5,3,0,7,9,4,2] [12] [] t194995 = true := by
  decide +kernel
def t194994 : CertTree := (.branch false t213714 [(2,t213715),(7,t213716)])
theorem t194994_ok : checkTreeNode 11 72 13 [1,10,0,5,3,9,7,0,4,2] [] [] t194994 = true := by
  dsimp only [t194994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213714_ok,t213715_ok,t213716_ok]
  decide +kernel
def t194993 : CertTree := (.conflictDup 0 4 6 10)
theorem t194993_ok : checkTreeNode 11 72 13 [1,10,9,5,3,0,7,12,4,2] [] [] t194993 = true := by
  decide +kernel
def t194992 : CertTree := (.conflictDup 1 3 5 7)
theorem t194992_ok : checkTreeNode 11 72 13 [1,10,9,5,3,12,7,0,4,2] [] [] t194992 = true := by
  decide +kernel
def t194991 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t194991_ok : checkTreeNode 11 72 13 [1,10,9,5,3,0,7,0,4,2] [12] [] t194991 = true := by
  decide +kernel
def t194990 : CertTree := (.conflictDup 4 6 7 9)
theorem t194990_ok : checkTreeNode 11 72 13 [1,9,0,5,3,12,7,11,4,2] [] [] t194990 = true := by
  decide +kernel
def t194989 : CertTree := (.conflictDup 2 4 7 10)
theorem t194989_ok : checkTreeNode 11 72 13 [1,9,12,5,3,0,7,11,4,2] [] [] t194989 = true := by
  decide +kernel
def t194988 : CertTree := (.branch false t213711 [(2,t213712),(5,t213713)])
theorem t194988_ok : checkTreeNode 11 72 13 [1,9,0,5,3,0,7,11,4,2] [12] [] t194988 = true := by
  dsimp only [t194988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213711_ok,t213712_ok,t213713_ok]
  decide +kernel
def t194987 : CertTree := (.conflictDup 5 7 7 10)
theorem t194987_ok : checkTreeNode 11 72 13 [1,9,0,5,3,11,7,12,4,2] [] [] t194987 = true := by
  decide +kernel
def t194986 : CertTree := (.conflictDup 1 3 4 7)
theorem t194986_ok : checkTreeNode 11 72 13 [1,9,12,5,3,11,7,0,4,2] [] [] t194986 = true := by
  decide +kernel
def t194985 : CertTree := (.branch false t213708 [(2,t213709),(7,t213710)])
theorem t194985_ok : checkTreeNode 11 72 13 [1,9,0,5,3,11,7,0,4,2] [12] [] t194985 = true := by
  dsimp only [t194985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213708_ok,t213709_ok,t213710_ok]
  decide +kernel
def t194984 : CertTree := (.conflictDup 2 4 7 9)
theorem t194984_ok : checkTreeNode 11 72 13 [1,9,11,5,3,0,7,12,4,2] [] [] t194984 = true := by
  decide +kernel
def t194983 : CertTree := (.conflictDup 2 5 5 7)
theorem t194983_ok : checkTreeNode 11 72 13 [1,9,11,5,3,12,7,0,4,2] [] [] t194983 = true := by
  decide +kernel
def t194982 : CertTree := (.dual 6 [(1,p 0x2a4a0e3c73143988)] [])
theorem t194982_ok : checkTreeNode 11 72 13 [1,9,11,5,3,0,7,0,4,2] [12] [] t194982 = true := by
  decide +kernel
def t194981 : CertTree := (.branch false t213705 [(2,t213706),(5,t213707)])
theorem t194981_ok : checkTreeNode 11 72 13 [1,9,0,5,3,0,7,12,4,2] [11] [] t194981 = true := by
  dsimp only [t194981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213705_ok,t213706_ok,t213707_ok]
  decide +kernel
def t194980 : CertTree := (.branch false t213702 [(2,t213703),(7,t213704)])
theorem t194980_ok : checkTreeNode 11 72 13 [1,9,0,5,3,12,7,0,4,2] [11] [] t194980 = true := by
  dsimp only [t194980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213702_ok,t213703_ok,t213704_ok]
  decide +kernel
def t194979 : CertTree := (.dual 7 [(1,p 0x54a41c78e62873103186)] [])
theorem t194979_ok : checkTreeNode 11 72 13 [1,9,12,5,3,0,7,0,4,2] [11] [] t194979 = true := by
  decide +kernel
def t194978 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t194978_ok : checkTreeNode 11 72 13 [1,9,0,5,3,0,7,0,4,2] [12,11] [] t194978 = true := by
  decide +kernel
def t194977 : CertTree := (.branch false t213699 [(2,t213700),(7,t213701)])
theorem t194977_ok : checkTreeNode 11 72 13 [1,11,0,5,3,7,9,0,4,2] [] [] t194977 = true := by
  dsimp only [t194977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213699_ok,t213700_ok,t213701_ok]
  decide +kernel
def t194976 : CertTree := (.conflictDup 5 7 7 10)
theorem t194976_ok : checkTreeNode 11 72 13 [1,0,9,5,3,7,11,12,4,2] [] [] t194976 = true := by
  decide +kernel
def t194975 : CertTree := (.conflictDup 1 3 4 7)
theorem t194975_ok : checkTreeNode 11 72 13 [1,12,9,5,3,7,11,0,4,2] [] [] t194975 = true := by
  decide +kernel
def t194974 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t194974_ok : checkTreeNode 11 72 13 [1,0,9,5,3,7,11,0,4,2] [12] [] t194974 = true := by
  decide +kernel
def t194973 : CertTree := (.branch false t213696 [(6,t213697),(7,t213698)])
theorem t194973_ok : checkTreeNode 11 72 13 [1,11,9,5,3,7,0,0,4,2] [] [] t194973 = true := by
  dsimp only [t194973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213696_ok,t213697_ok,t213698_ok]
  decide +kernel
def t194972 : CertTree := (.branch false t213693 [(5,t213694),(7,t213695)])
theorem t194972_ok : checkTreeNode 11 72 13 [1,10,7,5,3,0,9,0,4,2] [] [] t194972 = true := by
  dsimp only [t194972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213693_ok,t213694_ok,t213695_ok]
  decide +kernel
def t166250 : CertTree := (.advance 3 5 t195015)
theorem t166250_ok : checkTreeNode 11 72 12 [1,0,10,9,3,5,0,7,4,2] [] [] t166250 = true := by
  dsimp only [t166250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195015_ok]
  decide +kernel
def t166249 : CertTree := (.conflictDup 4 7 7 9)
theorem t166249_ok : checkTreeNode 11 72 12 [1,0,9,10,3,5,7,11,4,2] [] [] t166249 = true := by
  decide +kernel
def t166248 : CertTree := (.conflictDup 0 2 5 7)
theorem t166248_ok : checkTreeNode 11 72 12 [1,11,9,10,3,5,7,0,4,2] [] [] t166248 = true := by
  decide +kernel
def t166247 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t166247_ok : checkTreeNode 11 72 12 [1,0,9,10,3,5,7,0,4,2] [11] [] t166247 = true := by
  decide +kernel
def t166246 : CertTree := (.advance 5 7 t195014)
theorem t166246_ok : checkTreeNode 11 72 12 [1,10,9,0,3,5,7,0,4,2] [] [] t166246 = true := by
  dsimp only [t166246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195014_ok]
  decide +kernel
def t166245 : CertTree := (.conflictDup 4 7 7 9)
theorem t166245_ok : checkTreeNode 11 72 12 [1,9,0,0,3,5,7,11,4,2] [] [] t166245 = true := by
  decide +kernel
def t166244 : CertTree := (.advance 5 7 t195013)
theorem t166244_ok : checkTreeNode 11 72 12 [1,9,0,11,3,5,7,0,4,2] [] [] t166244 = true := by
  dsimp only [t166244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195013_ok]
  decide +kernel
def t166243 : CertTree := (.advance 5 7 t195012)
theorem t166243_ok : checkTreeNode 11 72 12 [1,9,11,0,3,5,7,0,4,2] [] [] t166243 = true := by
  dsimp only [t166243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195012_ok]
  decide +kernel
def t166242 : CertTree := (.dual 10 [(2,p 0xa90838d1c318818c2),(1,p 0x10840b1c318818c2),(1,p 0x21081618c6)] [])
theorem t166242_ok : checkTreeNode 11 72 12 [1,9,0,0,3,5,7,0,4,2] [11] [] t166242 = true := by
  decide +kernel
def t166241 : CertTree := (.conflictDup 4 7 7 10)
theorem t166241_ok : checkTreeNode 11 72 12 [1,0,0,7,3,5,9,11,4,2] [] [] t166241 = true := by
  decide +kernel
def t166240 : CertTree := (.branch false t195009 [(1,t195010),(7,t195011)])
theorem t166240_ok : checkTreeNode 11 72 12 [1,0,11,7,3,5,9,0,4,2] [] [] t166240 = true := by
  dsimp only [t166240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195009_ok,t195010_ok,t195011_ok]
  decide +kernel
def t166239 : CertTree := (.advance 0 2 t195008)
theorem t166239_ok : checkTreeNode 11 72 12 [1,11,0,7,3,5,9,0,4,2] [] [] t166239 = true := by
  dsimp only [t166239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195008_ok]
  decide +kernel
def t166238 : CertTree := (.dual 8 [(1,p 0xa9483884185922082),(1,p 0x842038a1082)] [])
theorem t166238_ok : checkTreeNode 11 72 12 [1,0,0,7,3,5,9,0,4,2] [11] [] t166238 = true := by
  decide +kernel
def t166237 : CertTree := (.conflictDup 3 6 7 9)
theorem t166237_ok : checkTreeNode 11 72 12 [1,0,9,7,3,5,0,11,4,2] [] [] t166237 = true := by
  decide +kernel
def t166236 : CertTree := (.conflictDup 2 4 5 7)
theorem t166236_ok : checkTreeNode 11 72 12 [1,0,9,7,3,5,11,0,4,2] [] [] t166236 = true := by
  decide +kernel
def t166235 : CertTree := (.advance 0 2 t195007)
theorem t166235_ok : checkTreeNode 11 72 12 [1,11,9,7,3,5,0,0,4,2] [] [] t166235 = true := by
  dsimp only [t166235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195007_ok]
  decide +kernel
def t166234 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t166234_ok : checkTreeNode 11 72 12 [1,0,9,7,3,5,0,0,4,2] [11] [] t166234 = true := by
  decide +kernel
def t166233 : CertTree := (.branch false t195004 [(3,t195005),(6,t195006)])
theorem t166233_ok : checkTreeNode 11 72 12 [1,10,7,0,3,5,0,9,4,2] [] [] t166233 = true := by
  dsimp only [t166233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195004_ok,t195005_ok,t195006_ok]
  decide +kernel
def t166232 : CertTree := (.conflictDup 3 6 7 10)
theorem t166232_ok : checkTreeNode 11 72 12 [1,0,7,9,3,5,10,11,4,2] [] [] t166232 = true := by
  decide +kernel
def t166231 : CertTree := (.conflictDup 1 3 4 7)
theorem t166231_ok : checkTreeNode 11 72 12 [1,11,7,9,3,5,10,0,4,2] [] [] t166231 = true := by
  decide +kernel
def t166230 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t166230_ok : checkTreeNode 11 72 12 [1,0,7,9,3,5,10,0,4,2] [11] [] t166230 = true := by
  decide +kernel
def t166229 : CertTree := (.conflictDup 0 3 7 10)
theorem t166229_ok : checkTreeNode 11 72 12 [1,9,7,0,3,5,0,11,4,2] [] [] t166229 = true := by
  decide +kernel
def t166228 : CertTree := (.conflictDup 1 3 5 7)
theorem t166228_ok : checkTreeNode 11 72 12 [1,9,7,0,3,5,11,0,4,2] [] [] t166228 = true := by
  decide +kernel
def t166227 : CertTree := (.branch false t195001 [(6,t195002),(7,t195003)])
theorem t166227_ok : checkTreeNode 11 72 12 [1,9,7,11,3,5,0,0,4,2] [] [] t166227 = true := by
  dsimp only [t166227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195001_ok,t195002_ok,t195003_ok]
  decide +kernel
def t166226 : CertTree := (.dual 3 [(1,p 0xa9e39cc1ce5162106)] [])
theorem t166226_ok : checkTreeNode 11 72 12 [1,9,7,0,3,5,0,0,4,2] [11] [] t166226 = true := by
  decide +kernel
def t166225 : CertTree := (.branch false t194998 [(1,t194999),(5,t195000)])
theorem t166225_ok : checkTreeNode 11 72 12 [1,0,10,5,3,0,9,7,4,2] [] [] t166225 = true := by
  dsimp only [t166225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194998_ok,t194999_ok,t195000_ok]
  decide +kernel
def t166224 : CertTree := (.branch false t194995 [(2,t194996),(5,t194997)])
theorem t166224_ok : checkTreeNode 11 72 12 [1,10,0,5,3,0,7,9,4,2] [] [] t166224 = true := by
  dsimp only [t166224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194995_ok,t194996_ok,t194997_ok]
  decide +kernel
def t166223 : CertTree := (.conflictDup 3 6 7 10)
theorem t166223_ok : checkTreeNode 11 72 12 [1,0,10,5,3,9,7,11,4,2] [] [] t166223 = true := by
  decide +kernel
def t166222 : CertTree := (.conflictDup 0 2 4 6)
theorem t166222_ok : checkTreeNode 11 72 12 [1,11,10,5,3,9,7,0,4,2] [] [] t166222 = true := by
  decide +kernel
def t166221 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t166221_ok : checkTreeNode 11 72 12 [1,0,10,5,3,9,7,0,4,2] [11] [] t166221 = true := by
  decide +kernel
def t166220 : CertTree := (.advance 4 6 t194994)
theorem t166220_ok : checkTreeNode 11 72 12 [1,10,0,5,3,9,7,0,4,2] [] [] t166220 = true := by
  dsimp only [t166220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194994_ok]
  decide +kernel
def t166219 : CertTree := (.branch false t194991 [(5,t194992),(7,t194993)])
theorem t166219_ok : checkTreeNode 11 72 12 [1,10,9,5,3,0,7,0,4,2] [] [] t166219 = true := by
  dsimp only [t166219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194991_ok,t194992_ok,t194993_ok]
  decide +kernel
def t166218 : CertTree := (.branch false t194988 [(2,t194989),(5,t194990)])
theorem t166218_ok : checkTreeNode 11 72 12 [1,9,0,5,3,0,7,11,4,2] [] [] t166218 = true := by
  dsimp only [t166218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194988_ok,t194989_ok,t194990_ok]
  decide +kernel
def t166217 : CertTree := (.branch false t194985 [(2,t194986),(7,t194987)])
theorem t166217_ok : checkTreeNode 11 72 12 [1,9,0,5,3,11,7,0,4,2] [] [] t166217 = true := by
  dsimp only [t166217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194985_ok,t194986_ok,t194987_ok]
  decide +kernel
def t166216 : CertTree := (.branch false t194982 [(5,t194983),(7,t194984)])
theorem t166216_ok : checkTreeNode 11 72 12 [1,9,11,5,3,0,7,0,4,2] [] [] t166216 = true := by
  dsimp only [t166216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194982_ok,t194983_ok,t194984_ok]
  decide +kernel
def t166215 : CertTree := (.branch false t194978 [(2,t194979),(5,t194980),(7,t194981)])
theorem t166215_ok : checkTreeNode 11 72 12 [1,9,0,5,3,0,7,0,4,2] [11] [] t166215 = true := by
  dsimp only [t166215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194978_ok,t194979_ok,t194980_ok,t194981_ok]
  decide +kernel
def t166214 : CertTree := (.conflictDup 3 6 7 9)
theorem t166214_ok : checkTreeNode 11 72 12 [1,0,0,5,3,7,9,11,4,2] [] [] t166214 = true := by
  decide +kernel
def t166213 : CertTree := (.conflictDup 2 4 5 7)
theorem t166213_ok : checkTreeNode 11 72 12 [1,0,11,5,3,7,9,0,4,2] [] [] t166213 = true := by
  decide +kernel
def t166212 : CertTree := (.advance 0 2 t194977)
theorem t166212_ok : checkTreeNode 11 72 12 [1,11,0,5,3,7,9,0,4,2] [] [] t166212 = true := by
  dsimp only [t166212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194977_ok]
  decide +kernel
def t166211 : CertTree := (.dual 8 [(1,p 0xa9483884185922082),(1,p 0x842038a1082)] [])
theorem t166211_ok : checkTreeNode 11 72 12 [1,0,0,5,3,7,9,0,4,2] [11] [] t166211 = true := by
  decide +kernel
def t166210 : CertTree := (.conflictDup 2 5 7 10)
theorem t166210_ok : checkTreeNode 11 72 12 [1,0,9,5,3,7,0,11,4,2] [] [] t166210 = true := by
  decide +kernel
def t166209 : CertTree := (.branch false t194974 [(1,t194975),(7,t194976)])
theorem t166209_ok : checkTreeNode 11 72 12 [1,0,9,5,3,7,11,0,4,2] [] [] t166209 = true := by
  dsimp only [t166209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194974_ok,t194975_ok,t194976_ok]
  decide +kernel
def t166208 : CertTree := (.advance 0 2 t194973)
theorem t166208_ok : checkTreeNode 11 72 12 [1,11,9,5,3,7,0,0,4,2] [] [] t166208 = true := by
  dsimp only [t166208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194973_ok]
  decide +kernel
def t166207 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t166207_ok : checkTreeNode 11 72 12 [1,0,9,5,3,7,0,0,4,2] [11] [] t166207 = true := by
  decide +kernel
def t166206 : CertTree := (.conflictDup 4 6 7 9)
theorem t166206_ok : checkTreeNode 11 72 12 [1,0,7,5,3,11,9,10,4,2] [] [] t166206 = true := by
  decide +kernel
def t166205 : CertTree := (.conflictDup 1 4 6 9)
theorem t166205_ok : checkTreeNode 11 72 12 [1,11,7,5,3,0,9,10,4,2] [] [] t166205 = true := by
  decide +kernel
def t166204 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t166204_ok : checkTreeNode 11 72 12 [1,0,7,5,3,0,9,10,4,2] [11] [] t166204 = true := by
  decide +kernel
def t166203 : CertTree := (.conflictDup 2 5 7 9)
theorem t166203_ok : checkTreeNode 11 72 12 [1,0,7,5,3,10,9,11,4,2] [] [] t166203 = true := by
  decide +kernel
def t166202 : CertTree := (.conflictDup 0 3 5 7)
theorem t166202_ok : checkTreeNode 11 72 12 [1,11,7,5,3,10,9,0,4,2] [] [] t166202 = true := by
  decide +kernel
def t166201 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t166201_ok : checkTreeNode 11 72 12 [1,0,7,5,3,10,9,0,4,2] [11] [] t166201 = true := by
  decide +kernel
def t166200 : CertTree := (.advance 2 4 t194972)
theorem t166200_ok : checkTreeNode 11 72 12 [1,10,7,5,3,0,9,0,4,2] [] [] t166200 = true := by
  dsimp only [t166200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194972_ok]
  decide +kernel
def t129742 : CertTree := (.conflictDup 3 6 6 8)
theorem t129742_ok : checkTreeNode 11 72 11 [1,0,0,9,3,5,10,7,4,2] [] [] t129742 = true := by
  decide +kernel
def t129741 : CertTree := (.advance 7 9 t166250)
theorem t129741_ok : checkTreeNode 11 72 11 [1,0,10,9,3,5,0,7,4,2] [] [] t129741 = true := by
  dsimp only [t129741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166250_ok]
  decide +kernel
def t129740 : CertTree := (.conflictDup 0 2 7 9)
theorem t129740_ok : checkTreeNode 11 72 11 [1,10,0,9,3,5,0,7,4,2] [] [] t129740 = true := by
  decide +kernel
def t129739 : CertTree := (.dual 8 [(1,p 0xa9073073945922082),(1,p 0x739c38a1082)] [])
theorem t129739_ok : checkTreeNode 11 72 11 [1,0,0,9,3,5,0,7,4,2] [10] [] t129739 = true := by
  decide +kernel
def t129738 : CertTree := (.dual 5000 [(156,p 0xd18830e1882),(625,p 0xd14830e1882),(469,p 0x14840e1882)] [])
theorem t129738_ok : checkTreeNode 11 72 11 [1,0,9,0,3,5,10,7,4,2] [] [] t129738 = true := by
  decide +kernel
def t129737 : CertTree := (.conflictDup 3 5 7 10)
theorem t129737_ok : checkTreeNode 11 72 11 [1,0,9,10,3,5,0,7,4,2] [] [] t129737 = true := by
  decide +kernel
def t129736 : CertTree := (.conflictDup 0 2 7 9)
theorem t129736_ok : checkTreeNode 11 72 11 [1,10,9,0,3,5,0,7,4,2] [] [] t129736 = true := by
  decide +kernel
def t129735 : CertTree := (.dual 10004 [(385,p 0x1528e614728f1883162882),(769,p 0x111ce60e728d14830e1882),(1923,p 0x39ce10840a1082)] [])
theorem t129735_ok : checkTreeNode 11 72 11 [1,0,9,0,3,5,0,7,4,2] [10] [] t129735 = true := by
  decide +kernel
def t129734 : CertTree := (.dual 5000 [(156,p 0xd18830e1882),(625,p 0xd14830e1882),(469,p 0x14840e1882)] [])
theorem t129734_ok : checkTreeNode 11 72 11 [1,0,9,0,3,5,7,10,4,2] [] [] t129734 = true := by
  decide +kernel
def t129733 : CertTree := (.branch false t166247 [(1,t166248),(7,t166249)])
theorem t129733_ok : checkTreeNode 11 72 11 [1,0,9,10,3,5,7,0,4,2] [] [] t129733 = true := by
  dsimp only [t129733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166247_ok,t166248_ok,t166249_ok]
  decide +kernel
def t129732 : CertTree := (.advance 0 2 t166246)
theorem t129732_ok : checkTreeNode 11 72 11 [1,10,9,0,3,5,7,0,4,2] [] [] t129732 = true := by
  dsimp only [t129732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166246_ok]
  decide +kernel
def t129731 : CertTree := (.dual 10006 [(556,p 0x2a520e290614828f1c831a3082),(1111,p 0x521014840e1882)] [])
theorem t129731_ok : checkTreeNode 11 72 11 [1,0,9,0,3,5,7,0,4,2] [10] [] t129731 = true := by
  decide +kernel
def t129730 : CertTree := (.branch false t166242 [(2,t166243),(3,t166244),(7,t166245)])
theorem t129730_ok : checkTreeNode 11 72 11 [1,9,0,0,3,5,7,0,4,2] [] [] t129730 = true := by
  dsimp only [t129730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166242_ok,t166243_ok,t166244_ok,t166245_ok]
  decide +kernel
def t129729 : CertTree := (.branch false t166238 [(1,t166239),(2,t166240),(7,t166241)])
theorem t129729_ok : checkTreeNode 11 72 11 [1,0,0,7,3,5,9,0,4,2] [] [] t129729 = true := by
  dsimp only [t129729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166238_ok,t166239_ok,t166240_ok,t166241_ok]
  decide +kernel
def t129728 : CertTree := (.branch false t166234 [(1,t166235),(6,t166236),(7,t166237)])
theorem t129728_ok : checkTreeNode 11 72 11 [1,0,9,7,3,5,0,0,4,2] [] [] t129728 = true := by
  dsimp only [t129728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166234_ok,t166235_ok,t166236_ok,t166237_ok]
  decide +kernel
def t129727 : CertTree := (.conflictDup 5 7 7 10)
theorem t129727_ok : checkTreeNode 11 72 11 [1,0,7,0,3,5,10,9,4,2] [] [] t129727 = true := by
  decide +kernel
def t129726 : CertTree := (.conflictDup 3 5 7 9)
theorem t129726_ok : checkTreeNode 11 72 11 [1,0,7,10,3,5,0,9,4,2] [] [] t129726 = true := by
  decide +kernel
def t129725 : CertTree := (.advance 0 2 t166233)
theorem t129725_ok : checkTreeNode 11 72 11 [1,10,7,0,3,5,0,9,4,2] [] [] t129725 = true := by
  dsimp only [t129725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166233_ok]
  decide +kernel
def t129724 : CertTree := (.dual 10004 [(385,p 0x1528e614728f1883162882),(769,p 0x111ce60e728d14830e1882),(1923,p 0x39ce10840a1082)] [])
theorem t129724_ok : checkTreeNode 11 72 11 [1,0,7,0,3,5,0,9,4,2] [10] [] t129724 = true := by
  decide +kernel
def t129723 : CertTree := (.conflictDup 5 7 7 9)
theorem t129723_ok : checkTreeNode 11 72 11 [1,0,7,0,3,5,9,10,4,2] [] [] t129723 = true := by
  decide +kernel
def t129722 : CertTree := (.conflictDup 2 4 4 7)
theorem t129722_ok : checkTreeNode 11 72 11 [1,0,7,10,3,5,9,0,4,2] [] [] t129722 = true := by
  decide +kernel
def t129721 : CertTree := (.conflictDup 1 3 4 7)
theorem t129721_ok : checkTreeNode 11 72 11 [1,10,7,0,3,5,9,0,4,2] [] [] t129721 = true := by
  decide +kernel
def t129720 : CertTree := (.dual 10006 [(556,p 0x2a520e290614828f1c831a3082),(1111,p 0x521014840e1882)] [])
theorem t129720_ok : checkTreeNode 11 72 11 [1,0,7,0,3,5,9,0,4,2] [10] [] t129720 = true := by
  decide +kernel
def t129719 : CertTree := (.conflictDup 2 4 7 10)
theorem t129719_ok : checkTreeNode 11 72 11 [1,0,7,9,3,5,0,10,4,2] [] [] t129719 = true := by
  decide +kernel
def t129718 : CertTree := (.branch false t166230 [(1,t166231),(7,t166232)])
theorem t129718_ok : checkTreeNode 11 72 11 [1,0,7,9,3,5,10,0,4,2] [] [] t129718 = true := by
  dsimp only [t129718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166230_ok,t166231_ok,t166232_ok]
  decide +kernel
def t129717 : CertTree := (.conflictDup 1 3 3 6)
theorem t129717_ok : checkTreeNode 11 72 11 [1,10,7,9,3,5,0,0,4,2] [] [] t129717 = true := by
  decide +kernel
def t129716 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t129716_ok : checkTreeNode 11 72 11 [1,0,7,9,3,5,0,0,4,2] [10] [] t129716 = true := by
  decide +kernel
def t129715 : CertTree := (.branch false t166226 [(3,t166227),(6,t166228),(7,t166229)])
theorem t129715_ok : checkTreeNode 11 72 11 [1,9,7,0,3,5,0,0,4,2] [] [] t129715 = true := by
  dsimp only [t129715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166226_ok,t166227_ok,t166228_ok,t166229_ok]
  decide +kernel
def t129714 : CertTree := (.conflictDup 4 6 7 10)
theorem t129714_ok : checkTreeNode 11 72 11 [1,0,0,5,3,10,9,7,4,2] [] [] t129714 = true := by
  decide +kernel
def t129713 : CertTree := (.advance 7 9 t166225)
theorem t129713_ok : checkTreeNode 11 72 11 [1,0,10,5,3,0,9,7,4,2] [] [] t129713 = true := by
  dsimp only [t129713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166225_ok]
  decide +kernel
def t129712 : CertTree := (.conflictDup 0 2 7 9)
theorem t129712_ok : checkTreeNode 11 72 11 [1,10,0,5,3,0,9,7,4,2] [] [] t129712 = true := by
  decide +kernel
def t129711 : CertTree := (.dual 10001 [(263,p 0xa9062873106962882),(1053,p 0x88e62863105922082),(789,p 0x18c60a1082)] [])
theorem t129711_ok : checkTreeNode 11 72 11 [1,0,0,5,3,0,9,7,4,2] [10] [] t129711 = true := by
  decide +kernel
def t129710 : CertTree := (.conflictDup 3 6 6 8)
theorem t129710_ok : checkTreeNode 11 72 11 [1,0,0,5,3,9,10,7,4,2] [] [] t129710 = true := by
  decide +kernel
def t129709 : CertTree := (.dual 2 [(1,p 0x1ce70a1082),(1,p 0x39ce)] [])
theorem t129709_ok : checkTreeNode 11 72 11 [1,0,10,5,3,9,0,7,4,2] [] [] t129709 = true := by
  decide +kernel
def t129708 : CertTree := (.conflictDup 0 2 7 9)
theorem t129708_ok : checkTreeNode 11 72 11 [1,10,0,5,3,9,0,7,4,2] [] [] t129708 = true := by
  decide +kernel
def t129707 : CertTree := (.dual 8 [(1,p 0xa9073073945922082),(1,p 0x739c38a1082)] [])
theorem t129707_ok : checkTreeNode 11 72 11 [1,0,0,5,3,9,0,7,4,2] [10] [] t129707 = true := by
  decide +kernel
def t129706 : CertTree := (.conflictDup 2 5 6 8)
theorem t129706_ok : checkTreeNode 11 72 11 [1,0,9,5,3,0,10,7,4,2] [] [] t129706 = true := by
  decide +kernel
def t129705 : CertTree := (.conflictDup 4 6 7 10)
theorem t129705_ok : checkTreeNode 11 72 11 [1,0,9,5,3,10,0,7,4,2] [] [] t129705 = true := by
  decide +kernel
def t129704 : CertTree := (.conflictDup 0 2 7 9)
theorem t129704_ok : checkTreeNode 11 72 11 [1,10,9,5,3,0,0,7,4,2] [] [] t129704 = true := by
  decide +kernel
def t129703 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t129703_ok : checkTreeNode 11 72 11 [1,0,9,5,3,0,0,7,4,2] [10] [] t129703 = true := by
  decide +kernel
def t129702 : CertTree := (.conflictDup 4 6 7 9)
theorem t129702_ok : checkTreeNode 11 72 11 [1,0,0,5,3,10,7,9,4,2] [] [] t129702 = true := by
  decide +kernel
def t129701 : CertTree := (.conflictDup 2 4 7 10)
theorem t129701_ok : checkTreeNode 11 72 11 [1,0,10,5,3,0,7,9,4,2] [] [] t129701 = true := by
  decide +kernel
def t129700 : CertTree := (.advance 0 2 t166224)
theorem t129700_ok : checkTreeNode 11 72 11 [1,10,0,5,3,0,7,9,4,2] [] [] t129700 = true := by
  dsimp only [t129700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166224_ok]
  decide +kernel
def t129699 : CertTree := (.dual 8 [(1,p 0x88e62863105922082),(1,p 0x34631438a1082)] [])
theorem t129699_ok : checkTreeNode 11 72 11 [1,0,0,5,3,0,7,9,4,2] [10] [] t129699 = true := by
  decide +kernel
def t129698 : CertTree := (.conflictDup 5 7 7 10)
theorem t129698_ok : checkTreeNode 11 72 11 [1,0,0,5,3,9,7,10,4,2] [] [] t129698 = true := by
  decide +kernel
def t129697 : CertTree := (.branch false t166221 [(1,t166222),(7,t166223)])
theorem t129697_ok : checkTreeNode 11 72 11 [1,0,10,5,3,9,7,0,4,2] [] [] t129697 = true := by
  dsimp only [t129697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166221_ok,t166222_ok,t166223_ok]
  decide +kernel
def t129696 : CertTree := (.advance 0 2 t166220)
theorem t129696_ok : checkTreeNode 11 72 11 [1,10,0,5,3,9,7,0,4,2] [] [] t129696 = true := by
  dsimp only [t129696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166220_ok]
  decide +kernel
def t129695 : CertTree := (.dual 8 [(1,p 0xa9483884185922082),(1,p 0x842038a1082)] [])
theorem t129695_ok : checkTreeNode 11 72 11 [1,0,0,5,3,9,7,0,4,2] [10] [] t129695 = true := by
  decide +kernel
def t129694 : CertTree := (.conflictDup 2 4 7 9)
theorem t129694_ok : checkTreeNode 11 72 11 [1,0,9,5,3,0,7,10,4,2] [] [] t129694 = true := by
  decide +kernel
def t129693 : CertTree := (.conflictDup 2 5 5 7)
theorem t129693_ok : checkTreeNode 11 72 11 [1,0,9,5,3,10,7,0,4,2] [] [] t129693 = true := by
  decide +kernel
def t129692 : CertTree := (.advance 0 2 t166219)
theorem t129692_ok : checkTreeNode 11 72 11 [1,10,9,5,3,0,7,0,4,2] [] [] t129692 = true := by
  dsimp only [t129692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166219_ok]
  decide +kernel
def t129691 : CertTree := (.dual 5000 [(156,p 0x2a520e548314398818c3162882),(469,p 0x2a520e3c7314398818c3162882)] [])
theorem t129691_ok : checkTreeNode 11 72 11 [1,0,9,5,3,0,7,0,4,2] [10] [] t129691 = true := by
  decide +kernel
def t129690 : CertTree := (.branch false t166215 [(2,t166216),(5,t166217),(7,t166218)])
theorem t129690_ok : checkTreeNode 11 72 11 [1,9,0,5,3,0,7,0,4,2] [] [] t129690 = true := by
  dsimp only [t129690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166215_ok,t166216_ok,t166217_ok,t166218_ok]
  decide +kernel
def t129689 : CertTree := (.branch false t166211 [(1,t166212),(2,t166213),(7,t166214)])
theorem t129689_ok : checkTreeNode 11 72 11 [1,0,0,5,3,7,9,0,4,2] [] [] t129689 = true := by
  dsimp only [t129689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166211_ok,t166212_ok,t166213_ok,t166214_ok]
  decide +kernel
def t129688 : CertTree := (.branch false t166207 [(1,t166208),(6,t166209),(7,t166210)])
theorem t129688_ok : checkTreeNode 11 72 11 [1,0,9,5,3,7,0,0,4,2] [] [] t129688 = true := by
  dsimp only [t129688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166207_ok,t166208_ok,t166209_ok,t166210_ok]
  decide +kernel
def t129687 : CertTree := (.branch false t166204 [(1,t166205),(5,t166206)])
theorem t129687_ok : checkTreeNode 11 72 11 [1,0,7,5,3,0,9,10,4,2] [] [] t129687 = true := by
  dsimp only [t129687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166204_ok,t166205_ok,t166206_ok]
  decide +kernel
def t129686 : CertTree := (.branch false t166201 [(1,t166202),(7,t166203)])
theorem t129686_ok : checkTreeNode 11 72 11 [1,0,7,5,3,10,9,0,4,2] [] [] t129686 = true := by
  dsimp only [t129686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166201_ok,t166202_ok,t166203_ok]
  decide +kernel
def t129685 : CertTree := (.advance 0 2 t166200)
theorem t129685_ok : checkTreeNode 11 72 11 [1,10,7,5,3,0,9,0,4,2] [] [] t129685 = true := by
  dsimp only [t129685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166200_ok]
  decide +kernel
def t129684 : CertTree := (.dual 8 [(1,p 0x15290722398a18c4122082),(1,p 0x10840d18c50a1082)] [])
theorem t129684_ok : checkTreeNode 11 72 11 [1,0,7,5,3,0,9,0,4,2] [10] [] t129684 = true := by
  decide +kernel
def t90152 : CertTree := (.dual 8 [(1,p 0x1e58e1882),(1,p 0x1638e1882)] [])
theorem t90152_ok : checkTreeNode 11 72 10 [1,0,0,0,3,5,9,7,4,2] [] [] t90152 = true := by
  decide +kernel
def t90151 : CertTree := (.branch false t129739 [(1,t129740),(2,t129741),(6,t129742)])
theorem t90151_ok : checkTreeNode 11 72 10 [1,0,0,9,3,5,0,7,4,2] [] [] t90151 = true := by
  dsimp only [t90151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129739_ok,t129740_ok,t129741_ok,t129742_ok]
  decide +kernel
def t90150 : CertTree := (.branch false t129735 [(1,t129736),(3,t129737),(6,t129738)])
theorem t90150_ok : checkTreeNode 11 72 10 [1,0,9,0,3,5,0,7,4,2] [] [] t90150 = true := by
  dsimp only [t90150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129735_ok,t129736_ok,t129737_ok,t129738_ok]
  decide +kernel
def t90149 : CertTree := (.dual 1 [(1,p 0x1ce71218c6)] [])
theorem t90149_ok : checkTreeNode 11 72 10 [1,9,0,0,3,5,0,7,4,2] [] [] t90149 = true := by
  decide +kernel
def t90148 : CertTree := (.dual 2 [(1,p 0x1ce71638a1082)] [])
theorem t90148_ok : checkTreeNode 11 72 10 [1,0,0,0,3,5,0,7,4,2] [9] [] t90148 = true := by
  decide +kernel
def t90147 : CertTree := (.conflictDup 4 7 7 10)
theorem t90147_ok : checkTreeNode 11 72 10 [1,0,0,0,3,5,7,9,4,2] [] [] t90147 = true := by
  decide +kernel
def t90146 : CertTree := (.conflictDup 3 5 5 7)
theorem t90146_ok : checkTreeNode 11 72 10 [1,0,0,9,3,5,7,0,4,2] [] [] t90146 = true := by
  decide +kernel
def t90145 : CertTree := (.branch false t129731 [(1,t129732),(3,t129733),(7,t129734)])
theorem t90145_ok : checkTreeNode 11 72 10 [1,0,9,0,3,5,7,0,4,2] [] [] t90145 = true := by
  dsimp only [t90145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129731_ok,t129732_ok,t129733_ok,t129734_ok]
  decide +kernel
def t90144 : CertTree := (.advance 0 2 t129730)
theorem t90144_ok : checkTreeNode 11 72 10 [1,9,0,0,3,5,7,0,4,2] [] [] t90144 = true := by
  dsimp only [t90144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129730_ok]
  decide +kernel
def t90143 : CertTree := (.dual 10005 [(556,p 0x54a41c520c29051e69a3082),(555,p 0x29081a38e1882),(556,p 0x29081638e1882)] [])
theorem t90143_ok : checkTreeNode 11 72 10 [1,0,0,0,3,5,7,0,4,2] [9] [] t90143 = true := by
  decide +kernel
def t90142 : CertTree := (.conflictDup 3 6 7 10)
theorem t90142_ok : checkTreeNode 11 72 10 [1,0,0,7,3,5,0,9,4,2] [] [] t90142 = true := by
  decide +kernel
def t90141 : CertTree := (.advance 3 5 t129729)
theorem t90141_ok : checkTreeNode 11 72 10 [1,0,0,7,3,5,9,0,4,2] [] [] t90141 = true := by
  dsimp only [t90141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129729_ok]
  decide +kernel
def t90140 : CertTree := (.advance 3 5 t129728)
theorem t90140_ok : checkTreeNode 11 72 10 [1,0,9,7,3,5,0,0,4,2] [] [] t90140 = true := by
  dsimp only [t90140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129728_ok]
  decide +kernel
def t90139 : CertTree := (.conflictDup 0 2 3 5)
theorem t90139_ok : checkTreeNode 11 72 10 [1,9,0,7,3,5,0,0,4,2] [] [] t90139 = true := by
  decide +kernel
def t90138 : CertTree := (.dual 10005 [(556,p 0x55528e614728739069a3082),(555,p 0x2a78e730739438e1882),(556,p 0x153c739838e1882)] [])
theorem t90138_ok : checkTreeNode 11 72 10 [1,0,0,7,3,5,0,0,4,2] [9] [] t90138 = true := by
  decide +kernel
def t90137 : CertTree := (.branch false t129724 [(1,t129725),(3,t129726),(6,t129727)])
theorem t90137_ok : checkTreeNode 11 72 10 [1,0,7,0,3,5,0,9,4,2] [] [] t90137 = true := by
  dsimp only [t90137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129724_ok,t129725_ok,t129726_ok,t129727_ok]
  decide +kernel
def t90136 : CertTree := (.branch false t129720 [(1,t129721),(3,t129722),(7,t129723)])
theorem t90136_ok : checkTreeNode 11 72 10 [1,0,7,0,3,5,9,0,4,2] [] [] t90136 = true := by
  dsimp only [t90136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129720_ok,t129721_ok,t129722_ok,t129723_ok]
  decide +kernel
def t90135 : CertTree := (.branch false t129716 [(1,t129717),(6,t129718),(7,t129719)])
theorem t90135_ok : checkTreeNode 11 72 10 [1,0,7,9,3,5,0,0,4,2] [] [] t90135 = true := by
  dsimp only [t90135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129716_ok,t129717_ok,t129718_ok,t129719_ok]
  decide +kernel
def t90134 : CertTree := (.advance 0 2 t129715)
theorem t90134_ok : checkTreeNode 11 72 10 [1,9,7,0,3,5,0,0,4,2] [] [] t90134 = true := by
  dsimp only [t90134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129715_ok]
  decide +kernel
def t90133 : CertTree := (.dual 4 [(1,p 0x5511ce60e728d10830e1882)] [])
theorem t90133_ok : checkTreeNode 11 72 10 [1,0,7,0,3,5,0,0,4,2] [9] [] t90133 = true := by
  decide +kernel
def t90132 : CertTree := (.branch false t129711 [(1,t129712),(2,t129713),(5,t129714)])
theorem t90132_ok : checkTreeNode 11 72 10 [1,0,0,5,3,0,9,7,4,2] [] [] t90132 = true := by
  dsimp only [t90132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129711_ok,t129712_ok,t129713_ok,t129714_ok]
  decide +kernel
def t90131 : CertTree := (.branch false t129707 [(1,t129708),(2,t129709),(6,t129710)])
theorem t90131_ok : checkTreeNode 11 72 10 [1,0,0,5,3,9,0,7,4,2] [] [] t90131 = true := by
  dsimp only [t90131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129707_ok,t129708_ok,t129709_ok,t129710_ok]
  decide +kernel
def t90130 : CertTree := (.branch false t129703 [(1,t129704),(5,t129705),(6,t129706)])
theorem t90130_ok : checkTreeNode 11 72 10 [1,0,9,5,3,0,0,7,4,2] [] [] t90130 = true := by
  dsimp only [t90130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129703_ok,t129704_ok,t129705_ok,t129706_ok]
  decide +kernel
def t90129 : CertTree := (.dual 1 [(1,p 0x3c631818c6)] [])
theorem t90129_ok : checkTreeNode 11 72 10 [1,9,0,5,3,0,0,7,4,2] [] [] t90129 = true := by
  decide +kernel
def t90128 : CertTree := (.dual 8 [(1,p 0x2a88e62863105922082),(1,p 0xf34631438a1082)] [])
theorem t90128_ok : checkTreeNode 11 72 10 [1,0,0,5,3,0,0,7,4,2] [9] [] t90128 = true := by
  decide +kernel
def t90127 : CertTree := (.branch false t129699 [(1,t129700),(2,t129701),(5,t129702)])
theorem t90127_ok : checkTreeNode 11 72 10 [1,0,0,5,3,0,7,9,4,2] [] [] t90127 = true := by
  dsimp only [t90127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129699_ok,t129700_ok,t129701_ok,t129702_ok]
  decide +kernel
def t90126 : CertTree := (.branch false t129695 [(1,t129696),(2,t129697),(7,t129698)])
theorem t90126_ok : checkTreeNode 11 72 10 [1,0,0,5,3,9,7,0,4,2] [] [] t90126 = true := by
  dsimp only [t90126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129695_ok,t129696_ok,t129697_ok,t129698_ok]
  decide +kernel
def t90125 : CertTree := (.branch false t129691 [(1,t129692),(5,t129693),(7,t129694)])
theorem t90125_ok : checkTreeNode 11 72 10 [1,0,9,5,3,0,7,0,4,2] [] [] t90125 = true := by
  dsimp only [t90125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129691_ok,t129692_ok,t129693_ok,t129694_ok]
  decide +kernel
def t90124 : CertTree := (.advance 0 2 t129690)
theorem t90124_ok : checkTreeNode 11 72 10 [1,9,0,5,3,0,7,0,4,2] [] [] t90124 = true := by
  dsimp only [t90124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129690_ok]
  decide +kernel
def t90123 : CertTree := (.dual 10002 [(833,p 0x54a41c78e62873105922082),(834,p 0x54a41c78e628631058e1882),(833,p 0x18c60a1082)] [])
theorem t90123_ok : checkTreeNode 11 72 10 [1,0,0,5,3,0,7,0,4,2] [9] [] t90123 = true := by
  decide +kernel
def t90122 : CertTree := (.conflictDup 3 6 7 10)
theorem t90122_ok : checkTreeNode 11 72 10 [1,0,0,5,3,7,0,9,4,2] [] [] t90122 = true := by
  decide +kernel
def t90121 : CertTree := (.advance 4 6 t129689)
theorem t90121_ok : checkTreeNode 11 72 10 [1,0,0,5,3,7,9,0,4,2] [] [] t90121 = true := by
  dsimp only [t90121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129689_ok]
  decide +kernel
def t90120 : CertTree := (.advance 4 6 t129688)
theorem t90120_ok : checkTreeNode 11 72 10 [1,0,9,5,3,7,0,0,4,2] [] [] t90120 = true := by
  dsimp only [t90120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129688_ok]
  decide +kernel
def t90119 : CertTree := (.conflictDup 0 2 4 6)
theorem t90119_ok : checkTreeNode 11 72 10 [1,9,0,5,3,7,0,0,4,2] [] [] t90119 = true := by
  decide +kernel
def t90118 : CertTree := (.dual 16 [(1,p 0x55520e60e72873906962882),(3,p 0x54739c48a1082),(1,p 0x1ce70a1082)] [])
theorem t90118_ok : checkTreeNode 11 72 10 [1,0,0,5,3,7,0,0,4,2] [9] [] t90118 = true := by
  decide +kernel
def t90117 : CertTree := (.conflictDup 2 5 7 10)
theorem t90117_ok : checkTreeNode 11 72 10 [1,0,7,5,3,0,0,9,4,2] [] [] t90117 = true := by
  decide +kernel
def t90116 : CertTree := (.branch false t129684 [(1,t129685),(5,t129686),(7,t129687)])
theorem t90116_ok : checkTreeNode 11 72 10 [1,0,7,5,3,0,9,0,4,2] [] [] t90116 = true := by
  dsimp only [t90116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129684_ok,t129685_ok,t129686_ok,t129687_ok]
  decide +kernel
def t90115 : CertTree := (.conflictDup 2 4 4 6)
theorem t90115_ok : checkTreeNode 11 72 10 [1,0,7,5,3,9,0,0,4,2] [] [] t90115 = true := by
  decide +kernel
def t90114 : CertTree := (.dual 4 [(1,p 0x5513c63143188),(1,p 0x39ce)] [])
theorem t90114_ok : checkTreeNode 11 72 10 [1,9,7,5,3,0,0,0,4,2] [] [] t90114 = true := by
  decide +kernel
def t90113 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t90113_ok : checkTreeNode 11 72 10 [1,0,7,5,3,0,0,0,4,2] [9] [] t90113 = true := by
  decide +kernel
def t54298 : CertTree := (.branch false t90148 [(1,t90149),(2,t90150),(3,t90151),(6,t90152)])
theorem t54298_ok : checkTreeNode 11 72 9 [1,0,0,0,3,5,0,7,4,2] [] [] t54298 = true := by
  dsimp only [t54298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90148_ok,t90149_ok,t90150_ok,t90151_ok,t90152_ok]
  decide +kernel
def t54297 : CertTree := (.branch false t90143 [(1,t90144),(2,t90145),(3,t90146),(7,t90147)])
theorem t54297_ok : checkTreeNode 11 72 9 [1,0,0,0,3,5,7,0,4,2] [] [] t54297 = true := by
  dsimp only [t54297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90143_ok,t90144_ok,t90145_ok,t90146_ok,t90147_ok]
  decide +kernel
def t54296 : CertTree := (.branch false t90138 [(1,t90139),(2,t90140),(6,t90141),(7,t90142)])
theorem t54296_ok : checkTreeNode 11 72 9 [1,0,0,7,3,5,0,0,4,2] [] [] t54296 = true := by
  dsimp only [t54296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90138_ok,t90139_ok,t90140_ok,t90141_ok,t90142_ok]
  decide +kernel
def t54295 : CertTree := (.branch false t90133 [(1,t90134),(3,t90135),(6,t90136),(7,t90137)])
theorem t54295_ok : checkTreeNode 11 72 9 [1,0,7,0,3,5,0,0,4,2] [] [] t54295 = true := by
  dsimp only [t54295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90133_ok,t90134_ok,t90135_ok,t90136_ok,t90137_ok]
  decide +kernel
def t54294 : CertTree := (.branch false t90128 [(1,t90129),(2,t90130),(5,t90131),(6,t90132)])
theorem t54294_ok : checkTreeNode 11 72 9 [1,0,0,5,3,0,0,7,4,2] [] [] t54294 = true := by
  dsimp only [t54294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90128_ok,t90129_ok,t90130_ok,t90131_ok,t90132_ok]
  decide +kernel
def t54293 : CertTree := (.branch false t90123 [(1,t90124),(2,t90125),(5,t90126),(7,t90127)])
theorem t54293_ok : checkTreeNode 11 72 9 [1,0,0,5,3,0,7,0,4,2] [] [] t54293 = true := by
  dsimp only [t54293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90123_ok,t90124_ok,t90125_ok,t90126_ok,t90127_ok]
  decide +kernel
def t54292 : CertTree := (.branch false t90118 [(1,t90119),(2,t90120),(6,t90121),(7,t90122)])
theorem t54292_ok : checkTreeNode 11 72 9 [1,0,0,5,3,7,0,0,4,2] [] [] t54292 = true := by
  dsimp only [t54292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90118_ok,t90119_ok,t90120_ok,t90121_ok,t90122_ok]
  decide +kernel
def t54291 : CertTree := (.branch false t90113 [(1,t90114),(5,t90115),(6,t90116),(7,t90117)])
theorem t54291_ok : checkTreeNode 11 72 9 [1,0,7,5,3,0,0,0,4,2] [] [] t54291 = true := by
  dsimp only [t54291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90113_ok,t90114_ok,t90115_ok,t90116_ok,t90117_ok]
  decide +kernel
def t27924 : CertTree := (.advance 4 6 t54298)
theorem t27924_ok : checkTreeNode 11 72 8 [1,0,0,0,3,5,0,7,4,2] [] [] t27924 = true := by
  dsimp only [t27924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54298_ok]
  decide +kernel
def t27923 : CertTree := (.advance 4 6 t54297)
theorem t27923_ok : checkTreeNode 11 72 8 [1,0,0,0,3,5,7,0,4,2] [] [] t27923 = true := by
  dsimp only [t27923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54297_ok]
  decide +kernel
def t27922 : CertTree := (.advance 4 6 t54296)
theorem t27922_ok : checkTreeNode 11 72 8 [1,0,0,7,3,5,0,0,4,2] [] [] t27922 = true := by
  dsimp only [t27922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54296_ok]
  decide +kernel
def t27921 : CertTree := (.advance 4 6 t54295)
theorem t27921_ok : checkTreeNode 11 72 8 [1,0,7,0,3,5,0,0,4,2] [] [] t27921 = true := by
  dsimp only [t27921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54295_ok]
  decide +kernel
def t27920 : CertTree := (.conflictDup 0 2 4 6)
theorem t27920_ok : checkTreeNode 11 72 8 [1,7,0,0,3,5,0,0,4,2] [] [] t27920 = true := by
  decide +kernel
def t27919 : CertTree := (.dual 10000 [(769,p 0xaa639cc1ce51a58e1882),(385,p 0xaa639cc1ce51a48e1882),(769,p 0xa9e39cc1ce51a48e1882),(385,p 0xa9e39cc1ce51638e1882),(384,p 0x4cf1ce61638a1082)] [])
theorem t27919_ok : checkTreeNode 11 72 8 [1,0,0,0,3,5,0,0,4,2] [7] [] t27919 = true := by
  decide +kernel
def t27918 : CertTree := (.advance 3 5 t54294)
theorem t27918_ok : checkTreeNode 11 72 8 [1,0,0,5,3,0,0,7,4,2] [] [] t27918 = true := by
  dsimp only [t27918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54294_ok]
  decide +kernel
def t27917 : CertTree := (.advance 3 5 t54293)
theorem t27917_ok : checkTreeNode 11 72 8 [1,0,0,5,3,0,7,0,4,2] [] [] t27917 = true := by
  dsimp only [t27917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54293_ok]
  decide +kernel
def t27916 : CertTree := (.advance 3 5 t54292)
theorem t27916_ok : checkTreeNode 11 72 8 [1,0,0,5,3,7,0,0,4,2] [] [] t27916 = true := by
  dsimp only [t27916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54292_ok]
  decide +kernel
def t27915 : CertTree := (.advance 3 5 t54291)
theorem t27915_ok : checkTreeNode 11 72 8 [1,0,7,5,3,0,0,0,4,2] [] [] t27915 = true := by
  dsimp only [t27915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54291_ok]
  decide +kernel
def t27914 : CertTree := (.conflictDup 0 2 3 5)
theorem t27914_ok : checkTreeNode 11 72 8 [1,7,0,5,3,0,0,0,4,2] [] [] t27914 = true := by
  decide +kernel
def t27913 : CertTree := (.dual 8 [(1,p 0xaaa88e62863105922082),(1,p 0x44f34631438a1082)] [])
theorem t27913_ok : checkTreeNode 11 72 8 [1,0,0,5,3,0,0,0,4,2] [7] [] t27913 = true := by
  decide +kernel
def t11574 : CertTree := (.branch false t27919 [(1,t27920),(2,t27921),(3,t27922),(6,t27923),(7,t27924)])
theorem t11574_ok : checkTreeNode 11 72 7 [1,0,0,0,3,5,0,0,4,2] [] [] t11574 = true := by
  dsimp only [t11574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27919_ok,t27920_ok,t27921_ok,t27922_ok,t27923_ok,t27924_ok]
  decide +kernel
def t11573 : CertTree := (.branch false t27913 [(1,t27914),(2,t27915),(5,t27916),(6,t27917),(7,t27918)])
theorem t11573_ok : checkTreeNode 11 72 7 [1,0,0,5,3,0,0,0,4,2] [] [] t11573 = true := by
  dsimp only [t11573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27913_ok,t27914_ok,t27915_ok,t27916_ok,t27917_ok,t27918_ok]
  decide +kernel
def t3664 : CertTree := (.advance 8 10 t11574)
theorem t3664_ok : checkTreeNode 11 72 6 [1,0,0,0,3,5,0,0,4,2] [] [] t3664 = true := by
  dsimp only [t3664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11574_ok]
  decide +kernel
def t3663 : CertTree := (.advance 8 10 t11573)
theorem t3663_ok : checkTreeNode 11 72 6 [1,0,0,5,3,0,0,0,4,2] [] [] t3663 = true := by
  dsimp only [t3663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11573_ok]
  decide +kernel
end Pure11L72
