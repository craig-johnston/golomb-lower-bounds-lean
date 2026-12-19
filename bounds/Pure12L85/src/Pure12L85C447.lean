import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210202 : CertTree := (.conflictDup 0 4 7 10)
theorem t210202_ok : checkTreeNode 12 85 17 [1,2,16,9,5,7,8,11,13,4,6] [] [] t210202 = true := by
  decide +kernel
def t210201 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210201_ok : checkTreeNode 12 85 17 [1,2,0,9,5,7,8,11,13,4,6] [16] [] t210201 = true := by
  decide +kernel
def t208162 : CertTree := (.branch false t210201 [(2,t210202)])
theorem t208162_ok : checkTreeNode 12 85 16 [1,2,0,9,5,7,8,11,13,4,6] [] [] t208162 = true := by
  dsimp only [t208162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210201_ok,t210202_ok]
  decide +kernel
def t201680 : CertTree := (.conflictDup 5 7 7 10)
theorem t201680_ok : checkTreeNode 12 85 15 [1,2,0,11,5,7,14,8,9,4,6] [] [] t201680 = true := by
  decide +kernel
def t201679 : CertTree := (.conflictDup 1 4 7 11)
theorem t201679_ok : checkTreeNode 12 85 15 [1,2,14,11,5,7,0,8,9,4,6] [] [] t201679 = true := by
  decide +kernel
def t201678 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t201678_ok : checkTreeNode 12 85 15 [1,2,0,11,5,7,0,8,9,4,6] [14] [] t201678 = true := by
  decide +kernel
def t201677 : CertTree := (.advance 5 7 t208162)
theorem t201677_ok : checkTreeNode 12 85 15 [1,2,0,9,5,7,8,11,13,4,6] [] [] t201677 = true := by
  dsimp only [t201677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208162_ok]
  decide +kernel
def t201676 : CertTree := (.conflictDup 3 7 7 10)
theorem t201676_ok : checkTreeNode 12 85 15 [1,2,0,7,5,8,9,14,11,4,6] [] [] t201676 = true := by
  decide +kernel
def t201675 : CertTree := (.conflictDup 2 4 8 11)
theorem t201675_ok : checkTreeNode 12 85 15 [1,2,14,7,5,8,9,0,11,4,6] [] [] t201675 = true := by
  decide +kernel
def t201674 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t201674_ok : checkTreeNode 12 85 15 [1,2,0,7,5,8,9,0,11,4,6] [14] [] t201674 = true := by
  decide +kernel
def t186768 : CertTree := (.conflictDup 3 6 6 9)
theorem t186768_ok : checkTreeNode 12 85 14 [1,2,0,9,5,13,8,12,7,4,6] [] [] t186768 = true := by
  decide +kernel
def t186767 : CertTree := (.conflictDup 1 5 7 11)
theorem t186767_ok : checkTreeNode 12 85 14 [1,2,13,9,5,0,8,12,7,4,6] [] [] t186767 = true := by
  decide +kernel
def t186766 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t186766_ok : checkTreeNode 12 85 14 [1,2,0,9,5,0,8,12,7,4,6] [13] [] t186766 = true := by
  decide +kernel
def t186765 : CertTree := (.branch false t201678 [(2,t201679),(6,t201680)])
theorem t186765_ok : checkTreeNode 12 85 14 [1,2,0,11,5,7,0,8,9,4,6] [] [] t186765 = true := by
  dsimp only [t186765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201678_ok,t201679_ok,t201680_ok]
  decide +kernel
def t186764 : CertTree := (.conflictDup 4 7 8 11)
theorem t186764_ok : checkTreeNode 12 85 14 [1,2,0,9,5,7,11,8,13,4,6] [] [] t186764 = true := by
  decide +kernel
def t186763 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t186763_ok : checkTreeNode 12 85 14 [1,2,13,9,5,7,11,8,0,4,6] [] [] t186763 = true := by
  decide +kernel
def t186762 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t186762_ok : checkTreeNode 12 85 14 [1,2,0,9,5,7,11,8,0,4,6] [13] [] t186762 = true := by
  decide +kernel
def t186761 : CertTree := (.conflictDup 3 6 8 11)
theorem t186761_ok : checkTreeNode 12 85 14 [1,2,0,11,5,7,8,9,13,4,6] [] [] t186761 = true := by
  decide +kernel
def t186760 : CertTree := (.conflictDup 2 4 5 8)
theorem t186760_ok : checkTreeNode 12 85 14 [1,2,13,11,5,7,8,9,0,4,6] [] [] t186760 = true := by
  decide +kernel
def t186759 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t186759_ok : checkTreeNode 12 85 14 [1,2,0,11,5,7,8,9,0,4,6] [13] [] t186759 = true := by
  decide +kernel
def t186758 : CertTree := (.advance 3 5 t201677)
theorem t186758_ok : checkTreeNode 12 85 14 [1,2,0,9,5,7,8,11,13,4,6] [] [] t186758 = true := by
  dsimp only [t186758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201677_ok]
  decide +kernel
def t186757 : CertTree := (.conflictDup 1 3 5 7)
theorem t186757_ok : checkTreeNode 12 85 14 [1,2,13,9,5,7,8,11,0,4,6] [] [] t186757 = true := by
  decide +kernel
def t186756 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t186756_ok : checkTreeNode 12 85 14 [1,2,0,9,5,7,8,11,0,4,6] [13] [] t186756 = true := by
  decide +kernel
def t186755 : CertTree := (.branch false t201674 [(2,t201675),(7,t201676)])
theorem t186755_ok : checkTreeNode 12 85 14 [1,2,0,7,5,8,9,0,11,4,6] [] [] t186755 = true := by
  dsimp only [t186755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201674_ok,t201675_ok,t201676_ok]
  decide +kernel
def t158013 : CertTree := (.branch false t186766 [(2,t186767),(5,t186768)])
theorem t158013_ok : checkTreeNode 12 85 13 [1,2,0,9,5,0,8,12,7,4,6] [] [] t158013 = true := by
  dsimp only [t158013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186766_ok,t186767_ok,t186768_ok]
  decide +kernel
def t158012 : CertTree := (.conflictDup 4 6 8 11)
theorem t158012_ok : checkTreeNode 12 85 13 [1,2,0,9,5,12,8,0,7,4,6] [] [] t158012 = true := by
  decide +kernel
def t158011 : CertTree := (.conflictDup 1 3 3 5)
theorem t158011_ok : checkTreeNode 12 85 13 [1,2,12,9,5,0,8,0,7,4,6] [] [] t158011 = true := by
  decide +kernel
def t158010 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t158010_ok : checkTreeNode 12 85 13 [1,2,0,9,5,0,8,0,7,4,6] [12] [] t158010 = true := by
  decide +kernel
def t158009 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t158009_ok : checkTreeNode 12 85 13 [1,2,0,8,5,0,9,12,7,4,6] [] [] t158009 = true := by
  decide +kernel
def t158008 : CertTree := (.conflictDup 4 6 8 11)
theorem t158008_ok : checkTreeNode 12 85 13 [1,2,0,8,5,12,9,0,7,4,6] [] [] t158008 = true := by
  decide +kernel
def t158007 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t158007_ok : checkTreeNode 12 85 13 [1,2,12,8,5,0,9,0,7,4,6] [] [] t158007 = true := by
  decide +kernel
def t158006 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t158006_ok : checkTreeNode 12 85 13 [1,2,0,8,5,0,9,0,7,4,6] [12] [] t158006 = true := by
  decide +kernel
def t158005 : CertTree := (.conflictDup 4 7 8 11)
theorem t158005_ok : checkTreeNode 12 85 13 [1,2,0,11,5,9,8,7,12,4,6] [] [] t158005 = true := by
  decide +kernel
def t158004 : CertTree := (.conflictDup 0 3 6 8)
theorem t158004_ok : checkTreeNode 12 85 13 [1,2,12,11,5,9,8,7,0,4,6] [] [] t158004 = true := by
  decide +kernel
def t158003 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158003_ok : checkTreeNode 12 85 13 [1,2,0,11,5,9,8,7,0,4,6] [12] [] t158003 = true := by
  decide +kernel
def t158002 : CertTree := (.conflictDup 3 6 8 11)
theorem t158002_ok : checkTreeNode 12 85 13 [1,2,0,9,5,8,11,7,12,4,6] [] [] t158002 = true := by
  decide +kernel
def t158001 : CertTree := (.conflictDup 2 5 5 8)
theorem t158001_ok : checkTreeNode 12 85 13 [1,2,12,9,5,8,11,7,0,4,6] [] [] t158001 = true := by
  decide +kernel
def t158000 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158000_ok : checkTreeNode 12 85 13 [1,2,0,9,5,8,11,7,0,4,6] [12] [] t158000 = true := by
  decide +kernel
def t157999 : CertTree := (.conflictDup 3 6 8 11)
theorem t157999_ok : checkTreeNode 12 85 13 [1,2,0,8,5,9,11,7,12,4,6] [] [] t157999 = true := by
  decide +kernel
def t157998 : CertTree := (.conflictDup 1 5 5 8)
theorem t157998_ok : checkTreeNode 12 85 13 [1,2,12,8,5,9,11,7,0,4,6] [] [] t157998 = true := by
  decide +kernel
def t157997 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t157997_ok : checkTreeNode 12 85 13 [1,2,0,8,5,9,11,7,0,4,6] [12] [] t157997 = true := by
  decide +kernel
def t157996 : CertTree := (.conflictDup 3 6 8 11)
theorem t157996_ok : checkTreeNode 12 85 13 [1,2,0,9,5,8,7,11,12,4,6] [] [] t157996 = true := by
  decide +kernel
def t157995 : CertTree := (.conflictDup 2 5 5 8)
theorem t157995_ok : checkTreeNode 12 85 13 [1,2,12,9,5,8,7,11,0,4,6] [] [] t157995 = true := by
  decide +kernel
def t157994 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t157994_ok : checkTreeNode 12 85 13 [1,2,0,9,5,8,7,11,0,4,6] [12] [] t157994 = true := by
  decide +kernel
def t157993 : CertTree := (.conflictDup 3 6 8 11)
theorem t157993_ok : checkTreeNode 12 85 13 [1,2,0,8,5,9,7,11,12,4,6] [] [] t157993 = true := by
  decide +kernel
def t157992 : CertTree := (.conflictDup 1 5 5 8)
theorem t157992_ok : checkTreeNode 12 85 13 [1,2,12,8,5,9,7,11,0,4,6] [] [] t157992 = true := by
  decide +kernel
def t157991 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t157991_ok : checkTreeNode 12 85 13 [1,2,0,8,5,9,7,11,0,4,6] [12] [] t157991 = true := by
  decide +kernel
def t157990 : CertTree := (.advance 8 10 t186765)
theorem t157990_ok : checkTreeNode 12 85 13 [1,2,0,11,5,7,0,8,9,4,6] [] [] t157990 = true := by
  dsimp only [t157990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186765_ok]
  decide +kernel
def t157989 : CertTree := (.branch false t186762 [(2,t186763),(8,t186764)])
theorem t157989_ok : checkTreeNode 12 85 13 [1,2,0,9,5,7,11,8,0,4,6] [] [] t157989 = true := by
  dsimp only [t157989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186762_ok,t186763_ok,t186764_ok]
  decide +kernel
def t157988 : CertTree := (.branch false t186759 [(2,t186760),(8,t186761)])
theorem t157988_ok : checkTreeNode 12 85 13 [1,2,0,11,5,7,8,9,0,4,6] [] [] t157988 = true := by
  dsimp only [t157988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186759_ok,t186760_ok,t186761_ok]
  decide +kernel
def t157987 : CertTree := (.branch false t186756 [(2,t186757),(8,t186758)])
theorem t157987_ok : checkTreeNode 12 85 13 [1,2,0,9,5,7,8,11,0,4,6] [] [] t157987 = true := by
  dsimp only [t157987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186756_ok,t186757_ok,t186758_ok]
  decide +kernel
def t157986 : CertTree := (.advance 4 6 t186755)
theorem t157986_ok : checkTreeNode 12 85 13 [1,2,0,7,5,8,9,0,11,4,6] [] [] t157986 = true := by
  dsimp only [t157986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186755_ok]
  decide +kernel
def t118271 : CertTree := (.branch false t158010 [(2,t158011),(5,t158012),(7,t158013)])
theorem t118271_ok : checkTreeNode 12 85 12 [1,2,0,9,5,0,8,0,7,4,6] [] [] t118271 = true := by
  dsimp only [t118271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158010_ok,t158011_ok,t158012_ok,t158013_ok]
  decide +kernel
def t118270 : CertTree := (.branch false t158006 [(2,t158007),(5,t158008),(7,t158009)])
theorem t118270_ok : checkTreeNode 12 85 12 [1,2,0,8,5,0,9,0,7,4,6] [] [] t118270 = true := by
  dsimp only [t118270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158006_ok,t158007_ok,t158008_ok,t158009_ok]
  decide +kernel
def t118269 : CertTree := (.conflictDup 6 8 8 10)
theorem t118269_ok : checkTreeNode 12 85 12 [1,2,0,0,5,9,8,7,11,4,6] [] [] t118269 = true := by
  decide +kernel
def t118268 : CertTree := (.branch false t158003 [(2,t158004),(8,t158005)])
theorem t118268_ok : checkTreeNode 12 85 12 [1,2,0,11,5,9,8,7,0,4,6] [] [] t118268 = true := by
  dsimp only [t118268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158003_ok,t158004_ok,t158005_ok]
  decide +kernel
def t118267 : CertTree := (.conflictDup 0 3 4 6)
theorem t118267_ok : checkTreeNode 12 85 12 [1,2,11,0,5,9,8,7,0,4,6] [] [] t118267 = true := by
  decide +kernel
def t118266 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t118266_ok : checkTreeNode 12 85 12 [1,2,0,0,5,9,8,7,0,4,6] [11] [] t118266 = true := by
  decide +kernel
def t118265 : CertTree := (.conflictDup 4 7 7 10)
theorem t118265_ok : checkTreeNode 12 85 12 [1,2,0,0,5,8,9,7,11,4,6] [] [] t118265 = true := by
  decide +kernel
def t118264 : CertTree := (.conflictDup 3 5 6 8)
theorem t118264_ok : checkTreeNode 12 85 12 [1,2,0,11,5,8,9,7,0,4,6] [] [] t118264 = true := by
  decide +kernel
def t118263 : CertTree := (.conflictDup 1 3 4 6)
theorem t118263_ok : checkTreeNode 12 85 12 [1,2,11,0,5,8,9,7,0,4,6] [] [] t118263 = true := by
  decide +kernel
def t118262 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t118262_ok : checkTreeNode 12 85 12 [1,2,0,0,5,8,9,7,0,4,6] [11] [] t118262 = true := by
  decide +kernel
def t118261 : CertTree := (.conflictDup 3 6 7 10)
theorem t118261_ok : checkTreeNode 12 85 12 [1,2,0,9,5,8,0,7,11,4,6] [] [] t118261 = true := by
  decide +kernel
def t118260 : CertTree := (.branch false t158000 [(2,t158001),(8,t158002)])
theorem t118260_ok : checkTreeNode 12 85 12 [1,2,0,9,5,8,11,7,0,4,6] [] [] t118260 = true := by
  dsimp only [t118260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158000_ok,t158001_ok,t158002_ok]
  decide +kernel
def t118259 : CertTree := (.conflictDup 1 3 4 6)
theorem t118259_ok : checkTreeNode 12 85 12 [1,2,11,9,5,8,0,7,0,4,6] [] [] t118259 = true := by
  decide +kernel
def t118258 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t118258_ok : checkTreeNode 12 85 12 [1,2,0,9,5,8,0,7,0,4,6] [11] [] t118258 = true := by
  decide +kernel
def t118257 : CertTree := (.conflictDup 3 6 7 10)
theorem t118257_ok : checkTreeNode 12 85 12 [1,2,0,8,5,9,0,7,11,4,6] [] [] t118257 = true := by
  decide +kernel
def t118256 : CertTree := (.branch false t157997 [(2,t157998),(8,t157999)])
theorem t118256_ok : checkTreeNode 12 85 12 [1,2,0,8,5,9,11,7,0,4,6] [] [] t118256 = true := by
  dsimp only [t118256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157997_ok,t157998_ok,t157999_ok]
  decide +kernel
def t118255 : CertTree := (.conflictDup 0 3 4 6)
theorem t118255_ok : checkTreeNode 12 85 12 [1,2,11,8,5,9,0,7,0,4,6] [] [] t118255 = true := by
  decide +kernel
def t118254 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t118254_ok : checkTreeNode 12 85 12 [1,2,0,8,5,9,0,7,0,4,6] [11] [] t118254 = true := by
  decide +kernel
def t118253 : CertTree := (.conflictDup 6 8 8 11)
theorem t118253_ok : checkTreeNode 12 85 12 [1,2,0,0,5,9,7,11,8,4,6] [] [] t118253 = true := by
  decide +kernel
def t118252 : CertTree := (.conflictDup 3 5 5 7)
theorem t118252_ok : checkTreeNode 12 85 12 [1,2,0,11,5,9,7,0,8,4,6] [] [] t118252 = true := by
  decide +kernel
def t118251 : CertTree := (.conflictDup 0 3 4 6)
theorem t118251_ok : checkTreeNode 12 85 12 [1,2,11,0,5,9,7,0,8,4,6] [] [] t118251 = true := by
  decide +kernel
def t118250 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t118250_ok : checkTreeNode 12 85 12 [1,2,0,0,5,9,7,0,8,4,6] [11] [] t118250 = true := by
  decide +kernel
def t118249 : CertTree := (.conflictDup 6 8 8 11)
theorem t118249_ok : checkTreeNode 12 85 12 [1,2,0,9,5,0,7,11,8,4,6] [] [] t118249 = true := by
  decide +kernel
def t118248 : CertTree := (.conflictDup 5 7 8 11)
theorem t118248_ok : checkTreeNode 12 85 12 [1,2,0,9,5,11,7,0,8,4,6] [] [] t118248 = true := by
  decide +kernel
def t118247 : CertTree := (.conflictDup 0 3 3 5)
theorem t118247_ok : checkTreeNode 12 85 12 [1,2,11,9,5,0,7,0,8,4,6] [] [] t118247 = true := by
  decide +kernel
def t118246 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t118246_ok : checkTreeNode 12 85 12 [1,2,0,9,5,0,7,0,8,4,6] [11] [] t118246 = true := by
  decide +kernel
def t118245 : CertTree := (.conflictDup 4 7 8 11)
theorem t118245_ok : checkTreeNode 12 85 12 [1,2,0,0,5,9,7,8,11,4,6] [] [] t118245 = true := by
  decide +kernel
def t118244 : CertTree := (.conflictDup 3 5 5 7)
theorem t118244_ok : checkTreeNode 12 85 12 [1,2,0,11,5,9,7,8,0,4,6] [] [] t118244 = true := by
  decide +kernel
def t118243 : CertTree := (.conflictDup 0 3 4 6)
theorem t118243_ok : checkTreeNode 12 85 12 [1,2,11,0,5,9,7,8,0,4,6] [] [] t118243 = true := by
  decide +kernel
def t118242 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t118242_ok : checkTreeNode 12 85 12 [1,2,0,0,5,9,7,8,0,4,6] [11] [] t118242 = true := by
  decide +kernel
def t118241 : CertTree := (.conflictDup 5 7 8 10)
theorem t118241_ok : checkTreeNode 12 85 12 [1,2,0,0,5,8,7,9,11,4,6] [] [] t118241 = true := by
  decide +kernel
def t118240 : CertTree := (.conflictDup 3 5 6 8)
theorem t118240_ok : checkTreeNode 12 85 12 [1,2,0,11,5,8,7,9,0,4,6] [] [] t118240 = true := by
  decide +kernel
def t118239 : CertTree := (.conflictDup 1 3 4 6)
theorem t118239_ok : checkTreeNode 12 85 12 [1,2,11,0,5,8,7,9,0,4,6] [] [] t118239 = true := by
  decide +kernel
def t118238 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t118238_ok : checkTreeNode 12 85 12 [1,2,0,0,5,8,7,9,0,4,6] [11] [] t118238 = true := by
  decide +kernel
def t118237 : CertTree := (.conflictDup 5 7 8 10)
theorem t118237_ok : checkTreeNode 12 85 12 [1,2,0,9,5,8,7,0,11,4,6] [] [] t118237 = true := by
  decide +kernel
def t118236 : CertTree := (.branch false t157994 [(2,t157995),(8,t157996)])
theorem t118236_ok : checkTreeNode 12 85 12 [1,2,0,9,5,8,7,11,0,4,6] [] [] t118236 = true := by
  dsimp only [t118236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157994_ok,t157995_ok,t157996_ok]
  decide +kernel
def t118235 : CertTree := (.conflictDup 2 4 4 7)
theorem t118235_ok : checkTreeNode 12 85 12 [1,2,11,9,5,8,7,0,0,4,6] [] [] t118235 = true := by
  decide +kernel
def t118234 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t118234_ok : checkTreeNode 12 85 12 [1,2,0,9,5,8,7,0,0,4,6] [11] [] t118234 = true := by
  decide +kernel
def t118233 : CertTree := (.conflictDup 4 7 8 11)
theorem t118233_ok : checkTreeNode 12 85 12 [1,2,0,8,5,9,7,0,11,4,6] [] [] t118233 = true := by
  decide +kernel
def t118232 : CertTree := (.branch false t157991 [(2,t157992),(8,t157993)])
theorem t118232_ok : checkTreeNode 12 85 12 [1,2,0,8,5,9,7,11,0,4,6] [] [] t118232 = true := by
  dsimp only [t118232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157991_ok,t157992_ok,t157993_ok]
  decide +kernel
def t118231 : CertTree := (.conflictDup 1 4 4 7)
theorem t118231_ok : checkTreeNode 12 85 12 [1,2,11,8,5,9,7,0,0,4,6] [] [] t118231 = true := by
  decide +kernel
def t118230 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t118230_ok : checkTreeNode 12 85 12 [1,2,0,8,5,9,7,0,0,4,6] [11] [] t118230 = true := by
  decide +kernel
def t118229 : CertTree := (.conflictDup 6 8 8 11)
theorem t118229_ok : checkTreeNode 12 85 12 [1,2,0,0,5,7,11,8,9,4,6] [] [] t118229 = true := by
  decide +kernel
def t118228 : CertTree := (.advance 4 6 t157990)
theorem t118228_ok : checkTreeNode 12 85 12 [1,2,0,11,5,7,0,8,9,4,6] [] [] t118228 = true := by
  dsimp only [t118228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157990_ok]
  decide +kernel
def t118227 : CertTree := (.conflictDup 1 3 8 10)
theorem t118227_ok : checkTreeNode 12 85 12 [1,2,11,0,5,7,0,8,9,4,6] [] [] t118227 = true := by
  decide +kernel
def t118226 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t118226_ok : checkTreeNode 12 85 12 [1,2,0,0,5,7,0,8,9,4,6] [11] [] t118226 = true := by
  decide +kernel
def t118225 : CertTree := (.conflictDup 4 7 8 11)
theorem t118225_ok : checkTreeNode 12 85 12 [1,2,0,0,5,7,9,8,11,4,6] [] [] t118225 = true := by
  decide +kernel
def t118224 : CertTree := (.conflictDup 3 5 5 7)
theorem t118224_ok : checkTreeNode 12 85 12 [1,2,0,11,5,7,9,8,0,4,6] [] [] t118224 = true := by
  decide +kernel
def t118223 : CertTree := (.dual 2 [(1,p 0xa4a42908)] [])
theorem t118223_ok : checkTreeNode 12 85 12 [1,2,11,0,5,7,9,8,0,4,6] [] [] t118223 = true := by
  decide +kernel
def t118222 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t118222_ok : checkTreeNode 12 85 12 [1,2,0,0,5,7,9,8,0,4,6] [11] [] t118222 = true := by
  decide +kernel
def t118221 : CertTree := (.conflictDup 3 6 8 11)
theorem t118221_ok : checkTreeNode 12 85 12 [1,2,0,9,5,7,0,8,11,4,6] [] [] t118221 = true := by
  decide +kernel
def t118220 : CertTree := (.advance 4 6 t157989)
theorem t118220_ok : checkTreeNode 12 85 12 [1,2,0,9,5,7,11,8,0,4,6] [] [] t118220 = true := by
  dsimp only [t118220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157989_ok]
  decide +kernel
def t118219 : CertTree := (.conflictDup 0 3 3 5)
theorem t118219_ok : checkTreeNode 12 85 12 [1,2,11,9,5,7,0,8,0,4,6] [] [] t118219 = true := by
  decide +kernel
def t118218 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t118218_ok : checkTreeNode 12 85 12 [1,2,0,9,5,7,0,8,0,4,6] [11] [] t118218 = true := by
  decide +kernel
def t118217 : CertTree := (.conflictDup 5 7 8 10)
theorem t118217_ok : checkTreeNode 12 85 12 [1,2,0,0,5,7,8,9,11,4,6] [] [] t118217 = true := by
  decide +kernel
def t118216 : CertTree := (.advance 4 6 t157988)
theorem t118216_ok : checkTreeNode 12 85 12 [1,2,0,11,5,7,8,9,0,4,6] [] [] t118216 = true := by
  dsimp only [t118216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157988_ok]
  decide +kernel
def t118215 : CertTree := (.dual 9998 [(588,p 0x172d2812938949878c41862083102),(2353,p 0x94a42108),(2941,p 0x4a52)] [])
theorem t118215_ok : checkTreeNode 12 85 12 [1,2,11,0,5,7,8,9,0,4,6] [] [] t118215 = true := by
  decide +kernel
def t118214 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t118214_ok : checkTreeNode 12 85 12 [1,2,0,0,5,7,8,9,0,4,6] [11] [] t118214 = true := by
  decide +kernel
def t118213 : CertTree := (.conflictDup 3 6 8 11)
theorem t118213_ok : checkTreeNode 12 85 12 [1,2,0,9,5,7,8,0,11,4,6] [] [] t118213 = true := by
  decide +kernel
def t118212 : CertTree := (.advance 4 6 t157987)
theorem t118212_ok : checkTreeNode 12 85 12 [1,2,0,9,5,7,8,11,0,4,6] [] [] t118212 = true := by
  dsimp only [t118212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157987_ok]
  decide +kernel
def t118211 : CertTree := (.conflictDup 2 4 4 7)
theorem t118211_ok : checkTreeNode 12 85 12 [1,2,11,9,5,7,8,0,0,4,6] [] [] t118211 = true := by
  decide +kernel
def t118210 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t118210_ok : checkTreeNode 12 85 12 [1,2,0,9,5,7,8,0,0,4,6] [11] [] t118210 = true := by
  decide +kernel
def t118209 : CertTree := (.conflictDup 3 6 7 9)
theorem t118209_ok : checkTreeNode 12 85 12 [1,2,0,8,5,7,0,9,11,4,6] [] [] t118209 = true := by
  decide +kernel
def t118208 : CertTree := (.conflictDup 3 6 6 8)
theorem t118208_ok : checkTreeNode 12 85 12 [1,2,0,8,5,7,11,9,0,4,6] [] [] t118208 = true := by
  decide +kernel
def t118207 : CertTree := (.conflictDup 1 3 3 5)
theorem t118207_ok : checkTreeNode 12 85 12 [1,2,11,8,5,7,0,9,0,4,6] [] [] t118207 = true := by
  decide +kernel
def t118206 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t118206_ok : checkTreeNode 12 85 12 [1,2,0,8,5,7,0,9,0,4,6] [11] [] t118206 = true := by
  decide +kernel
def t118205 : CertTree := (.conflictDup 4 7 8 11)
theorem t118205_ok : checkTreeNode 12 85 12 [1,2,0,8,5,7,9,0,11,4,6] [] [] t118205 = true := by
  decide +kernel
def t118204 : CertTree := (.conflictDup 3 6 6 8)
theorem t118204_ok : checkTreeNode 12 85 12 [1,2,0,8,5,7,9,11,0,4,6] [] [] t118204 = true := by
  decide +kernel
def t118203 : CertTree := (.conflictDup 1 4 4 7)
theorem t118203_ok : checkTreeNode 12 85 12 [1,2,11,8,5,7,9,0,0,4,6] [] [] t118203 = true := by
  decide +kernel
def t118202 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t118202_ok : checkTreeNode 12 85 12 [1,2,0,8,5,7,9,0,0,4,6] [11] [] t118202 = true := by
  decide +kernel
def t118201 : CertTree := (.conflictDup 3 6 8 11)
theorem t118201_ok : checkTreeNode 12 85 12 [1,2,0,7,5,9,0,8,11,4,6] [] [] t118201 = true := by
  decide +kernel
def t118200 : CertTree := (.dual 9 [(1,p 0x5cb4a0524e2c518828c2),(1,p 0x4a52)] [])
theorem t118200_ok : checkTreeNode 12 85 12 [1,2,0,7,5,9,11,8,0,4,6] [] [] t118200 = true := by
  decide +kernel
def t118199 : CertTree := (.conflictDup 0 3 4 6)
theorem t118199_ok : checkTreeNode 12 85 12 [1,2,11,7,5,9,0,8,0,4,6] [] [] t118199 = true := by
  decide +kernel
def t118198 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t118198_ok : checkTreeNode 12 85 12 [1,2,0,7,5,9,0,8,0,4,6] [11] [] t118198 = true := by
  decide +kernel
def t118197 : CertTree := (.conflictDup 6 8 8 11)
theorem t118197_ok : checkTreeNode 12 85 12 [1,2,0,7,5,0,8,11,9,4,6] [] [] t118197 = true := by
  decide +kernel
def t118196 : CertTree := (.conflictDup 5 7 8 11)
theorem t118196_ok : checkTreeNode 12 85 12 [1,2,0,7,5,11,8,0,9,4,6] [] [] t118196 = true := by
  decide +kernel
def t118195 : CertTree := (.conflictDup 1 3 8 10)
theorem t118195_ok : checkTreeNode 12 85 12 [1,2,11,7,5,0,8,0,9,4,6] [] [] t118195 = true := by
  decide +kernel
def t118194 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t118194_ok : checkTreeNode 12 85 12 [1,2,0,7,5,0,8,0,9,4,6] [11] [] t118194 = true := by
  decide +kernel
def t118193 : CertTree := (.conflictDup 3 6 8 11)
theorem t118193_ok : checkTreeNode 12 85 12 [1,2,0,7,5,9,8,0,11,4,6] [] [] t118193 = true := by
  decide +kernel
def t118192 : CertTree := (.dual 9 [(1,p 0x5cb4a0524e2c518828c2),(1,p 0x4a52)] [])
theorem t118192_ok : checkTreeNode 12 85 12 [1,2,0,7,5,9,8,11,0,4,6] [] [] t118192 = true := by
  decide +kernel
def t118191 : CertTree := (.conflictDup 0 3 4 6)
theorem t118191_ok : checkTreeNode 12 85 12 [1,2,11,7,5,9,8,0,0,4,6] [] [] t118191 = true := by
  decide +kernel
def t118190 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t118190_ok : checkTreeNode 12 85 12 [1,2,0,7,5,9,8,0,0,4,6] [11] [] t118190 = true := by
  decide +kernel
def t118189 : CertTree := (.conflictDup 3 6 7 9)
theorem t118189_ok : checkTreeNode 12 85 12 [1,2,0,7,5,8,0,9,11,4,6] [] [] t118189 = true := by
  decide +kernel
def t118188 : CertTree := (.conflictDup 3 6 6 8)
theorem t118188_ok : checkTreeNode 12 85 12 [1,2,0,7,5,8,11,9,0,4,6] [] [] t118188 = true := by
  decide +kernel
def t118187 : CertTree := (.conflictDup 1 3 4 6)
theorem t118187_ok : checkTreeNode 12 85 12 [1,2,11,7,5,8,0,9,0,4,6] [] [] t118187 = true := by
  decide +kernel
def t118186 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t118186_ok : checkTreeNode 12 85 12 [1,2,0,7,5,8,0,9,0,4,6] [11] [] t118186 = true := by
  decide +kernel
def t118185 : CertTree := (.advance 3 5 t157986)
theorem t118185_ok : checkTreeNode 12 85 12 [1,2,0,7,5,8,9,0,11,4,6] [] [] t118185 = true := by
  dsimp only [t118185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157986_ok]
  decide +kernel
def t118184 : CertTree := (.conflictDup 3 6 6 8)
theorem t118184_ok : checkTreeNode 12 85 12 [1,2,0,7,5,8,9,11,0,4,6] [] [] t118184 = true := by
  decide +kernel
def t118183 : CertTree := (.conflictDup 1 3 4 6)
theorem t118183_ok : checkTreeNode 12 85 12 [1,2,11,7,5,8,9,0,0,4,6] [] [] t118183 = true := by
  decide +kernel
def t118182 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t118182_ok : checkTreeNode 12 85 12 [1,2,0,7,5,8,9,0,0,4,6] [11] [] t118182 = true := by
  decide +kernel
def t80729 : CertTree := (.advance 8 10 t118271)
theorem t80729_ok : checkTreeNode 12 85 11 [1,2,0,9,5,0,8,0,7,4,6] [] [] t80729 = true := by
  dsimp only [t80729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118271_ok]
  decide +kernel
def t80728 : CertTree := (.advance 8 10 t118270)
theorem t80728_ok : checkTreeNode 12 85 11 [1,2,0,8,5,0,9,0,7,4,6] [] [] t80728 = true := by
  dsimp only [t80728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118270_ok]
  decide +kernel
def t80727 : CertTree := (.branch false t118266 [(2,t118267),(3,t118268),(8,t118269)])
theorem t80727_ok : checkTreeNode 12 85 11 [1,2,0,0,5,9,8,7,0,4,6] [] [] t80727 = true := by
  dsimp only [t80727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118266_ok,t118267_ok,t118268_ok,t118269_ok]
  decide +kernel
def t80726 : CertTree := (.branch false t118262 [(2,t118263),(3,t118264),(8,t118265)])
theorem t80726_ok : checkTreeNode 12 85 11 [1,2,0,0,5,8,9,7,0,4,6] [] [] t80726 = true := by
  dsimp only [t80726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118262_ok,t118263_ok,t118264_ok,t118265_ok]
  decide +kernel
def t80725 : CertTree := (.branch false t118258 [(2,t118259),(6,t118260),(8,t118261)])
theorem t80725_ok : checkTreeNode 12 85 11 [1,2,0,9,5,8,0,7,0,4,6] [] [] t80725 = true := by
  dsimp only [t80725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118258_ok,t118259_ok,t118260_ok,t118261_ok]
  decide +kernel
def t80724 : CertTree := (.branch false t118254 [(2,t118255),(6,t118256),(8,t118257)])
theorem t80724_ok : checkTreeNode 12 85 11 [1,2,0,8,5,9,0,7,0,4,6] [] [] t80724 = true := by
  dsimp only [t80724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118254_ok,t118255_ok,t118256_ok,t118257_ok]
  decide +kernel
def t80723 : CertTree := (.branch false t118250 [(2,t118251),(3,t118252),(7,t118253)])
theorem t80723_ok : checkTreeNode 12 85 11 [1,2,0,0,5,9,7,0,8,4,6] [] [] t80723 = true := by
  dsimp only [t80723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118250_ok,t118251_ok,t118252_ok,t118253_ok]
  decide +kernel
def t80722 : CertTree := (.branch false t118246 [(2,t118247),(5,t118248),(7,t118249)])
theorem t80722_ok : checkTreeNode 12 85 11 [1,2,0,9,5,0,7,0,8,4,6] [] [] t80722 = true := by
  dsimp only [t80722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118246_ok,t118247_ok,t118248_ok,t118249_ok]
  decide +kernel
def t80721 : CertTree := (.branch false t118242 [(2,t118243),(3,t118244),(8,t118245)])
theorem t80721_ok : checkTreeNode 12 85 11 [1,2,0,0,5,9,7,8,0,4,6] [] [] t80721 = true := by
  dsimp only [t80721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118242_ok,t118243_ok,t118244_ok,t118245_ok]
  decide +kernel
def t80720 : CertTree := (.branch false t118238 [(2,t118239),(3,t118240),(8,t118241)])
theorem t80720_ok : checkTreeNode 12 85 11 [1,2,0,0,5,8,7,9,0,4,6] [] [] t80720 = true := by
  dsimp only [t80720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118238_ok,t118239_ok,t118240_ok,t118241_ok]
  decide +kernel
def t80719 : CertTree := (.branch false t118234 [(2,t118235),(7,t118236),(8,t118237)])
theorem t80719_ok : checkTreeNode 12 85 11 [1,2,0,9,5,8,7,0,0,4,6] [] [] t80719 = true := by
  dsimp only [t80719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118234_ok,t118235_ok,t118236_ok,t118237_ok]
  decide +kernel
def t80718 : CertTree := (.branch false t118230 [(2,t118231),(7,t118232),(8,t118233)])
theorem t80718_ok : checkTreeNode 12 85 11 [1,2,0,8,5,9,7,0,0,4,6] [] [] t80718 = true := by
  dsimp only [t80718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118230_ok,t118231_ok,t118232_ok,t118233_ok]
  decide +kernel
def t80717 : CertTree := (.branch false t118226 [(2,t118227),(3,t118228),(6,t118229)])
theorem t80717_ok : checkTreeNode 12 85 11 [1,2,0,0,5,7,0,8,9,4,6] [] [] t80717 = true := by
  dsimp only [t80717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118226_ok,t118227_ok,t118228_ok,t118229_ok]
  decide +kernel
def t80716 : CertTree := (.branch false t118222 [(2,t118223),(3,t118224),(8,t118225)])
theorem t80716_ok : checkTreeNode 12 85 11 [1,2,0,0,5,7,9,8,0,4,6] [] [] t80716 = true := by
  dsimp only [t80716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118222_ok,t118223_ok,t118224_ok,t118225_ok]
  decide +kernel
def t80715 : CertTree := (.branch false t118218 [(2,t118219),(6,t118220),(8,t118221)])
theorem t80715_ok : checkTreeNode 12 85 11 [1,2,0,9,5,7,0,8,0,4,6] [] [] t80715 = true := by
  dsimp only [t80715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118218_ok,t118219_ok,t118220_ok,t118221_ok]
  decide +kernel
def t80714 : CertTree := (.branch false t118214 [(2,t118215),(3,t118216),(8,t118217)])
theorem t80714_ok : checkTreeNode 12 85 11 [1,2,0,0,5,7,8,9,0,4,6] [] [] t80714 = true := by
  dsimp only [t80714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118214_ok,t118215_ok,t118216_ok,t118217_ok]
  decide +kernel
def t80713 : CertTree := (.branch false t118210 [(2,t118211),(7,t118212),(8,t118213)])
theorem t80713_ok : checkTreeNode 12 85 11 [1,2,0,9,5,7,8,0,0,4,6] [] [] t80713 = true := by
  dsimp only [t80713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118210_ok,t118211_ok,t118212_ok,t118213_ok]
  decide +kernel
def t80712 : CertTree := (.branch false t118206 [(2,t118207),(6,t118208),(8,t118209)])
theorem t80712_ok : checkTreeNode 12 85 11 [1,2,0,8,5,7,0,9,0,4,6] [] [] t80712 = true := by
  dsimp only [t80712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118206_ok,t118207_ok,t118208_ok,t118209_ok]
  decide +kernel
def t80711 : CertTree := (.branch false t118202 [(2,t118203),(7,t118204),(8,t118205)])
theorem t80711_ok : checkTreeNode 12 85 11 [1,2,0,8,5,7,9,0,0,4,6] [] [] t80711 = true := by
  dsimp only [t80711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118202_ok,t118203_ok,t118204_ok,t118205_ok]
  decide +kernel
def t80710 : CertTree := (.branch false t118198 [(2,t118199),(6,t118200),(8,t118201)])
theorem t80710_ok : checkTreeNode 12 85 11 [1,2,0,7,5,9,0,8,0,4,6] [] [] t80710 = true := by
  dsimp only [t80710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118198_ok,t118199_ok,t118200_ok,t118201_ok]
  decide +kernel
def t80709 : CertTree := (.branch false t118194 [(2,t118195),(5,t118196),(7,t118197)])
theorem t80709_ok : checkTreeNode 12 85 11 [1,2,0,7,5,0,8,0,9,4,6] [] [] t80709 = true := by
  dsimp only [t80709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118194_ok,t118195_ok,t118196_ok,t118197_ok]
  decide +kernel
def t80708 : CertTree := (.branch false t118190 [(2,t118191),(7,t118192),(8,t118193)])
theorem t80708_ok : checkTreeNode 12 85 11 [1,2,0,7,5,9,8,0,0,4,6] [] [] t80708 = true := by
  dsimp only [t80708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118190_ok,t118191_ok,t118192_ok,t118193_ok]
  decide +kernel
def t80707 : CertTree := (.branch false t118186 [(2,t118187),(6,t118188),(8,t118189)])
theorem t80707_ok : checkTreeNode 12 85 11 [1,2,0,7,5,8,0,9,0,4,6] [] [] t80707 = true := by
  dsimp only [t80707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118186_ok,t118187_ok,t118188_ok,t118189_ok]
  decide +kernel
def t80706 : CertTree := (.branch false t118182 [(2,t118183),(7,t118184),(8,t118185)])
theorem t80706_ok : checkTreeNode 12 85 11 [1,2,0,7,5,8,9,0,0,4,6] [] [] t80706 = true := by
  dsimp only [t80706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118182_ok,t118183_ok,t118184_ok,t118185_ok]
  decide +kernel
def t45042 : CertTree := (.conflictDup 6 8 8 11)
theorem t45042_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,8,9,7,4,6] [] [] t45042 = true := by
  decide +kernel
def t45041 : CertTree := (.conflictDup 5 7 8 11)
theorem t45041_ok : checkTreeNode 12 85 10 [1,2,0,0,5,9,8,0,7,4,6] [] [] t45041 = true := by
  decide +kernel
def t45040 : CertTree := (.advance 9 11 t80729)
theorem t45040_ok : checkTreeNode 12 85 10 [1,2,0,9,5,0,8,0,7,4,6] [] [] t45040 = true := by
  dsimp only [t45040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80729_ok]
  decide +kernel
def t45039 : CertTree := (.conflictDup 1 3 8 10)
theorem t45039_ok : checkTreeNode 12 85 10 [1,2,9,0,5,0,8,0,7,4,6] [] [] t45039 = true := by
  decide +kernel
def t45038 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t45038_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,8,0,7,4,6] [9] [] t45038 = true := by
  decide +kernel
def t45037 : CertTree := (.dual 9 [(1,p 0x1544731431882c518828c2),(2,p 0x1e318c),(1,p 0x318c)] [])
theorem t45037_ok : checkTreeNode 12 85 10 [1,2,0,8,5,0,0,9,7,4,6] [] [] t45037 = true := by
  decide +kernel
def t45036 : CertTree := (.advance 9 11 t80728)
theorem t45036_ok : checkTreeNode 12 85 10 [1,2,0,8,5,0,9,0,7,4,6] [] [] t45036 = true := by
  dsimp only [t45036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80728_ok]
  decide +kernel
def t45035 : CertTree := (.dual 10000 [(3333,p 0x2239ce1c318818c2),(6667,p 0x2239ce)] [])
theorem t45035_ok : checkTreeNode 12 85 10 [1,2,0,8,5,9,0,0,7,4,6] [] [] t45035 = true := by
  decide +kernel
def t45034 : CertTree := (.conflictDup 2 4 8 11)
theorem t45034_ok : checkTreeNode 12 85 10 [1,2,9,8,5,0,0,0,7,4,6] [] [] t45034 = true := by
  decide +kernel
def t45033 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t45033_ok : checkTreeNode 12 85 10 [1,2,0,8,5,0,0,0,7,4,6] [9] [] t45033 = true := by
  decide +kernel
def t45032 : CertTree := (.dual 9999 [(333,p 0x992628f2c518828c2),(667,p 0x990628d2c518828c2),(333,p 0x78e628b1c318818c2)] [])
theorem t45032_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,8,7,9,4,6] [] [] t45032 = true := by
  decide +kernel
def t45031 : CertTree := (.advance 9 11 t80727)
theorem t45031_ok : checkTreeNode 12 85 10 [1,2,0,0,5,9,8,7,0,4,6] [] [] t45031 = true := by
  dsimp only [t45031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80727_ok]
  decide +kernel
def t45030 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t45030_ok : checkTreeNode 12 85 10 [1,2,0,9,5,0,8,7,0,4,6] [] [] t45030 = true := by
  decide +kernel
def t45029 : CertTree := (.dual 1 [(1,p 0x1294863182108)] [])
theorem t45029_ok : checkTreeNode 12 85 10 [1,2,9,0,5,0,8,7,0,4,6] [] [] t45029 = true := by
  decide +kernel
def t45028 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t45028_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,8,7,0,4,6] [9] [] t45028 = true := by
  decide +kernel
def t45027 : CertTree := (.conflictDup 4 6 8 10)
theorem t45027_ok : checkTreeNode 12 85 10 [1,2,0,0,5,8,0,7,9,4,6] [] [] t45027 = true := by
  decide +kernel
def t45026 : CertTree := (.advance 9 11 t80726)
theorem t45026_ok : checkTreeNode 12 85 10 [1,2,0,0,5,8,9,7,0,4,6] [] [] t45026 = true := by
  dsimp only [t45026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80726_ok]
  decide +kernel
def t45025 : CertTree := (.advance 9 11 t80725)
theorem t45025_ok : checkTreeNode 12 85 10 [1,2,0,9,5,8,0,7,0,4,6] [] [] t45025 = true := by
  dsimp only [t45025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80725_ok]
  decide +kernel
def t45024 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t45024_ok : checkTreeNode 12 85 10 [1,2,9,0,5,8,0,7,0,4,6] [] [] t45024 = true := by
  decide +kernel
def t45023 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t45023_ok : checkTreeNode 12 85 10 [1,2,0,0,5,8,0,7,0,4,6] [9] [] t45023 = true := by
  decide +kernel
def t45022 : CertTree := (.conflictDup 3 5 8 10)
theorem t45022_ok : checkTreeNode 12 85 10 [1,2,0,8,5,0,0,7,9,4,6] [] [] t45022 = true := by
  decide +kernel
def t45021 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t45021_ok : checkTreeNode 12 85 10 [1,2,0,8,5,0,9,7,0,4,6] [] [] t45021 = true := by
  decide +kernel
def t45020 : CertTree := (.advance 9 11 t80724)
theorem t45020_ok : checkTreeNode 12 85 10 [1,2,0,8,5,9,0,7,0,4,6] [] [] t45020 = true := by
  dsimp only [t45020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80724_ok]
  decide +kernel
def t45019 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t45019_ok : checkTreeNode 12 85 10 [1,2,9,8,5,0,0,7,0,4,6] [] [] t45019 = true := by
  decide +kernel
def t45018 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t45018_ok : checkTreeNode 12 85 10 [1,2,0,8,5,0,0,7,0,4,6] [9] [] t45018 = true := by
  decide +kernel
def t45017 : CertTree := (.dual 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] [])
theorem t45017_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,7,9,8,4,6] [] [] t45017 = true := by
  decide +kernel
def t45016 : CertTree := (.advance 9 11 t80723)
theorem t45016_ok : checkTreeNode 12 85 10 [1,2,0,0,5,9,7,0,8,4,6] [] [] t45016 = true := by
  dsimp only [t45016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80723_ok]
  decide +kernel
def t45015 : CertTree := (.advance 9 11 t80722)
theorem t45015_ok : checkTreeNode 12 85 10 [1,2,0,9,5,0,7,0,8,4,6] [] [] t45015 = true := by
  dsimp only [t45015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80722_ok]
  decide +kernel
def t45014 : CertTree := (.conflictDup 0 3 8 10)
theorem t45014_ok : checkTreeNode 12 85 10 [1,2,9,0,5,0,7,0,8,4,6] [] [] t45014 = true := by
  decide +kernel
def t45013 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t45013_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,7,0,8,4,6] [9] [] t45013 = true := by
  decide +kernel
def t45012 : CertTree := (.dual 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] [])
theorem t45012_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,7,8,9,4,6] [] [] t45012 = true := by
  decide +kernel
def t45011 : CertTree := (.advance 9 11 t80721)
theorem t45011_ok : checkTreeNode 12 85 10 [1,2,0,0,5,9,7,8,0,4,6] [] [] t45011 = true := by
  dsimp only [t45011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80721_ok]
  decide +kernel
def t45010 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t45010_ok : checkTreeNode 12 85 10 [1,2,0,9,5,0,7,8,0,4,6] [] [] t45010 = true := by
  decide +kernel
def t45009 : CertTree := (.dual 1 [(1,p 0x1294863182108)] [])
theorem t45009_ok : checkTreeNode 12 85 10 [1,2,9,0,5,0,7,8,0,4,6] [] [] t45009 = true := by
  decide +kernel
def t45008 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t45008_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,7,8,0,4,6] [9] [] t45008 = true := by
  decide +kernel
def t45007 : CertTree := (.conflictDup 4 6 8 10)
theorem t45007_ok : checkTreeNode 12 85 10 [1,2,0,0,5,8,7,0,9,4,6] [] [] t45007 = true := by
  decide +kernel
def t45006 : CertTree := (.advance 9 11 t80720)
theorem t45006_ok : checkTreeNode 12 85 10 [1,2,0,0,5,8,7,9,0,4,6] [] [] t45006 = true := by
  dsimp only [t45006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80720_ok]
  decide +kernel
def t45005 : CertTree := (.advance 9 11 t80719)
theorem t45005_ok : checkTreeNode 12 85 10 [1,2,0,9,5,8,7,0,0,4,6] [] [] t45005 = true := by
  dsimp only [t45005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80719_ok]
  decide +kernel
def t45004 : CertTree := (.dual 10000 [(3333,p 0x1744841c2908),(3334,p 0x84202108)] [])
theorem t45004_ok : checkTreeNode 12 85 10 [1,2,9,0,5,8,7,0,0,4,6] [] [] t45004 = true := by
  decide +kernel
def t45003 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t45003_ok : checkTreeNode 12 85 10 [1,2,0,0,5,8,7,0,0,4,6] [9] [] t45003 = true := by
  decide +kernel
def t45002 : CertTree := (.conflictDup 3 5 8 10)
theorem t45002_ok : checkTreeNode 12 85 10 [1,2,0,8,5,0,7,0,9,4,6] [] [] t45002 = true := by
  decide +kernel
def t45001 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t45001_ok : checkTreeNode 12 85 10 [1,2,0,8,5,0,7,9,0,4,6] [] [] t45001 = true := by
  decide +kernel
def t45000 : CertTree := (.advance 9 11 t80718)
theorem t45000_ok : checkTreeNode 12 85 10 [1,2,0,8,5,9,7,0,0,4,6] [] [] t45000 = true := by
  dsimp only [t45000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80718_ok]
  decide +kernel
def t44999 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t44999_ok : checkTreeNode 12 85 10 [1,2,9,8,5,0,7,0,0,4,6] [] [] t44999 = true := by
  decide +kernel
def t44998 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t44998_ok : checkTreeNode 12 85 10 [1,2,0,8,5,0,7,0,0,4,6] [9] [] t44998 = true := by
  decide +kernel
def t44997 : CertTree := (.advance 9 11 t80717)
theorem t44997_ok : checkTreeNode 12 85 10 [1,2,0,0,5,7,0,8,9,4,6] [] [] t44997 = true := by
  dsimp only [t44997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80717_ok]
  decide +kernel
def t44996 : CertTree := (.advance 9 11 t80716)
theorem t44996_ok : checkTreeNode 12 85 10 [1,2,0,0,5,7,9,8,0,4,6] [] [] t44996 = true := by
  dsimp only [t44996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80716_ok]
  decide +kernel
def t44995 : CertTree := (.advance 9 11 t80715)
theorem t44995_ok : checkTreeNode 12 85 10 [1,2,0,9,5,7,0,8,0,4,6] [] [] t44995 = true := by
  dsimp only [t44995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80715_ok]
  decide +kernel
def t44994 : CertTree := (.conflictDup 0 3 4 6)
theorem t44994_ok : checkTreeNode 12 85 10 [1,2,9,0,5,7,0,8,0,4,6] [] [] t44994 = true := by
  decide +kernel
def t44993 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t44993_ok : checkTreeNode 12 85 10 [1,2,0,0,5,7,0,8,0,4,6] [9] [] t44993 = true := by
  decide +kernel
def t44992 : CertTree := (.dual 3 [(1,p 0x990838d1c318818c2)] [])
theorem t44992_ok : checkTreeNode 12 85 10 [1,2,0,0,5,7,8,0,9,4,6] [] [] t44992 = true := by
  decide +kernel
def t44991 : CertTree := (.advance 9 11 t80714)
theorem t44991_ok : checkTreeNode 12 85 10 [1,2,0,0,5,7,8,9,0,4,6] [] [] t44991 = true := by
  dsimp only [t44991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80714_ok]
  decide +kernel
def t44990 : CertTree := (.advance 9 11 t80713)
theorem t44990_ok : checkTreeNode 12 85 10 [1,2,0,9,5,7,8,0,0,4,6] [] [] t44990 = true := by
  dsimp only [t44990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80713_ok]
  decide +kernel
def t44989 : CertTree := (.conflictDup 0 3 4 6)
theorem t44989_ok : checkTreeNode 12 85 10 [1,2,9,0,5,7,8,0,0,4,6] [] [] t44989 = true := by
  decide +kernel
def t44988 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t44988_ok : checkTreeNode 12 85 10 [1,2,0,0,5,7,8,0,0,4,6] [9] [] t44988 = true := by
  decide +kernel
def t44987 : CertTree := (.conflictDup 3 5 8 10)
theorem t44987_ok : checkTreeNode 12 85 10 [1,2,0,8,5,7,0,0,9,4,6] [] [] t44987 = true := by
  decide +kernel
def t44986 : CertTree := (.advance 9 11 t80712)
theorem t44986_ok : checkTreeNode 12 85 10 [1,2,0,8,5,7,0,9,0,4,6] [] [] t44986 = true := by
  dsimp only [t44986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80712_ok]
  decide +kernel
def t44985 : CertTree := (.advance 9 11 t80711)
theorem t44985_ok : checkTreeNode 12 85 10 [1,2,0,8,5,7,9,0,0,4,6] [] [] t44985 = true := by
  dsimp only [t44985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80711_ok]
  decide +kernel
def t44984 : CertTree := (.conflictDup 0 3 4 6)
theorem t44984_ok : checkTreeNode 12 85 10 [1,2,9,8,5,7,0,0,0,4,6] [] [] t44984 = true := by
  decide +kernel
def t44983 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t44983_ok : checkTreeNode 12 85 10 [1,2,0,8,5,7,0,0,0,4,6] [9] [] t44983 = true := by
  decide +kernel
def t44982 : CertTree := (.dual 9 [(1,p 0x1544731431882c518828c2),(2,p 0x1e318c),(1,p 0x318c)] [])
theorem t44982_ok : checkTreeNode 12 85 10 [1,2,0,7,5,0,0,8,9,4,6] [] [] t44982 = true := by
  decide +kernel
def t44981 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t44981_ok : checkTreeNode 12 85 10 [1,2,0,7,5,0,9,8,0,4,6] [] [] t44981 = true := by
  decide +kernel
def t44980 : CertTree := (.advance 9 11 t80710)
theorem t44980_ok : checkTreeNode 12 85 10 [1,2,0,7,5,9,0,8,0,4,6] [] [] t44980 = true := by
  dsimp only [t44980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80710_ok]
  decide +kernel
def t44979 : CertTree := (.conflictDup 0 3 3 5)
theorem t44979_ok : checkTreeNode 12 85 10 [1,2,9,7,5,0,0,8,0,4,6] [] [] t44979 = true := by
  decide +kernel
def t44978 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t44978_ok : checkTreeNode 12 85 10 [1,2,0,7,5,0,0,8,0,4,6] [9] [] t44978 = true := by
  decide +kernel
def t44977 : CertTree := (.advance 9 11 t80709)
theorem t44977_ok : checkTreeNode 12 85 10 [1,2,0,7,5,0,8,0,9,4,6] [] [] t44977 = true := by
  dsimp only [t44977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80709_ok]
  decide +kernel
def t44976 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t44976_ok : checkTreeNode 12 85 10 [1,2,0,7,5,0,8,9,0,4,6] [] [] t44976 = true := by
  decide +kernel
def t44975 : CertTree := (.advance 9 11 t80708)
theorem t44975_ok : checkTreeNode 12 85 10 [1,2,0,7,5,9,8,0,0,4,6] [] [] t44975 = true := by
  dsimp only [t44975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80708_ok]
  decide +kernel
def t44974 : CertTree := (.conflictDup 0 3 3 5)
theorem t44974_ok : checkTreeNode 12 85 10 [1,2,9,7,5,0,8,0,0,4,6] [] [] t44974 = true := by
  decide +kernel
def t44973 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t44973_ok : checkTreeNode 12 85 10 [1,2,0,7,5,0,8,0,0,4,6] [9] [] t44973 = true := by
  decide +kernel
def t44972 : CertTree := (.conflictDup 4 6 8 10)
theorem t44972_ok : checkTreeNode 12 85 10 [1,2,0,7,5,8,0,0,9,4,6] [] [] t44972 = true := by
  decide +kernel
def t44971 : CertTree := (.advance 9 11 t80707)
theorem t44971_ok : checkTreeNode 12 85 10 [1,2,0,7,5,8,0,9,0,4,6] [] [] t44971 = true := by
  dsimp only [t44971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80707_ok]
  decide +kernel
def t44970 : CertTree := (.advance 9 11 t80706)
theorem t44970_ok : checkTreeNode 12 85 10 [1,2,0,7,5,8,9,0,0,4,6] [] [] t44970 = true := by
  dsimp only [t44970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80706_ok]
  decide +kernel
def t44969 : CertTree := (.conflictDup 0 3 3 5)
theorem t44969_ok : checkTreeNode 12 85 10 [1,2,9,7,5,8,0,0,0,4,6] [] [] t44969 = true := by
  decide +kernel
def t44968 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t44968_ok : checkTreeNode 12 85 10 [1,2,0,7,5,8,0,0,0,4,6] [9] [] t44968 = true := by
  decide +kernel
def t22844 : CertTree := (.dual 10000 [(3333,p 0x2268c628b1c318818c2),(3334,p 0x3c63182108)] [])
theorem t22844_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,0,8,7,4,6] [] [] t22844 = true := by
  decide +kernel
def t22843 : CertTree := (.branch false t45038 [(2,t45039),(3,t45040),(5,t45041),(7,t45042)])
theorem t22843_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,8,0,7,4,6] [] [] t22843 = true := by
  dsimp only [t22843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45038_ok,t45039_ok,t45040_ok,t45041_ok,t45042_ok]
  decide +kernel
def t22842 : CertTree := (.dual 10000 [(3333,p 0x2678e730b1c318818c2),(3334,p 0x44739c2108)] [])
theorem t22842_ok : checkTreeNode 12 85 9 [1,2,0,0,5,8,0,0,7,4,6] [] [] t22842 = true := by
  decide +kernel
def t22841 : CertTree := (.branch false t45033 [(2,t45034),(5,t45035),(6,t45036),(7,t45037)])
theorem t22841_ok : checkTreeNode 12 85 9 [1,2,0,8,5,0,0,0,7,4,6] [] [] t22841 = true := by
  dsimp only [t22841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45033_ok,t45034_ok,t45035_ok,t45036_ok,t45037_ok]
  decide +kernel
def t22840 : CertTree := (.conflictDup 1 3 9 11)
theorem t22840_ok : checkTreeNode 12 85 9 [1,2,8,0,5,0,0,0,7,4,6] [] [] t22840 = true := by
  decide +kernel
def t22839 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t22839_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,0,0,7,4,6] [8] [] t22839 = true := by
  decide +kernel
def t22838 : CertTree := (.dual 10000 [(3333,p 0x2268c628b1c318818c2),(3334,p 0x3c63182108)] [])
theorem t22838_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,0,7,8,4,6] [] [] t22838 = true := by
  decide +kernel
def t22837 : CertTree := (.branch false t45028 [(2,t45029),(3,t45030),(5,t45031),(8,t45032)])
theorem t22837_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,8,7,0,4,6] [] [] t22837 = true := by
  dsimp only [t22837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45028_ok,t45029_ok,t45030_ok,t45031_ok,t45032_ok]
  decide +kernel
def t22836 : CertTree := (.branch false t45023 [(2,t45024),(3,t45025),(6,t45026),(8,t45027)])
theorem t22836_ok : checkTreeNode 12 85 9 [1,2,0,0,5,8,0,7,0,4,6] [] [] t22836 = true := by
  dsimp only [t22836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45023_ok,t45024_ok,t45025_ok,t45026_ok,t45027_ok]
  decide +kernel
def t22835 : CertTree := (.branch false t45018 [(2,t45019),(5,t45020),(6,t45021),(8,t45022)])
theorem t22835_ok : checkTreeNode 12 85 9 [1,2,0,8,5,0,0,7,0,4,6] [] [] t22835 = true := by
  dsimp only [t22835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45018_ok,t45019_ok,t45020_ok,t45021_ok,t45022_ok]
  decide +kernel
def t22834 : CertTree := (.conflictDup 1 3 9 11)
theorem t22834_ok : checkTreeNode 12 85 9 [1,2,8,0,5,0,0,7,0,4,6] [] [] t22834 = true := by
  decide +kernel
def t22833 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t22833_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,0,7,0,4,6] [8] [] t22833 = true := by
  decide +kernel
def t22832 : CertTree := (.branch false t45013 [(2,t45014),(3,t45015),(5,t45016),(7,t45017)])
theorem t22832_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,7,0,8,4,6] [] [] t22832 = true := by
  dsimp only [t22832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45013_ok,t45014_ok,t45015_ok,t45016_ok,t45017_ok]
  decide +kernel
def t22831 : CertTree := (.branch false t45008 [(2,t45009),(3,t45010),(5,t45011),(8,t45012)])
theorem t22831_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,7,8,0,4,6] [] [] t22831 = true := by
  dsimp only [t22831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45008_ok,t45009_ok,t45010_ok,t45011_ok,t45012_ok]
  decide +kernel
def t22830 : CertTree := (.branch false t45003 [(2,t45004),(3,t45005),(7,t45006),(8,t45007)])
theorem t22830_ok : checkTreeNode 12 85 9 [1,2,0,0,5,8,7,0,0,4,6] [] [] t22830 = true := by
  dsimp only [t22830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45003_ok,t45004_ok,t45005_ok,t45006_ok,t45007_ok]
  decide +kernel
def t22829 : CertTree := (.branch false t44998 [(2,t44999),(5,t45000),(7,t45001),(8,t45002)])
theorem t22829_ok : checkTreeNode 12 85 9 [1,2,0,8,5,0,7,0,0,4,6] [] [] t22829 = true := by
  dsimp only [t22829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44998_ok,t44999_ok,t45000_ok,t45001_ok,t45002_ok]
  decide +kernel
def t22828 : CertTree := (.conflictDup 1 3 9 11)
theorem t22828_ok : checkTreeNode 12 85 9 [1,2,8,0,5,0,7,0,0,4,6] [] [] t22828 = true := by
  decide +kernel
def t22827 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t22827_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,7,0,0,4,6] [8] [] t22827 = true := by
  decide +kernel
def t22826 : CertTree := (.conflictDup 4 6 8 10)
theorem t22826_ok : checkTreeNode 12 85 9 [1,2,0,0,5,7,0,0,8,4,6] [] [] t22826 = true := by
  decide +kernel
def t22825 : CertTree := (.branch false t44993 [(2,t44994),(3,t44995),(6,t44996),(8,t44997)])
theorem t22825_ok : checkTreeNode 12 85 9 [1,2,0,0,5,7,0,8,0,4,6] [] [] t22825 = true := by
  dsimp only [t22825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44993_ok,t44994_ok,t44995_ok,t44996_ok,t44997_ok]
  decide +kernel
def t22824 : CertTree := (.branch false t44988 [(2,t44989),(3,t44990),(7,t44991),(8,t44992)])
theorem t22824_ok : checkTreeNode 12 85 9 [1,2,0,0,5,7,8,0,0,4,6] [] [] t22824 = true := by
  dsimp only [t22824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44988_ok,t44989_ok,t44990_ok,t44991_ok,t44992_ok]
  decide +kernel
def t22823 : CertTree := (.branch false t44983 [(2,t44984),(6,t44985),(7,t44986),(8,t44987)])
theorem t22823_ok : checkTreeNode 12 85 9 [1,2,0,8,5,7,0,0,0,4,6] [] [] t22823 = true := by
  dsimp only [t22823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44983_ok,t44984_ok,t44985_ok,t44986_ok,t44987_ok]
  decide +kernel
def t22822 : CertTree := (.conflictDup 1 3 9 11)
theorem t22822_ok : checkTreeNode 12 85 9 [1,2,8,0,5,7,0,0,0,4,6] [] [] t22822 = true := by
  decide +kernel
def t22821 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t22821_ok : checkTreeNode 12 85 9 [1,2,0,0,5,7,0,0,0,4,6] [8] [] t22821 = true := by
  decide +kernel
def t22820 : CertTree := (.conflictDup 3 5 8 10)
theorem t22820_ok : checkTreeNode 12 85 9 [1,2,0,7,5,0,0,0,8,4,6] [] [] t22820 = true := by
  decide +kernel
def t22819 : CertTree := (.branch false t44978 [(2,t44979),(5,t44980),(6,t44981),(8,t44982)])
theorem t22819_ok : checkTreeNode 12 85 9 [1,2,0,7,5,0,0,8,0,4,6] [] [] t22819 = true := by
  dsimp only [t22819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44978_ok,t44979_ok,t44980_ok,t44981_ok,t44982_ok]
  decide +kernel
def t22818 : CertTree := (.branch false t44973 [(2,t44974),(5,t44975),(7,t44976),(8,t44977)])
theorem t22818_ok : checkTreeNode 12 85 9 [1,2,0,7,5,0,8,0,0,4,6] [] [] t22818 = true := by
  dsimp only [t22818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44973_ok,t44974_ok,t44975_ok,t44976_ok,t44977_ok]
  decide +kernel
def t22817 : CertTree := (.branch false t44968 [(2,t44969),(6,t44970),(7,t44971),(8,t44972)])
theorem t22817_ok : checkTreeNode 12 85 9 [1,2,0,7,5,8,0,0,0,4,6] [] [] t22817 = true := by
  dsimp only [t22817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44968_ok,t44969_ok,t44970_ok,t44971_ok,t44972_ok]
  decide +kernel
def t22816 : CertTree := (.conflictDup 1 3 9 11)
theorem t22816_ok : checkTreeNode 12 85 9 [1,2,8,7,5,0,0,0,0,4,6] [] [] t22816 = true := by
  decide +kernel
def t22815 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t22815_ok : checkTreeNode 12 85 9 [1,2,0,7,5,0,0,0,0,4,6] [8] [] t22815 = true := by
  decide +kernel
def t11049 : CertTree := (.branch false t22839 [(2,t22840),(3,t22841),(5,t22842),(6,t22843),(7,t22844)])
theorem t11049_ok : checkTreeNode 12 85 8 [1,2,0,0,5,0,0,0,7,4,6] [] [] t11049 = true := by
  dsimp only [t11049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22839_ok,t22840_ok,t22841_ok,t22842_ok,t22843_ok,t22844_ok]
  decide +kernel
def t11048 : CertTree := (.branch false t22833 [(2,t22834),(3,t22835),(5,t22836),(6,t22837),(8,t22838)])
theorem t11048_ok : checkTreeNode 12 85 8 [1,2,0,0,5,0,0,7,0,4,6] [] [] t11048 = true := by
  dsimp only [t11048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22833_ok,t22834_ok,t22835_ok,t22836_ok,t22837_ok,t22838_ok]
  decide +kernel
def t11047 : CertTree := (.branch false t22827 [(2,t22828),(3,t22829),(5,t22830),(7,t22831),(8,t22832)])
theorem t11047_ok : checkTreeNode 12 85 8 [1,2,0,0,5,0,7,0,0,4,6] [] [] t11047 = true := by
  dsimp only [t11047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22827_ok,t22828_ok,t22829_ok,t22830_ok,t22831_ok,t22832_ok]
  decide +kernel
def t11046 : CertTree := (.branch false t22821 [(2,t22822),(3,t22823),(6,t22824),(7,t22825),(8,t22826)])
theorem t11046_ok : checkTreeNode 12 85 8 [1,2,0,0,5,7,0,0,0,4,6] [] [] t11046 = true := by
  dsimp only [t11046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22821_ok,t22822_ok,t22823_ok,t22824_ok,t22825_ok,t22826_ok]
  decide +kernel
def t11045 : CertTree := (.branch false t22815 [(2,t22816),(5,t22817),(6,t22818),(7,t22819),(8,t22820)])
theorem t11045_ok : checkTreeNode 12 85 8 [1,2,0,7,5,0,0,0,0,4,6] [] [] t11045 = true := by
  dsimp only [t11045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22815_ok,t22816_ok,t22817_ok,t22818_ok,t22819_ok,t22820_ok]
  decide +kernel
def t11044 : CertTree := (.conflictDup 0 3 9 11)
theorem t11044_ok : checkTreeNode 12 85 8 [1,2,7,0,5,0,0,0,0,4,6] [] [] t11044 = true := by
  decide +kernel
def t11043 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t11043_ok : checkTreeNode 12 85 8 [1,2,0,0,5,0,0,0,0,4,6] [7] [] t11043 = true := by
  decide +kernel
def t4509 : CertTree := (.dual 8 [(1,p 0xb96b5175d120e61e68841842082102),(1,p 0xb96b51544f1ce61a2108),(1,p 0xb96b5111ce7162108)] [])
theorem t4509_ok : checkTreeNode 12 85 7 [1,2,6,0,0,5,0,0,0,4,0] [] [] t4509 = true := by
  decide +kernel
def t4508 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae49cc44f34518828c2),(1,p 0x172d6a2eba641cc3cd2c418820c2),(2,p 0x172d6a2eba241cc3cd24418820c2),(3,p 0x172d6a2e8a239cc34b1c318818c2),(1,p 0xb96b5111ce7162108),(15,p 0x5ad6)] [])
theorem t4508_ok : checkTreeNode 12 85 7 [1,2,0,0,0,5,0,0,0,4,0] [6] [] t4508 = true := by
  decide +kernel
def t4507 : CertTree := (.branch false t11043 [(2,t11044),(3,t11045),(5,t11046),(6,t11047),(7,t11048),(8,t11049)])
theorem t4507_ok : checkTreeNode 12 85 7 [1,2,0,0,5,0,0,0,0,4,6] [] [] t4507 = true := by
  dsimp only [t4507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11043_ok,t11044_ok,t11045_ok,t11046_ok,t11047_ok,t11048_ok,t11049_ok]
  decide +kernel
end Pure12L85
