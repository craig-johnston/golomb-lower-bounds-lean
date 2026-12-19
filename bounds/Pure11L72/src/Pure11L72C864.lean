import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229517 : CertTree := (.conflictDup 0 3 7 9)
theorem t229517_ok : checkTreeNode 11 72 17 [3,1,16,8,6,5,10,13,7,2] [12] [] t229517 = true := by
  decide +kernel
def t229516 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229516_ok : checkTreeNode 11 72 17 [3,1,0,8,6,5,10,13,7,2] [16,12] [] t229516 = true := by
  decide +kernel
def t229515 : CertTree := (.conflictDup 0 4 7 10)
theorem t229515_ok : checkTreeNode 11 72 17 [3,1,13,9,6,5,7,16,8,2] [] [] t229515 = true := by
  decide +kernel
def t229514 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t229514_ok : checkTreeNode 11 72 17 [3,1,13,9,6,5,7,0,8,2] [16] [] t229514 = true := by
  decide +kernel
def t229513 : CertTree := (.conflictDup 2 5 6 10)
theorem t229513_ok : checkTreeNode 11 72 17 [3,1,16,9,6,5,7,14,8,2] [13] [] t229513 = true := by
  decide +kernel
def t229512 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229512_ok : checkTreeNode 11 72 17 [3,1,0,9,6,5,7,14,8,2] [16,13] [] t229512 = true := by
  decide +kernel
def t229511 : CertTree := (.conflictDup 0 3 7 10)
theorem t229511_ok : checkTreeNode 11 72 17 [3,1,16,6,8,5,10,11,7,2] [12] [] t229511 = true := by
  decide +kernel
def t229510 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229510_ok : checkTreeNode 11 72 17 [3,1,0,6,8,5,10,11,7,2] [16,12] [] t229510 = true := by
  decide +kernel
def t227771 : CertTree := (.branch false t229516 [(2,t229517)])
theorem t227771_ok : checkTreeNode 11 72 16 [3,1,0,8,6,5,10,13,7,2] [12] [] t227771 = true := by
  dsimp only [t227771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229516_ok,t229517_ok]
  decide +kernel
def t227770 : CertTree := (.branch false t229514 [(7,t229515)])
theorem t227770_ok : checkTreeNode 11 72 16 [3,1,13,9,6,5,7,0,8,2] [] [] t227770 = true := by
  dsimp only [t227770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229514_ok,t229515_ok]
  decide +kernel
def t227769 : CertTree := (.branch false t229512 [(2,t229513)])
theorem t227769_ok : checkTreeNode 11 72 16 [3,1,0,9,6,5,7,14,8,2] [13] [] t227769 = true := by
  dsimp only [t227769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229512_ok,t229513_ok]
  decide +kernel
def t227768 : CertTree := (.branch false t229510 [(2,t229511)])
theorem t227768_ok : checkTreeNode 11 72 16 [3,1,0,6,8,5,10,11,7,2] [12] [] t227768 = true := by
  dsimp only [t227768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229510_ok,t229511_ok]
  decide +kernel
def t227767 : CertTree := (.conflictDup 1 5 6 9)
theorem t227767_ok : checkTreeNode 11 72 16 [3,1,15,6,8,5,12,11,7,2] [10] [] t227767 = true := by
  decide +kernel
def t227766 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227766_ok : checkTreeNode 11 72 16 [3,1,0,6,8,5,12,11,7,2] [15,10] [] t227766 = true := by
  decide +kernel
def t227765 : CertTree := (.conflictDup 0 3 7 10)
theorem t227765_ok : checkTreeNode 11 72 16 [3,1,15,6,7,5,11,9,8,2] [14] [] t227765 = true := by
  decide +kernel
def t227764 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227764_ok : checkTreeNode 11 72 16 [3,1,0,6,7,5,11,9,8,2] [15,14] [] t227764 = true := by
  decide +kernel
def t224463 : CertTree := (.advance 5 7 t227771)
theorem t224463_ok : checkTreeNode 11 72 15 [3,1,0,8,6,5,10,13,7,2] [12] [] t224463 = true := by
  dsimp only [t224463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227771_ok]
  decide +kernel
def t224462 : CertTree := (.advance 3 5 t227770)
theorem t224462_ok : checkTreeNode 11 72 15 [3,1,13,9,6,5,7,0,8,2] [] [] t224462 = true := by
  dsimp only [t224462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227770_ok]
  decide +kernel
def t224461 : CertTree := (.advance 3 5 t227769)
theorem t224461_ok : checkTreeNode 11 72 15 [3,1,0,9,6,5,7,14,8,2] [13] [] t224461 = true := by
  dsimp only [t224461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227769_ok]
  decide +kernel
def t224460 : CertTree := (.conflictDup 0 3 4 7)
theorem t224460_ok : checkTreeNode 11 72 15 [3,1,14,9,6,5,7,0,8,2] [13] [] t224460 = true := by
  decide +kernel
def t224459 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t224459_ok : checkTreeNode 11 72 15 [3,1,0,9,6,5,7,0,8,2] [14,13] [] t224459 = true := by
  decide +kernel
def t224458 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t224458_ok : checkTreeNode 11 72 15 [3,1,9,0,6,5,7,8,14,2] [] [] t224458 = true := by
  decide +kernel
def t224457 : CertTree := (.conflictDup 3 5 5 8)
theorem t224457_ok : checkTreeNode 11 72 15 [3,1,9,14,6,5,7,8,0,2] [] [] t224457 = true := by
  decide +kernel
def t224456 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t224456_ok : checkTreeNode 11 72 15 [3,1,9,0,6,5,7,8,0,2] [14] [] t224456 = true := by
  decide +kernel
def t224455 : CertTree := (.conflictDup 5 7 7 10)
theorem t224455_ok : checkTreeNode 11 72 15 [3,1,0,7,6,5,14,9,8,2] [12] [] t224455 = true := by
  decide +kernel
def t224454 : CertTree := (.conflictDup 0 3 3 6)
theorem t224454_ok : checkTreeNode 11 72 15 [3,1,14,7,6,5,0,9,8,2] [12] [] t224454 = true := by
  decide +kernel
def t224453 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t224453_ok : checkTreeNode 11 72 15 [3,1,0,7,6,5,0,9,8,2] [14,12] [] t224453 = true := by
  decide +kernel
def t224452 : CertTree := (.conflictDup 2 4 7 10)
theorem t224452_ok : checkTreeNode 11 72 15 [3,1,14,6,10,5,8,11,7,2] [12] [] t224452 = true := by
  decide +kernel
def t224451 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224451_ok : checkTreeNode 11 72 15 [3,1,0,6,10,5,8,11,7,2] [14,12] [] t224451 = true := by
  decide +kernel
def t224450 : CertTree := (.conflictDup 1 4 7 10)
theorem t224450_ok : checkTreeNode 11 72 15 [3,1,14,6,11,5,8,12,7,2] [10] [] t224450 = true := by
  decide +kernel
def t224449 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224449_ok : checkTreeNode 11 72 15 [3,1,0,6,11,5,8,12,7,2] [14,10] [] t224449 = true := by
  decide +kernel
def t224448 : CertTree := (.advance 5 7 t227768)
theorem t224448_ok : checkTreeNode 11 72 15 [3,1,0,6,8,5,10,11,7,2] [12] [] t224448 = true := by
  dsimp only [t224448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227768_ok]
  decide +kernel
def t224447 : CertTree := (.branch false t227766 [(2,t227767)])
theorem t224447_ok : checkTreeNode 11 72 15 [3,1,0,6,8,5,12,11,7,2] [10] [] t224447 = true := by
  dsimp only [t224447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227766_ok,t227767_ok]
  decide +kernel
def t224446 : CertTree := (.conflictDup 1 5 6 9)
theorem t224446_ok : checkTreeNode 11 72 15 [3,1,14,6,7,5,11,9,8,2] [] [] t224446 = true := by
  decide +kernel
def t224445 : CertTree := (.branch false t227764 [(2,t227765)])
theorem t224445_ok : checkTreeNode 11 72 15 [3,1,0,6,7,5,11,9,8,2] [14] [] t224445 = true := by
  dsimp only [t224445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227764_ok,t227765_ok]
  decide +kernel
def t216868 : CertTree := (.advance 3 5 t224463)
theorem t216868_ok : checkTreeNode 11 72 14 [3,1,0,8,6,5,10,13,7,2] [12] [] t216868 = true := by
  dsimp only [t216868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224463_ok]
  decide +kernel
def t216867 : CertTree := (.conflictDup 2 4 4 7)
theorem t216867_ok : checkTreeNode 11 72 14 [3,1,13,8,6,5,10,0,7,2] [12] [] t216867 = true := by
  decide +kernel
def t216866 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216866_ok : checkTreeNode 11 72 14 [3,1,0,8,6,5,10,0,7,2] [13,12] [] t216866 = true := by
  decide +kernel
def t216865 : CertTree := (.conflictDup 0 3 7 10)
theorem t216865_ok : checkTreeNode 11 72 14 [3,1,13,12,6,5,9,7,8,2] [] [] t216865 = true := by
  decide +kernel
def t216864 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t216864_ok : checkTreeNode 11 72 14 [3,1,0,12,6,5,9,7,8,2] [13] [] t216864 = true := by
  decide +kernel
def t216863 : CertTree := (.conflictDup 5 7 8 10)
theorem t216863_ok : checkTreeNode 11 72 14 [3,1,8,0,6,5,10,7,13,2] [] [] t216863 = true := by
  decide +kernel
def t216862 : CertTree := (.conflictDup 1 4 5 8)
theorem t216862_ok : checkTreeNode 11 72 14 [3,1,8,13,6,5,10,7,0,2] [] [] t216862 = true := by
  decide +kernel
def t216861 : CertTree := (.dual 10001 [(1667,p 0x54a4a058841842082102),(1666,p 0xa4a42108)] [])
theorem t216861_ok : checkTreeNode 11 72 14 [3,1,8,0,6,5,10,7,0,2] [13] [] t216861 = true := by
  decide +kernel
def t216860 : CertTree := (.conflictDup 3 5 7 10)
theorem t216860_ok : checkTreeNode 11 72 14 [3,1,0,13,6,5,7,9,8,2] [] [] t216860 = true := by
  decide +kernel
def t216859 : CertTree := (.conflictDup 0 3 7 9)
theorem t216859_ok : checkTreeNode 11 72 14 [3,1,13,0,6,5,7,9,8,2] [] [] t216859 = true := by
  decide +kernel
def t216858 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t216858_ok : checkTreeNode 11 72 14 [3,1,0,0,6,5,7,9,8,2] [13] [] t216858 = true := by
  decide +kernel
def t216857 : CertTree := (.conflictDup 3 6 6 8)
theorem t216857_ok : checkTreeNode 11 72 14 [3,1,0,9,6,5,7,13,8,2] [] [] t216857 = true := by
  decide +kernel
def t216856 : CertTree := (.advance 1 3 t224462)
theorem t216856_ok : checkTreeNode 11 72 14 [3,1,13,9,6,5,7,0,8,2] [] [] t216856 = true := by
  dsimp only [t216856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224462_ok]
  decide +kernel
def t216855 : CertTree := (.branch false t224459 [(2,t224460),(7,t224461)])
theorem t216855_ok : checkTreeNode 11 72 14 [3,1,0,9,6,5,7,0,8,2] [13] [] t216855 = true := by
  dsimp only [t216855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224459_ok,t224460_ok,t224461_ok]
  decide +kernel
def t216854 : CertTree := (.branch false t224456 [(3,t224457),(8,t224458)])
theorem t216854_ok : checkTreeNode 11 72 14 [3,1,9,0,6,5,7,8,0,2] [] [] t216854 = true := by
  dsimp only [t216854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224456_ok,t224457_ok,t224458_ok]
  decide +kernel
def t216853 : CertTree := (.branch false t224453 [(2,t224454),(6,t224455)])
theorem t216853_ok : checkTreeNode 11 72 14 [3,1,0,7,6,5,0,9,8,2] [12] [] t216853 = true := by
  dsimp only [t216853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224453_ok,t224454_ok,t224455_ok]
  decide +kernel
def t216852 : CertTree := (.branch false t224451 [(2,t224452)])
theorem t216852_ok : checkTreeNode 11 72 14 [3,1,0,6,10,5,8,11,7,2] [12] [] t216852 = true := by
  dsimp only [t216852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224451_ok,t224452_ok]
  decide +kernel
def t216851 : CertTree := (.branch false t224449 [(2,t224450)])
theorem t216851_ok : checkTreeNode 11 72 14 [3,1,0,6,11,5,8,12,7,2] [10] [] t216851 = true := by
  dsimp only [t216851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224449_ok,t224450_ok]
  decide +kernel
def t216850 : CertTree := (.advance 3 5 t224448)
theorem t216850_ok : checkTreeNode 11 72 14 [3,1,0,6,8,5,10,11,7,2] [12] [] t216850 = true := by
  dsimp only [t216850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224448_ok]
  decide +kernel
def t216849 : CertTree := (.advance 3 5 t224447)
theorem t216849_ok : checkTreeNode 11 72 14 [3,1,0,6,8,5,12,11,7,2] [10] [] t216849 = true := by
  dsimp only [t216849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224447_ok]
  decide +kernel
def t216848 : CertTree := (.conflictDup 4 7 7 9)
theorem t216848_ok : checkTreeNode 11 72 14 [3,1,0,6,9,5,7,13,8,2] [11] [] t216848 = true := by
  decide +kernel
def t216847 : CertTree := (.conflictDup 1 3 4 6)
theorem t216847_ok : checkTreeNode 11 72 14 [3,1,13,6,9,5,7,0,8,2] [11] [] t216847 = true := by
  decide +kernel
def t216846 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t216846_ok : checkTreeNode 11 72 14 [3,1,0,6,9,5,7,0,8,2] [13,11] [] t216846 = true := by
  decide +kernel
def t216845 : CertTree := (.branch false t224445 [(2,t224446)])
theorem t216845_ok : checkTreeNode 11 72 14 [3,1,0,6,7,5,11,9,8,2] [] [] t216845 = true := by
  dsimp only [t216845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224445_ok,t224446_ok]
  decide +kernel
def t201270 : CertTree := (.conflictDup 5 7 7 10)
theorem t201270_ok : checkTreeNode 11 72 13 [3,1,0,10,6,5,12,8,7,2] [] [] t201270 = true := by
  decide +kernel
def t201269 : CertTree := (.conflictDup 0 3 3 5)
theorem t201269_ok : checkTreeNode 11 72 13 [3,1,12,10,6,5,0,8,7,2] [] [] t201269 = true := by
  decide +kernel
def t201268 : CertTree := (.dual 3 [(1,p 0x2239cc1c318818c2)] [])
theorem t201268_ok : checkTreeNode 11 72 13 [3,1,0,10,6,5,0,8,7,2] [12] [] t201268 = true := by
  decide +kernel
def t201267 : CertTree := (.conflictDup 3 6 7 10)
theorem t201267_ok : checkTreeNode 11 72 13 [3,1,0,10,6,5,8,12,7,2] [] [] t201267 = true := by
  decide +kernel
def t201266 : CertTree := (.conflictDup 1 3 5 7)
theorem t201266_ok : checkTreeNode 11 72 13 [3,1,12,10,6,5,8,0,7,2] [] [] t201266 = true := by
  decide +kernel
def t201265 : CertTree := (.dual 2 [(1,p 0x21080e18c4),(1,p 0x4210)] [])
theorem t201265_ok : checkTreeNode 11 72 13 [3,1,0,10,6,5,8,0,7,2] [12] [] t201265 = true := by
  decide +kernel
def t201264 : CertTree := (.conflictDup 4 7 7 10)
theorem t201264_ok : checkTreeNode 11 72 13 [3,1,0,8,6,5,10,12,7,2] [] [] t201264 = true := by
  decide +kernel
def t201263 : CertTree := (.conflictDup 1 4 4 7)
theorem t201263_ok : checkTreeNode 11 72 13 [3,1,12,8,6,5,10,0,7,2] [] [] t201263 = true := by
  decide +kernel
def t201262 : CertTree := (.branch false t216866 [(2,t216867),(7,t216868)])
theorem t201262_ok : checkTreeNode 11 72 13 [3,1,0,8,6,5,10,0,7,2] [12] [] t201262 = true := by
  dsimp only [t201262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216866_ok,t216867_ok,t216868_ok]
  decide +kernel
def t201261 : CertTree := (.branch false t216864 [(2,t216865)])
theorem t201261_ok : checkTreeNode 11 72 13 [3,1,0,12,6,5,9,7,8,2] [] [] t201261 = true := by
  dsimp only [t201261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216864_ok,t216865_ok]
  decide +kernel
def t201260 : CertTree := (.conflictDup 0 3 6 8)
theorem t201260_ok : checkTreeNode 11 72 13 [3,1,12,0,6,5,9,7,8,2] [] [] t201260 = true := by
  decide +kernel
def t201259 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t201259_ok : checkTreeNode 11 72 13 [3,1,0,0,6,5,9,7,8,2] [12] [] t201259 = true := by
  decide +kernel
def t201258 : CertTree := (.branch false t216861 [(3,t216862),(8,t216863)])
theorem t201258_ok : checkTreeNode 11 72 13 [3,1,8,0,6,5,10,7,0,2] [] [] t201258 = true := by
  dsimp only [t201258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216861_ok,t216862_ok,t216863_ok]
  decide +kernel
def t201257 : CertTree := (.branch false t216858 [(2,t216859),(3,t216860)])
theorem t201257_ok : checkTreeNode 11 72 13 [3,1,0,0,6,5,7,9,8,2] [] [] t201257 = true := by
  dsimp only [t201257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216858_ok,t216859_ok,t216860_ok]
  decide +kernel
def t201256 : CertTree := (.branch false t216855 [(2,t216856),(7,t216857)])
theorem t201256_ok : checkTreeNode 11 72 13 [3,1,0,9,6,5,7,0,8,2] [] [] t201256 = true := by
  dsimp only [t201256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216855_ok,t216856_ok,t216857_ok]
  decide +kernel
def t201255 : CertTree := (.advance 0 3 t216854)
theorem t201255_ok : checkTreeNode 11 72 13 [3,1,9,0,6,5,7,8,0,2] [] [] t201255 = true := by
  dsimp only [t201255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216854_ok]
  decide +kernel
def t201254 : CertTree := (.conflictDup 5 7 7 9)
theorem t201254_ok : checkTreeNode 11 72 13 [3,1,0,7,6,5,12,9,8,2] [] [] t201254 = true := by
  decide +kernel
def t201253 : CertTree := (.conflictDup 2 4 7 10)
theorem t201253_ok : checkTreeNode 11 72 13 [3,1,12,7,6,5,0,9,8,2] [] [] t201253 = true := by
  decide +kernel
def t201252 : CertTree := (.advance 3 5 t216853)
theorem t201252_ok : checkTreeNode 11 72 13 [3,1,0,7,6,5,0,9,8,2] [12] [] t201252 = true := by
  dsimp only [t201252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216853_ok]
  decide +kernel
def t201251 : CertTree := (.conflictDup 4 7 7 9)
theorem t201251_ok : checkTreeNode 11 72 13 [3,1,0,7,6,5,9,12,8,2] [] [] t201251 = true := by
  decide +kernel
def t201250 : CertTree := (.conflictDup 1 4 4 7)
theorem t201250_ok : checkTreeNode 11 72 13 [3,1,12,7,6,5,9,0,8,2] [] [] t201250 = true := by
  decide +kernel
def t201249 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t201249_ok : checkTreeNode 11 72 13 [3,1,0,7,6,5,9,0,8,2] [12] [] t201249 = true := by
  decide +kernel
def t201248 : CertTree := (.conflictDup 2 4 7 9)
theorem t201248_ok : checkTreeNode 11 72 13 [3,1,12,6,10,5,8,11,7,2] [] [] t201248 = true := by
  decide +kernel
def t201247 : CertTree := (.advance 5 7 t216852)
theorem t201247_ok : checkTreeNode 11 72 13 [3,1,0,6,10,5,8,11,7,2] [12] [] t201247 = true := by
  dsimp only [t201247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216852_ok]
  decide +kernel
def t201246 : CertTree := (.conflictDup 3 6 7 10)
theorem t201246_ok : checkTreeNode 11 72 13 [3,1,0,6,10,5,8,12,7,2] [11] [] t201246 = true := by
  decide +kernel
def t201245 : CertTree := (.conflictDup 1 3 5 7)
theorem t201245_ok : checkTreeNode 11 72 13 [3,1,12,6,10,5,8,0,7,2] [11] [] t201245 = true := by
  decide +kernel
def t201244 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201244_ok : checkTreeNode 11 72 13 [3,1,0,6,10,5,8,0,7,2] [12,11] [] t201244 = true := by
  decide +kernel
def t201243 : CertTree := (.conflictDup 0 4 6 8)
theorem t201243_ok : checkTreeNode 11 72 13 [3,1,10,6,0,5,8,12,7,2] [] [] t201243 = true := by
  decide +kernel
def t201242 : CertTree := (.conflictDup 1 4 4 6)
theorem t201242_ok : checkTreeNode 11 72 13 [3,1,10,6,12,5,8,0,7,2] [] [] t201242 = true := by
  decide +kernel
def t201241 : CertTree := (.dual 2 [(1,p 0x44841c294a),(1,p 0x294a)] [])
theorem t201241_ok : checkTreeNode 11 72 13 [3,1,10,6,0,5,8,0,7,2] [12] [] t201241 = true := by
  decide +kernel
def t201240 : CertTree := (.advance 5 7 t216851)
theorem t201240_ok : checkTreeNode 11 72 13 [3,1,0,6,11,5,8,12,7,2] [10] [] t201240 = true := by
  dsimp only [t201240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216851_ok]
  decide +kernel
def t201239 : CertTree := (.conflictDup 1 3 5 7)
theorem t201239_ok : checkTreeNode 11 72 13 [3,1,12,6,11,5,8,0,7,2] [10] [] t201239 = true := by
  decide +kernel
def t201238 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201238_ok : checkTreeNode 11 72 13 [3,1,0,6,11,5,8,0,7,2] [12,10] [] t201238 = true := by
  decide +kernel
def t201237 : CertTree := (.conflictDup 2 4 7 9)
theorem t201237_ok : checkTreeNode 11 72 13 [3,1,12,6,8,5,10,11,7,2] [] [] t201237 = true := by
  decide +kernel
def t201236 : CertTree := (.advance 4 6 t216850)
theorem t201236_ok : checkTreeNode 11 72 13 [3,1,0,6,8,5,10,11,7,2] [12] [] t201236 = true := by
  dsimp only [t201236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216850_ok]
  decide +kernel
def t201235 : CertTree := (.conflictDup 3 6 7 9)
theorem t201235_ok : checkTreeNode 11 72 13 [3,1,0,6,8,5,10,12,7,2] [11] [] t201235 = true := by
  decide +kernel
def t201234 : CertTree := (.conflictDup 1 3 4 6)
theorem t201234_ok : checkTreeNode 11 72 13 [3,1,12,6,8,5,10,0,7,2] [11] [] t201234 = true := by
  decide +kernel
def t201233 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201233_ok : checkTreeNode 11 72 13 [3,1,0,6,8,5,10,0,7,2] [12,11] [] t201233 = true := by
  decide +kernel
def t201232 : CertTree := (.advance 4 6 t216849)
theorem t201232_ok : checkTreeNode 11 72 13 [3,1,0,6,8,5,12,11,7,2] [10] [] t201232 = true := by
  dsimp only [t201232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216849_ok]
  decide +kernel
def t201231 : CertTree := (.conflictDup 2 4 7 9)
theorem t201231_ok : checkTreeNode 11 72 13 [3,1,12,6,8,5,0,11,7,2] [10] [] t201231 = true := by
  decide +kernel
def t201230 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t201230_ok : checkTreeNode 11 72 13 [3,1,0,6,8,5,0,11,7,2] [12,10] [] t201230 = true := by
  decide +kernel
def t201229 : CertTree := (.conflictDup 3 6 7 9)
theorem t201229_ok : checkTreeNode 11 72 13 [3,1,0,6,8,5,11,12,7,2] [10] [] t201229 = true := by
  decide +kernel
def t201228 : CertTree := (.conflictDup 0 3 5 7)
theorem t201228_ok : checkTreeNode 11 72 13 [3,1,12,6,8,5,11,0,7,2] [10] [] t201228 = true := by
  decide +kernel
def t201227 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201227_ok : checkTreeNode 11 72 13 [3,1,0,6,8,5,11,0,7,2] [12,10] [] t201227 = true := by
  decide +kernel
def t201226 : CertTree := (.conflictDup 2 4 7 10)
theorem t201226_ok : checkTreeNode 11 72 13 [3,1,12,6,8,5,10,7,9,2] [] [] t201226 = true := by
  decide +kernel
def t201225 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t201225_ok : checkTreeNode 11 72 13 [3,1,0,6,8,5,10,7,9,2] [12] [] t201225 = true := by
  decide +kernel
def t201224 : CertTree := (.conflictDup 3 6 6 8)
theorem t201224_ok : checkTreeNode 11 72 13 [3,1,0,6,8,5,12,7,9,2] [10] [] t201224 = true := by
  decide +kernel
def t201223 : CertTree := (.conflictDup 2 4 7 10)
theorem t201223_ok : checkTreeNode 11 72 13 [3,1,12,6,8,5,0,7,9,2] [10] [] t201223 = true := by
  decide +kernel
def t201222 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t201222_ok : checkTreeNode 11 72 13 [3,1,0,6,8,5,0,7,9,2] [12,10] [] t201222 = true := by
  decide +kernel
def t201221 : CertTree := (.branch false t216846 [(2,t216847),(7,t216848)])
theorem t201221_ok : checkTreeNode 11 72 13 [3,1,0,6,9,5,7,0,8,2] [11] [] t201221 = true := by
  dsimp only [t201221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216846_ok,t216847_ok,t216848_ok]
  decide +kernel
def t201220 : CertTree := (.advance 3 5 t216845)
theorem t201220_ok : checkTreeNode 11 72 13 [3,1,0,6,7,5,11,9,8,2] [] [] t201220 = true := by
  dsimp only [t201220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216845_ok]
  decide +kernel
def t174712 : CertTree := (.branch false t201268 [(2,t201269),(6,t201270)])
theorem t174712_ok : checkTreeNode 11 72 12 [3,1,0,10,6,5,0,8,7,2] [] [] t174712 = true := by
  dsimp only [t174712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201268_ok,t201269_ok,t201270_ok]
  decide +kernel
def t174711 : CertTree := (.branch false t201265 [(2,t201266),(7,t201267)])
theorem t174711_ok : checkTreeNode 11 72 12 [3,1,0,10,6,5,8,0,7,2] [] [] t174711 = true := by
  dsimp only [t174711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201265_ok,t201266_ok,t201267_ok]
  decide +kernel
def t174710 : CertTree := (.branch false t201262 [(2,t201263),(7,t201264)])
theorem t174710_ok : checkTreeNode 11 72 12 [3,1,0,8,6,5,10,0,7,2] [] [] t174710 = true := by
  dsimp only [t174710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201262_ok,t201263_ok,t201264_ok]
  decide +kernel
def t174709 : CertTree := (.branch false t201259 [(2,t201260),(3,t201261)])
theorem t174709_ok : checkTreeNode 11 72 12 [3,1,0,0,6,5,9,7,8,2] [] [] t174709 = true := by
  dsimp only [t174709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201259_ok,t201260_ok,t201261_ok]
  decide +kernel
def t174708 : CertTree := (.advance 0 3 t201258)
theorem t174708_ok : checkTreeNode 11 72 12 [3,1,8,0,6,5,10,7,0,2] [] [] t174708 = true := by
  dsimp only [t174708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201258_ok]
  decide +kernel
def t174707 : CertTree := (.advance 5 7 t201257)
theorem t174707_ok : checkTreeNode 11 72 12 [3,1,0,0,6,5,7,9,8,2] [] [] t174707 = true := by
  dsimp only [t174707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201257_ok]
  decide +kernel
def t174706 : CertTree := (.advance 5 7 t201256)
theorem t174706_ok : checkTreeNode 11 72 12 [3,1,0,9,6,5,7,0,8,2] [] [] t174706 = true := by
  dsimp only [t174706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201256_ok]
  decide +kernel
def t174705 : CertTree := (.advance 5 7 t201255)
theorem t174705_ok : checkTreeNode 11 72 12 [3,1,9,0,6,5,7,8,0,2] [] [] t174705 = true := by
  dsimp only [t174705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201255_ok]
  decide +kernel
def t174704 : CertTree := (.branch false t201252 [(2,t201253),(6,t201254)])
theorem t174704_ok : checkTreeNode 11 72 12 [3,1,0,7,6,5,0,9,8,2] [] [] t174704 = true := by
  dsimp only [t174704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201252_ok,t201253_ok,t201254_ok]
  decide +kernel
def t174703 : CertTree := (.branch false t201249 [(2,t201250),(7,t201251)])
theorem t174703_ok : checkTreeNode 11 72 12 [3,1,0,7,6,5,9,0,8,2] [] [] t174703 = true := by
  dsimp only [t174703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201249_ok,t201250_ok,t201251_ok]
  decide +kernel
def t174702 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t174702_ok : checkTreeNode 11 72 12 [3,1,0,6,0,5,11,8,7,2] [10] [] t174702 = true := by
  decide +kernel
def t174701 : CertTree := (.conflictDup 3 5 7 10)
theorem t174701_ok : checkTreeNode 11 72 12 [3,1,0,6,11,5,0,8,7,2] [10] [] t174701 = true := by
  decide +kernel
def t174700 : CertTree := (.conflictDup 2 4 7 10)
theorem t174700_ok : checkTreeNode 11 72 12 [3,1,11,6,0,5,0,8,7,2] [10] [] t174700 = true := by
  decide +kernel
def t174699 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t174699_ok : checkTreeNode 11 72 12 [3,1,0,6,0,5,0,8,7,2] [11,10] [] t174699 = true := by
  decide +kernel
def t174698 : CertTree := (.conflictDup 3 5 7 9)
theorem t174698_ok : checkTreeNode 11 72 12 [3,1,0,6,11,5,8,10,7,2] [] [] t174698 = true := by
  decide +kernel
def t174697 : CertTree := (.conflictDup 2 4 7 9)
theorem t174697_ok : checkTreeNode 11 72 12 [3,1,11,6,0,5,8,10,7,2] [] [] t174697 = true := by
  decide +kernel
def t174696 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t174696_ok : checkTreeNode 11 72 12 [3,1,0,6,0,5,8,10,7,2] [11] [] t174696 = true := by
  decide +kernel
def t174695 : CertTree := (.branch false t201247 [(2,t201248)])
theorem t174695_ok : checkTreeNode 11 72 12 [3,1,0,6,10,5,8,11,7,2] [] [] t174695 = true := by
  dsimp only [t174695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201247_ok,t201248_ok]
  decide +kernel
def t174694 : CertTree := (.conflictDup 0 3 4 6)
theorem t174694_ok : checkTreeNode 11 72 12 [3,1,11,6,10,5,8,0,7,2] [] [] t174694 = true := by
  decide +kernel
def t174693 : CertTree := (.branch false t201244 [(2,t201245),(7,t201246)])
theorem t174693_ok : checkTreeNode 11 72 12 [3,1,0,6,10,5,8,0,7,2] [11] [] t174693 = true := by
  dsimp only [t174693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201244_ok,t201245_ok,t201246_ok]
  decide +kernel
def t174692 : CertTree := (.branch false t201241 [(4,t201242),(7,t201243)])
theorem t174692_ok : checkTreeNode 11 72 12 [3,1,10,6,0,5,8,0,7,2] [] [] t174692 = true := by
  dsimp only [t174692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201241_ok,t201242_ok,t201243_ok]
  decide +kernel
def t174691 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t174691_ok : checkTreeNode 11 72 12 [3,1,0,6,0,5,8,11,7,2] [10] [] t174691 = true := by
  decide +kernel
def t174690 : CertTree := (.branch false t201238 [(2,t201239),(7,t201240)])
theorem t174690_ok : checkTreeNode 11 72 12 [3,1,0,6,11,5,8,0,7,2] [10] [] t174690 = true := by
  dsimp only [t174690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201238_ok,t201239_ok,t201240_ok]
  decide +kernel
def t174689 : CertTree := (.dual 4 [(1,p 0x1521071a2948)] [])
theorem t174689_ok : checkTreeNode 11 72 12 [3,1,11,6,0,5,8,0,7,2] [10] [] t174689 = true := by
  decide +kernel
def t174688 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t174688_ok : checkTreeNode 11 72 12 [3,1,0,6,0,5,8,0,7,2] [11,10] [] t174688 = true := by
  decide +kernel
def t174687 : CertTree := (.branch false t201236 [(2,t201237)])
theorem t174687_ok : checkTreeNode 11 72 12 [3,1,0,6,8,5,10,11,7,2] [] [] t174687 = true := by
  dsimp only [t174687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201236_ok,t201237_ok]
  decide +kernel
def t174686 : CertTree := (.conflictDup 0 3 5 7)
theorem t174686_ok : checkTreeNode 11 72 12 [3,1,11,6,8,5,10,0,7,2] [] [] t174686 = true := by
  decide +kernel
def t174685 : CertTree := (.branch false t201233 [(2,t201234),(7,t201235)])
theorem t174685_ok : checkTreeNode 11 72 12 [3,1,0,6,8,5,10,0,7,2] [11] [] t174685 = true := by
  dsimp only [t174685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201233_ok,t201234_ok,t201235_ok]
  decide +kernel
def t174684 : CertTree := (.branch false t201230 [(2,t201231),(6,t201232)])
theorem t174684_ok : checkTreeNode 11 72 12 [3,1,0,6,8,5,0,11,7,2] [10] [] t174684 = true := by
  dsimp only [t174684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201230_ok,t201231_ok,t201232_ok]
  decide +kernel
def t174683 : CertTree := (.branch false t201227 [(2,t201228),(7,t201229)])
theorem t174683_ok : checkTreeNode 11 72 12 [3,1,0,6,8,5,11,0,7,2] [10] [] t174683 = true := by
  dsimp only [t174683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201227_ok,t201228_ok,t201229_ok]
  decide +kernel
def t174682 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t174682_ok : checkTreeNode 11 72 12 [3,1,11,6,8,5,0,0,7,2] [10] [] t174682 = true := by
  decide +kernel
def t174681 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t174681_ok : checkTreeNode 11 72 12 [3,1,0,6,8,5,0,0,7,2] [11,10] [] t174681 = true := by
  decide +kernel
def t174680 : CertTree := (.conflictDup 3 5 7 10)
theorem t174680_ok : checkTreeNode 11 72 12 [3,1,0,6,11,5,9,7,8,2] [] [] t174680 = true := by
  decide +kernel
def t174679 : CertTree := (.conflictDup 2 4 7 10)
theorem t174679_ok : checkTreeNode 11 72 12 [3,1,11,6,0,5,9,7,8,2] [] [] t174679 = true := by
  decide +kernel
def t174678 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t174678_ok : checkTreeNode 11 72 12 [3,1,0,6,0,5,9,7,8,2] [11] [] t174678 = true := by
  decide +kernel
def t174677 : CertTree := (.branch false t201225 [(2,t201226)])
theorem t174677_ok : checkTreeNode 11 72 12 [3,1,0,6,8,5,10,7,9,2] [] [] t174677 = true := by
  dsimp only [t174677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201225_ok,t201226_ok]
  decide +kernel
def t174676 : CertTree := (.branch false t201222 [(2,t201223),(6,t201224)])
theorem t174676_ok : checkTreeNode 11 72 12 [3,1,0,6,8,5,0,7,9,2] [10] [] t174676 = true := by
  dsimp only [t174676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201222_ok,t201223_ok,t201224_ok]
  decide +kernel
def t174675 : CertTree := (.conflictDup 3 5 7 9)
theorem t174675_ok : checkTreeNode 11 72 12 [3,1,0,6,11,5,7,9,8,2] [] [] t174675 = true := by
  decide +kernel
def t174674 : CertTree := (.conflictDup 2 4 7 9)
theorem t174674_ok : checkTreeNode 11 72 12 [3,1,11,6,0,5,7,9,8,2] [] [] t174674 = true := by
  decide +kernel
def t174673 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t174673_ok : checkTreeNode 11 72 12 [3,1,0,6,0,5,7,9,8,2] [11] [] t174673 = true := by
  decide +kernel
def t174672 : CertTree := (.conflictDup 4 7 7 10)
theorem t174672_ok : checkTreeNode 11 72 12 [3,1,0,6,9,5,7,11,8,2] [] [] t174672 = true := by
  decide +kernel
def t174671 : CertTree := (.conflictDup 1 3 5 7)
theorem t174671_ok : checkTreeNode 11 72 12 [3,1,11,6,9,5,7,0,8,2] [] [] t174671 = true := by
  decide +kernel
def t174670 : CertTree := (.advance 5 7 t201221)
theorem t174670_ok : checkTreeNode 11 72 12 [3,1,0,6,9,5,7,0,8,2] [11] [] t174670 = true := by
  dsimp only [t174670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201221_ok]
  decide +kernel
def t174669 : CertTree := (.advance 4 6 t201220)
theorem t174669_ok : checkTreeNode 11 72 12 [3,1,0,6,7,5,11,9,8,2] [] [] t174669 = true := by
  dsimp only [t174669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201220_ok]
  decide +kernel
def t174668 : CertTree := (.conflictDup 2 4 7 9)
theorem t174668_ok : checkTreeNode 11 72 12 [3,1,11,6,7,5,0,9,8,2] [] [] t174668 = true := by
  decide +kernel
def t174667 : CertTree := (.dual 5 [(1,p 0x2239cc24418818c2),(2,p 0x39ce)] [])
theorem t174667_ok : checkTreeNode 11 72 12 [3,1,0,6,7,5,0,9,8,2] [11] [] t174667 = true := by
  decide +kernel
def t174666 : CertTree := (.conflictDup 4 7 7 10)
theorem t174666_ok : checkTreeNode 11 72 12 [3,1,0,6,7,5,9,11,8,2] [] [] t174666 = true := by
  decide +kernel
def t174665 : CertTree := (.conflictDup 0 4 4 7)
theorem t174665_ok : checkTreeNode 11 72 12 [3,1,11,6,7,5,9,0,8,2] [] [] t174665 = true := by
  decide +kernel
def t174664 : CertTree := (.dual 10000 [(3333,p 0x42101c318818c2),(6667,p 0x4210)] [])
theorem t174664_ok : checkTreeNode 11 72 12 [3,1,0,6,7,5,9,0,8,2] [11] [] t174664 = true := by
  decide +kernel
def t140017 : CertTree := (.conflictDup 5 7 7 9)
theorem t140017_ok : checkTreeNode 11 72 11 [3,1,0,0,6,5,10,8,7,2] [] [] t140017 = true := by
  decide +kernel
def t140016 : CertTree := (.advance 4 6 t174712)
theorem t140016_ok : checkTreeNode 11 72 11 [3,1,0,10,6,5,0,8,7,2] [] [] t140016 = true := by
  dsimp only [t140016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174712_ok]
  decide +kernel
def t140015 : CertTree := (.conflictDup 1 3 4 6)
theorem t140015_ok : checkTreeNode 11 72 11 [3,1,10,0,6,5,0,8,7,2] [] [] t140015 = true := by
  decide +kernel
def t140014 : CertTree := (.dual 10000 [(1667,p 0x111ce60e728d1c318818c2),(1666,p 0x78e730b1c318818c2),(1667,p 0x2108)] [])
theorem t140014_ok : checkTreeNode 11 72 11 [3,1,0,0,6,5,0,8,7,2] [10] [] t140014 = true := by
  decide +kernel
def t140013 : CertTree := (.conflictDup 4 7 7 10)
theorem t140013_ok : checkTreeNode 11 72 11 [3,1,0,0,6,5,8,10,7,2] [] [] t140013 = true := by
  decide +kernel
def t140012 : CertTree := (.advance 4 6 t174711)
theorem t140012_ok : checkTreeNode 11 72 11 [3,1,0,10,6,5,8,0,7,2] [] [] t140012 = true := by
  dsimp only [t140012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174711_ok]
  decide +kernel
def t140011 : CertTree := (.conflictDup 1 3 4 6)
theorem t140011_ok : checkTreeNode 11 72 11 [3,1,10,0,6,5,8,0,7,2] [] [] t140011 = true := by
  decide +kernel
def t140010 : CertTree := (.dual 9 [(2,p 0xa90838b1c318818c2),(1,p 0x10840b1c318818c2)] [])
theorem t140010_ok : checkTreeNode 11 72 11 [3,1,0,0,6,5,8,0,7,2] [10] [] t140010 = true := by
  decide +kernel
def t140009 : CertTree := (.conflictDup 3 6 7 10)
theorem t140009_ok : checkTreeNode 11 72 11 [3,1,0,8,6,5,0,10,7,2] [] [] t140009 = true := by
  decide +kernel
def t140008 : CertTree := (.advance 4 6 t174710)
theorem t140008_ok : checkTreeNode 11 72 11 [3,1,0,8,6,5,10,0,7,2] [] [] t140008 = true := by
  dsimp only [t140008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174710_ok]
  decide +kernel
def t140007 : CertTree := (.conflictDup 1 3 4 6)
theorem t140007_ok : checkTreeNode 11 72 11 [3,1,10,8,6,5,0,0,7,2] [] [] t140007 = true := by
  decide +kernel
def t140006 : CertTree := (.dual 2 [(1,p 0x111ce70e18c4),(1,p 0x2239ce)] [])
theorem t140006_ok : checkTreeNode 11 72 11 [3,1,0,8,6,5,0,0,7,2] [10] [] t140006 = true := by
  decide +kernel
def t140005 : CertTree := (.advance 4 6 t174709)
theorem t140005_ok : checkTreeNode 11 72 11 [3,1,0,0,6,5,9,7,8,2] [] [] t140005 = true := by
  dsimp only [t140005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174709_ok]
  decide +kernel
def t140004 : CertTree := (.conflictDup 0 3 8 10)
theorem t140004_ok : checkTreeNode 11 72 11 [3,1,8,0,6,5,0,7,10,2] [] [] t140004 = true := by
  decide +kernel
def t140003 : CertTree := (.advance 4 6 t174708)
theorem t140003_ok : checkTreeNode 11 72 11 [3,1,8,0,6,5,10,7,0,2] [] [] t140003 = true := by
  dsimp only [t140003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174708_ok]
  decide +kernel
def t140002 : CertTree := (.dual 10 [(2,p 0x2a525044839839ca),(1,p 0x5252)] [])
theorem t140002_ok : checkTreeNode 11 72 11 [3,1,8,10,6,5,0,7,0,2] [] [] t140002 = true := by
  decide +kernel
def t140001 : CertTree := (.dual 10001 [(1667,p 0x1529282241cc1ce51a2106),(1666,p 0x14948739c2908)] [])
theorem t140001_ok : checkTreeNode 11 72 11 [3,1,8,0,6,5,0,7,0,2] [10] [] t140001 = true := by
  decide +kernel
def t140000 : CertTree := (.advance 4 6 t174707)
theorem t140000_ok : checkTreeNode 11 72 11 [3,1,0,0,6,5,7,9,8,2] [] [] t140000 = true := by
  dsimp only [t140000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174707_ok]
  decide +kernel
def t139999 : CertTree := (.advance 4 6 t174706)
theorem t139999_ok : checkTreeNode 11 72 11 [3,1,0,9,6,5,7,0,8,2] [] [] t139999 = true := by
  dsimp only [t139999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174706_ok]
  decide +kernel
def t139998 : CertTree := (.advance 4 6 t174705)
theorem t139998_ok : checkTreeNode 11 72 11 [3,1,9,0,6,5,7,8,0,2] [] [] t139998 = true := by
  dsimp only [t139998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174705_ok]
  decide +kernel
def t139997 : CertTree := (.conflictDup 5 7 8 10)
theorem t139997_ok : checkTreeNode 11 72 11 [3,1,0,8,6,5,7,9,10,2] [] [] t139997 = true := by
  decide +kernel
def t139996 : CertTree := (.conflictDup 2 4 4 7)
theorem t139996_ok : checkTreeNode 11 72 11 [3,1,10,8,6,5,7,9,0,2] [] [] t139996 = true := by
  decide +kernel
def t139995 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t139995_ok : checkTreeNode 11 72 11 [3,1,0,8,6,5,7,9,0,2] [10] [] t139995 = true := by
  decide +kernel
def t139994 : CertTree := (.advance 4 6 t174704)
theorem t139994_ok : checkTreeNode 11 72 11 [3,1,0,7,6,5,0,9,8,2] [] [] t139994 = true := by
  dsimp only [t139994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174704_ok]
  decide +kernel
def t139993 : CertTree := (.advance 4 6 t174703)
theorem t139993_ok : checkTreeNode 11 72 11 [3,1,0,7,6,5,9,0,8,2] [] [] t139993 = true := by
  dsimp only [t139993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174703_ok]
  decide +kernel
def t139992 : CertTree := (.conflictDup 4 7 7 10)
theorem t139992_ok : checkTreeNode 11 72 11 [3,1,0,7,6,5,9,8,10,2] [] [] t139992 = true := by
  decide +kernel
def t139991 : CertTree := (.conflictDup 2 4 6 8)
theorem t139991_ok : checkTreeNode 11 72 11 [3,1,10,7,6,5,9,8,0,2] [] [] t139991 = true := by
  decide +kernel
def t139990 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t139990_ok : checkTreeNode 11 72 11 [3,1,0,7,6,5,9,8,0,2] [10] [] t139990 = true := by
  decide +kernel
def t139989 : CertTree := (.conflictDup 5 7 7 9)
theorem t139989_ok : checkTreeNode 11 72 11 [3,1,0,6,0,5,10,8,7,2] [] [] t139989 = true := by
  decide +kernel
def t139988 : CertTree := (.conflictDup 4 6 7 9)
theorem t139988_ok : checkTreeNode 11 72 11 [3,1,0,6,10,5,0,8,7,2] [] [] t139988 = true := by
  decide +kernel
def t139987 : CertTree := (.conflictDup 1 4 7 10)
theorem t139987_ok : checkTreeNode 11 72 11 [3,1,10,6,0,5,0,8,7,2] [] [] t139987 = true := by
  decide +kernel
def t139986 : CertTree := (.branch false t174699 [(2,t174700),(4,t174701),(6,t174702)])
theorem t139986_ok : checkTreeNode 11 72 11 [3,1,0,6,0,5,0,8,7,2] [10] [] t139986 = true := by
  dsimp only [t139986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174699_ok,t174700_ok,t174701_ok,t174702_ok]
  decide +kernel
def t139985 : CertTree := (.branch false t174696 [(2,t174697),(4,t174698)])
theorem t139985_ok : checkTreeNode 11 72 11 [3,1,0,6,0,5,8,10,7,2] [] [] t139985 = true := by
  dsimp only [t139985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174696_ok,t174697_ok,t174698_ok]
  decide +kernel
def t139984 : CertTree := (.branch false t174693 [(2,t174694),(7,t174695)])
theorem t139984_ok : checkTreeNode 11 72 11 [3,1,0,6,10,5,8,0,7,2] [] [] t139984 = true := by
  dsimp only [t139984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174693_ok,t174694_ok,t174695_ok]
  decide +kernel
def t139983 : CertTree := (.advance 1 3 t174692)
theorem t139983_ok : checkTreeNode 11 72 11 [3,1,10,6,0,5,8,0,7,2] [] [] t139983 = true := by
  dsimp only [t139983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174692_ok]
  decide +kernel
def t139982 : CertTree := (.branch false t174688 [(2,t174689),(4,t174690),(7,t174691)])
theorem t139982_ok : checkTreeNode 11 72 11 [3,1,0,6,0,5,8,0,7,2] [10] [] t139982 = true := by
  dsimp only [t139982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174688_ok,t174689_ok,t174690_ok,t174691_ok]
  decide +kernel
def t139981 : CertTree := (.conflictDup 3 6 7 10)
theorem t139981_ok : checkTreeNode 11 72 11 [3,1,0,6,8,5,0,10,7,2] [] [] t139981 = true := by
  decide +kernel
def t139980 : CertTree := (.branch false t174685 [(2,t174686),(7,t174687)])
theorem t139980_ok : checkTreeNode 11 72 11 [3,1,0,6,8,5,10,0,7,2] [] [] t139980 = true := by
  dsimp only [t139980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174685_ok,t174686_ok,t174687_ok]
  decide +kernel
def t139979 : CertTree := (.conflictDup 0 3 3 5)
theorem t139979_ok : checkTreeNode 11 72 11 [3,1,10,6,8,5,0,0,7,2] [] [] t139979 = true := by
  decide +kernel
def t139978 : CertTree := (.branch false t174681 [(2,t174682),(6,t174683),(7,t174684)])
theorem t139978_ok : checkTreeNode 11 72 11 [3,1,0,6,8,5,0,0,7,2] [10] [] t139978 = true := by
  dsimp only [t139978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174681_ok,t174682_ok,t174683_ok,t174684_ok]
  decide +kernel
def t139977 : CertTree := (.branch false t174678 [(2,t174679),(4,t174680)])
theorem t139977_ok : checkTreeNode 11 72 11 [3,1,0,6,0,5,9,7,8,2] [] [] t139977 = true := by
  dsimp only [t139977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174678_ok,t174679_ok,t174680_ok]
  decide +kernel
def t139976 : CertTree := (.conflictDup 3 5 7 9)
theorem t139976_ok : checkTreeNode 11 72 11 [3,1,0,6,10,5,8,7,9,2] [] [] t139976 = true := by
  decide +kernel
def t139975 : CertTree := (.conflictDup 1 3 8 10)
theorem t139975_ok : checkTreeNode 11 72 11 [3,1,10,6,0,5,8,7,9,2] [] [] t139975 = true := by
  decide +kernel
def t139974 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t139974_ok : checkTreeNode 11 72 11 [3,1,0,6,0,5,8,7,9,2] [10] [] t139974 = true := by
  decide +kernel
def t139973 : CertTree := (.advance 8 10 t174677)
theorem t139973_ok : checkTreeNode 11 72 11 [3,1,0,6,8,5,10,7,9,2] [] [] t139973 = true := by
  dsimp only [t139973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174677_ok]
  decide +kernel
def t139972 : CertTree := (.conflictDup 1 3 8 10)
theorem t139972_ok : checkTreeNode 11 72 11 [3,1,10,6,8,5,0,7,9,2] [] [] t139972 = true := by
  decide +kernel
def t139971 : CertTree := (.advance 8 10 t174676)
theorem t139971_ok : checkTreeNode 11 72 11 [3,1,0,6,8,5,0,7,9,2] [10] [] t139971 = true := by
  dsimp only [t139971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174676_ok]
  decide +kernel
def t139970 : CertTree := (.branch false t174673 [(2,t174674),(4,t174675)])
theorem t139970_ok : checkTreeNode 11 72 11 [3,1,0,6,0,5,7,9,8,2] [] [] t139970 = true := by
  dsimp only [t139970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174673_ok,t174674_ok,t174675_ok]
  decide +kernel
def t139969 : CertTree := (.branch false t174670 [(2,t174671),(7,t174672)])
theorem t139969_ok : checkTreeNode 11 72 11 [3,1,0,6,9,5,7,0,8,2] [] [] t139969 = true := by
  dsimp only [t139969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174670_ok,t174671_ok,t174672_ok]
  decide +kernel
def t139968 : CertTree := (.conflictDup 4 6 6 8)
theorem t139968_ok : checkTreeNode 11 72 11 [3,1,0,6,10,5,7,8,9,2] [] [] t139968 = true := by
  decide +kernel
def t139967 : CertTree := (.conflictDup 1 3 8 10)
theorem t139967_ok : checkTreeNode 11 72 11 [3,1,10,6,0,5,7,8,9,2] [] [] t139967 = true := by
  decide +kernel
def t139966 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t139966_ok : checkTreeNode 11 72 11 [3,1,0,6,0,5,7,8,9,2] [10] [] t139966 = true := by
  decide +kernel
def t139965 : CertTree := (.conflictDup 3 6 7 9)
theorem t139965_ok : checkTreeNode 11 72 11 [3,1,0,6,8,5,7,10,9,2] [] [] t139965 = true := by
  decide +kernel
def t139964 : CertTree := (.conflictDup 1 3 8 10)
theorem t139964_ok : checkTreeNode 11 72 11 [3,1,10,6,8,5,7,0,9,2] [] [] t139964 = true := by
  decide +kernel
def t139963 : CertTree := (.dual 2 [(1,p 0x21080e18c4),(1,p 0x4210)] [])
theorem t139963_ok : checkTreeNode 11 72 11 [3,1,0,6,8,5,7,0,9,2] [10] [] t139963 = true := by
  decide +kernel
def t139962 : CertTree := (.conflictDup 5 7 8 10)
theorem t139962_ok : checkTreeNode 11 72 11 [3,1,0,6,8,5,7,9,10,2] [] [] t139962 = true := by
  decide +kernel
def t139961 : CertTree := (.conflictDup 2 4 6 8)
theorem t139961_ok : checkTreeNode 11 72 11 [3,1,10,6,8,5,7,9,0,2] [] [] t139961 = true := by
  decide +kernel
def t139960 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t139960_ok : checkTreeNode 11 72 11 [3,1,0,6,8,5,7,9,0,2] [10] [] t139960 = true := by
  decide +kernel
def t139959 : CertTree := (.branch false t174667 [(2,t174668),(6,t174669)])
theorem t139959_ok : checkTreeNode 11 72 11 [3,1,0,6,7,5,0,9,8,2] [] [] t139959 = true := by
  dsimp only [t139959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174667_ok,t174668_ok,t174669_ok]
  decide +kernel
def t139958 : CertTree := (.branch false t174664 [(2,t174665),(7,t174666)])
theorem t139958_ok : checkTreeNode 11 72 11 [3,1,0,6,7,5,9,0,8,2] [] [] t139958 = true := by
  dsimp only [t139958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174664_ok,t174665_ok,t174666_ok]
  decide +kernel
def t139957 : CertTree := (.conflictDup 3 6 6 8)
theorem t139957_ok : checkTreeNode 11 72 11 [3,1,0,6,7,5,10,8,9,2] [] [] t139957 = true := by
  decide +kernel
def t139956 : CertTree := (.conflictDup 1 3 8 10)
theorem t139956_ok : checkTreeNode 11 72 11 [3,1,10,6,7,5,0,8,9,2] [] [] t139956 = true := by
  decide +kernel
def t139955 : CertTree := (.dual 10002 [(1667,p 0x2239cc24418820c2),(5000,p 0x39ce)] [])
theorem t139955_ok : checkTreeNode 11 72 11 [3,1,0,6,7,5,0,8,9,2] [10] [] t139955 = true := by
  decide +kernel
def t139954 : CertTree := (.conflictDup 4 6 8 10)
theorem t139954_ok : checkTreeNode 11 72 11 [3,1,0,6,7,5,9,8,10,2] [] [] t139954 = true := by
  decide +kernel
def t139953 : CertTree := (.conflictDup 1 4 6 8)
theorem t139953_ok : checkTreeNode 11 72 11 [3,1,10,6,7,5,9,8,0,2] [] [] t139953 = true := by
  decide +kernel
def t139952 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t139952_ok : checkTreeNode 11 72 11 [3,1,0,6,7,5,9,8,0,2] [10] [] t139952 = true := by
  decide +kernel
def t100871 : CertTree := (.branch false t140014 [(2,t140015),(3,t140016),(6,t140017)])
theorem t100871_ok : checkTreeNode 11 72 10 [3,1,0,0,6,5,0,8,7,2] [] [] t100871 = true := by
  dsimp only [t100871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140014_ok,t140015_ok,t140016_ok,t140017_ok]
  decide +kernel
def t100870 : CertTree := (.branch false t140010 [(2,t140011),(3,t140012),(7,t140013)])
theorem t100870_ok : checkTreeNode 11 72 10 [3,1,0,0,6,5,8,0,7,2] [] [] t100870 = true := by
  dsimp only [t100870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140010_ok,t140011_ok,t140012_ok,t140013_ok]
  decide +kernel
def t100869 : CertTree := (.branch false t140006 [(2,t140007),(6,t140008),(7,t140009)])
theorem t100869_ok : checkTreeNode 11 72 10 [3,1,0,8,6,5,0,0,7,2] [] [] t100869 = true := by
  dsimp only [t100869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140006_ok,t140007_ok,t140008_ok,t140009_ok]
  decide +kernel
def t100868 : CertTree := (.advance 8 10 t140005)
theorem t100868_ok : checkTreeNode 11 72 10 [3,1,0,0,6,5,9,7,8,2] [] [] t100868 = true := by
  dsimp only [t100868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140005_ok]
  decide +kernel
def t100867 : CertTree := (.conflictDup 3 5 7 9)
theorem t100867_ok : checkTreeNode 11 72 10 [3,1,0,9,6,5,0,7,8,2] [] [] t100867 = true := by
  decide +kernel
def t100866 : CertTree := (.conflictDup 1 3 8 10)
theorem t100866_ok : checkTreeNode 11 72 10 [3,1,9,0,6,5,0,7,8,2] [] [] t100866 = true := by
  decide +kernel
def t100865 : CertTree := (.dual 2 [(1,p 0x3c739848e18c4),(1,p 0x2108)] [])
theorem t100865_ok : checkTreeNode 11 72 10 [3,1,0,0,6,5,0,7,8,2] [9] [] t100865 = true := by
  decide +kernel
def t100864 : CertTree := (.conflictDup 4 6 8 10)
theorem t100864_ok : checkTreeNode 11 72 10 [3,1,0,0,6,5,8,7,9,2] [] [] t100864 = true := by
  decide +kernel
def t100863 : CertTree := (.conflictDup 3 5 6 8)
theorem t100863_ok : checkTreeNode 11 72 10 [3,1,0,9,6,5,8,7,0,2] [] [] t100863 = true := by
  decide +kernel
def t100862 : CertTree := (.conflictDup 0 3 5 7)
theorem t100862_ok : checkTreeNode 11 72 10 [3,1,9,0,6,5,8,7,0,2] [] [] t100862 = true := by
  decide +kernel
def t100861 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t100861_ok : checkTreeNode 11 72 10 [3,1,0,0,6,5,8,7,0,2] [9] [] t100861 = true := by
  decide +kernel
def t100860 : CertTree := (.conflictDup 4 6 8 10)
theorem t100860_ok : checkTreeNode 11 72 10 [3,1,0,8,6,5,0,7,9,2] [] [] t100860 = true := by
  decide +kernel
def t100859 : CertTree := (.conflictDup 3 5 5 7)
theorem t100859_ok : checkTreeNode 11 72 10 [3,1,0,8,6,5,9,7,0,2] [] [] t100859 = true := by
  decide +kernel
def t100858 : CertTree := (.dual 5001 [(278,p 0x54a4a0a90730839439c8),(833,p 0x1529282239cc)] [])
theorem t100858_ok : checkTreeNode 11 72 10 [3,1,9,8,6,5,0,7,0,2] [] [] t100858 = true := by
  decide +kernel
def t100857 : CertTree := (.dual 5001 [(278,p 0x54a4a0a90730839439c82c518828c2),(833,p 0x1529282239cc1c318818c2)] [])
theorem t100857_ok : checkTreeNode 11 72 10 [3,1,0,8,6,5,0,7,0,2] [9] [] t100857 = true := by
  decide +kernel
def t100856 : CertTree := (.branch false t140001 [(3,t140002),(6,t140003),(8,t140004)])
theorem t100856_ok : checkTreeNode 11 72 10 [3,1,8,0,6,5,0,7,0,2] [] [] t100856 = true := by
  dsimp only [t100856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140001_ok,t140002_ok,t140003_ok,t140004_ok]
  decide +kernel
def t100855 : CertTree := (.advance 8 10 t140000)
theorem t100855_ok : checkTreeNode 11 72 10 [3,1,0,0,6,5,7,9,8,2] [] [] t100855 = true := by
  dsimp only [t100855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140000_ok]
  decide +kernel
def t100854 : CertTree := (.advance 8 10 t139999)
theorem t100854_ok : checkTreeNode 11 72 10 [3,1,0,9,6,5,7,0,8,2] [] [] t100854 = true := by
  dsimp only [t100854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139999_ok]
  decide +kernel
def t100853 : CertTree := (.conflictDup 1 3 8 10)
theorem t100853_ok : checkTreeNode 11 72 10 [3,1,9,0,6,5,7,0,8,2] [] [] t100853 = true := by
  decide +kernel
def t100852 : CertTree := (.dual 10001 [(667,p 0x15290710830d1c318818c2),(2666,p 0x890838b1c318818c2),(2667,p 0x2108)] [])
theorem t100852_ok : checkTreeNode 11 72 10 [3,1,0,0,6,5,7,0,8,2] [9] [] t100852 = true := by
  decide +kernel
def t100851 : CertTree := (.conflictDup 4 6 8 10)
theorem t100851_ok : checkTreeNode 11 72 10 [3,1,0,0,6,5,7,8,9,2] [] [] t100851 = true := by
  decide +kernel
def t100850 : CertTree := (.conflictDup 3 5 6 8)
theorem t100850_ok : checkTreeNode 11 72 10 [3,1,0,9,6,5,7,8,0,2] [] [] t100850 = true := by
  decide +kernel
def t100849 : CertTree := (.advance 1 3 t139998)
theorem t100849_ok : checkTreeNode 11 72 10 [3,1,9,0,6,5,7,8,0,2] [] [] t100849 = true := by
  dsimp only [t100849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139998_ok]
  decide +kernel
def t100848 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t100848_ok : checkTreeNode 11 72 10 [3,1,0,0,6,5,7,8,0,2] [9] [] t100848 = true := by
  decide +kernel
def t100847 : CertTree := (.conflictDup 4 6 8 10)
theorem t100847_ok : checkTreeNode 11 72 10 [3,1,0,8,6,5,7,0,9,2] [] [] t100847 = true := by
  decide +kernel
def t100846 : CertTree := (.branch false t139995 [(2,t139996),(8,t139997)])
theorem t100846_ok : checkTreeNode 11 72 10 [3,1,0,8,6,5,7,9,0,2] [] [] t100846 = true := by
  dsimp only [t100846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139995_ok,t139996_ok,t139997_ok]
  decide +kernel
def t100845 : CertTree := (.conflictDup 1 4 4 7)
theorem t100845_ok : checkTreeNode 11 72 10 [3,1,9,8,6,5,7,0,0,2] [] [] t100845 = true := by
  decide +kernel
def t100844 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t100844_ok : checkTreeNode 11 72 10 [3,1,0,8,6,5,7,0,0,2] [9] [] t100844 = true := by
  decide +kernel
def t100843 : CertTree := (.advance 8 10 t139994)
theorem t100843_ok : checkTreeNode 11 72 10 [3,1,0,7,6,5,0,9,8,2] [] [] t100843 = true := by
  dsimp only [t100843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139994_ok]
  decide +kernel
def t100842 : CertTree := (.advance 8 10 t139993)
theorem t100842_ok : checkTreeNode 11 72 10 [3,1,0,7,6,5,9,0,8,2] [] [] t100842 = true := by
  dsimp only [t100842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139993_ok]
  decide +kernel
def t100841 : CertTree := (.conflictDup 1 3 8 10)
theorem t100841_ok : checkTreeNode 11 72 10 [3,1,9,7,6,5,0,0,8,2] [] [] t100841 = true := by
  decide +kernel
def t100840 : CertTree := (.dual 10001 [(556,p 0x1554839839ca2c518828c2),(555,p 0x1544739839ca2c518828c2),(3889,p 0x2239ce)] [])
theorem t100840_ok : checkTreeNode 11 72 10 [3,1,0,7,6,5,0,0,8,2] [9] [] t100840 = true := by
  decide +kernel
def t100839 : CertTree := (.conflictDup 4 6 8 10)
theorem t100839_ok : checkTreeNode 11 72 10 [3,1,0,7,6,5,0,8,9,2] [] [] t100839 = true := by
  decide +kernel
def t100838 : CertTree := (.branch false t139990 [(2,t139991),(8,t139992)])
theorem t100838_ok : checkTreeNode 11 72 10 [3,1,0,7,6,5,9,8,0,2] [] [] t100838 = true := by
  dsimp only [t100838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139990_ok,t139991_ok,t139992_ok]
  decide +kernel
def t100837 : CertTree := (.conflictDup 0 3 3 5)
theorem t100837_ok : checkTreeNode 11 72 10 [3,1,9,7,6,5,0,8,0,2] [] [] t100837 = true := by
  decide +kernel
def t100836 : CertTree := (.dual 5001 [(278,p 0x54a4a0a90730839439c82c518828c2),(833,p 0x1529282239cc1c318818c2)] [])
theorem t100836_ok : checkTreeNode 11 72 10 [3,1,0,7,6,5,0,8,0,2] [9] [] t100836 = true := by
  decide +kernel
def t100835 : CertTree := (.branch false t139986 [(2,t139987),(4,t139988),(6,t139989)])
theorem t100835_ok : checkTreeNode 11 72 10 [3,1,0,6,0,5,0,8,7,2] [] [] t100835 = true := by
  dsimp only [t100835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139986_ok,t139987_ok,t139988_ok,t139989_ok]
  decide +kernel
def t100834 : CertTree := (.branch false t139982 [(2,t139983),(4,t139984),(7,t139985)])
theorem t100834_ok : checkTreeNode 11 72 10 [3,1,0,6,0,5,8,0,7,2] [] [] t100834 = true := by
  dsimp only [t100834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139982_ok,t139983_ok,t139984_ok,t139985_ok]
  decide +kernel
def t100833 : CertTree := (.branch false t139978 [(2,t139979),(6,t139980),(7,t139981)])
theorem t100833_ok : checkTreeNode 11 72 10 [3,1,0,6,8,5,0,0,7,2] [] [] t100833 = true := by
  dsimp only [t100833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139978_ok,t139979_ok,t139980_ok,t139981_ok]
  decide +kernel
def t100832 : CertTree := (.advance 8 10 t139977)
theorem t100832_ok : checkTreeNode 11 72 10 [3,1,0,6,0,5,9,7,8,2] [] [] t100832 = true := by
  dsimp only [t100832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139977_ok]
  decide +kernel
def t100831 : CertTree := (.conflictDup 3 5 7 9)
theorem t100831_ok : checkTreeNode 11 72 10 [3,1,0,6,9,5,0,7,8,2] [] [] t100831 = true := by
  decide +kernel
def t100830 : CertTree := (.conflictDup 1 3 8 10)
theorem t100830_ok : checkTreeNode 11 72 10 [3,1,9,6,0,5,0,7,8,2] [] [] t100830 = true := by
  decide +kernel
def t100829 : CertTree := (.dual 10002 [(1667,p 0x1120e61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t100829_ok : checkTreeNode 11 72 10 [3,1,0,6,0,5,0,7,8,2] [9] [] t100829 = true := by
  decide +kernel
def t100828 : CertTree := (.branch false t139974 [(2,t139975),(4,t139976)])
theorem t100828_ok : checkTreeNode 11 72 10 [3,1,0,6,0,5,8,7,9,2] [] [] t100828 = true := by
  dsimp only [t100828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139974_ok,t139975_ok,t139976_ok]
  decide +kernel
def t100827 : CertTree := (.conflictDup 3 5 6 8)
theorem t100827_ok : checkTreeNode 11 72 10 [3,1,0,6,9,5,8,7,0,2] [] [] t100827 = true := by
  decide +kernel
def t100826 : CertTree := (.conflictDup 2 4 6 8)
theorem t100826_ok : checkTreeNode 11 72 10 [3,1,9,6,0,5,8,7,0,2] [] [] t100826 = true := by
  decide +kernel
def t100825 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t100825_ok : checkTreeNode 11 72 10 [3,1,0,6,0,5,8,7,0,2] [9] [] t100825 = true := by
  decide +kernel
def t100824 : CertTree := (.branch false t139971 [(2,t139972),(6,t139973)])
theorem t100824_ok : checkTreeNode 11 72 10 [3,1,0,6,8,5,0,7,9,2] [] [] t100824 = true := by
  dsimp only [t100824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139971_ok,t139972_ok,t139973_ok]
  decide +kernel
def t100823 : CertTree := (.conflictDup 3 5 5 7)
theorem t100823_ok : checkTreeNode 11 72 10 [3,1,0,6,8,5,9,7,0,2] [] [] t100823 = true := by
  decide +kernel
def t100822 : CertTree := (.conflictDup 0 3 4 6)
theorem t100822_ok : checkTreeNode 11 72 10 [3,1,9,6,8,5,0,7,0,2] [] [] t100822 = true := by
  decide +kernel
def t100821 : CertTree := (.dual 6 [(1,p 0x2a52504c839839ca24418820c2)] [])
theorem t100821_ok : checkTreeNode 11 72 10 [3,1,0,6,8,5,0,7,0,2] [9] [] t100821 = true := by
  decide +kernel
def t100820 : CertTree := (.advance 8 10 t139970)
theorem t100820_ok : checkTreeNode 11 72 10 [3,1,0,6,0,5,7,9,8,2] [] [] t100820 = true := by
  dsimp only [t100820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139970_ok]
  decide +kernel
def t100819 : CertTree := (.advance 8 10 t139969)
theorem t100819_ok : checkTreeNode 11 72 10 [3,1,0,6,9,5,7,0,8,2] [] [] t100819 = true := by
  dsimp only [t100819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139969_ok]
  decide +kernel
def t100818 : CertTree := (.conflictDup 1 3 8 10)
theorem t100818_ok : checkTreeNode 11 72 10 [3,1,9,6,0,5,7,0,8,2] [] [] t100818 = true := by
  decide +kernel
def t100817 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t100817_ok : checkTreeNode 11 72 10 [3,1,0,6,0,5,7,0,8,2] [9] [] t100817 = true := by
  decide +kernel
def t100816 : CertTree := (.branch false t139966 [(2,t139967),(4,t139968)])
theorem t100816_ok : checkTreeNode 11 72 10 [3,1,0,6,0,5,7,8,9,2] [] [] t100816 = true := by
  dsimp only [t100816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139966_ok,t139967_ok,t139968_ok]
  decide +kernel
def t100815 : CertTree := (.conflictDup 3 5 6 8)
theorem t100815_ok : checkTreeNode 11 72 10 [3,1,0,6,9,5,7,8,0,2] [] [] t100815 = true := by
  decide +kernel
def t100814 : CertTree := (.conflictDup 2 4 6 8)
theorem t100814_ok : checkTreeNode 11 72 10 [3,1,9,6,0,5,7,8,0,2] [] [] t100814 = true := by
  decide +kernel
def t100813 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t100813_ok : checkTreeNode 11 72 10 [3,1,0,6,0,5,7,8,0,2] [9] [] t100813 = true := by
  decide +kernel
def t100812 : CertTree := (.branch false t139963 [(2,t139964),(7,t139965)])
theorem t100812_ok : checkTreeNode 11 72 10 [3,1,0,6,8,5,7,0,9,2] [] [] t100812 = true := by
  dsimp only [t100812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139963_ok,t139964_ok,t139965_ok]
  decide +kernel
def t100811 : CertTree := (.branch false t139960 [(2,t139961),(8,t139962)])
theorem t100811_ok : checkTreeNode 11 72 10 [3,1,0,6,8,5,7,9,0,2] [] [] t100811 = true := by
  dsimp only [t100811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139960_ok,t139961_ok,t139962_ok]
  decide +kernel
def t100810 : CertTree := (.conflictDup 0 3 4 6)
theorem t100810_ok : checkTreeNode 11 72 10 [3,1,9,6,8,5,7,0,0,2] [] [] t100810 = true := by
  decide +kernel
def t100809 : CertTree := (.dual 9997 [(714,p 0x555290714830a41442083c718830c2),(715,p 0x264210)] [])
theorem t100809_ok : checkTreeNode 11 72 10 [3,1,0,6,8,5,7,0,0,2] [9] [] t100809 = true := by
  decide +kernel
def t100808 : CertTree := (.advance 8 10 t139959)
theorem t100808_ok : checkTreeNode 11 72 10 [3,1,0,6,7,5,0,9,8,2] [] [] t100808 = true := by
  dsimp only [t100808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139959_ok]
  decide +kernel
def t100807 : CertTree := (.advance 8 10 t139958)
theorem t100807_ok : checkTreeNode 11 72 10 [3,1,0,6,7,5,9,0,8,2] [] [] t100807 = true := by
  dsimp only [t100807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139958_ok]
  decide +kernel
def t100806 : CertTree := (.conflictDup 1 3 8 10)
theorem t100806_ok : checkTreeNode 11 72 10 [3,1,9,6,7,5,0,0,8,2] [] [] t100806 = true := by
  decide +kernel
def t100805 : CertTree := (.dual 10001 [(556,p 0x1554839839ca2c518828c2),(555,p 0x1544739839ca2c518828c2),(3889,p 0x2239ce)] [])
theorem t100805_ok : checkTreeNode 11 72 10 [3,1,0,6,7,5,0,0,8,2] [9] [] t100805 = true := by
  decide +kernel
def t100804 : CertTree := (.branch false t139955 [(2,t139956),(6,t139957)])
theorem t100804_ok : checkTreeNode 11 72 10 [3,1,0,6,7,5,0,8,9,2] [] [] t100804 = true := by
  dsimp only [t100804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139955_ok,t139956_ok,t139957_ok]
  decide +kernel
def t100803 : CertTree := (.branch false t139952 [(2,t139953),(8,t139954)])
theorem t100803_ok : checkTreeNode 11 72 10 [3,1,0,6,7,5,9,8,0,2] [] [] t100803 = true := by
  dsimp only [t100803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139952_ok,t139953_ok,t139954_ok]
  decide +kernel
def t100802 : CertTree := (.conflictDup 0 3 3 5)
theorem t100802_ok : checkTreeNode 11 72 10 [3,1,9,6,7,5,0,8,0,2] [] [] t100802 = true := by
  decide +kernel
def t100801 : CertTree := (.dual 9999 [(667,p 0x54a4a0a94730939441c834618830c2),(166,p 0x54a4a0990730839439c834618830c2)] [])
theorem t100801_ok : checkTreeNode 11 72 10 [3,1,0,6,7,5,0,8,0,2] [9] [] t100801 = true := by
  decide +kernel
def t62277 : CertTree := (.advance 8 10 t100871)
theorem t62277_ok : checkTreeNode 11 72 9 [3,1,0,0,6,5,0,8,7,2] [] [] t62277 = true := by
  dsimp only [t62277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100871_ok]
  decide +kernel
def t62276 : CertTree := (.advance 8 10 t100870)
theorem t62276_ok : checkTreeNode 11 72 9 [3,1,0,0,6,5,8,0,7,2] [] [] t62276 = true := by
  dsimp only [t62276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100870_ok]
  decide +kernel
def t62275 : CertTree := (.advance 8 10 t100869)
theorem t62275_ok : checkTreeNode 11 72 9 [3,1,0,8,6,5,0,0,7,2] [] [] t62275 = true := by
  dsimp only [t62275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100869_ok]
  decide +kernel
def t62274 : CertTree := (.conflictDup 1 3 8 10)
theorem t62274_ok : checkTreeNode 11 72 9 [3,1,8,0,6,5,0,0,7,2] [] [] t62274 = true := by
  decide +kernel
def t62273 : CertTree := (.dual 10000 [(3333,p 0x2a78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t62273_ok : checkTreeNode 11 72 9 [3,1,0,0,6,5,0,0,7,2] [8] [] t62273 = true := by
  decide +kernel
def t62272 : CertTree := (.branch false t100865 [(2,t100866),(3,t100867),(6,t100868)])
theorem t62272_ok : checkTreeNode 11 72 9 [3,1,0,0,6,5,0,7,8,2] [] [] t62272 = true := by
  dsimp only [t62272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100865_ok,t100866_ok,t100867_ok,t100868_ok]
  decide +kernel
def t62271 : CertTree := (.branch false t100861 [(2,t100862),(3,t100863),(8,t100864)])
theorem t62271_ok : checkTreeNode 11 72 9 [3,1,0,0,6,5,8,7,0,2] [] [] t62271 = true := by
  dsimp only [t62271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100861_ok,t100862_ok,t100863_ok,t100864_ok]
  decide +kernel
def t62270 : CertTree := (.branch false t100857 [(2,t100858),(6,t100859),(8,t100860)])
theorem t62270_ok : checkTreeNode 11 72 9 [3,1,0,8,6,5,0,7,0,2] [] [] t62270 = true := by
  dsimp only [t62270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100857_ok,t100858_ok,t100859_ok,t100860_ok]
  decide +kernel
def t62269 : CertTree := (.advance 1 3 t100856)
theorem t62269_ok : checkTreeNode 11 72 9 [3,1,8,0,6,5,0,7,0,2] [] [] t62269 = true := by
  dsimp only [t62269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100856_ok]
  decide +kernel
def t62268 : CertTree := (.dual 8 [(1,p 0xa94941120e60e728d24418818c2),(1,p 0x54a4a088e730d1c318818c2)] [])
theorem t62268_ok : checkTreeNode 11 72 9 [3,1,0,0,6,5,0,7,0,2] [8] [] t62268 = true := by
  decide +kernel
def t62267 : CertTree := (.branch false t100852 [(2,t100853),(3,t100854),(7,t100855)])
theorem t62267_ok : checkTreeNode 11 72 9 [3,1,0,0,6,5,7,0,8,2] [] [] t62267 = true := by
  dsimp only [t62267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100852_ok,t100853_ok,t100854_ok,t100855_ok]
  decide +kernel
def t62266 : CertTree := (.branch false t100848 [(2,t100849),(3,t100850),(8,t100851)])
theorem t62266_ok : checkTreeNode 11 72 9 [3,1,0,0,6,5,7,8,0,2] [] [] t62266 = true := by
  dsimp only [t62266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100848_ok,t100849_ok,t100850_ok,t100851_ok]
  decide +kernel
def t62265 : CertTree := (.branch false t100844 [(2,t100845),(7,t100846),(8,t100847)])
theorem t62265_ok : checkTreeNode 11 72 9 [3,1,0,8,6,5,7,0,0,2] [] [] t62265 = true := by
  dsimp only [t62265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100844_ok,t100845_ok,t100846_ok,t100847_ok]
  decide +kernel
def t62264 : CertTree := (.conflictDup 0 3 5 7)
theorem t62264_ok : checkTreeNode 11 72 9 [3,1,8,0,6,5,7,0,0,2] [] [] t62264 = true := by
  decide +kernel
def t62263 : CertTree := (.dual 20 [(1,p 0xaaa520e29061482913c718830c2),(2,p 0x2a990838b1c318818c2)] [])
theorem t62263_ok : checkTreeNode 11 72 9 [3,1,0,0,6,5,7,0,0,2] [8] [] t62263 = true := by
  decide +kernel
def t62262 : CertTree := (.branch false t100840 [(2,t100841),(6,t100842),(7,t100843)])
theorem t62262_ok : checkTreeNode 11 72 9 [3,1,0,7,6,5,0,0,8,2] [] [] t62262 = true := by
  dsimp only [t62262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100840_ok,t100841_ok,t100842_ok,t100843_ok]
  decide +kernel
def t62261 : CertTree := (.branch false t100836 [(2,t100837),(6,t100838),(8,t100839)])
theorem t62261_ok : checkTreeNode 11 72 9 [3,1,0,7,6,5,0,8,0,2] [] [] t62261 = true := by
  dsimp only [t62261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100836_ok,t100837_ok,t100838_ok,t100839_ok]
  decide +kernel
def t62260 : CertTree := (.conflictDup 3 5 5 7)
theorem t62260_ok : checkTreeNode 11 72 9 [3,1,0,7,6,5,8,0,0,2] [] [] t62260 = true := by
  decide +kernel
def t62259 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c8),(2,p 0x55554839839ca),(2,p 0x2aa9e39cc),(1,p 0xa4a439ce)] [])
theorem t62259_ok : checkTreeNode 11 72 9 [3,1,8,7,6,5,0,0,0,2] [] [] t62259 = true := by
  decide +kernel
def t62258 : CertTree := (.dual 9996 [(694,p 0xaaaa94730939441c834618830c2),(139,p 0xaaa890730839439c834618830c2),(834,p 0x264210)] [])
theorem t62258_ok : checkTreeNode 11 72 9 [3,1,0,7,6,5,0,0,0,2] [8] [] t62258 = true := by
  decide +kernel
def t62257 : CertTree := (.advance 8 10 t100835)
theorem t62257_ok : checkTreeNode 11 72 9 [3,1,0,6,0,5,0,8,7,2] [] [] t62257 = true := by
  dsimp only [t62257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100835_ok]
  decide +kernel
def t62256 : CertTree := (.advance 8 10 t100834)
theorem t62256_ok : checkTreeNode 11 72 9 [3,1,0,6,0,5,8,0,7,2] [] [] t62256 = true := by
  dsimp only [t62256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100834_ok]
  decide +kernel
def t62255 : CertTree := (.advance 8 10 t100833)
theorem t62255_ok : checkTreeNode 11 72 9 [3,1,0,6,8,5,0,0,7,2] [] [] t62255 = true := by
  dsimp only [t62255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100833_ok]
  decide +kernel
def t62254 : CertTree := (.conflictDup 1 3 8 10)
theorem t62254_ok : checkTreeNode 11 72 9 [3,1,8,6,0,5,0,0,7,2] [] [] t62254 = true := by
  decide +kernel
def t62253 : CertTree := (.dual 10002 [(1667,p 0x5511ce61a314824418820c2),(3333,p 0x44739c294a)] [])
theorem t62253_ok : checkTreeNode 11 72 9 [3,1,0,6,0,5,0,0,7,2] [8] [] t62253 = true := by
  decide +kernel
def t62252 : CertTree := (.branch false t100829 [(2,t100830),(4,t100831),(6,t100832)])
theorem t62252_ok : checkTreeNode 11 72 9 [3,1,0,6,0,5,0,7,8,2] [] [] t62252 = true := by
  dsimp only [t62252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100829_ok,t100830_ok,t100831_ok,t100832_ok]
  decide +kernel
def t62251 : CertTree := (.branch false t100825 [(2,t100826),(4,t100827),(8,t100828)])
theorem t62251_ok : checkTreeNode 11 72 9 [3,1,0,6,0,5,8,7,0,2] [] [] t62251 = true := by
  dsimp only [t62251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100825_ok,t100826_ok,t100827_ok,t100828_ok]
  decide +kernel
def t62250 : CertTree := (.branch false t100821 [(2,t100822),(6,t100823),(8,t100824)])
theorem t62250_ok : checkTreeNode 11 72 9 [3,1,0,6,8,5,0,7,0,2] [] [] t62250 = true := by
  dsimp only [t62250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100821_ok,t100822_ok,t100823_ok,t100824_ok]
  decide +kernel
def t62249 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t62249_ok : checkTreeNode 11 72 9 [3,1,8,6,0,5,0,7,0,2] [] [] t62249 = true := by
  decide +kernel
def t62248 : CertTree := (.dual 10004 [(455,p 0xa94941528e622394834518828c2),(909,p 0xa94941120e61a314824418820c2),(1363,p 0x14948739c294a)] [])
theorem t62248_ok : checkTreeNode 11 72 9 [3,1,0,6,0,5,0,7,0,2] [8] [] t62248 = true := by
  decide +kernel
def t62247 : CertTree := (.branch false t100817 [(2,t100818),(4,t100819),(7,t100820)])
theorem t62247_ok : checkTreeNode 11 72 9 [3,1,0,6,0,5,7,0,8,2] [] [] t62247 = true := by
  dsimp only [t62247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100817_ok,t100818_ok,t100819_ok,t100820_ok]
  decide +kernel
def t62246 : CertTree := (.branch false t100813 [(2,t100814),(4,t100815),(8,t100816)])
theorem t62246_ok : checkTreeNode 11 72 9 [3,1,0,6,0,5,7,8,0,2] [] [] t62246 = true := by
  dsimp only [t62246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100813_ok,t100814_ok,t100815_ok,t100816_ok]
  decide +kernel
def t62245 : CertTree := (.branch false t100809 [(2,t100810),(7,t100811),(8,t100812)])
theorem t62245_ok : checkTreeNode 11 72 9 [3,1,0,6,8,5,7,0,0,2] [] [] t62245 = true := by
  dsimp only [t62245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100809_ok,t100810_ok,t100811_ok,t100812_ok]
  decide +kernel
def t62244 : CertTree := (.conflictDup 0 3 5 7)
theorem t62244_ok : checkTreeNode 11 72 9 [3,1,8,6,0,5,7,0,0,2] [] [] t62244 = true := by
  decide +kernel
def t62243 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t62243_ok : checkTreeNode 11 72 9 [3,1,0,6,0,5,7,0,0,2] [8] [] t62243 = true := by
  decide +kernel
def t62242 : CertTree := (.branch false t100805 [(2,t100806),(6,t100807),(7,t100808)])
theorem t62242_ok : checkTreeNode 11 72 9 [3,1,0,6,7,5,0,0,8,2] [] [] t62242 = true := by
  dsimp only [t62242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100805_ok,t100806_ok,t100807_ok,t100808_ok]
  decide +kernel
def t62241 : CertTree := (.branch false t100801 [(2,t100802),(6,t100803),(8,t100804)])
theorem t62241_ok : checkTreeNode 11 72 9 [3,1,0,6,7,5,0,8,0,2] [] [] t62241 = true := by
  dsimp only [t62241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100801_ok,t100802_ok,t100803_ok,t100804_ok]
  decide +kernel
def t62240 : CertTree := (.conflictDup 3 5 5 7)
theorem t62240_ok : checkTreeNode 11 72 9 [3,1,0,6,7,5,8,0,0,2] [] [] t62240 = true := by
  decide +kernel
def t62239 : CertTree := (.conflictDup 0 3 4 6)
theorem t62239_ok : checkTreeNode 11 72 9 [3,1,8,6,7,5,0,0,0,2] [] [] t62239 = true := by
  decide +kernel
def t62238 : CertTree := (.dual 9996 [(694,p 0xaaaa94730939441c834618830c2),(139,p 0xaaa890730839439c834618830c2),(834,p 0x264210)] [])
theorem t62238_ok : checkTreeNode 11 72 9 [3,1,0,6,7,5,0,0,0,2] [8] [] t62238 = true := by
  decide +kernel
def t31821 : CertTree := (.branch false t62273 [(2,t62274),(3,t62275),(6,t62276),(7,t62277)])
theorem t31821_ok : checkTreeNode 11 72 8 [3,1,0,0,6,5,0,0,7,2] [] [] t31821 = true := by
  dsimp only [t31821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62273_ok,t62274_ok,t62275_ok,t62276_ok,t62277_ok]
  decide +kernel
def t31820 : CertTree := (.branch false t62268 [(2,t62269),(3,t62270),(6,t62271),(8,t62272)])
theorem t31820_ok : checkTreeNode 11 72 8 [3,1,0,0,6,5,0,7,0,2] [] [] t31820 = true := by
  dsimp only [t31820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62268_ok,t62269_ok,t62270_ok,t62271_ok,t62272_ok]
  decide +kernel
def t31819 : CertTree := (.branch false t62263 [(2,t62264),(3,t62265),(7,t62266),(8,t62267)])
theorem t31819_ok : checkTreeNode 11 72 8 [3,1,0,0,6,5,7,0,0,2] [] [] t31819 = true := by
  dsimp only [t31819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62263_ok,t62264_ok,t62265_ok,t62266_ok,t62267_ok]
  decide +kernel
def t31818 : CertTree := (.branch false t62258 [(2,t62259),(6,t62260),(7,t62261),(8,t62262)])
theorem t31818_ok : checkTreeNode 11 72 8 [3,1,0,7,6,5,0,0,0,2] [] [] t31818 = true := by
  dsimp only [t31818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62258_ok,t62259_ok,t62260_ok,t62261_ok,t62262_ok]
  decide +kernel
def t31817 : CertTree := (.conflictDup 0 3 4 6)
theorem t31817_ok : checkTreeNode 11 72 8 [3,1,7,0,6,5,0,0,0,2] [] [] t31817 = true := by
  decide +kernel
def t31816 : CertTree := (.dual 10000 [(238,p 0x1555520e610728f34618830c2),(1667,p 0x155511ce60e728d1c318818c2),(238,p 0xaa278e730b1c318818c2),(714,p 0x1544739c58e18c4)] [])
theorem t31816_ok : checkTreeNode 11 72 8 [3,1,0,0,6,5,0,0,0,2] [7] [] t31816 = true := by
  decide +kernel
def t31815 : CertTree := (.branch false t62253 [(2,t62254),(4,t62255),(6,t62256),(7,t62257)])
theorem t31815_ok : checkTreeNode 11 72 8 [3,1,0,6,0,5,0,0,7,2] [] [] t31815 = true := by
  dsimp only [t31815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62253_ok,t62254_ok,t62255_ok,t62256_ok,t62257_ok]
  decide +kernel
def t31814 : CertTree := (.branch false t62248 [(2,t62249),(4,t62250),(6,t62251),(8,t62252)])
theorem t31814_ok : checkTreeNode 11 72 8 [3,1,0,6,0,5,0,7,0,2] [] [] t31814 = true := by
  dsimp only [t31814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62248_ok,t62249_ok,t62250_ok,t62251_ok,t62252_ok]
  decide +kernel
def t31813 : CertTree := (.branch false t62243 [(2,t62244),(4,t62245),(7,t62246),(8,t62247)])
theorem t31813_ok : checkTreeNode 11 72 8 [3,1,0,6,0,5,7,0,0,2] [] [] t31813 = true := by
  dsimp only [t31813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62243_ok,t62244_ok,t62245_ok,t62246_ok,t62247_ok]
  decide +kernel
def t31812 : CertTree := (.branch false t62238 [(2,t62239),(6,t62240),(7,t62241),(8,t62242)])
theorem t31812_ok : checkTreeNode 11 72 8 [3,1,0,6,7,5,0,0,0,2] [] [] t31812 = true := by
  dsimp only [t31812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62238_ok,t62239_ok,t62240_ok,t62241_ok,t62242_ok]
  decide +kernel
def t31811 : CertTree := (.dual 10001 [(1667,p 0x155511ce61a2948),(1666,p 0x1544f1ce61a2948),(1667,p 0x2239ce)] [])
theorem t31811_ok : checkTreeNode 11 72 8 [3,1,7,6,0,5,0,0,0,2] [] [] t31811 = true := by
  decide +kernel
def t31810 : CertTree := (.dual 10001 [(588,p 0x1555320e61e314824418820c2),(588,p 0x1555120e61e314824418820c2),(589,p 0x155511ce61e314824418818c2),(1176,p 0x1544739c294a)] [])
theorem t31810_ok : checkTreeNode 11 72 8 [3,1,0,6,0,5,0,0,0,2] [7] [] t31810 = true := by
  decide +kernel
def t13333 : CertTree := (.branch false t31816 [(2,t31817),(3,t31818),(6,t31819),(7,t31820),(8,t31821)])
theorem t13333_ok : checkTreeNode 11 72 7 [3,1,0,0,6,5,0,0,0,2] [] [] t13333 = true := by
  dsimp only [t13333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31816_ok,t31817_ok,t31818_ok,t31819_ok,t31820_ok,t31821_ok]
  decide +kernel
def t13332 : CertTree := (.branch false t31810 [(2,t31811),(4,t31812),(6,t31813),(7,t31814),(8,t31815)])
theorem t13332_ok : checkTreeNode 11 72 7 [3,1,0,6,0,5,0,0,0,2] [] [] t13332 = true := by
  dsimp only [t13332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31810_ok,t31811_ok,t31812_ok,t31813_ok,t31814_ok,t31815_ok]
  decide +kernel
end Pure11L72
