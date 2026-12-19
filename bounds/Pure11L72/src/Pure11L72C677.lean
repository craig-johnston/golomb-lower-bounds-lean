import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226249 : CertTree := (.conflictDup 0 4 7 10)
theorem t226249_ok : checkTreeNode 11 72 16 [1,4,12,7,11,2,8,15,6,3] [14] [] t226249 = true := by
  decide +kernel
def t226248 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226248_ok : checkTreeNode 11 72 16 [1,4,12,7,11,2,8,0,6,3] [15,14] [] t226248 = true := by
  decide +kernel
def t226247 : CertTree := (.conflictDup 1 4 7 10)
theorem t226247_ok : checkTreeNode 11 72 16 [1,4,13,7,12,2,8,15,6,3] [11] [] t226247 = true := by
  decide +kernel
def t226246 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226246_ok : checkTreeNode 11 72 16 [1,4,13,7,12,2,8,0,6,3] [15,11] [] t226246 = true := by
  decide +kernel
def t226245 : CertTree := (.conflictDup 1 3 7 10)
theorem t226245_ok : checkTreeNode 11 72 16 [1,4,15,7,11,2,12,10,6,3] [8] [] t226245 = true := by
  decide +kernel
def t226244 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226244_ok : checkTreeNode 11 72 16 [1,4,0,7,11,2,12,10,6,3] [15,8] [] t226244 = true := by
  decide +kernel
def t221298 : CertTree := (.conflictDup 5 7 7 10)
theorem t221298_ok : checkTreeNode 11 72 15 [1,4,0,8,10,2,14,7,6,3] [11] [] t221298 = true := by
  decide +kernel
def t221297 : CertTree := (.conflictDup 1 3 3 5)
theorem t221297_ok : checkTreeNode 11 72 15 [1,4,14,8,10,2,0,7,6,3] [11] [] t221297 = true := by
  decide +kernel
def t221296 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t221296_ok : checkTreeNode 11 72 15 [1,4,0,8,10,2,0,7,6,3] [14,11] [] t221296 = true := by
  decide +kernel
def t221295 : CertTree := (.conflictDup 1 4 7 10)
theorem t221295_ok : checkTreeNode 11 72 15 [1,4,12,7,11,2,8,14,6,3] [] [] t221295 = true := by
  decide +kernel
def t221294 : CertTree := (.branch false t226248 [(7,t226249)])
theorem t221294_ok : checkTreeNode 11 72 15 [1,4,12,7,11,2,8,0,6,3] [14] [] t221294 = true := by
  dsimp only [t221294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226248_ok,t226249_ok]
  decide +kernel
def t221293 : CertTree := (.conflictDup 3 6 7 9)
theorem t221293_ok : checkTreeNode 11 72 15 [1,4,0,7,11,2,8,14,6,3] [12] [] t221293 = true := by
  decide +kernel
def t221292 : CertTree := (.conflictDup 2 4 4 7)
theorem t221292_ok : checkTreeNode 11 72 15 [1,4,14,7,11,2,8,0,6,3] [12] [] t221292 = true := by
  decide +kernel
def t221291 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t221291_ok : checkTreeNode 11 72 15 [1,4,0,7,11,2,8,0,6,3] [14,12] [] t221291 = true := by
  decide +kernel
def t221290 : CertTree := (.branch false t226246 [(7,t226247)])
theorem t221290_ok : checkTreeNode 11 72 15 [1,4,13,7,12,2,8,0,6,3] [11] [] t221290 = true := by
  dsimp only [t221290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226246_ok,t226247_ok]
  decide +kernel
def t221289 : CertTree := (.branch false t226244 [(2,t226245)])
theorem t221289_ok : checkTreeNode 11 72 15 [1,4,0,7,11,2,12,10,6,3] [8] [] t221289 = true := by
  dsimp only [t221289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226244_ok,t226245_ok]
  decide +kernel
def t210039 : CertTree := (.conflictDup 2 5 7 10)
theorem t210039_ok : checkTreeNode 11 72 14 [1,3,6,11,8,0,2,13,5,7] [] [] t210039 = true := by
  decide +kernel
def t210038 : CertTree := (.conflictDup 0 4 4 6)
theorem t210038_ok : checkTreeNode 11 72 14 [1,3,6,11,8,13,2,0,5,7] [] [] t210038 = true := by
  decide +kernel
def t210037 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t210037_ok : checkTreeNode 11 72 14 [1,3,6,11,8,0,2,0,5,7] [13] [] t210037 = true := by
  decide +kernel
def t209882 : CertTree := (.branch false t221296 [(2,t221297),(6,t221298)])
theorem t209882_ok : checkTreeNode 11 72 14 [1,4,0,8,10,2,0,7,6,3] [11] [] t209882 = true := by
  dsimp only [t209882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221296_ok,t221297_ok,t221298_ok]
  decide +kernel
def t209881 : CertTree := (.branch false t221294 [(7,t221295)])
theorem t209881_ok : checkTreeNode 11 72 14 [1,4,12,7,11,2,8,0,6,3] [] [] t209881 = true := by
  dsimp only [t209881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221294_ok,t221295_ok]
  decide +kernel
def t209880 : CertTree := (.branch false t221291 [(2,t221292),(7,t221293)])
theorem t209880_ok : checkTreeNode 11 72 14 [1,4,0,7,11,2,8,0,6,3] [12] [] t209880 = true := by
  dsimp only [t209880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221291_ok,t221292_ok,t221293_ok]
  decide +kernel
def t209879 : CertTree := (.conflictDup 1 4 7 10)
theorem t209879_ok : checkTreeNode 11 72 14 [1,4,11,7,0,2,8,13,6,3] [12] [] t209879 = true := by
  decide +kernel
def t209878 : CertTree := (.conflictDup 0 4 4 7)
theorem t209878_ok : checkTreeNode 11 72 14 [1,4,11,7,13,2,8,0,6,3] [12] [] t209878 = true := by
  decide +kernel
def t209877 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t209877_ok : checkTreeNode 11 72 14 [1,4,11,7,0,2,8,0,6,3] [13,12] [] t209877 = true := by
  decide +kernel
def t209876 : CertTree := (.conflictDup 4 7 7 10)
theorem t209876_ok : checkTreeNode 11 72 14 [1,4,0,7,12,2,8,13,6,3] [11] [] t209876 = true := by
  decide +kernel
def t209875 : CertTree := (.advance 4 6 t221290)
theorem t209875_ok : checkTreeNode 11 72 14 [1,4,13,7,12,2,8,0,6,3] [11] [] t209875 = true := by
  dsimp only [t209875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221290_ok]
  decide +kernel
def t209874 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t209874_ok : checkTreeNode 11 72 14 [1,4,0,7,12,2,8,0,6,3] [13,11] [] t209874 = true := by
  decide +kernel
def t209873 : CertTree := (.conflictDup 2 4 7 9)
theorem t209873_ok : checkTreeNode 11 72 14 [1,4,12,7,0,2,8,13,6,3] [11] [] t209873 = true := by
  decide +kernel
def t209872 : CertTree := (.conflictDup 1 4 4 7)
theorem t209872_ok : checkTreeNode 11 72 14 [1,4,12,7,13,2,8,0,6,3] [11] [] t209872 = true := by
  decide +kernel
def t209871 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t209871_ok : checkTreeNode 11 72 14 [1,4,12,7,0,2,8,0,6,3] [13,11] [] t209871 = true := by
  decide +kernel
def t209870 : CertTree := (.conflictDup 3 5 5 7)
theorem t209870_ok : checkTreeNode 11 72 14 [1,4,0,7,8,2,13,12,6,3] [11] [] t209870 = true := by
  decide +kernel
def t209869 : CertTree := (.conflictDup 0 3 7 9)
theorem t209869_ok : checkTreeNode 11 72 14 [1,4,13,7,8,2,0,12,6,3] [11] [] t209869 = true := by
  decide +kernel
def t209868 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t209868_ok : checkTreeNode 11 72 14 [1,4,0,7,8,2,0,12,6,3] [13,11] [] t209868 = true := by
  decide +kernel
def t209867 : CertTree := (.advance 5 7 t221289)
theorem t209867_ok : checkTreeNode 11 72 14 [1,4,0,7,11,2,12,10,6,3] [8] [] t209867 = true := by
  dsimp only [t209867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221289_ok]
  decide +kernel
def t188020 : CertTree := (.branch false t210037 [(5,t210038),(7,t210039)])
theorem t188020_ok : checkTreeNode 11 72 13 [1,3,6,11,8,0,2,0,5,7] [] [] t188020 = true := by
  dsimp only [t188020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210037_ok,t210038_ok,t210039_ok]
  decide +kernel
def t187759 : CertTree := (.conflictDup 3 5 5 9)
theorem t187759_ok : checkTreeNode 11 72 13 [1,4,0,11,12,2,8,7,6,3] [] [] t187759 = true := by
  decide +kernel
def t187758 : CertTree := (.conflictDup 1 3 7 10)
theorem t187758_ok : checkTreeNode 11 72 13 [1,4,12,11,0,2,8,7,6,3] [] [] t187758 = true := by
  decide +kernel
def t187757 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t187757_ok : checkTreeNode 11 72 13 [1,4,0,11,0,2,8,7,6,3] [12] [] t187757 = true := by
  decide +kernel
def t187756 : CertTree := (.conflictDup 3 5 6 8)
theorem t187756_ok : checkTreeNode 11 72 13 [1,4,0,11,8,2,12,7,6,3] [] [] t187756 = true := by
  decide +kernel
def t187755 : CertTree := (.conflictDup 1 3 7 10)
theorem t187755_ok : checkTreeNode 11 72 13 [1,4,12,11,8,2,0,7,6,3] [] [] t187755 = true := by
  decide +kernel
def t187754 : CertTree := (.dual 3 [(1,p 0x2239cc1c318818c2)] [])
theorem t187754_ok : checkTreeNode 11 72 13 [1,4,0,11,8,2,0,7,6,3] [12] [] t187754 = true := by
  decide +kernel
def t187753 : CertTree := (.advance 7 9 t209882)
theorem t187753_ok : checkTreeNode 11 72 13 [1,4,0,8,10,2,0,7,6,3] [11] [] t187753 = true := by
  dsimp only [t187753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209882_ok]
  decide +kernel
def t187752 : CertTree := (.conflictDup 5 7 7 9)
theorem t187752_ok : checkTreeNode 11 72 13 [1,4,0,7,11,2,12,8,6,3] [10] [] t187752 = true := by
  decide +kernel
def t187751 : CertTree := (.conflictDup 0 3 7 10)
theorem t187751_ok : checkTreeNode 11 72 13 [1,4,12,7,11,2,0,8,6,3] [10] [] t187751 = true := by
  decide +kernel
def t187750 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t187750_ok : checkTreeNode 11 72 13 [1,4,0,7,11,2,0,8,6,3] [12,10] [] t187750 = true := by
  decide +kernel
def t187749 : CertTree := (.conflictDup 3 5 6 8)
theorem t187749_ok : checkTreeNode 11 72 13 [1,4,0,7,12,2,8,11,6,3] [] [] t187749 = true := by
  decide +kernel
def t187748 : CertTree := (.conflictDup 0 3 7 9)
theorem t187748_ok : checkTreeNode 11 72 13 [1,4,12,7,0,2,8,11,6,3] [] [] t187748 = true := by
  decide +kernel
def t187747 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t187747_ok : checkTreeNode 11 72 13 [1,4,0,7,0,2,8,11,6,3] [12] [] t187747 = true := by
  decide +kernel
def t187746 : CertTree := (.conflictDup 4 7 7 10)
theorem t187746_ok : checkTreeNode 11 72 13 [1,4,0,7,11,2,8,12,6,3] [] [] t187746 = true := by
  decide +kernel
def t187745 : CertTree := (.advance 4 6 t209881)
theorem t187745_ok : checkTreeNode 11 72 13 [1,4,12,7,11,2,8,0,6,3] [] [] t187745 = true := by
  dsimp only [t187745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209881_ok]
  decide +kernel
def t187744 : CertTree := (.advance 4 6 t209880)
theorem t187744_ok : checkTreeNode 11 72 13 [1,4,0,7,11,2,8,0,6,3] [12] [] t187744 = true := by
  dsimp only [t187744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209880_ok]
  decide +kernel
def t187743 : CertTree := (.conflictDup 2 4 7 9)
theorem t187743_ok : checkTreeNode 11 72 13 [1,4,11,7,0,2,8,12,6,3] [] [] t187743 = true := by
  decide +kernel
def t187742 : CertTree := (.conflictDup 1 4 4 7)
theorem t187742_ok : checkTreeNode 11 72 13 [1,4,11,7,12,2,8,0,6,3] [] [] t187742 = true := by
  decide +kernel
def t187741 : CertTree := (.branch false t209877 [(4,t209878),(7,t209879)])
theorem t187741_ok : checkTreeNode 11 72 13 [1,4,11,7,0,2,8,0,6,3] [12] [] t187741 = true := by
  dsimp only [t187741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209877_ok,t209878_ok,t209879_ok]
  decide +kernel
def t187740 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t187740_ok : checkTreeNode 11 72 13 [1,4,0,7,0,2,8,12,6,3] [11] [] t187740 = true := by
  decide +kernel
def t187739 : CertTree := (.branch false t209874 [(2,t209875),(7,t209876)])
theorem t187739_ok : checkTreeNode 11 72 13 [1,4,0,7,12,2,8,0,6,3] [11] [] t187739 = true := by
  dsimp only [t187739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209874_ok,t209875_ok,t209876_ok]
  decide +kernel
def t187738 : CertTree := (.branch false t209871 [(4,t209872),(7,t209873)])
theorem t187738_ok : checkTreeNode 11 72 13 [1,4,12,7,0,2,8,0,6,3] [11] [] t187738 = true := by
  dsimp only [t187738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209871_ok,t209872_ok,t209873_ok]
  decide +kernel
def t187737 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t187737_ok : checkTreeNode 11 72 13 [1,4,0,7,0,2,8,0,6,3] [12,11] [] t187737 = true := by
  decide +kernel
def t187736 : CertTree := (.conflictDup 4 7 7 10)
theorem t187736_ok : checkTreeNode 11 72 13 [1,4,0,7,8,2,11,12,6,3] [] [] t187736 = true := by
  decide +kernel
def t187735 : CertTree := (.conflictDup 0 3 3 6)
theorem t187735_ok : checkTreeNode 11 72 13 [1,4,12,7,8,2,11,0,6,3] [] [] t187735 = true := by
  decide +kernel
def t187734 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t187734_ok : checkTreeNode 11 72 13 [1,4,0,7,8,2,11,0,6,3] [12] [] t187734 = true := by
  decide +kernel
def t187733 : CertTree := (.branch false t209868 [(2,t209869),(6,t209870)])
theorem t187733_ok : checkTreeNode 11 72 13 [1,4,0,7,8,2,0,12,6,3] [11] [] t187733 = true := by
  dsimp only [t187733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209868_ok,t209869_ok,t209870_ok]
  decide +kernel
def t187732 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t187732_ok : checkTreeNode 11 72 13 [1,4,0,7,8,2,12,0,6,3] [11] [] t187732 = true := by
  decide +kernel
def t187731 : CertTree := (.conflictDup 0 3 3 6)
theorem t187731_ok : checkTreeNode 11 72 13 [1,4,12,7,8,2,0,0,6,3] [11] [] t187731 = true := by
  decide +kernel
def t187730 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t187730_ok : checkTreeNode 11 72 13 [1,4,0,7,8,2,0,0,6,3] [12,11] [] t187730 = true := by
  decide +kernel
def t187729 : CertTree := (.advance 4 6 t209867)
theorem t187729_ok : checkTreeNode 11 72 13 [1,4,0,7,11,2,12,10,6,3] [8] [] t187729 = true := by
  dsimp only [t187729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209867_ok]
  decide +kernel
def t187728 : CertTree := (.conflictDup 2 4 7 10)
theorem t187728_ok : checkTreeNode 11 72 13 [1,4,12,7,11,2,0,10,6,3] [8] [] t187728 = true := by
  decide +kernel
def t187727 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t187727_ok : checkTreeNode 11 72 13 [1,4,0,7,11,2,0,10,6,3] [12,8] [] t187727 = true := by
  decide +kernel
def t157302 : CertTree := (.conflictDup 3 6 7 10)
theorem t157302_ok : checkTreeNode 11 72 12 [1,3,0,9,6,8,2,11,5,7] [] [] t157302 = true := by
  decide +kernel
def t157301 : CertTree := (.conflictDup 1 3 4 6)
theorem t157301_ok : checkTreeNode 11 72 12 [1,3,11,9,6,8,2,0,5,7] [] [] t157301 = true := by
  decide +kernel
def t157300 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t157300_ok : checkTreeNode 11 72 12 [1,3,0,9,6,8,2,0,5,7] [11] [] t157300 = true := by
  decide +kernel
def t157299 : CertTree := (.conflictDup 5 7 8 10)
theorem t157299_ok : checkTreeNode 11 72 12 [1,3,0,10,6,11,2,7,5,8] [] [] t157299 = true := by
  decide +kernel
def t157298 : CertTree := (.conflictDup 1 3 6 9)
theorem t157298_ok : checkTreeNode 11 72 12 [1,3,11,10,6,0,2,7,5,8] [] [] t157298 = true := by
  decide +kernel
def t157297 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t157297_ok : checkTreeNode 11 72 12 [1,3,0,10,6,0,2,7,5,8] [11] [] t157297 = true := by
  decide +kernel
def t157296 : CertTree := (.conflictDup 3 6 7 10)
theorem t157296_ok : checkTreeNode 11 72 12 [1,3,0,6,9,8,2,11,5,7] [] [] t157296 = true := by
  decide +kernel
def t157295 : CertTree := (.conflictDup 2 4 4 6)
theorem t157295_ok : checkTreeNode 11 72 12 [1,3,11,6,9,8,2,0,5,7] [] [] t157295 = true := by
  decide +kernel
def t157294 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t157294_ok : checkTreeNode 11 72 12 [1,3,0,6,9,8,2,0,5,7] [11] [] t157294 = true := by
  decide +kernel
def t157293 : CertTree := (.conflictDup 6 8 8 10)
theorem t157293_ok : checkTreeNode 11 72 12 [1,3,0,6,10,7,2,11,5,8] [] [] t157293 = true := by
  decide +kernel
def t157292 : CertTree := (.conflictDup 2 4 4 6)
theorem t157292_ok : checkTreeNode 11 72 12 [1,3,11,6,10,7,2,0,5,8] [] [] t157292 = true := by
  decide +kernel
def t157291 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t157291_ok : checkTreeNode 11 72 12 [1,3,0,6,10,7,2,0,5,8] [11] [] t157291 = true := by
  decide +kernel
def t157290 : CertTree := (.dual 11 [(1,p 0x44731458a41852082902),(3,p 0x73182108)] [])
theorem t157290_ok : checkTreeNode 11 72 12 [1,3,6,0,8,0,2,11,5,7] [] [] t157290 = true := by
  decide +kernel
def t157289 : CertTree := (.dual 2 [(1,p 0x44841c2108),(1,p 0x2108)] [])
theorem t157289_ok : checkTreeNode 11 72 12 [1,3,6,0,8,11,2,0,5,7] [] [] t157289 = true := by
  decide +kernel
def t157288 : CertTree := (.advance 8 10 t188020)
theorem t157288_ok : checkTreeNode 11 72 12 [1,3,6,11,8,0,2,0,5,7] [] [] t157288 = true := by
  dsimp only [t157288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188020_ok]
  decide +kernel
def t157287 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t157287_ok : checkTreeNode 11 72 12 [1,3,6,0,8,0,2,0,5,7] [11] [] t157287 = true := by
  decide +kernel
def t157286 : CertTree := (.conflictDup 6 8 8 10)
theorem t157286_ok : checkTreeNode 11 72 12 [1,3,6,0,7,0,2,11,5,8] [] [] t157286 = true := by
  decide +kernel
def t157285 : CertTree := (.conflictDup 5 7 8 10)
theorem t157285_ok : checkTreeNode 11 72 12 [1,3,6,0,7,11,2,0,5,8] [] [] t157285 = true := by
  decide +kernel
def t157284 : CertTree := (.dual 4 [(1,p 0x1325071e398a)] [])
theorem t157284_ok : checkTreeNode 11 72 12 [1,3,6,11,7,0,2,0,5,8] [] [] t157284 = true := by
  decide +kernel
def t157283 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t157283_ok : checkTreeNode 11 72 12 [1,3,6,0,7,0,2,0,5,8] [11] [] t157283 = true := by
  decide +kernel
def t156861 : CertTree := (.conflictDup 4 6 7 9)
theorem t156861_ok : checkTreeNode 11 72 12 [1,4,0,0,11,2,8,7,6,3] [] [] t156861 = true := by
  decide +kernel
def t156860 : CertTree := (.branch false t187757 [(2,t187758),(4,t187759)])
theorem t156860_ok : checkTreeNode 11 72 12 [1,4,0,11,0,2,8,7,6,3] [] [] t156860 = true := by
  dsimp only [t156860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187757_ok,t187758_ok,t187759_ok]
  decide +kernel
def t156859 : CertTree := (.conflictDup 0 3 7 10)
theorem t156859_ok : checkTreeNode 11 72 12 [1,4,11,0,0,2,8,7,6,3] [] [] t156859 = true := by
  decide +kernel
def t156858 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t156858_ok : checkTreeNode 11 72 12 [1,4,0,0,0,2,8,7,6,3] [11] [] t156858 = true := by
  decide +kernel
def t156857 : CertTree := (.conflictDup 5 7 7 9)
theorem t156857_ok : checkTreeNode 11 72 12 [1,4,0,0,8,2,11,7,6,3] [] [] t156857 = true := by
  decide +kernel
def t156856 : CertTree := (.branch false t187754 [(2,t187755),(6,t187756)])
theorem t156856_ok : checkTreeNode 11 72 12 [1,4,0,11,8,2,0,7,6,3] [] [] t156856 = true := by
  dsimp only [t156856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187754_ok,t187755_ok,t187756_ok]
  decide +kernel
def t156855 : CertTree := (.conflictDup 0 3 7 10)
theorem t156855_ok : checkTreeNode 11 72 12 [1,4,11,0,8,2,0,7,6,3] [] [] t156855 = true := by
  decide +kernel
def t156854 : CertTree := (.dual 10000 [(1667,p 0x111ce60e728d1c318818c2),(1666,p 0x78e730b1c318818c2)] [])
theorem t156854_ok : checkTreeNode 11 72 12 [1,4,0,0,8,2,0,7,6,3] [11] [] t156854 = true := by
  decide +kernel
def t156853 : CertTree := (.conflictDup 4 6 7 9)
theorem t156853_ok : checkTreeNode 11 72 12 [1,4,0,8,11,2,10,7,6,3] [] [] t156853 = true := by
  decide +kernel
def t156852 : CertTree := (.conflictDup 0 3 7 10)
theorem t156852_ok : checkTreeNode 11 72 12 [1,4,11,8,0,2,10,7,6,3] [] [] t156852 = true := by
  decide +kernel
def t156851 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(833,p 0x314a)] [])
theorem t156851_ok : checkTreeNode 11 72 12 [1,4,0,8,0,2,10,7,6,3] [11] [] t156851 = true := by
  decide +kernel
def t156850 : CertTree := (.conflictDup 5 7 7 9)
theorem t156850_ok : checkTreeNode 11 72 12 [1,4,0,8,10,2,11,7,6,3] [] [] t156850 = true := by
  decide +kernel
def t156849 : CertTree := (.conflictDup 0 3 7 10)
theorem t156849_ok : checkTreeNode 11 72 12 [1,4,11,8,10,2,0,7,6,3] [] [] t156849 = true := by
  decide +kernel
def t156848 : CertTree := (.advance 4 6 t187753)
theorem t156848_ok : checkTreeNode 11 72 12 [1,4,0,8,10,2,0,7,6,3] [11] [] t156848 = true := by
  dsimp only [t156848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187753_ok]
  decide +kernel
def t156847 : CertTree := (.conflictDup 5 7 7 9)
theorem t156847_ok : checkTreeNode 11 72 12 [1,4,10,8,0,2,11,7,6,3] [] [] t156847 = true := by
  decide +kernel
def t156846 : CertTree := (.conflictDup 4 6 7 9)
theorem t156846_ok : checkTreeNode 11 72 12 [1,4,10,8,11,2,0,7,6,3] [] [] t156846 = true := by
  decide +kernel
def t156845 : CertTree := (.dual 10000 [(1154,p 0x1520e61a3148),(769,p 0x111ce61a3148),(769,p 0x1ce71a2948)] [])
theorem t156845_ok : checkTreeNode 11 72 12 [1,4,10,8,0,2,0,7,6,3] [11] [] t156845 = true := by
  decide +kernel
def t156844 : CertTree := (.conflictDup 3 5 6 8)
theorem t156844_ok : checkTreeNode 11 72 12 [1,4,0,7,11,2,10,8,6,3] [] [] t156844 = true := by
  decide +kernel
def t156843 : CertTree := (.conflictDup 2 4 6 8)
theorem t156843_ok : checkTreeNode 11 72 12 [1,4,11,7,0,2,10,8,6,3] [] [] t156843 = true := by
  decide +kernel
def t156842 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(833,p 0x314a)] [])
theorem t156842_ok : checkTreeNode 11 72 12 [1,4,0,7,0,2,10,8,6,3] [11] [] t156842 = true := by
  decide +kernel
def t156841 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(833,p 0x314a)] [])
theorem t156841_ok : checkTreeNode 11 72 12 [1,4,0,7,0,2,11,8,6,3] [10] [] t156841 = true := by
  decide +kernel
def t156840 : CertTree := (.branch false t187750 [(2,t187751),(6,t187752)])
theorem t156840_ok : checkTreeNode 11 72 12 [1,4,0,7,11,2,0,8,6,3] [10] [] t156840 = true := by
  dsimp only [t156840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187750_ok,t187751_ok,t187752_ok]
  decide +kernel
def t156839 : CertTree := (.dual 10000 [(1154,p 0x1520e61a3148),(769,p 0x111ce61a3148),(769,p 0x1ce71a2948)] [])
theorem t156839_ok : checkTreeNode 11 72 12 [1,4,11,7,0,2,0,8,6,3] [10] [] t156839 = true := by
  decide +kernel
def t156838 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t156838_ok : checkTreeNode 11 72 12 [1,4,0,7,0,2,0,8,6,3] [11,10] [] t156838 = true := by
  decide +kernel
def t156837 : CertTree := (.branch false t187747 [(2,t187748),(4,t187749)])
theorem t156837_ok : checkTreeNode 11 72 12 [1,4,0,7,0,2,8,11,6,3] [] [] t156837 = true := by
  dsimp only [t156837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187747_ok,t187748_ok,t187749_ok]
  decide +kernel
def t156836 : CertTree := (.branch false t187744 [(2,t187745),(7,t187746)])
theorem t156836_ok : checkTreeNode 11 72 12 [1,4,0,7,11,2,8,0,6,3] [] [] t156836 = true := by
  dsimp only [t156836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187744_ok,t187745_ok,t187746_ok]
  decide +kernel
def t156835 : CertTree := (.branch false t187741 [(4,t187742),(7,t187743)])
theorem t156835_ok : checkTreeNode 11 72 12 [1,4,11,7,0,2,8,0,6,3] [] [] t156835 = true := by
  dsimp only [t156835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187741_ok,t187742_ok,t187743_ok]
  decide +kernel
def t156834 : CertTree := (.branch false t187737 [(2,t187738),(4,t187739),(7,t187740)])
theorem t156834_ok : checkTreeNode 11 72 12 [1,4,0,7,0,2,8,0,6,3] [11] [] t156834 = true := by
  dsimp only [t156834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187737_ok,t187738_ok,t187739_ok,t187740_ok]
  decide +kernel
def t156833 : CertTree := (.conflictDup 3 6 7 9)
theorem t156833_ok : checkTreeNode 11 72 12 [1,4,0,7,8,2,0,11,6,3] [] [] t156833 = true := by
  decide +kernel
def t156832 : CertTree := (.branch false t187734 [(2,t187735),(7,t187736)])
theorem t156832_ok : checkTreeNode 11 72 12 [1,4,0,7,8,2,11,0,6,3] [] [] t156832 = true := by
  dsimp only [t156832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187734_ok,t187735_ok,t187736_ok]
  decide +kernel
def t156831 : CertTree := (.conflictDup 1 3 3 5)
theorem t156831_ok : checkTreeNode 11 72 12 [1,4,11,7,8,2,0,0,6,3] [] [] t156831 = true := by
  decide +kernel
def t156830 : CertTree := (.branch false t187730 [(2,t187731),(6,t187732),(7,t187733)])
theorem t156830_ok : checkTreeNode 11 72 12 [1,4,0,7,8,2,0,0,6,3] [11] [] t156830 = true := by
  dsimp only [t156830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187730_ok,t187731_ok,t187732_ok,t187733_ok]
  decide +kernel
def t156829 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t156829_ok : checkTreeNode 11 72 12 [1,4,0,7,0,2,11,10,6,3] [8] [] t156829 = true := by
  decide +kernel
def t156828 : CertTree := (.branch false t187727 [(2,t187728),(6,t187729)])
theorem t156828_ok : checkTreeNode 11 72 12 [1,4,0,7,11,2,0,10,6,3] [8] [] t156828 = true := by
  dsimp only [t156828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187727_ok,t187728_ok,t187729_ok]
  decide +kernel
def t156827 : CertTree := (.conflictDup 0 3 7 9)
theorem t156827_ok : checkTreeNode 11 72 12 [1,4,11,7,0,2,0,10,6,3] [8] [] t156827 = true := by
  decide +kernel
def t156826 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t156826_ok : checkTreeNode 11 72 12 [1,4,0,7,0,2,0,10,6,3] [11,8] [] t156826 = true := by
  decide +kernel
def t120291 : CertTree := (.branch false t157300 [(2,t157301),(7,t157302)])
theorem t120291_ok : checkTreeNode 11 72 11 [1,3,0,9,6,8,2,0,5,7] [] [] t120291 = true := by
  dsimp only [t120291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157300_ok,t157301_ok,t157302_ok]
  decide +kernel
def t120290 : CertTree := (.conflictDup 6 8 8 10)
theorem t120290_ok : checkTreeNode 11 72 11 [1,3,0,8,6,9,2,10,5,7] [] [] t120290 = true := by
  decide +kernel
def t120289 : CertTree := (.conflictDup 0 3 3 5)
theorem t120289_ok : checkTreeNode 11 72 11 [1,3,10,8,6,9,2,0,5,7] [] [] t120289 = true := by
  decide +kernel
def t120288 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t120288_ok : checkTreeNode 11 72 11 [1,3,0,8,6,9,2,0,5,7] [10] [] t120288 = true := by
  decide +kernel
def t120287 : CertTree := (.conflictDup 5 7 7 9)
theorem t120287_ok : checkTreeNode 11 72 11 [1,3,0,0,6,10,2,7,5,8] [] [] t120287 = true := by
  decide +kernel
def t120286 : CertTree := (.branch false t157297 [(2,t157298),(5,t157299)])
theorem t120286_ok : checkTreeNode 11 72 11 [1,3,0,10,6,0,2,7,5,8] [] [] t120286 = true := by
  dsimp only [t120286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157297_ok,t157298_ok,t157299_ok]
  decide +kernel
def t120285 : CertTree := (.conflictDup 1 3 8 10)
theorem t120285_ok : checkTreeNode 11 72 11 [1,3,10,0,6,0,2,7,5,8] [] [] t120285 = true := by
  decide +kernel
def t120284 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t120284_ok : checkTreeNode 11 72 11 [1,3,0,0,6,0,2,7,5,8] [10] [] t120284 = true := by
  decide +kernel
def t120283 : CertTree := (.branch false t157294 [(2,t157295),(7,t157296)])
theorem t120283_ok : checkTreeNode 11 72 11 [1,3,0,6,9,8,2,0,5,7] [] [] t120283 = true := by
  dsimp only [t120283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157294_ok,t157295_ok,t157296_ok]
  decide +kernel
def t120282 : CertTree := (.conflictDup 6 8 8 10)
theorem t120282_ok : checkTreeNode 11 72 11 [1,3,0,6,8,9,2,10,5,7] [] [] t120282 = true := by
  decide +kernel
def t120281 : CertTree := (.conflictDup 1 4 4 7)
theorem t120281_ok : checkTreeNode 11 72 11 [1,3,10,6,8,9,2,0,5,7] [] [] t120281 = true := by
  decide +kernel
def t120280 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t120280_ok : checkTreeNode 11 72 11 [1,3,0,6,8,9,2,0,5,7] [10] [] t120280 = true := by
  decide +kernel
def t120279 : CertTree := (.dual 10002 [(1111,p 0x22394824418820c2),(556,p 0x1e294824418820c2)] [])
theorem t120279_ok : checkTreeNode 11 72 11 [1,3,0,6,0,7,2,10,5,8] [] [] t120279 = true := by
  decide +kernel
def t120278 : CertTree := (.branch false t157291 [(2,t157292),(7,t157293)])
theorem t120278_ok : checkTreeNode 11 72 11 [1,3,0,6,10,7,2,0,5,8] [] [] t120278 = true := by
  dsimp only [t120278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157291_ok,t157292_ok,t157293_ok]
  decide +kernel
def t120277 : CertTree := (.conflictDup 1 3 8 10)
theorem t120277_ok : checkTreeNode 11 72 11 [1,3,10,6,0,7,2,0,5,8] [] [] t120277 = true := by
  decide +kernel
def t120276 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t120276_ok : checkTreeNode 11 72 11 [1,3,0,6,0,7,2,0,5,8] [10] [] t120276 = true := by
  decide +kernel
def t120275 : CertTree := (.branch false t157287 [(3,t157288),(5,t157289),(7,t157290)])
theorem t120275_ok : checkTreeNode 11 72 11 [1,3,6,0,8,0,2,0,5,7] [] [] t120275 = true := by
  dsimp only [t120275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157287_ok,t157288_ok,t157289_ok,t157290_ok]
  decide +kernel
def t120274 : CertTree := (.branch false t157283 [(3,t157284),(5,t157285),(7,t157286)])
theorem t120274_ok : checkTreeNode 11 72 11 [1,3,6,0,7,0,2,0,5,8] [] [] t120274 = true := by
  dsimp only [t120274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157283_ok,t157284_ok,t157285_ok,t157286_ok]
  decide +kernel
def t119749 : CertTree := (.branch false t156858 [(2,t156859),(3,t156860),(4,t156861)])
theorem t119749_ok : checkTreeNode 11 72 11 [1,4,0,0,0,2,8,7,6,3] [] [] t119749 = true := by
  dsimp only [t119749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156858_ok,t156859_ok,t156860_ok,t156861_ok]
  decide +kernel
def t119748 : CertTree := (.branch false t156854 [(2,t156855),(3,t156856),(6,t156857)])
theorem t119748_ok : checkTreeNode 11 72 11 [1,4,0,0,8,2,0,7,6,3] [] [] t119748 = true := by
  dsimp only [t119748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156854_ok,t156855_ok,t156856_ok,t156857_ok]
  decide +kernel
def t119747 : CertTree := (.branch false t156851 [(2,t156852),(4,t156853)])
theorem t119747_ok : checkTreeNode 11 72 11 [1,4,0,8,0,2,10,7,6,3] [] [] t119747 = true := by
  dsimp only [t119747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156851_ok,t156852_ok,t156853_ok]
  decide +kernel
def t119746 : CertTree := (.branch false t156848 [(2,t156849),(6,t156850)])
theorem t119746_ok : checkTreeNode 11 72 11 [1,4,0,8,10,2,0,7,6,3] [] [] t119746 = true := by
  dsimp only [t119746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156848_ok,t156849_ok,t156850_ok]
  decide +kernel
def t119745 : CertTree := (.branch false t156845 [(4,t156846),(6,t156847)])
theorem t119745_ok : checkTreeNode 11 72 11 [1,4,10,8,0,2,0,7,6,3] [] [] t119745 = true := by
  dsimp only [t119745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156845_ok,t156846_ok,t156847_ok]
  decide +kernel
def t119744 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t119744_ok : checkTreeNode 11 72 11 [1,4,0,8,0,2,0,7,6,3] [10] [] t119744 = true := by
  decide +kernel
def t119743 : CertTree := (.branch false t156842 [(2,t156843),(4,t156844)])
theorem t119743_ok : checkTreeNode 11 72 11 [1,4,0,7,0,2,10,8,6,3] [] [] t119743 = true := by
  dsimp only [t119743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156842_ok,t156843_ok,t156844_ok]
  decide +kernel
def t119742 : CertTree := (.conflictDup 3 5 7 10)
theorem t119742_ok : checkTreeNode 11 72 11 [1,4,0,7,10,2,0,8,6,3] [] [] t119742 = true := by
  decide +kernel
def t119741 : CertTree := (.conflictDup 2 4 7 10)
theorem t119741_ok : checkTreeNode 11 72 11 [1,4,10,7,0,2,0,8,6,3] [] [] t119741 = true := by
  decide +kernel
def t119740 : CertTree := (.branch false t156838 [(2,t156839),(4,t156840),(6,t156841)])
theorem t119740_ok : checkTreeNode 11 72 11 [1,4,0,7,0,2,0,8,6,3] [10] [] t119740 = true := by
  dsimp only [t119740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156838_ok,t156839_ok,t156840_ok,t156841_ok]
  decide +kernel
def t119739 : CertTree := (.branch false t156834 [(2,t156835),(4,t156836),(7,t156837)])
theorem t119739_ok : checkTreeNode 11 72 11 [1,4,0,7,0,2,8,0,6,3] [] [] t119739 = true := by
  dsimp only [t119739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156834_ok,t156835_ok,t156836_ok,t156837_ok]
  decide +kernel
def t119738 : CertTree := (.branch false t156830 [(2,t156831),(6,t156832),(7,t156833)])
theorem t119738_ok : checkTreeNode 11 72 11 [1,4,0,7,8,2,0,0,6,3] [] [] t119738 = true := by
  dsimp only [t119738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156830_ok,t156831_ok,t156832_ok,t156833_ok]
  decide +kernel
def t119737 : CertTree := (.conflictDup 1 4 7 10)
theorem t119737_ok : checkTreeNode 11 72 11 [1,4,8,7,0,2,0,10,6,3] [] [] t119737 = true := by
  decide +kernel
def t119736 : CertTree := (.conflictDup 1 3 5 7)
theorem t119736_ok : checkTreeNode 11 72 11 [1,4,8,7,0,2,10,0,6,3] [] [] t119736 = true := by
  decide +kernel
def t119735 : CertTree := (.conflictDup 1 3 4 6)
theorem t119735_ok : checkTreeNode 11 72 11 [1,4,8,7,10,2,0,0,6,3] [] [] t119735 = true := by
  decide +kernel
def t119734 : CertTree := (.dual 10000 [(294,p 0x1554739878a520528c2944),(1471,p 0x5511ce61e2948),(588,p 0x153c7398314a),(294,p 0x4c739c294a),(882,p 0x739c294a)] [])
theorem t119734_ok : checkTreeNode 11 72 11 [1,4,8,7,0,2,0,0,6,3] [10] [] t119734 = true := by
  decide +kernel
def t119733 : CertTree := (.branch false t156826 [(2,t156827),(4,t156828),(6,t156829)])
theorem t119733_ok : checkTreeNode 11 72 11 [1,4,0,7,0,2,0,10,6,3] [8] [] t119733 = true := by
  dsimp only [t119733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156826_ok,t156827_ok,t156828_ok,t156829_ok]
  decide +kernel
def t119732 : CertTree := (.dual 10002 [(1429,p 0x2a4a0e21061e314824418820c2),(1428,p 0x10840629418c6)] [])
theorem t119732_ok : checkTreeNode 11 72 11 [1,4,0,7,0,2,10,0,6,3] [8] [] t119732 = true := by
  decide +kernel
def t119731 : CertTree := (.dual 4 [(1,p 0xa9e39cc1c318818c2),(1,p 0x113c739818c6)] [])
theorem t119731_ok : checkTreeNode 11 72 11 [1,4,0,7,10,2,0,0,6,3] [8] [] t119731 = true := by
  decide +kernel
def t119730 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t119730_ok : checkTreeNode 11 72 11 [1,4,10,7,0,2,0,0,6,3] [8] [] t119730 = true := by
  decide +kernel
def t119729 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t119729_ok : checkTreeNode 11 72 11 [1,4,0,7,0,2,0,0,6,3] [10,8] [] t119729 = true := by
  decide +kernel
def t119728 : CertTree := (.conflictDup 0 3 5 7)
theorem t119728_ok : checkTreeNode 11 72 11 [1,4,7,0,0,2,10,8,6,3] [] [] t119728 = true := by
  decide +kernel
def t119727 : CertTree := (.conflictDup 0 3 4 6)
theorem t119727_ok : checkTreeNode 11 72 11 [1,4,7,0,10,2,0,8,6,3] [] [] t119727 = true := by
  decide +kernel
def t119726 : CertTree := (.conflictDup 2 4 7 10)
theorem t119726_ok : checkTreeNode 11 72 11 [1,4,7,10,0,2,0,8,6,3] [] [] t119726 = true := by
  decide +kernel
def t119725 : CertTree := (.dual 2 [(1,p 0x839c6922106)] [])
theorem t119725_ok : checkTreeNode 11 72 11 [1,4,7,0,0,2,0,8,6,3] [10] [] t119725 = true := by
  decide +kernel
def t119724 : CertTree := (.conflictDup 1 4 7 10)
theorem t119724_ok : checkTreeNode 11 72 11 [1,4,7,8,0,2,0,10,6,3] [] [] t119724 = true := by
  decide +kernel
def t119723 : CertTree := (.conflictDup 0 3 5 7)
theorem t119723_ok : checkTreeNode 11 72 11 [1,4,7,8,0,2,10,0,6,3] [] [] t119723 = true := by
  decide +kernel
def t119722 : CertTree := (.conflictDup 0 3 4 6)
theorem t119722_ok : checkTreeNode 11 72 11 [1,4,7,8,10,2,0,0,6,3] [] [] t119722 = true := by
  decide +kernel
def t119721 : CertTree := (.dual 10000 [(294,p 0x1554739878a520528c2944),(1471,p 0x5511ce61e2948),(588,p 0x153c7398314a),(294,p 0x4c739c294a),(882,p 0x739c294a)] [])
theorem t119721_ok : checkTreeNode 11 72 11 [1,4,7,8,0,2,0,0,6,3] [10] [] t119721 = true := by
  decide +kernel
def t81767 : CertTree := (.conflictDup 4 6 6 9)
theorem t81767_ok : checkTreeNode 11 72 10 [1,3,0,0,6,9,2,8,5,7] [] [] t81767 = true := by
  decide +kernel
def t81766 : CertTree := (.conflictDup 3 5 6 9)
theorem t81766_ok : checkTreeNode 11 72 10 [1,3,0,9,6,0,2,8,5,7] [] [] t81766 = true := by
  decide +kernel
def t81765 : CertTree := (.conflictDup 1 3 8 10)
theorem t81765_ok : checkTreeNode 11 72 10 [1,3,9,0,6,0,2,8,5,7] [] [] t81765 = true := by
  decide +kernel
def t81764 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t81764_ok : checkTreeNode 11 72 10 [1,3,0,0,6,0,2,8,5,7] [9] [] t81764 = true := by
  decide +kernel
def t81763 : CertTree := (.conflictDup 4 6 7 9)
theorem t81763_ok : checkTreeNode 11 72 10 [1,3,0,0,6,8,2,9,5,7] [] [] t81763 = true := by
  decide +kernel
def t81762 : CertTree := (.advance 5 7 t120291)
theorem t81762_ok : checkTreeNode 11 72 10 [1,3,0,9,6,8,2,0,5,7] [] [] t81762 = true := by
  dsimp only [t81762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120291_ok]
  decide +kernel
def t81761 : CertTree := (.conflictDup 1 3 8 10)
theorem t81761_ok : checkTreeNode 11 72 10 [1,3,9,0,6,8,2,0,5,7] [] [] t81761 = true := by
  decide +kernel
def t81760 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t81760_ok : checkTreeNode 11 72 10 [1,3,0,0,6,8,2,0,5,7] [9] [] t81760 = true := by
  decide +kernel
def t81759 : CertTree := (.conflictDup 3 5 7 9)
theorem t81759_ok : checkTreeNode 11 72 10 [1,3,0,8,6,0,2,9,5,7] [] [] t81759 = true := by
  decide +kernel
def t81758 : CertTree := (.branch false t120288 [(2,t120289),(7,t120290)])
theorem t81758_ok : checkTreeNode 11 72 10 [1,3,0,8,6,9,2,0,5,7] [] [] t81758 = true := by
  dsimp only [t81758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120288_ok,t120289_ok,t120290_ok]
  decide +kernel
def t81757 : CertTree := (.conflictDup 1 3 8 10)
theorem t81757_ok : checkTreeNode 11 72 10 [1,3,9,8,6,0,2,0,5,7] [] [] t81757 = true := by
  decide +kernel
def t81756 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t81756_ok : checkTreeNode 11 72 10 [1,3,0,8,6,0,2,0,5,7] [9] [] t81756 = true := by
  decide +kernel
def t81755 : CertTree := (.branch false t120284 [(2,t120285),(3,t120286),(5,t120287)])
theorem t81755_ok : checkTreeNode 11 72 10 [1,3,0,0,6,0,2,7,5,8] [] [] t81755 = true := by
  dsimp only [t81755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120284_ok,t120285_ok,t120286_ok,t120287_ok]
  decide +kernel
def t81754 : CertTree := (.conflictDup 0 3 6 8)
theorem t81754_ok : checkTreeNode 11 72 10 [1,3,7,0,6,0,2,9,5,8] [] [] t81754 = true := by
  decide +kernel
def t81753 : CertTree := (.conflictDup 0 3 5 7)
theorem t81753_ok : checkTreeNode 11 72 10 [1,3,7,0,6,9,2,0,5,8] [] [] t81753 = true := by
  decide +kernel
def t81752 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t81752_ok : checkTreeNode 11 72 10 [1,3,7,9,6,0,2,0,5,8] [] [] t81752 = true := by
  decide +kernel
def t81751 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t81751_ok : checkTreeNode 11 72 10 [1,3,7,0,6,0,2,0,5,8] [9] [] t81751 = true := by
  decide +kernel
def t81750 : CertTree := (.dual 10001 [(526,p 0x2239482c418820c2),(527,p 0x22394824418820c2),(526,p 0x1e294824418820c2)] [])
theorem t81750_ok : checkTreeNode 11 72 10 [1,3,0,6,0,9,2,8,5,7] [] [] t81750 = true := by
  decide +kernel
def t81749 : CertTree := (.conflictDup 3 5 6 9)
theorem t81749_ok : checkTreeNode 11 72 10 [1,3,0,6,9,0,2,8,5,7] [] [] t81749 = true := by
  decide +kernel
def t81748 : CertTree := (.conflictDup 1 3 8 10)
theorem t81748_ok : checkTreeNode 11 72 10 [1,3,9,6,0,0,2,8,5,7] [] [] t81748 = true := by
  decide +kernel
def t81747 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t81747_ok : checkTreeNode 11 72 10 [1,3,0,6,0,0,2,8,5,7] [9] [] t81747 = true := by
  decide +kernel
def t81746 : CertTree := (.dual 10001 [(526,p 0x2239482c418820c2),(527,p 0x22394824418820c2),(526,p 0x1e294824418820c2)] [])
theorem t81746_ok : checkTreeNode 11 72 10 [1,3,0,6,0,8,2,9,5,7] [] [] t81746 = true := by
  decide +kernel
def t81745 : CertTree := (.advance 5 7 t120283)
theorem t81745_ok : checkTreeNode 11 72 10 [1,3,0,6,9,8,2,0,5,7] [] [] t81745 = true := by
  dsimp only [t81745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120283_ok]
  decide +kernel
def t81744 : CertTree := (.conflictDup 1 3 8 10)
theorem t81744_ok : checkTreeNode 11 72 10 [1,3,9,6,0,8,2,0,5,7] [] [] t81744 = true := by
  decide +kernel
def t81743 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t81743_ok : checkTreeNode 11 72 10 [1,3,0,6,0,8,2,0,5,7] [9] [] t81743 = true := by
  decide +kernel
def t81742 : CertTree := (.conflictDup 3 5 7 9)
theorem t81742_ok : checkTreeNode 11 72 10 [1,3,0,6,8,0,2,9,5,7] [] [] t81742 = true := by
  decide +kernel
def t81741 : CertTree := (.branch false t120280 [(2,t120281),(7,t120282)])
theorem t81741_ok : checkTreeNode 11 72 10 [1,3,0,6,8,9,2,0,5,7] [] [] t81741 = true := by
  dsimp only [t81741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120280_ok,t120281_ok,t120282_ok]
  decide +kernel
def t81740 : CertTree := (.conflictDup 1 3 8 10)
theorem t81740_ok : checkTreeNode 11 72 10 [1,3,9,6,8,0,2,0,5,7] [] [] t81740 = true := by
  decide +kernel
def t81739 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t81739_ok : checkTreeNode 11 72 10 [1,3,0,6,8,0,2,0,5,7] [9] [] t81739 = true := by
  decide +kernel
def t81738 : CertTree := (.branch false t120276 [(2,t120277),(4,t120278),(7,t120279)])
theorem t81738_ok : checkTreeNode 11 72 10 [1,3,0,6,0,7,2,0,5,8] [] [] t81738 = true := by
  dsimp only [t81738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120276_ok,t120277_ok,t120278_ok,t120279_ok]
  decide +kernel
def t81737 : CertTree := (.advance 0 3 t120275)
theorem t81737_ok : checkTreeNode 11 72 10 [1,3,6,0,8,0,2,0,5,7] [] [] t81737 = true := by
  dsimp only [t81737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120275_ok]
  decide +kernel
def t81736 : CertTree := (.advance 0 3 t120274)
theorem t81736_ok : checkTreeNode 11 72 10 [1,3,6,0,7,0,2,0,5,8] [] [] t81736 = true := by
  dsimp only [t81736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120274_ok]
  decide +kernel
def t81248 : CertTree := (.advance 5 7 t119749)
theorem t81248_ok : checkTreeNode 11 72 10 [1,4,0,0,0,2,8,7,6,3] [] [] t81248 = true := by
  dsimp only [t81248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119749_ok]
  decide +kernel
def t81247 : CertTree := (.advance 4 6 t119748)
theorem t81247_ok : checkTreeNode 11 72 10 [1,4,0,0,8,2,0,7,6,3] [] [] t81247 = true := by
  dsimp only [t81247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119748_ok]
  decide +kernel
def t81246 : CertTree := (.branch false t119744 [(2,t119745),(4,t119746),(6,t119747)])
theorem t81246_ok : checkTreeNode 11 72 10 [1,4,0,8,0,2,0,7,6,3] [] [] t81246 = true := by
  dsimp only [t81246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119744_ok,t119745_ok,t119746_ok,t119747_ok]
  decide +kernel
def t81245 : CertTree := (.branch false t119740 [(2,t119741),(4,t119742),(6,t119743)])
theorem t81245_ok : checkTreeNode 11 72 10 [1,4,0,7,0,2,0,8,6,3] [] [] t81245 = true := by
  dsimp only [t81245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119740_ok,t119741_ok,t119742_ok,t119743_ok]
  decide +kernel
def t81244 : CertTree := (.advance 5 7 t119739)
theorem t81244_ok : checkTreeNode 11 72 10 [1,4,0,7,0,2,8,0,6,3] [] [] t81244 = true := by
  dsimp only [t81244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119739_ok]
  decide +kernel
def t81243 : CertTree := (.advance 4 6 t119738)
theorem t81243_ok : checkTreeNode 11 72 10 [1,4,0,7,8,2,0,0,6,3] [] [] t81243 = true := by
  dsimp only [t81243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119738_ok]
  decide +kernel
def t81242 : CertTree := (.branch false t119734 [(4,t119735),(6,t119736),(7,t119737)])
theorem t81242_ok : checkTreeNode 11 72 10 [1,4,8,7,0,2,0,0,6,3] [] [] t81242 = true := by
  dsimp only [t81242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119734_ok,t119735_ok,t119736_ok,t119737_ok]
  decide +kernel
def t81241 : CertTree := (.branch false t119729 [(2,t119730),(4,t119731),(6,t119732),(7,t119733)])
theorem t81241_ok : checkTreeNode 11 72 10 [1,4,0,7,0,2,0,0,6,3] [8] [] t81241 = true := by
  dsimp only [t81241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119729_ok,t119730_ok,t119731_ok,t119732_ok,t119733_ok]
  decide +kernel
def t81240 : CertTree := (.branch false t119725 [(3,t119726),(4,t119727),(6,t119728)])
theorem t81240_ok : checkTreeNode 11 72 10 [1,4,7,0,0,2,0,8,6,3] [] [] t81240 = true := by
  dsimp only [t81240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119725_ok,t119726_ok,t119727_ok,t119728_ok]
  decide +kernel
def t81239 : CertTree := (.branch false t119721 [(4,t119722),(6,t119723),(7,t119724)])
theorem t81239_ok : checkTreeNode 11 72 10 [1,4,7,8,0,2,0,0,6,3] [] [] t81239 = true := by
  dsimp only [t81239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119721_ok,t119722_ok,t119723_ok,t119724_ok]
  decide +kernel
def t47903 : CertTree := (.branch false t81764 [(2,t81765),(3,t81766),(5,t81767)])
theorem t47903_ok : checkTreeNode 11 72 9 [1,3,0,0,6,0,2,8,5,7] [] [] t47903 = true := by
  dsimp only [t47903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81764_ok,t81765_ok,t81766_ok,t81767_ok]
  decide +kernel
def t47902 : CertTree := (.branch false t81760 [(2,t81761),(3,t81762),(7,t81763)])
theorem t47902_ok : checkTreeNode 11 72 9 [1,3,0,0,6,8,2,0,5,7] [] [] t47902 = true := by
  dsimp only [t47902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81760_ok,t81761_ok,t81762_ok,t81763_ok]
  decide +kernel
def t47901 : CertTree := (.branch false t81756 [(2,t81757),(5,t81758),(7,t81759)])
theorem t47901_ok : checkTreeNode 11 72 9 [1,3,0,8,6,0,2,0,5,7] [] [] t47901 = true := by
  dsimp only [t47901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81756_ok,t81757_ok,t81758_ok,t81759_ok]
  decide +kernel
def t47900 : CertTree := (.conflictDup 0 3 8 10)
theorem t47900_ok : checkTreeNode 11 72 9 [1,3,8,0,6,0,2,0,5,7] [] [] t47900 = true := by
  decide +kernel
def t47899 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t47899_ok : checkTreeNode 11 72 9 [1,3,0,0,6,0,2,0,5,7] [8] [] t47899 = true := by
  decide +kernel
def t47898 : CertTree := (.advance 6 8 t81755)
theorem t47898_ok : checkTreeNode 11 72 9 [1,3,0,0,6,0,2,7,5,8] [] [] t47898 = true := by
  dsimp only [t47898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81755_ok]
  decide +kernel
def t47897 : CertTree := (.conflictDup 4 6 6 9)
theorem t47897_ok : checkTreeNode 11 72 9 [1,3,0,0,6,8,2,7,5,0] [] [] t47897 = true := by
  decide +kernel
def t47896 : CertTree := (.conflictDup 3 5 6 9)
theorem t47896_ok : checkTreeNode 11 72 9 [1,3,0,8,6,0,2,7,5,0] [] [] t47896 = true := by
  decide +kernel
def t47895 : CertTree := (.conflictDup 0 3 7 9)
theorem t47895_ok : checkTreeNode 11 72 9 [1,3,8,0,6,0,2,7,5,0] [] [] t47895 = true := by
  decide +kernel
def t47894 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t47894_ok : checkTreeNode 11 72 9 [1,3,0,0,6,0,2,7,5,0] [8] [] t47894 = true := by
  decide +kernel
def t47893 : CertTree := (.conflictDup 4 6 8 10)
theorem t47893_ok : checkTreeNode 11 72 9 [1,3,0,0,6,7,2,0,5,8] [] [] t47893 = true := by
  decide +kernel
def t47892 : CertTree := (.conflictDup 4 6 7 9)
theorem t47892_ok : checkTreeNode 11 72 9 [1,3,0,0,6,7,2,8,5,0] [] [] t47892 = true := by
  decide +kernel
def t47891 : CertTree := (.dual 10005 [(556,p 0xa94a495290714830a41442083c718838c2),(555,p 0x2a52924c941c420c1c318818c2)] [])
theorem t47891_ok : checkTreeNode 11 72 9 [1,3,0,8,6,7,2,0,5,0] [] [] t47891 = true := by
  decide +kernel
def t47890 : CertTree := (.dual 9998 [(370,p 0xa94a495290714830941478e41872083902),(2963,p 0x2a529244841c2108),(1111,p 0x54a5242108)] [])
theorem t47890_ok : checkTreeNode 11 72 9 [1,3,8,0,6,7,2,0,5,0] [] [] t47890 = true := by
  decide +kernel
def t47889 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t47889_ok : checkTreeNode 11 72 9 [1,3,0,0,6,7,2,0,5,0] [8] [] t47889 = true := by
  decide +kernel
def t47888 : CertTree := (.conflictDup 3 5 8 10)
theorem t47888_ok : checkTreeNode 11 72 9 [1,3,0,7,6,0,2,0,5,8] [] [] t47888 = true := by
  decide +kernel
def t47887 : CertTree := (.conflictDup 3 5 7 9)
theorem t47887_ok : checkTreeNode 11 72 9 [1,3,0,7,6,0,2,8,5,0] [] [] t47887 = true := by
  decide +kernel
def t47886 : CertTree := (.dual 13 [(1,p 0xa94a49529071483094144a083c618830c2)] [])
theorem t47886_ok : checkTreeNode 11 72 9 [1,3,0,7,6,8,2,0,5,0] [] [] t47886 = true := by
  decide +kernel
def t47885 : CertTree := (.dual 10000 [(385,p 0x2a529254a41c98e62873103986),(1153,p 0x1529492a4a0e4463143188),(385,p 0xa528318c),(4615,p 0x5294)] [])
theorem t47885_ok : checkTreeNode 11 72 9 [1,3,8,7,6,0,2,0,5,0] [] [] t47885 = true := by
  decide +kernel
def t47884 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t47884_ok : checkTreeNode 11 72 9 [1,3,0,7,6,0,2,0,5,0] [8] [] t47884 = true := by
  decide +kernel
def t47883 : CertTree := (.branch false t81751 [(3,t81752),(5,t81753),(7,t81754)])
theorem t47883_ok : checkTreeNode 11 72 9 [1,3,7,0,6,0,2,0,5,8] [] [] t47883 = true := by
  dsimp only [t47883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81751_ok,t81752_ok,t81753_ok,t81754_ok]
  decide +kernel
def t47882 : CertTree := (.conflictDup 1 3 6 8)
theorem t47882_ok : checkTreeNode 11 72 9 [1,3,7,0,6,0,2,8,5,0] [] [] t47882 = true := by
  decide +kernel
def t47881 : CertTree := (.conflictDup 1 3 5 7)
theorem t47881_ok : checkTreeNode 11 72 9 [1,3,7,0,6,8,2,0,5,0] [] [] t47881 = true := by
  decide +kernel
def t47880 : CertTree := (.dual 10000 [(385,p 0x2a529254a41c98e62873103986),(1153,p 0x1529492a4a0e4463143188),(385,p 0xa528318c),(4615,p 0x5294)] [])
theorem t47880_ok : checkTreeNode 11 72 9 [1,3,7,8,6,0,2,0,5,0] [] [] t47880 = true := by
  decide +kernel
def t47879 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t47879_ok : checkTreeNode 11 72 9 [1,3,7,0,6,0,2,0,5,0] [8] [] t47879 = true := by
  decide +kernel
def t47878 : CertTree := (.branch false t81747 [(2,t81748),(4,t81749),(5,t81750)])
theorem t47878_ok : checkTreeNode 11 72 9 [1,3,0,6,0,0,2,8,5,7] [] [] t47878 = true := by
  dsimp only [t47878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81747_ok,t81748_ok,t81749_ok,t81750_ok]
  decide +kernel
def t47877 : CertTree := (.branch false t81743 [(2,t81744),(4,t81745),(7,t81746)])
theorem t47877_ok : checkTreeNode 11 72 9 [1,3,0,6,0,8,2,0,5,7] [] [] t47877 = true := by
  dsimp only [t47877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81743_ok,t81744_ok,t81745_ok,t81746_ok]
  decide +kernel
def t47876 : CertTree := (.branch false t81739 [(2,t81740),(5,t81741),(7,t81742)])
theorem t47876_ok : checkTreeNode 11 72 9 [1,3,0,6,8,0,2,0,5,7] [] [] t47876 = true := by
  dsimp only [t47876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81739_ok,t81740_ok,t81741_ok,t81742_ok]
  decide +kernel
def t47875 : CertTree := (.conflictDup 0 3 8 10)
theorem t47875_ok : checkTreeNode 11 72 9 [1,3,8,6,0,0,2,0,5,7] [] [] t47875 = true := by
  decide +kernel
def t47874 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t47874_ok : checkTreeNode 11 72 9 [1,3,0,6,0,0,2,0,5,7] [8] [] t47874 = true := by
  decide +kernel
def t47873 : CertTree := (.advance 5 7 t81738)
theorem t47873_ok : checkTreeNode 11 72 9 [1,3,0,6,0,7,2,0,5,8] [] [] t47873 = true := by
  dsimp only [t47873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81738_ok]
  decide +kernel
def t47872 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t47872_ok : checkTreeNode 11 72 9 [1,3,0,6,0,7,2,8,5,0] [] [] t47872 = true := by
  decide +kernel
def t47871 : CertTree := (.dual 33 [(1,p 0xa94a495290714830941442083c718838c2),(3,p 0x2a529254941c4a0c24418820c2)] [])
theorem t47871_ok : checkTreeNode 11 72 9 [1,3,0,6,8,7,2,0,5,0] [] [] t47871 = true := by
  decide +kernel
def t47870 : CertTree := (.dual 10001 [(1667,p 0x152949264a0e21061e2948),(833,p 0x2a529244841c394a),(833,p 0xa528294a)] [])
theorem t47870_ok : checkTreeNode 11 72 9 [1,3,8,6,0,7,2,0,5,0] [] [] t47870 = true := by
  decide +kernel
def t47869 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t47869_ok : checkTreeNode 11 72 9 [1,3,0,6,0,7,2,0,5,0] [8] [] t47869 = true := by
  decide +kernel
def t47868 : CertTree := (.conflictDup 3 5 8 10)
theorem t47868_ok : checkTreeNode 11 72 9 [1,3,0,6,7,0,2,0,5,8] [] [] t47868 = true := by
  decide +kernel
def t47867 : CertTree := (.conflictDup 3 5 7 9)
theorem t47867_ok : checkTreeNode 11 72 9 [1,3,0,6,7,0,2,8,5,0] [] [] t47867 = true := by
  decide +kernel
def t47866 : CertTree := (.dual 13 [(1,p 0xa94a49529071483094144a083c618830c2)] [])
theorem t47866_ok : checkTreeNode 11 72 9 [1,3,0,6,7,8,2,0,5,0] [] [] t47866 = true := by
  decide +kernel
def t47865 : CertTree := (.dual 10000 [(385,p 0x2a529254a41c98e62873103986),(1153,p 0x1529492a4a0e4463143188),(385,p 0xa528318c),(4615,p 0x5294)] [])
theorem t47865_ok : checkTreeNode 11 72 9 [1,3,8,6,7,0,2,0,5,0] [] [] t47865 = true := by
  decide +kernel
def t47864 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t47864_ok : checkTreeNode 11 72 9 [1,3,0,6,7,0,2,0,5,0] [8] [] t47864 = true := by
  decide +kernel
def t47863 : CertTree := (.conflictDup 0 3 6 8)
theorem t47863_ok : checkTreeNode 11 72 9 [1,3,6,0,0,0,2,8,5,7] [] [] t47863 = true := by
  decide +kernel
def t47862 : CertTree := (.conflictDup 0 3 5 7)
theorem t47862_ok : checkTreeNode 11 72 9 [1,3,6,0,0,8,2,0,5,7] [] [] t47862 = true := by
  decide +kernel
def t47861 : CertTree := (.advance 1 3 t81737)
theorem t47861_ok : checkTreeNode 11 72 9 [1,3,6,0,8,0,2,0,5,7] [] [] t47861 = true := by
  dsimp only [t47861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81737_ok]
  decide +kernel
def t47860 : CertTree := (.dual 4 [(1,p 0x4c841c7962948),(1,p 0x84207962948)] [])
theorem t47860_ok : checkTreeNode 11 72 9 [1,3,6,8,0,0,2,0,5,7] [] [] t47860 = true := by
  decide +kernel
def t47859 : CertTree := (.dual 30 [(1,p 0x54a41caa278c41852082902),(2,p 0x54a41c89e68a41842082102),(2,p 0xa42079a2908),(1,p 0x6962108)] [])
theorem t47859_ok : checkTreeNode 11 72 9 [1,3,6,0,0,0,2,0,5,7] [8] [] t47859 = true := by
  decide +kernel
def t47858 : CertTree := (.advance 1 3 t81736)
theorem t47858_ok : checkTreeNode 11 72 9 [1,3,6,0,7,0,2,0,5,8] [] [] t47858 = true := by
  dsimp only [t47858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81736_ok]
  decide +kernel
def t47857 : CertTree := (.conflictDup 0 3 6 8)
theorem t47857_ok : checkTreeNode 11 72 9 [1,3,6,0,7,0,2,8,5,0] [] [] t47857 = true := by
  decide +kernel
def t47856 : CertTree := (.conflictDup 0 3 5 7)
theorem t47856_ok : checkTreeNode 11 72 9 [1,3,6,0,7,8,2,0,5,0] [] [] t47856 = true := by
  decide +kernel
def t47855 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t47855_ok : checkTreeNode 11 72 9 [1,3,6,8,7,0,2,0,5,0] [] [] t47855 = true := by
  decide +kernel
def t47854 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t47854_ok : checkTreeNode 11 72 9 [1,3,6,0,7,0,2,0,5,0] [8] [] t47854 = true := by
  decide +kernel
def t47456 : CertTree := (.advance 8 10 t81248)
theorem t47456_ok : checkTreeNode 11 72 9 [1,4,0,0,0,2,8,7,6,3] [] [] t47456 = true := by
  dsimp only [t47456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81248_ok]
  decide +kernel
def t47455 : CertTree := (.advance 8 10 t81247)
theorem t47455_ok : checkTreeNode 11 72 9 [1,4,0,0,8,2,0,7,6,3] [] [] t47455 = true := by
  dsimp only [t47455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81247_ok]
  decide +kernel
def t47454 : CertTree := (.advance 8 10 t81246)
theorem t47454_ok : checkTreeNode 11 72 9 [1,4,0,8,0,2,0,7,6,3] [] [] t47454 = true := by
  dsimp only [t47454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81246_ok]
  decide +kernel
def t47453 : CertTree := (.conflictDup 0 3 7 9)
theorem t47453_ok : checkTreeNode 11 72 9 [1,4,8,0,0,2,0,7,6,3] [] [] t47453 = true := by
  decide +kernel
def t47452 : CertTree := (.dual 10002 [(286,p 0x2a51cc3cd24418820c2),(1143,p 0x1e39cc34b1c318818c2),(1142,p 0x1e39cc3491c318818c2),(1429,p 0x3c739869218c6)] [])
theorem t47452_ok : checkTreeNode 11 72 9 [1,4,0,0,0,2,0,7,6,3] [8] [] t47452 = true := by
  decide +kernel
def t47451 : CertTree := (.advance 8 10 t81245)
theorem t47451_ok : checkTreeNode 11 72 9 [1,4,0,7,0,2,0,8,6,3] [] [] t47451 = true := by
  dsimp only [t47451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81245_ok]
  decide +kernel
def t47450 : CertTree := (.advance 8 10 t81244)
theorem t47450_ok : checkTreeNode 11 72 9 [1,4,0,7,0,2,8,0,6,3] [] [] t47450 = true := by
  dsimp only [t47450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81244_ok]
  decide +kernel
def t47449 : CertTree := (.advance 8 10 t81243)
theorem t47449_ok : checkTreeNode 11 72 9 [1,4,0,7,8,2,0,0,6,3] [] [] t47449 = true := by
  dsimp only [t47449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81243_ok]
  decide +kernel
def t47448 : CertTree := (.advance 8 10 t81242)
theorem t47448_ok : checkTreeNode 11 72 9 [1,4,8,7,0,2,0,0,6,3] [] [] t47448 = true := by
  dsimp only [t47448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81242_ok]
  decide +kernel
def t47447 : CertTree := (.advance 8 10 t81241)
theorem t47447_ok : checkTreeNode 11 72 9 [1,4,0,7,0,2,0,0,6,3] [8] [] t47447 = true := by
  dsimp only [t47447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81241_ok]
  decide +kernel
def t47446 : CertTree := (.advance 8 10 t81240)
theorem t47446_ok : checkTreeNode 11 72 9 [1,4,7,0,0,2,0,8,6,3] [] [] t47446 = true := by
  dsimp only [t47446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81240_ok]
  decide +kernel
def t47445 : CertTree := (.dual 2 [(1,p 0x21081a2108),(1,p 0x84202108)] [])
theorem t47445_ok : checkTreeNode 11 72 9 [1,4,7,0,0,2,8,0,6,3] [] [] t47445 = true := by
  decide +kernel
def t47444 : CertTree := (.dual 2 [(1,p 0x113c73982108),(1,p 0x84202108)] [])
theorem t47444_ok : checkTreeNode 11 72 9 [1,4,7,0,8,2,0,0,6,3] [] [] t47444 = true := by
  decide +kernel
def t47443 : CertTree := (.advance 8 10 t81239)
theorem t47443_ok : checkTreeNode 11 72 9 [1,4,7,8,0,2,0,0,6,3] [] [] t47443 = true := by
  dsimp only [t47443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81239_ok]
  decide +kernel
def t47442 : CertTree := (.dual 10002 [(286,p 0x55528e61e68841842082102),(1143,p 0x54f1ce61a2908),(1428,p 0x4cf1ce61a2108),(1143,p 0x44f1ce61a2108)] [])
theorem t47442_ok : checkTreeNode 11 72 9 [1,4,7,0,0,2,0,0,6,3] [8] [] t47442 = true := by
  decide +kernel
def t24089 : CertTree := (.branch false t47899 [(2,t47900),(3,t47901),(5,t47902),(7,t47903)])
theorem t24089_ok : checkTreeNode 11 72 8 [1,3,0,0,6,0,2,0,5,7] [] [] t24089 = true := by
  dsimp only [t24089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47899_ok,t47900_ok,t47901_ok,t47902_ok,t47903_ok]
  decide +kernel
def t24088 : CertTree := (.branch false t47894 [(2,t47895),(3,t47896),(5,t47897),(9,t47898)])
theorem t24088_ok : checkTreeNode 11 72 8 [1,3,0,0,6,0,2,7,5,0] [] [] t24088 = true := by
  dsimp only [t24088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47894_ok,t47895_ok,t47896_ok,t47897_ok,t47898_ok]
  decide +kernel
def t24087 : CertTree := (.branch false t47889 [(2,t47890),(3,t47891),(7,t47892),(9,t47893)])
theorem t24087_ok : checkTreeNode 11 72 8 [1,3,0,0,6,7,2,0,5,0] [] [] t24087 = true := by
  dsimp only [t24087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47889_ok,t47890_ok,t47891_ok,t47892_ok,t47893_ok]
  decide +kernel
def t24086 : CertTree := (.branch false t47884 [(2,t47885),(5,t47886),(7,t47887),(9,t47888)])
theorem t24086_ok : checkTreeNode 11 72 8 [1,3,0,7,6,0,2,0,5,0] [] [] t24086 = true := by
  dsimp only [t24086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47884_ok,t47885_ok,t47886_ok,t47887_ok,t47888_ok]
  decide +kernel
def t24085 : CertTree := (.branch false t47879 [(3,t47880),(5,t47881),(7,t47882),(9,t47883)])
theorem t24085_ok : checkTreeNode 11 72 8 [1,3,7,0,6,0,2,0,5,0] [] [] t24085 = true := by
  dsimp only [t24085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47879_ok,t47880_ok,t47881_ok,t47882_ok,t47883_ok]
  decide +kernel
def t24084 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t24084_ok : checkTreeNode 11 72 8 [1,3,0,0,6,0,2,0,5,0] [7] [] t24084 = true := by
  decide +kernel
def t24083 : CertTree := (.branch false t47874 [(2,t47875),(4,t47876),(5,t47877),(7,t47878)])
theorem t24083_ok : checkTreeNode 11 72 8 [1,3,0,6,0,0,2,0,5,7] [] [] t24083 = true := by
  dsimp only [t24083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47874_ok,t47875_ok,t47876_ok,t47877_ok,t47878_ok]
  decide +kernel
def t24082 : CertTree := (.dual 10002 [(1667,p 0x15294914a40a51c99e294824418820c2),(3333,p 0xa528294a)] [])
theorem t24082_ok : checkTreeNode 11 72 8 [1,3,0,6,0,0,2,7,5,0] [] [] t24082 = true := by
  decide +kernel
def t24081 : CertTree := (.branch false t47869 [(2,t47870),(4,t47871),(7,t47872),(9,t47873)])
theorem t24081_ok : checkTreeNode 11 72 8 [1,3,0,6,0,7,2,0,5,0] [] [] t24081 = true := by
  dsimp only [t24081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47869_ok,t47870_ok,t47871_ok,t47872_ok,t47873_ok]
  decide +kernel
def t24080 : CertTree := (.branch false t47864 [(2,t47865),(5,t47866),(7,t47867),(9,t47868)])
theorem t24080_ok : checkTreeNode 11 72 8 [1,3,0,6,7,0,2,0,5,0] [] [] t24080 = true := by
  dsimp only [t24080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47864_ok,t47865_ok,t47866_ok,t47867_ok,t47868_ok]
  decide +kernel
def t24079 : CertTree := (.dual 2 [(1,p 0x2a529244841c7962948)] [])
theorem t24079_ok : checkTreeNode 11 72 8 [1,3,7,6,0,0,2,0,5,0] [] [] t24079 = true := by
  decide +kernel
def t24078 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t24078_ok : checkTreeNode 11 72 8 [1,3,0,6,0,0,2,0,5,0] [7] [] t24078 = true := by
  decide +kernel
def t24077 : CertTree := (.branch false t47859 [(3,t47860),(4,t47861),(5,t47862),(7,t47863)])
theorem t24077_ok : checkTreeNode 11 72 8 [1,3,6,0,0,0,2,0,5,7] [] [] t24077 = true := by
  dsimp only [t24077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47859_ok,t47860_ok,t47861_ok,t47862_ok,t47863_ok]
  decide +kernel
def t24076 : CertTree := (.conflictDup 1 3 6 8)
theorem t24076_ok : checkTreeNode 11 72 8 [1,3,6,0,0,0,2,7,5,0] [] [] t24076 = true := by
  decide +kernel
def t24075 : CertTree := (.conflictDup 1 3 5 7)
theorem t24075_ok : checkTreeNode 11 72 8 [1,3,6,0,0,7,2,0,5,0] [] [] t24075 = true := by
  decide +kernel
def t24074 : CertTree := (.branch false t47854 [(3,t47855),(5,t47856),(7,t47857),(9,t47858)])
theorem t24074_ok : checkTreeNode 11 72 8 [1,3,6,0,7,0,2,0,5,0] [] [] t24074 = true := by
  dsimp only [t24074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47854_ok,t47855_ok,t47856_ok,t47857_ok,t47858_ok]
  decide +kernel
def t24073 : CertTree := (.dual 2 [(1,p 0x2a529244841c7962948)] [])
theorem t24073_ok : checkTreeNode 11 72 8 [1,3,6,7,0,0,2,0,5,0] [] [] t24073 = true := by
  decide +kernel
def t24072 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa278c41852082902),(2,p 0x2a529254a41c89e68a41842082102),(2,p 0xa94a48a42079a2908),(1,p 0x54a5246962108),(9,p 0x5294)] [])
theorem t24072_ok : checkTreeNode 11 72 8 [1,3,6,0,0,0,2,0,5,0] [7] [] t24072 = true := by
  decide +kernel
def t23798 : CertTree := (.branch false t47452 [(2,t47453),(3,t47454),(4,t47455),(6,t47456)])
theorem t23798_ok : checkTreeNode 11 72 8 [1,4,0,0,0,2,0,7,6,3] [] [] t23798 = true := by
  dsimp only [t23798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47452_ok,t47453_ok,t47454_ok,t47455_ok,t47456_ok]
  decide +kernel
def t23797 : CertTree := (.conflictDup 5 7 8 10)
theorem t23797_ok : checkTreeNode 11 72 8 [1,4,0,0,0,2,7,0,6,3] [] [] t23797 = true := by
  decide +kernel
def t23796 : CertTree := (.conflictDup 4 6 8 10)
theorem t23796_ok : checkTreeNode 11 72 8 [1,4,0,0,7,2,0,0,6,3] [] [] t23796 = true := by
  decide +kernel
def t23795 : CertTree := (.branch false t47447 [(2,t47448),(4,t47449),(6,t47450),(7,t47451)])
theorem t23795_ok : checkTreeNode 11 72 8 [1,4,0,7,0,2,0,0,6,3] [] [] t23795 = true := by
  dsimp only [t23795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47447_ok,t47448_ok,t47449_ok,t47450_ok,t47451_ok]
  decide +kernel
def t23794 : CertTree := (.branch false t47442 [(3,t47443),(4,t47444),(6,t47445),(7,t47446)])
theorem t23794_ok : checkTreeNode 11 72 8 [1,4,7,0,0,2,0,0,6,3] [] [] t23794 = true := by
  dsimp only [t23794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47442_ok,t47443_ok,t47444_ok,t47445_ok,t47446_ok]
  decide +kernel
def t23793 : CertTree := (.dual 10002 [(1429,p 0xaa241cc3cd24418820c2),(1428,p 0x133c739869218c6)] [])
theorem t23793_ok : checkTreeNode 11 72 8 [1,4,0,0,0,2,0,0,6,3] [7] [] t23793 = true := by
  decide +kernel
def t9506 : CertTree := (.branch false t24084 [(2,t24085),(3,t24086),(5,t24087),(7,t24088),(9,t24089)])
theorem t9506_ok : checkTreeNode 11 72 7 [1,3,0,0,6,0,2,0,5,0] [] [] t9506 = true := by
  dsimp only [t9506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24084_ok,t24085_ok,t24086_ok,t24087_ok,t24088_ok,t24089_ok]
  decide +kernel
def t9505 : CertTree := (.branch false t24078 [(2,t24079),(4,t24080),(5,t24081),(7,t24082),(9,t24083)])
theorem t9505_ok : checkTreeNode 11 72 7 [1,3,0,6,0,0,2,0,5,0] [] [] t9505 = true := by
  dsimp only [t9505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24078_ok,t24079_ok,t24080_ok,t24081_ok,t24082_ok,t24083_ok]
  decide +kernel
def t9504 : CertTree := (.branch false t24072 [(3,t24073),(4,t24074),(5,t24075),(7,t24076),(9,t24077)])
theorem t9504_ok : checkTreeNode 11 72 7 [1,3,6,0,0,0,2,0,5,0] [] [] t9504 = true := by
  dsimp only [t9504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24072_ok,t24073_ok,t24074_ok,t24075_ok,t24076_ok,t24077_ok]
  decide +kernel
def t9503 : CertTree := (.dual 30 [(1,p 0x54a524a94839544f34518828c2),(2,p 0x54a524a9483913cd2c418820c2),(2,p 0x15294914840f34b1c318818c2),(1,p 0x54a5246962108),(9,p 0x5294)] [])
theorem t9503_ok : checkTreeNode 11 72 7 [1,3,0,0,0,0,2,0,5,0] [6] [] t9503 = true := by
  decide +kernel
def t9355 : CertTree := (.branch false t23793 [(2,t23794),(3,t23795),(4,t23796),(6,t23797),(7,t23798)])
theorem t9355_ok : checkTreeNode 11 72 7 [1,4,0,0,0,2,0,0,6,3] [] [] t9355 = true := by
  dsimp only [t9355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23793_ok,t23794_ok,t23795_ok,t23796_ok,t23797_ok,t23798_ok]
  decide +kernel
end Pure11L72
