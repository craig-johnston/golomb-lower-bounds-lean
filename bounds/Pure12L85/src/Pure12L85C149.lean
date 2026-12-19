import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t186660 : CertTree := (.conflictDup 4 6 6 8)
theorem t186660_ok : checkTreeNode 12 85 14 [1,2,0,10,8,12,7,13,4,5,6] [] [] t186660 = true := by
  decide +kernel
def t186659 : CertTree := (.conflictDup 1 3 8 11)
theorem t186659_ok : checkTreeNode 12 85 14 [1,2,13,10,8,12,7,0,4,5,6] [] [] t186659 = true := by
  decide +kernel
def t186658 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186658_ok : checkTreeNode 12 85 14 [1,2,0,10,8,12,7,0,4,5,6] [13] [] t186658 = true := by
  decide +kernel
def t186657 : CertTree := (.conflictDup 5 7 7 9)
theorem t186657_ok : checkTreeNode 12 85 14 [1,2,0,8,12,7,10,13,4,5,6] [] [] t186657 = true := by
  decide +kernel
def t186656 : CertTree := (.conflictDup 1 3 8 11)
theorem t186656_ok : checkTreeNode 12 85 14 [1,2,13,8,12,7,10,0,4,5,6] [] [] t186656 = true := by
  decide +kernel
def t186655 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186655_ok : checkTreeNode 12 85 14 [1,2,0,8,12,7,10,0,4,5,6] [13] [] t186655 = true := by
  decide +kernel
def t186654 : CertTree := (.conflictDup 3 5 7 9)
theorem t186654_ok : checkTreeNode 12 85 14 [1,2,0,10,7,12,8,13,4,5,6] [] [] t186654 = true := by
  decide +kernel
def t186653 : CertTree := (.conflictDup 1 3 8 11)
theorem t186653_ok : checkTreeNode 12 85 14 [1,2,13,10,7,12,8,0,4,5,6] [] [] t186653 = true := by
  decide +kernel
def t186652 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186652_ok : checkTreeNode 12 85 14 [1,2,0,10,7,12,8,0,4,5,6] [13] [] t186652 = true := by
  decide +kernel
def t186651 : CertTree := (.conflictDup 3 6 7 11)
theorem t186651_ok : checkTreeNode 12 85 14 [1,2,0,10,11,8,6,13,4,5,7] [] [] t186651 = true := by
  decide +kernel
def t186650 : CertTree := (.conflictDup 0 3 8 11)
theorem t186650_ok : checkTreeNode 12 85 14 [1,2,13,10,11,8,6,0,4,5,7] [] [] t186650 = true := by
  decide +kernel
def t186649 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186649_ok : checkTreeNode 12 85 14 [1,2,0,10,11,8,6,0,4,5,7] [13] [] t186649 = true := by
  decide +kernel
def t186648 : CertTree := (.conflictDup 3 6 7 11)
theorem t186648_ok : checkTreeNode 12 85 14 [1,2,0,10,8,11,6,13,4,5,7] [] [] t186648 = true := by
  decide +kernel
def t186647 : CertTree := (.conflictDup 0 3 8 11)
theorem t186647_ok : checkTreeNode 12 85 14 [1,2,13,10,8,11,6,0,4,5,7] [] [] t186647 = true := by
  decide +kernel
def t186646 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186646_ok : checkTreeNode 12 85 14 [1,2,0,10,8,11,6,0,4,5,7] [13] [] t186646 = true := by
  decide +kernel
def t157877 : CertTree := (.dual 3 [(1,p 0x1e318a1c318818c2)] [])
theorem t157877_ok : checkTreeNode 12 85 13 [1,2,0,10,8,0,7,12,4,5,6] [] [] t157877 = true := by
  decide +kernel
def t157876 : CertTree := (.branch false t186658 [(2,t186659),(7,t186660)])
theorem t157876_ok : checkTreeNode 12 85 13 [1,2,0,10,8,12,7,0,4,5,6] [] [] t157876 = true := by
  dsimp only [t157876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186658_ok,t186659_ok,t186660_ok]
  decide +kernel
def t157875 : CertTree := (.conflictDup 0 3 8 11)
theorem t157875_ok : checkTreeNode 12 85 13 [1,2,12,10,8,0,7,0,4,5,6] [] [] t157875 = true := by
  decide +kernel
def t157874 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t157874_ok : checkTreeNode 12 85 13 [1,2,0,10,8,0,7,0,4,5,6] [12] [] t157874 = true := by
  decide +kernel
def t157873 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t157873_ok : checkTreeNode 12 85 13 [1,2,0,8,0,7,10,12,4,5,6] [] [] t157873 = true := by
  decide +kernel
def t157872 : CertTree := (.branch false t186655 [(2,t186656),(7,t186657)])
theorem t157872_ok : checkTreeNode 12 85 13 [1,2,0,8,12,7,10,0,4,5,6] [] [] t157872 = true := by
  dsimp only [t157872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186655_ok,t186656_ok,t186657_ok]
  decide +kernel
def t157871 : CertTree := (.conflictDup 0 3 8 11)
theorem t157871_ok : checkTreeNode 12 85 13 [1,2,12,8,0,7,10,0,4,5,6] [] [] t157871 = true := by
  decide +kernel
def t157870 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t157870_ok : checkTreeNode 12 85 13 [1,2,0,8,0,7,10,0,4,5,6] [12] [] t157870 = true := by
  decide +kernel
def t157869 : CertTree := (.dual 3 [(1,p 0x1e318a1c318818c2)] [])
theorem t157869_ok : checkTreeNode 12 85 13 [1,2,0,10,7,0,8,12,4,5,6] [] [] t157869 = true := by
  decide +kernel
def t157868 : CertTree := (.branch false t186652 [(2,t186653),(7,t186654)])
theorem t157868_ok : checkTreeNode 12 85 13 [1,2,0,10,7,12,8,0,4,5,6] [] [] t157868 = true := by
  dsimp only [t157868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186652_ok,t186653_ok,t186654_ok]
  decide +kernel
def t157867 : CertTree := (.conflictDup 0 3 8 11)
theorem t157867_ok : checkTreeNode 12 85 13 [1,2,12,10,7,0,8,0,4,5,6] [] [] t157867 = true := by
  decide +kernel
def t157866 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t157866_ok : checkTreeNode 12 85 13 [1,2,0,10,7,0,8,0,4,5,6] [12] [] t157866 = true := by
  decide +kernel
def t157865 : CertTree := (.branch false t186649 [(2,t186650),(7,t186651)])
theorem t157865_ok : checkTreeNode 12 85 13 [1,2,0,10,11,8,6,0,4,5,7] [] [] t157865 = true := by
  dsimp only [t157865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186649_ok,t186650_ok,t186651_ok]
  decide +kernel
def t157864 : CertTree := (.branch false t186646 [(2,t186647),(7,t186648)])
theorem t157864_ok : checkTreeNode 12 85 13 [1,2,0,10,8,11,6,0,4,5,7] [] [] t157864 = true := by
  dsimp only [t157864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186646_ok,t186647_ok,t186648_ok]
  decide +kernel
def t118038 : CertTree := (.branch false t157874 [(2,t157875),(5,t157876),(7,t157877)])
theorem t118038_ok : checkTreeNode 12 85 12 [1,2,0,10,8,0,7,0,4,5,6] [] [] t118038 = true := by
  dsimp only [t118038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157874_ok,t157875_ok,t157876_ok,t157877_ok]
  decide +kernel
def t118037 : CertTree := (.branch false t157870 [(2,t157871),(4,t157872),(7,t157873)])
theorem t118037_ok : checkTreeNode 12 85 12 [1,2,0,8,0,7,10,0,4,5,6] [] [] t118037 = true := by
  dsimp only [t118037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157870_ok,t157871_ok,t157872_ok,t157873_ok]
  decide +kernel
def t118036 : CertTree := (.branch false t157866 [(2,t157867),(5,t157868),(7,t157869)])
theorem t118036_ok : checkTreeNode 12 85 12 [1,2,0,10,7,0,8,0,4,5,6] [] [] t118036 = true := by
  dsimp only [t118036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157866_ok,t157867_ok,t157868_ok,t157869_ok]
  decide +kernel
def t118035 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t118035_ok : checkTreeNode 12 85 12 [1,2,0,10,0,8,6,11,4,5,7] [] [] t118035 = true := by
  decide +kernel
def t118034 : CertTree := (.advance 9 11 t157865)
theorem t118034_ok : checkTreeNode 12 85 12 [1,2,0,10,11,8,6,0,4,5,7] [] [] t118034 = true := by
  dsimp only [t118034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157865_ok]
  decide +kernel
def t118033 : CertTree := (.conflictDup 0 3 5 7)
theorem t118033_ok : checkTreeNode 12 85 12 [1,2,11,10,0,8,6,0,4,5,7] [] [] t118033 = true := by
  decide +kernel
def t118032 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t118032_ok : checkTreeNode 12 85 12 [1,2,0,10,0,8,6,0,4,5,7] [11] [] t118032 = true := by
  decide +kernel
def t118031 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t118031_ok : checkTreeNode 12 85 12 [1,2,0,10,8,0,6,11,4,5,7] [] [] t118031 = true := by
  decide +kernel
def t118030 : CertTree := (.advance 9 11 t157864)
theorem t118030_ok : checkTreeNode 12 85 12 [1,2,0,10,8,11,6,0,4,5,7] [] [] t118030 = true := by
  dsimp only [t118030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157864_ok]
  decide +kernel
def t118029 : CertTree := (.dual 4 [(1,p 0x1321071e398a),(1,p 0x4210)] [])
theorem t118029_ok : checkTreeNode 12 85 12 [1,2,11,10,8,0,6,0,4,5,7] [] [] t118029 = true := by
  decide +kernel
def t118028 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t118028_ok : checkTreeNode 12 85 12 [1,2,0,10,8,0,6,0,4,5,7] [11] [] t118028 = true := by
  decide +kernel
def t80380 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t80380_ok : checkTreeNode 12 85 11 [1,2,0,0,8,0,7,10,4,5,6] [] [] t80380 = true := by
  decide +kernel
def t80379 : CertTree := (.dual 3 [(1,p 0x990838b1c318818c2)] [])
theorem t80379_ok : checkTreeNode 12 85 11 [1,2,0,0,8,10,7,0,4,5,6] [] [] t80379 = true := by
  decide +kernel
def t80378 : CertTree := (.advance 9 11 t118038)
theorem t80378_ok : checkTreeNode 12 85 11 [1,2,0,10,8,0,7,0,4,5,6] [] [] t80378 = true := by
  dsimp only [t80378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118038_ok]
  decide +kernel
def t80377 : CertTree := (.dual 4 [(1,p 0x26420e3463142908),(1,p 0x42103463142908)] [])
theorem t80377_ok : checkTreeNode 12 85 11 [1,2,10,0,8,0,7,0,4,5,6] [] [] t80377 = true := by
  decide +kernel
def t80376 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t80376_ok : checkTreeNode 12 85 11 [1,2,0,0,8,0,7,0,4,5,6] [10] [] t80376 = true := by
  decide +kernel
def t80375 : CertTree := (.dual 3 [(1,p 0x111ce61a29481c318818c2)] [])
theorem t80375_ok : checkTreeNode 12 85 11 [1,2,0,8,0,7,0,10,4,5,6] [] [] t80375 = true := by
  decide +kernel
def t80374 : CertTree := (.advance 9 11 t118037)
theorem t80374_ok : checkTreeNode 12 85 11 [1,2,0,8,0,7,10,0,4,5,6] [] [] t80374 = true := by
  dsimp only [t80374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118037_ok]
  decide +kernel
def t80373 : CertTree := (.dual 10000 [(3333,p 0x99e39cc1c318818c2),(3334,p 0x2239ce)] [])
theorem t80373_ok : checkTreeNode 12 85 11 [1,2,0,8,10,7,0,0,4,5,6] [] [] t80373 = true := by
  decide +kernel
def t80372 : CertTree := (.dual 5 [(1,p 0x55120e61e3148)] [])
theorem t80372_ok : checkTreeNode 12 85 11 [1,2,10,8,0,7,0,0,4,5,6] [] [] t80372 = true := by
  decide +kernel
def t80371 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t80371_ok : checkTreeNode 12 85 11 [1,2,0,8,0,7,0,0,4,5,6] [10] [] t80371 = true := by
  decide +kernel
def t80370 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t80370_ok : checkTreeNode 12 85 11 [1,2,0,0,7,0,8,10,4,5,6] [] [] t80370 = true := by
  decide +kernel
def t80369 : CertTree := (.dual 3 [(1,p 0x990838b1c318818c2)] [])
theorem t80369_ok : checkTreeNode 12 85 11 [1,2,0,0,7,10,8,0,4,5,6] [] [] t80369 = true := by
  decide +kernel
def t80368 : CertTree := (.advance 9 11 t118036)
theorem t80368_ok : checkTreeNode 12 85 11 [1,2,0,10,7,0,8,0,4,5,6] [] [] t80368 = true := by
  dsimp only [t80368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118036_ok]
  decide +kernel
def t80367 : CertTree := (.dual 4 [(1,p 0x26420e3463142908),(1,p 0x42103463142908)] [])
theorem t80367_ok : checkTreeNode 12 85 11 [1,2,10,0,7,0,8,0,4,5,6] [] [] t80367 = true := by
  decide +kernel
def t80366 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t80366_ok : checkTreeNode 12 85 11 [1,2,0,0,7,0,8,0,4,5,6] [10] [] t80366 = true := by
  decide +kernel
def t80365 : CertTree := (.conflictDup 6 8 8 11)
theorem t80365_ok : checkTreeNode 12 85 11 [1,2,0,0,0,8,6,10,4,5,7] [] [] t80365 = true := by
  decide +kernel
def t80364 : CertTree := (.dual 3 [(1,p 0x990838b1c318818c2)] [])
theorem t80364_ok : checkTreeNode 12 85 11 [1,2,0,0,10,8,6,0,4,5,7] [] [] t80364 = true := by
  decide +kernel
def t80363 : CertTree := (.branch false t118032 [(2,t118033),(4,t118034),(7,t118035)])
theorem t80363_ok : checkTreeNode 12 85 11 [1,2,0,10,0,8,6,0,4,5,7] [] [] t80363 = true := by
  dsimp only [t80363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118032_ok,t118033_ok,t118034_ok,t118035_ok]
  decide +kernel
def t80362 : CertTree := (.conflictDup 1 3 9 11)
theorem t80362_ok : checkTreeNode 12 85 11 [1,2,10,0,0,8,6,0,4,5,7] [] [] t80362 = true := by
  decide +kernel
def t80361 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t80361_ok : checkTreeNode 12 85 11 [1,2,0,0,0,8,6,0,4,5,7] [10] [] t80361 = true := by
  decide +kernel
def t80360 : CertTree := (.conflictDup 6 8 8 11)
theorem t80360_ok : checkTreeNode 12 85 11 [1,2,0,0,8,0,6,10,4,5,7] [] [] t80360 = true := by
  decide +kernel
def t80359 : CertTree := (.conflictDup 5 7 8 11)
theorem t80359_ok : checkTreeNode 12 85 11 [1,2,0,0,8,10,6,0,4,5,7] [] [] t80359 = true := by
  decide +kernel
def t80358 : CertTree := (.branch false t118028 [(2,t118029),(5,t118030),(7,t118031)])
theorem t80358_ok : checkTreeNode 12 85 11 [1,2,0,10,8,0,6,0,4,5,7] [] [] t80358 = true := by
  dsimp only [t80358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118028_ok,t118029_ok,t118030_ok,t118031_ok]
  decide +kernel
def t80357 : CertTree := (.conflictDup 1 3 9 11)
theorem t80357_ok : checkTreeNode 12 85 11 [1,2,10,0,8,0,6,0,4,5,7] [] [] t80357 = true := by
  decide +kernel
def t80356 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t80356_ok : checkTreeNode 12 85 11 [1,2,0,0,8,0,6,0,4,5,7] [10] [] t80356 = true := by
  decide +kernel
def t80355 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t80355_ok : checkTreeNode 12 85 11 [1,2,0,0,6,0,8,10,4,5,7] [] [] t80355 = true := by
  decide +kernel
def t80354 : CertTree := (.conflictDup 4 6 8 11)
theorem t80354_ok : checkTreeNode 12 85 11 [1,2,0,0,6,10,8,0,4,5,7] [] [] t80354 = true := by
  decide +kernel
def t80353 : CertTree := (.conflictDup 3 5 8 11)
theorem t80353_ok : checkTreeNode 12 85 11 [1,2,0,10,6,0,8,0,4,5,7] [] [] t80353 = true := by
  decide +kernel
def t80352 : CertTree := (.conflictDup 1 3 9 11)
theorem t80352_ok : checkTreeNode 12 85 11 [1,2,10,0,6,0,8,0,4,5,7] [] [] t80352 = true := by
  decide +kernel
def t80351 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t80351_ok : checkTreeNode 12 85 11 [1,2,0,0,6,0,8,0,4,5,7] [10] [] t80351 = true := by
  decide +kernel
def t44557 : CertTree := (.branch false t80376 [(2,t80377),(3,t80378),(5,t80379),(7,t80380)])
theorem t44557_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,7,0,4,5,6] [] [] t44557 = true := by
  dsimp only [t44557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80376_ok,t80377_ok,t80378_ok,t80379_ok,t80380_ok]
  decide +kernel
def t44556 : CertTree := (.branch false t80371 [(2,t80372),(4,t80373),(6,t80374),(7,t80375)])
theorem t44556_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,0,0,4,5,6] [] [] t44556 = true := by
  dsimp only [t44556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80371_ok,t80372_ok,t80373_ok,t80374_ok,t80375_ok]
  decide +kernel
def t44555 : CertTree := (.branch false t80366 [(2,t80367),(3,t80368),(5,t80369),(7,t80370)])
theorem t44555_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,8,0,4,5,6] [] [] t44555 = true := by
  dsimp only [t44555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80366_ok,t80367_ok,t80368_ok,t80369_ok,t80370_ok]
  decide +kernel
def t44554 : CertTree := (.branch false t80361 [(2,t80362),(3,t80363),(4,t80364),(7,t80365)])
theorem t44554_ok : checkTreeNode 12 85 10 [1,2,0,0,0,8,6,0,4,5,7] [] [] t44554 = true := by
  dsimp only [t44554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80361_ok,t80362_ok,t80363_ok,t80364_ok,t80365_ok]
  decide +kernel
def t44553 : CertTree := (.branch false t80356 [(2,t80357),(3,t80358),(5,t80359),(7,t80360)])
theorem t44553_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,6,0,4,5,7] [] [] t44553 = true := by
  dsimp only [t44553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80356_ok,t80357_ok,t80358_ok,t80359_ok,t80360_ok]
  decide +kernel
def t44552 : CertTree := (.branch false t80351 [(2,t80352),(3,t80353),(5,t80354),(7,t80355)])
theorem t44552_ok : checkTreeNode 12 85 10 [1,2,0,0,6,0,8,0,4,5,7] [] [] t44552 = true := by
  dsimp only [t44552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80351_ok,t80352_ok,t80353_ok,t80354_ok,t80355_ok]
  decide +kernel
def t22622 : CertTree := (.conflictDup 6 8 8 11)
theorem t22622_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,7,8,4,5,6] [] [] t22622 = true := by
  decide +kernel
def t22621 : CertTree := (.conflictDup 5 7 8 11)
theorem t22621_ok : checkTreeNode 12 85 9 [1,2,0,0,0,8,7,0,4,5,6] [] [] t22621 = true := by
  decide +kernel
def t22620 : CertTree := (.advance 8 10 t44557)
theorem t22620_ok : checkTreeNode 12 85 9 [1,2,0,0,8,0,7,0,4,5,6] [] [] t22620 = true := by
  dsimp only [t22620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44557_ok]
  decide +kernel
def t22619 : CertTree := (.dual 10002 [(833,p 0x5ca41c79e314824418820c2),(834,p 0x54941c79a294824418820c2),(3333,p 0x1a294a)] [])
theorem t22619_ok : checkTreeNode 12 85 9 [1,2,0,8,0,0,7,0,4,5,6] [] [] t22619 = true := by
  decide +kernel
def t22618 : CertTree := (.conflictDup 0 3 9 11)
theorem t22618_ok : checkTreeNode 12 85 9 [1,2,8,0,0,0,7,0,4,5,6] [] [] t22618 = true := by
  decide +kernel
def t22617 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t22617_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,7,0,4,5,6] [8] [] t22617 = true := by
  decide +kernel
def t22616 : CertTree := (.dual 9 [(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34d1c318818c2)] [])
theorem t22616_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,0,8,4,5,6] [] [] t22616 = true := by
  decide +kernel
def t22615 : CertTree := (.conflictDup 5 7 8 11)
theorem t22615_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,8,0,4,5,6] [] [] t22615 = true := by
  decide +kernel
def t22614 : CertTree := (.conflictDup 4 6 8 11)
theorem t22614_ok : checkTreeNode 12 85 9 [1,2,0,0,8,7,0,0,4,5,6] [] [] t22614 = true := by
  decide +kernel
def t22613 : CertTree := (.advance 8 10 t44556)
theorem t22613_ok : checkTreeNode 12 85 9 [1,2,0,8,0,7,0,0,4,5,6] [] [] t22613 = true := by
  dsimp only [t22613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44556_ok]
  decide +kernel
def t22612 : CertTree := (.conflictDup 0 3 9 11)
theorem t22612_ok : checkTreeNode 12 85 9 [1,2,8,0,0,7,0,0,4,5,6] [] [] t22612 = true := by
  decide +kernel
def t22611 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t22611_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,0,0,4,5,6] [8] [] t22611 = true := by
  decide +kernel
def t22610 : CertTree := (.dual 3 [(1,p 0x2278c628b1c318818c2)] [])
theorem t22610_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,0,8,4,5,6] [] [] t22610 = true := by
  decide +kernel
def t22609 : CertTree := (.advance 8 10 t44555)
theorem t22609_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,8,0,4,5,6] [] [] t22609 = true := by
  dsimp only [t22609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44555_ok]
  decide +kernel
def t22608 : CertTree := (.conflictDup 4 6 8 11)
theorem t22608_ok : checkTreeNode 12 85 9 [1,2,0,0,7,8,0,0,4,5,6] [] [] t22608 = true := by
  decide +kernel
def t22607 : CertTree := (.conflictDup 3 5 8 11)
theorem t22607_ok : checkTreeNode 12 85 9 [1,2,0,8,7,0,0,0,4,5,6] [] [] t22607 = true := by
  decide +kernel
def t22606 : CertTree := (.conflictDup 0 3 9 11)
theorem t22606_ok : checkTreeNode 12 85 9 [1,2,8,0,7,0,0,0,4,5,6] [] [] t22606 = true := by
  decide +kernel
def t22605 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t22605_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,0,0,4,5,6] [8] [] t22605 = true := by
  decide +kernel
def t22604 : CertTree := (.conflictDup 7 9 9 11)
theorem t22604_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,6,8,4,5,7] [] [] t22604 = true := by
  decide +kernel
def t22603 : CertTree := (.advance 8 10 t44554)
theorem t22603_ok : checkTreeNode 12 85 9 [1,2,0,0,0,8,6,0,4,5,7] [] [] t22603 = true := by
  dsimp only [t22603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44554_ok]
  decide +kernel
def t22602 : CertTree := (.advance 8 10 t44553)
theorem t22602_ok : checkTreeNode 12 85 9 [1,2,0,0,8,0,6,0,4,5,7] [] [] t22602 = true := by
  dsimp only [t22602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44553_ok]
  decide +kernel
def t22601 : CertTree := (.dual 10000 [(208,p 0x5cb41c99e39482c518828c2),(209,p 0x5ca41c99e39482c518828c2),(208,p 0x5ca41c99e314824418820c2),(833,p 0x54941c79e314824418820c2),(1042,p 0x1a294a)] [])
theorem t22601_ok : checkTreeNode 12 85 9 [1,2,0,8,0,0,6,0,4,5,7] [] [] t22601 = true := by
  decide +kernel
def t22600 : CertTree := (.dual 1 [(1,p 0x84206962108)] [])
theorem t22600_ok : checkTreeNode 12 85 9 [1,2,8,0,0,0,6,0,4,5,7] [] [] t22600 = true := by
  decide +kernel
def t22599 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t22599_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,6,0,4,5,7] [8] [] t22599 = true := by
  decide +kernel
def t22598 : CertTree := (.conflictDup 7 9 9 11)
theorem t22598_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,0,8,4,5,7] [] [] t22598 = true := by
  decide +kernel
def t22597 : CertTree := (.advance 8 10 t44552)
theorem t22597_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,8,0,4,5,7] [] [] t22597 = true := by
  dsimp only [t22597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44552_ok]
  decide +kernel
def t22596 : CertTree := (.dual 10000 [(3333,p 0x2678e730b1c318818c2),(3334,p 0x44739c2108)] [])
theorem t22596_ok : checkTreeNode 12 85 9 [1,2,0,0,6,8,0,0,4,5,7] [] [] t22596 = true := by
  decide +kernel
def t22595 : CertTree := (.dual 9 [(1,p 0x5d544731439882c518828c2),(1,p 0x89e318c),(1,p 0x318c)] [])
theorem t22595_ok : checkTreeNode 12 85 9 [1,2,0,8,6,0,0,0,4,5,7] [] [] t22595 = true := by
  decide +kernel
def t22594 : CertTree := (.dual 4 [(1,p 0x4d13463142908),(1,p 0x44f3463142908),(1,p 0x39ce)] [])
theorem t22594_ok : checkTreeNode 12 85 9 [1,2,8,0,6,0,0,0,4,5,7] [] [] t22594 = true := by
  decide +kernel
def t22593 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t22593_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,0,0,4,5,7] [8] [] t22593 = true := by
  decide +kernel
def t10951 : CertTree := (.conflictDup 7 9 9 11)
theorem t10951_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,0,7,4,5,6] [] [] t10951 = true := by
  decide +kernel
def t10950 : CertTree := (.branch false t22617 [(2,t22618),(3,t22619),(4,t22620),(5,t22621),(7,t22622)])
theorem t10950_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,7,0,4,5,6] [] [] t10950 = true := by
  dsimp only [t10950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22617_ok,t22618_ok,t22619_ok,t22620_ok,t22621_ok,t22622_ok]
  decide +kernel
def t10949 : CertTree := (.branch false t22611 [(2,t22612),(3,t22613),(4,t22614),(6,t22615),(7,t22616)])
theorem t10949_ok : checkTreeNode 12 85 8 [1,2,0,0,0,7,0,0,4,5,6] [] [] t10949 = true := by
  dsimp only [t10949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22611_ok,t22612_ok,t22613_ok,t22614_ok,t22615_ok,t22616_ok]
  decide +kernel
def t10948 : CertTree := (.branch false t22605 [(2,t22606),(3,t22607),(5,t22608),(6,t22609),(7,t22610)])
theorem t10948_ok : checkTreeNode 12 85 8 [1,2,0,0,7,0,0,0,4,5,6] [] [] t10948 = true := by
  dsimp only [t10948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22605_ok,t22606_ok,t22607_ok,t22608_ok,t22609_ok,t22610_ok]
  decide +kernel
def t10947 : CertTree := (.dual 10002 [(1667,p 0xba679a314824418820c2),(3333,p 0x79a294a)] [])
theorem t10947_ok : checkTreeNode 12 85 8 [1,2,0,7,0,0,0,0,4,5,6] [] [] t10947 = true := by
  decide +kernel
def t10946 : CertTree := (.conflictDup 1 3 8 10)
theorem t10946_ok : checkTreeNode 12 85 8 [1,2,7,0,0,0,0,0,4,5,6] [] [] t10946 = true := by
  decide +kernel
def t10945 : CertTree := (.dual 48 [(2,p 0x175d344f34518828c2),(1,p 0x174d13cd2c418820c2),(2,p 0x174513cd24418820c2),(3,p 0x1144f34b1c318818c2),(1,p 0x89e6962108)] [])
theorem t10945_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,0,0,4,5,6] [7] [] t10945 = true := by
  decide +kernel
def t10944 : CertTree := (.branch false t22599 [(2,t22600),(3,t22601),(4,t22602),(5,t22603),(7,t22604)])
theorem t10944_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,6,0,4,5,7] [] [] t10944 = true := by
  dsimp only [t10944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22599_ok,t22600_ok,t22601_ok,t22602_ok,t22603_ok,t22604_ok]
  decide +kernel
def t10943 : CertTree := (.dual 48 [(2,p 0x5cb5a85ad22d6816b39344f34518828c2),(1,p 0x2e5ad42d6916b4113cd2c418820c2),(2,p 0x2e5ad42d6916b4113cd24418820c2),(3,p 0x172d6a16b48f34b1c318818c2),(1,p 0x5cb5a86962108),(15,p 0x5ad6)] [])
theorem t10943_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,6,7,4,5,0] [] [] t10943 = true := by
  decide +kernel
def t10942 : CertTree := (.dual 9999 [(833,p 0x5cb5a85ad25ca41c4a0c3cd24418820c2),(278,p 0x2e5ad42d692a4a0e3cd24418820c2),(1111,p 0xb96b50b5a4421034b1c318818c2),(1111,p 0x2d6b162108)] [])
theorem t10942_ok : checkTreeNode 12 85 8 [1,2,0,0,0,7,6,0,4,5,0] [] [] t10942 = true := by
  decide +kernel
def t10941 : CertTree := (.dual 10000 [(323,p 0x5cb5a85ad25cb41c990628f34518828c2),(322,p 0x5cb5a85ad25ca41c88e628d2c518828c2),(1290,p 0x5cb5a85ad24c841c78c628b1c318818c2),(968,p 0x16b5863182108)] [])
theorem t10941_ok : checkTreeNode 12 85 8 [1,2,0,0,7,0,6,0,4,5,0] [] [] t10941 = true := by
  decide +kernel
def t10940 : CertTree := (.dual 8 [(1,p 0x5cb5a85ad25ca41c89e39482c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t10940_ok : checkTreeNode 12 85 8 [1,2,0,7,0,0,6,0,4,5,0] [] [] t10940 = true := by
  decide +kernel
def t10939 : CertTree := (.conflictDup 1 3 8 10)
theorem t10939_ok : checkTreeNode 12 85 8 [1,2,7,0,0,0,6,0,4,5,0] [] [] t10939 = true := by
  decide +kernel
def t10938 : CertTree := (.dual 48 [(2,p 0xb96b50b5a4b96839344f34518828c2),(1,p 0xb96b50b5a4b9283913cd2c418820c2),(2,p 0xb96b50b5a4b9083913cd24418820c2),(3,p 0xb96b50b5a4890838f34b1c318818c2),(1,p 0xb96b5084206962108),(15,p 0x5ad6)] [])
theorem t10938_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,6,0,4,5,0] [7] [] t10938 = true := by
  decide +kernel
def t10937 : CertTree := (.branch false t22593 [(2,t22594),(3,t22595),(5,t22596),(6,t22597),(7,t22598)])
theorem t10937_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,0,0,4,5,7] [] [] t10937 = true := by
  dsimp only [t10937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22593_ok,t22594_ok,t22595_ok,t22596_ok,t22597_ok,t22598_ok]
  decide +kernel
def t10936 : CertTree := (.dual 48 [(2,p 0x5cb5a85ad22d682e990628f34518828c2),(1,p 0x5cb5a85ad22d682688e628d2c418820c2),(2,p 0x5cb5a85ad22d682288e628d24418820c2),(3,p 0x2e5ad42d692278c628b1c318818c2),(1,p 0x2e5ad43c63182108),(15,p 0x5ad6)] [])
theorem t10936_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,0,7,4,5,0] [] [] t10936 = true := by
  decide +kernel
def t10935 : CertTree := (.dual 10000 [(323,p 0x5cb5a85ad25cb41c990628f34518828c2),(322,p 0x5cb5a85ad25ca41c88e628d2c518828c2),(1290,p 0x5cb5a85ad24c841c78c628b1c318818c2),(968,p 0x16b5863182108)] [])
theorem t10935_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,7,0,4,5,0] [] [] t10935 = true := by
  decide +kernel
def t10934 : CertTree := (.dual 10003 [(435,p 0x5cb5a85ad25d728e614729134618830c2),(145,p 0x5cb5a85ad25d524e610728f34618830c2),(1014,p 0x2e5ad42d692678e730b1c318818c2)] [])
theorem t10934_ok : checkTreeNode 12 85 8 [1,2,0,0,6,7,0,0,4,5,0] [] [] t10934 = true := by
  decide +kernel
def t10933 : CertTree := (.dual 8 [(1,p 0x5cb5a85ad25d544731439882c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t10933_ok : checkTreeNode 12 85 8 [1,2,0,7,6,0,0,0,4,5,0] [] [] t10933 = true := by
  decide +kernel
def t10932 : CertTree := (.conflictDup 1 3 8 10)
theorem t10932_ok : checkTreeNode 12 85 8 [1,2,7,0,6,0,0,0,4,5,0] [] [] t10932 = true := by
  decide +kernel
def t10931 : CertTree := (.dual 48 [(2,p 0xb96b50b5a4bae990628f34518828c2),(1,p 0xb96b50b5a4ba688e628d2c418820c2),(2,p 0xb96b50b5a4ba288e628d24418820c2),(3,p 0xb96b50b5a48a278c628b1c318818c2),(1,p 0xb96b5113c63182108),(15,p 0x5ad6)] [])
theorem t10931_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,0,0,4,5,0] [7] [] t10931 = true := by
  decide +kernel
def t4483 : CertTree := (.branch false t10945 [(2,t10946),(3,t10947),(4,t10948),(5,t10949),(6,t10950),(7,t10951)])
theorem t4483_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,0,0,4,5,6] [] [] t4483 = true := by
  dsimp only [t4483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10945_ok,t10946_ok,t10947_ok,t10948_ok,t10949_ok,t10950_ok,t10951_ok]
  decide +kernel
def t4482 : CertTree := (.dual 48 [(2,p 0xb96b50b5a45ad05d344f34518828c2),(1,p 0xb96b50b5a45ad04d13cd2c418820c2),(2,p 0xb96b50b5a45ad04513cd24418820c2),(3,p 0x5cb5a85ad244f34b1c318818c2),(1,p 0x172d6a1e6962108),(15,p 0x5ad6)] [])
theorem t4482_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,0,6,4,5,0] [] [] t4482 = true := by
  decide +kernel
def t4481 : CertTree := (.branch false t10938 [(2,t10939),(3,t10940),(4,t10941),(5,t10942),(7,t10943),(10,t10944)])
theorem t4481_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,6,0,4,5,0] [] [] t4481 = true := by
  dsimp only [t4481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10938_ok,t10939_ok,t10940_ok,t10941_ok,t10942_ok,t10943_ok,t10944_ok]
  decide +kernel
def t4480 : CertTree := (.dual 9 [(1,p 0xb96b50b5a4ba641cc3cd24418820c2),(1,p 0xb96b50b5a499e39cc34b1c318818c2),(1,p 0x5ad61ce7162108)] [])
theorem t4480_ok : checkTreeNode 12 85 7 [1,2,0,0,0,6,0,0,4,5,0] [] [] t4480 = true := by
  decide +kernel
def t4479 : CertTree := (.branch false t10931 [(2,t10932),(3,t10933),(5,t10934),(6,t10935),(7,t10936),(10,t10937)])
theorem t4479_ok : checkTreeNode 12 85 7 [1,2,0,0,6,0,0,0,4,5,0] [] [] t4479 = true := by
  dsimp only [t4479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10931_ok,t10932_ok,t10933_ok,t10934_ok,t10935_ok,t10936_ok,t10937_ok]
  decide +kernel
def t4478 : CertTree := (.dual 10002 [(1667,p 0xb96b50b5a4aa679a314824418820c2),(1666,p 0x172d6a2279a294a),(1667,p 0xb5ac79a294a)] [])
theorem t4478_ok : checkTreeNode 12 85 7 [1,2,0,6,0,0,0,0,4,5,0] [] [] t4478 = true := by
  decide +kernel
def t4477 : CertTree := (.conflictDup 0 3 8 10)
theorem t4477_ok : checkTreeNode 12 85 7 [1,2,6,0,0,0,0,0,4,5,0] [] [] t4477 = true := by
  decide +kernel
def t4476 : CertTree := (.dual 48 [(2,p 0x172d6a16b4975d344f34518828c2),(1,p 0x172d6a16b4974d13cd2c418820c2),(2,p 0x172d6a16b4974513cd24418820c2),(3,p 0x172d6a16b49144f34b1c318818c2),(1,p 0x5cb5a889e6962108),(15,p 0x5ad6)] [])
theorem t4476_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,0,0,4,5,0] [6] [] t4476 = true := by
  decide +kernel
def t1557 : CertTree := (.dual 40 [(2,p 0x172d6a2eba689e68a41852082902),(1,p 0x172d6a2eba689e68a41842082102),(3,p 0x172d6a2e9a289e58841842082102),(1,p 0x5cb5a89a689e314a),(4,p 0x5cb5a89a279a294a)] [])
theorem t1557_ok : checkTreeNode 12 85 6 [1,2,5,0,0,0,0,0,0,4,0] [] [] t1557 = true := by
  decide +kernel
def t1556 : CertTree := (.dual 48 [(2,p 0x2e5ad45d75d344f34518828c2),(1,p 0x2e5ad45d74d13cd2c418820c2),(2,p 0x2e5ad45d74513cd24418820c2),(3,p 0x2e5ad45d144f34b1c318818c2),(1,p 0x5cb5a889e6962108),(15,p 0x5ad6)] [])
theorem t1556_ok : checkTreeNode 12 85 6 [1,2,0,0,0,0,0,0,0,4,0] [5] [] t1556 = true := by
  decide +kernel
def t1554 : CertTree := (.branch false t4476 [(2,t4477),(3,t4478),(4,t4479),(5,t4480),(6,t4481),(7,t4482),(10,t4483)])
theorem t1554_ok : checkTreeNode 12 85 6 [1,2,0,0,0,0,0,0,4,5,0] [] [] t1554 = true := by
  dsimp only [t1554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4476_ok,t4477_ok,t4478_ok,t4479_ok,t4480_ok,t4481_ok,t4482_ok,t4483_ok]
  decide +kernel
end Pure12L85
