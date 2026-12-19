import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t187056 : CertTree := (.conflictDup 0 3 8 10)
theorem t187056_ok : checkTreeNode 12 85 14 [1,2,13,6,8,10,5,12,9,7,4] [] [] t187056 = true := by
  decide +kernel
def t187055 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t187055_ok : checkTreeNode 12 85 14 [1,2,0,6,8,10,5,12,9,7,4] [13] [] t187055 = true := by
  decide +kernel
def t159020 : CertTree := (.conflictDup 4 6 8 10)
theorem t159020_ok : checkTreeNode 12 85 13 [1,2,0,6,10,9,5,8,12,7,4] [] [] t159020 = true := by
  decide +kernel
def t159019 : CertTree := (.conflictDup 1 3 5 7)
theorem t159019_ok : checkTreeNode 12 85 13 [1,2,12,6,10,9,5,8,0,7,4] [] [] t159019 = true := by
  decide +kernel
def t159018 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159018_ok : checkTreeNode 12 85 13 [1,2,0,6,10,9,5,8,0,7,4] [12] [] t159018 = true := by
  decide +kernel
def t159017 : CertTree := (.conflictDup 4 6 8 11)
theorem t159017_ok : checkTreeNode 12 85 13 [1,2,0,6,12,8,5,10,9,7,4] [] [] t159017 = true := by
  decide +kernel
def t159016 : CertTree := (.conflictDup 1 4 8 11)
theorem t159016_ok : checkTreeNode 12 85 13 [1,2,12,6,0,8,5,10,9,7,4] [] [] t159016 = true := by
  decide +kernel
def t159015 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t159015_ok : checkTreeNode 12 85 13 [1,2,0,6,0,8,5,10,9,7,4] [12] [] t159015 = true := by
  decide +kernel
def t159014 : CertTree := (.conflictDup 3 6 7 10)
theorem t159014_ok : checkTreeNode 12 85 13 [1,2,0,6,12,8,5,9,10,7,4] [] [] t159014 = true := by
  decide +kernel
def t159013 : CertTree := (.conflictDup 0 4 8 11)
theorem t159013_ok : checkTreeNode 12 85 13 [1,2,12,6,0,8,5,9,10,7,4] [] [] t159013 = true := by
  decide +kernel
def t159012 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t159012_ok : checkTreeNode 12 85 13 [1,2,0,6,0,8,5,9,10,7,4] [12] [] t159012 = true := by
  decide +kernel
def t159011 : CertTree := (.conflictDup 4 7 8 11)
theorem t159011_ok : checkTreeNode 12 85 13 [1,2,0,6,10,8,5,9,12,7,4] [] [] t159011 = true := by
  decide +kernel
def t159010 : CertTree := (.conflictDup 1 3 6 8)
theorem t159010_ok : checkTreeNode 12 85 13 [1,2,12,6,10,8,5,9,0,7,4] [] [] t159010 = true := by
  decide +kernel
def t159009 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159009_ok : checkTreeNode 12 85 13 [1,2,0,6,10,8,5,9,0,7,4] [12] [] t159009 = true := by
  decide +kernel
def t159008 : CertTree := (.conflictDup 4 6 8 11)
theorem t159008_ok : checkTreeNode 12 85 13 [1,2,0,6,8,12,5,10,9,7,4] [] [] t159008 = true := by
  decide +kernel
def t159007 : CertTree := (.conflictDup 1 4 8 11)
theorem t159007_ok : checkTreeNode 12 85 13 [1,2,12,6,8,0,5,10,9,7,4] [] [] t159007 = true := by
  decide +kernel
def t159006 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159006_ok : checkTreeNode 12 85 13 [1,2,0,6,8,0,5,10,9,7,4] [12] [] t159006 = true := by
  decide +kernel
def t159005 : CertTree := (.branch false t187055 [(2,t187056)])
theorem t159005_ok : checkTreeNode 12 85 13 [1,2,0,6,8,10,5,12,9,7,4] [] [] t159005 = true := by
  dsimp only [t159005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187055_ok,t187056_ok]
  decide +kernel
def t159004 : CertTree := (.conflictDup 1 4 8 11)
theorem t159004_ok : checkTreeNode 12 85 13 [1,2,12,6,8,10,5,0,9,7,4] [] [] t159004 = true := by
  decide +kernel
def t159003 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t159003_ok : checkTreeNode 12 85 13 [1,2,0,6,8,10,5,0,9,7,4] [12] [] t159003 = true := by
  decide +kernel
def t119977 : CertTree := (.branch false t159018 [(2,t159019),(8,t159020)])
theorem t119977_ok : checkTreeNode 12 85 12 [1,2,0,6,10,9,5,8,0,7,4] [] [] t119977 = true := by
  dsimp only [t119977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159018_ok,t159019_ok,t159020_ok]
  decide +kernel
def t119976 : CertTree := (.branch false t159015 [(2,t159016),(4,t159017)])
theorem t119976_ok : checkTreeNode 12 85 12 [1,2,0,6,0,8,5,10,9,7,4] [] [] t119976 = true := by
  dsimp only [t119976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159015_ok,t159016_ok,t159017_ok]
  decide +kernel
def t119975 : CertTree := (.branch false t159012 [(2,t159013),(4,t159014)])
theorem t119975_ok : checkTreeNode 12 85 12 [1,2,0,6,0,8,5,9,10,7,4] [] [] t119975 = true := by
  dsimp only [t119975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159012_ok,t159013_ok,t159014_ok]
  decide +kernel
def t119974 : CertTree := (.branch false t159009 [(2,t159010),(8,t159011)])
theorem t119974_ok : checkTreeNode 12 85 12 [1,2,0,6,10,8,5,9,0,7,4] [] [] t119974 = true := by
  dsimp only [t119974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159009_ok,t159010_ok,t159011_ok]
  decide +kernel
def t119973 : CertTree := (.branch false t159006 [(2,t159007),(5,t159008)])
theorem t119973_ok : checkTreeNode 12 85 12 [1,2,0,6,8,0,5,10,9,7,4] [] [] t119973 = true := by
  dsimp only [t119973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159006_ok,t159007_ok,t159008_ok]
  decide +kernel
def t119972 : CertTree := (.branch false t159003 [(2,t159004),(7,t159005)])
theorem t119972_ok : checkTreeNode 12 85 12 [1,2,0,6,8,10,5,0,9,7,4] [] [] t119972 = true := by
  dsimp only [t119972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159003_ok,t159004_ok,t159005_ok]
  decide +kernel
def t119971 : CertTree := (.conflictDup 6 8 8 10)
theorem t119971_ok : checkTreeNode 12 85 12 [1,2,0,6,8,10,5,11,7,9,4] [] [] t119971 = true := by
  decide +kernel
def t119970 : CertTree := (.conflictDup 1 3 9 11)
theorem t119970_ok : checkTreeNode 12 85 12 [1,2,11,6,8,10,5,0,7,9,4] [] [] t119970 = true := by
  decide +kernel
def t119969 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t119969_ok : checkTreeNode 12 85 12 [1,2,0,6,8,10,5,0,7,9,4] [11] [] t119969 = true := by
  decide +kernel
def t82463 : CertTree := (.conflictDup 5 7 8 10)
theorem t82463_ok : checkTreeNode 12 85 11 [1,2,0,6,0,10,5,9,8,7,4] [] [] t82463 = true := by
  decide +kernel
def t82462 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t82462_ok : checkTreeNode 12 85 11 [1,2,0,6,10,0,5,9,8,7,4] [] [] t82462 = true := by
  decide +kernel
def t82461 : CertTree := (.conflictDup 0 4 8 11)
theorem t82461_ok : checkTreeNode 12 85 11 [1,2,10,6,0,0,5,9,8,7,4] [] [] t82461 = true := by
  decide +kernel
def t82460 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t82460_ok : checkTreeNode 12 85 11 [1,2,0,6,0,0,5,9,8,7,4] [10] [] t82460 = true := by
  decide +kernel
def t82459 : CertTree := (.conflictDup 6 8 8 10)
theorem t82459_ok : checkTreeNode 12 85 11 [1,2,0,6,0,9,5,10,8,7,4] [] [] t82459 = true := by
  decide +kernel
def t82458 : CertTree := (.conflictDup 4 6 8 11)
theorem t82458_ok : checkTreeNode 12 85 11 [1,2,0,6,10,9,5,0,8,7,4] [] [] t82458 = true := by
  decide +kernel
def t82457 : CertTree := (.conflictDup 0 4 8 11)
theorem t82457_ok : checkTreeNode 12 85 11 [1,2,10,6,0,9,5,0,8,7,4] [] [] t82457 = true := by
  decide +kernel
def t82456 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t82456_ok : checkTreeNode 12 85 11 [1,2,0,6,0,9,5,0,8,7,4] [10] [] t82456 = true := by
  decide +kernel
def t82455 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t82455_ok : checkTreeNode 12 85 11 [1,2,0,6,0,10,5,8,9,7,4] [] [] t82455 = true := by
  decide +kernel
def t82454 : CertTree := (.conflictDup 3 5 8 10)
theorem t82454_ok : checkTreeNode 12 85 11 [1,2,0,6,10,0,5,8,9,7,4] [] [] t82454 = true := by
  decide +kernel
def t82453 : CertTree := (.conflictDup 2 4 8 10)
theorem t82453_ok : checkTreeNode 12 85 11 [1,2,10,6,0,0,5,8,9,7,4] [] [] t82453 = true := by
  decide +kernel
def t82452 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t82452_ok : checkTreeNode 12 85 11 [1,2,0,6,0,0,5,8,9,7,4] [10] [] t82452 = true := by
  decide +kernel
def t82451 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t82451_ok : checkTreeNode 12 85 11 [1,2,0,6,0,9,5,8,10,7,4] [] [] t82451 = true := by
  decide +kernel
def t82450 : CertTree := (.advance 9 11 t119977)
theorem t82450_ok : checkTreeNode 12 85 11 [1,2,0,6,10,9,5,8,0,7,4] [] [] t82450 = true := by
  dsimp only [t82450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119977_ok]
  decide +kernel
def t82449 : CertTree := (.conflictDup 0 3 6 8)
theorem t82449_ok : checkTreeNode 12 85 11 [1,2,10,6,0,9,5,8,0,7,4] [] [] t82449 = true := by
  decide +kernel
def t82448 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t82448_ok : checkTreeNode 12 85 11 [1,2,0,6,0,9,5,8,0,7,4] [10] [] t82448 = true := by
  decide +kernel
def t82447 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t82447_ok : checkTreeNode 12 85 11 [1,2,0,6,9,0,5,8,10,7,4] [] [] t82447 = true := by
  decide +kernel
def t82446 : CertTree := (.conflictDup 3 5 5 7)
theorem t82446_ok : checkTreeNode 12 85 11 [1,2,0,6,9,10,5,8,0,7,4] [] [] t82446 = true := by
  decide +kernel
def t82445 : CertTree := (.conflictDup 0 3 6 8)
theorem t82445_ok : checkTreeNode 12 85 11 [1,2,10,6,9,0,5,8,0,7,4] [] [] t82445 = true := by
  decide +kernel
def t82444 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t82444_ok : checkTreeNode 12 85 11 [1,2,0,6,9,0,5,8,0,7,4] [10] [] t82444 = true := by
  decide +kernel
def t82443 : CertTree := (.advance 9 11 t119976)
theorem t82443_ok : checkTreeNode 12 85 11 [1,2,0,6,0,8,5,10,9,7,4] [] [] t82443 = true := by
  dsimp only [t82443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119976_ok]
  decide +kernel
def t82442 : CertTree := (.conflictDup 3 5 8 10)
theorem t82442_ok : checkTreeNode 12 85 11 [1,2,0,6,10,8,5,0,9,7,4] [] [] t82442 = true := by
  decide +kernel
def t82441 : CertTree := (.conflictDup 2 4 8 10)
theorem t82441_ok : checkTreeNode 12 85 11 [1,2,10,6,0,8,5,0,9,7,4] [] [] t82441 = true := by
  decide +kernel
def t82440 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t82440_ok : checkTreeNode 12 85 11 [1,2,0,6,0,8,5,0,9,7,4] [10] [] t82440 = true := by
  decide +kernel
def t82439 : CertTree := (.advance 9 11 t119975)
theorem t82439_ok : checkTreeNode 12 85 11 [1,2,0,6,0,8,5,9,10,7,4] [] [] t82439 = true := by
  dsimp only [t82439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119975_ok]
  decide +kernel
def t82438 : CertTree := (.advance 9 11 t119974)
theorem t82438_ok : checkTreeNode 12 85 11 [1,2,0,6,10,8,5,9,0,7,4] [] [] t82438 = true := by
  dsimp only [t82438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119974_ok]
  decide +kernel
def t82437 : CertTree := (.conflictDup 0 3 5 7)
theorem t82437_ok : checkTreeNode 12 85 11 [1,2,10,6,0,8,5,9,0,7,4] [] [] t82437 = true := by
  decide +kernel
def t82436 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t82436_ok : checkTreeNode 12 85 11 [1,2,0,6,0,8,5,9,0,7,4] [10] [] t82436 = true := by
  decide +kernel
def t82435 : CertTree := (.conflictDup 4 6 8 10)
theorem t82435_ok : checkTreeNode 12 85 11 [1,2,0,6,9,8,5,0,10,7,4] [] [] t82435 = true := by
  decide +kernel
def t82434 : CertTree := (.conflictDup 3 5 6 8)
theorem t82434_ok : checkTreeNode 12 85 11 [1,2,0,6,9,8,5,10,0,7,4] [] [] t82434 = true := by
  decide +kernel
def t82433 : CertTree := (.conflictDup 0 3 5 7)
theorem t82433_ok : checkTreeNode 12 85 11 [1,2,10,6,9,8,5,0,0,7,4] [] [] t82433 = true := by
  decide +kernel
def t82432 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t82432_ok : checkTreeNode 12 85 11 [1,2,0,6,9,8,5,0,0,7,4] [10] [] t82432 = true := by
  decide +kernel
def t82431 : CertTree := (.advance 9 11 t119973)
theorem t82431_ok : checkTreeNode 12 85 11 [1,2,0,6,8,0,5,10,9,7,4] [] [] t82431 = true := by
  dsimp only [t82431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119973_ok]
  decide +kernel
def t82430 : CertTree := (.advance 9 11 t119972)
theorem t82430_ok : checkTreeNode 12 85 11 [1,2,0,6,8,10,5,0,9,7,4] [] [] t82430 = true := by
  dsimp only [t82430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119972_ok]
  decide +kernel
def t82429 : CertTree := (.conflictDup 2 4 8 10)
theorem t82429_ok : checkTreeNode 12 85 11 [1,2,10,6,8,0,5,0,9,7,4] [] [] t82429 = true := by
  decide +kernel
def t82428 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t82428_ok : checkTreeNode 12 85 11 [1,2,0,6,8,0,5,0,9,7,4] [10] [] t82428 = true := by
  decide +kernel
def t82427 : CertTree := (.conflictDup 6 8 8 10)
theorem t82427_ok : checkTreeNode 12 85 11 [1,2,0,6,0,9,5,10,7,8,4] [] [] t82427 = true := by
  decide +kernel
def t82426 : CertTree := (.conflictDup 4 6 8 11)
theorem t82426_ok : checkTreeNode 12 85 11 [1,2,0,6,10,9,5,0,7,8,4] [] [] t82426 = true := by
  decide +kernel
def t82425 : CertTree := (.conflictDup 1 3 9 11)
theorem t82425_ok : checkTreeNode 12 85 11 [1,2,10,6,0,9,5,0,7,8,4] [] [] t82425 = true := by
  decide +kernel
def t82424 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t82424_ok : checkTreeNode 12 85 11 [1,2,0,6,0,9,5,0,7,8,4] [10] [] t82424 = true := by
  decide +kernel
def t82423 : CertTree := (.conflictDup 4 6 8 10)
theorem t82423_ok : checkTreeNode 12 85 11 [1,2,0,6,9,8,5,0,7,10,4] [] [] t82423 = true := by
  decide +kernel
def t82422 : CertTree := (.conflictDup 4 6 7 9)
theorem t82422_ok : checkTreeNode 12 85 11 [1,2,0,6,9,8,5,10,7,0,4] [] [] t82422 = true := by
  decide +kernel
def t82421 : CertTree := (.conflictDup 0 3 5 7)
theorem t82421_ok : checkTreeNode 12 85 11 [1,2,10,6,9,8,5,0,7,0,4] [] [] t82421 = true := by
  decide +kernel
def t82420 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t82420_ok : checkTreeNode 12 85 11 [1,2,0,6,9,8,5,0,7,0,4] [10] [] t82420 = true := by
  decide +kernel
def t82419 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t82419_ok : checkTreeNode 12 85 11 [1,2,0,6,8,0,5,10,7,9,4] [] [] t82419 = true := by
  decide +kernel
def t82418 : CertTree := (.branch false t119969 [(2,t119970),(7,t119971)])
theorem t82418_ok : checkTreeNode 12 85 11 [1,2,0,6,8,10,5,0,7,9,4] [] [] t82418 = true := by
  dsimp only [t82418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119969_ok,t119970_ok,t119971_ok]
  decide +kernel
def t82417 : CertTree := (.conflictDup 0 3 9 11)
theorem t82417_ok : checkTreeNode 12 85 11 [1,2,10,6,8,0,5,0,7,9,4] [] [] t82417 = true := by
  decide +kernel
def t82416 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t82416_ok : checkTreeNode 12 85 11 [1,2,0,6,8,0,5,0,7,9,4] [10] [] t82416 = true := by
  decide +kernel
def t82415 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t82415_ok : checkTreeNode 12 85 11 [1,2,0,6,0,7,5,10,8,9,4] [] [] t82415 = true := by
  decide +kernel
def t82414 : CertTree := (.conflictDup 4 6 8 10)
theorem t82414_ok : checkTreeNode 12 85 11 [1,2,0,6,10,7,5,0,8,9,4] [] [] t82414 = true := by
  decide +kernel
def t82413 : CertTree := (.conflictDup 0 3 9 11)
theorem t82413_ok : checkTreeNode 12 85 11 [1,2,10,6,0,7,5,0,8,9,4] [] [] t82413 = true := by
  decide +kernel
def t82412 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t82412_ok : checkTreeNode 12 85 11 [1,2,0,6,0,7,5,0,8,9,4] [10] [] t82412 = true := by
  decide +kernel
def t82411 : CertTree := (.conflictDup 3 6 8 11)
theorem t82411_ok : checkTreeNode 12 85 11 [1,2,0,6,9,7,5,0,8,10,4] [] [] t82411 = true := by
  decide +kernel
def t82410 : CertTree := (.conflictDup 3 5 6 8)
theorem t82410_ok : checkTreeNode 12 85 11 [1,2,0,6,9,7,5,10,8,0,4] [] [] t82410 = true := by
  decide +kernel
def t82409 : CertTree := (.conflictDup 1 3 5 7)
theorem t82409_ok : checkTreeNode 12 85 11 [1,2,10,6,9,7,5,0,8,0,4] [] [] t82409 = true := by
  decide +kernel
def t82408 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t82408_ok : checkTreeNode 12 85 11 [1,2,0,6,9,7,5,0,8,0,4] [10] [] t82408 = true := by
  decide +kernel
def t82407 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t82407_ok : checkTreeNode 12 85 11 [1,2,0,6,7,0,5,10,9,8,4] [] [] t82407 = true := by
  decide +kernel
def t82406 : CertTree := (.conflictDup 4 6 8 10)
theorem t82406_ok : checkTreeNode 12 85 11 [1,2,0,6,7,10,5,0,9,8,4] [] [] t82406 = true := by
  decide +kernel
def t82405 : CertTree := (.conflictDup 1 3 9 11)
theorem t82405_ok : checkTreeNode 12 85 11 [1,2,10,6,7,0,5,0,9,8,4] [] [] t82405 = true := by
  decide +kernel
def t82404 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t82404_ok : checkTreeNode 12 85 11 [1,2,0,6,7,0,5,0,9,8,4] [10] [] t82404 = true := by
  decide +kernel
def t82403 : CertTree := (.conflictDup 3 6 8 11)
theorem t82403_ok : checkTreeNode 12 85 11 [1,2,0,6,7,9,5,0,10,8,4] [] [] t82403 = true := by
  decide +kernel
def t82402 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t82402_ok : checkTreeNode 12 85 11 [1,2,0,6,7,9,5,10,0,8,4] [] [] t82402 = true := by
  decide +kernel
def t82401 : CertTree := (.conflictDup 1 3 9 11)
theorem t82401_ok : checkTreeNode 12 85 11 [1,2,10,6,7,9,5,0,0,8,4] [] [] t82401 = true := by
  decide +kernel
def t82400 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t82400_ok : checkTreeNode 12 85 11 [1,2,0,6,7,9,5,0,0,8,4] [10] [] t82400 = true := by
  decide +kernel
def t82399 : CertTree := (.conflictDup 5 7 9 11)
theorem t82399_ok : checkTreeNode 12 85 11 [1,2,0,6,7,9,5,0,8,10,4] [] [] t82399 = true := by
  decide +kernel
def t82398 : CertTree := (.dual 10002 [(519,p 0x172d4916a40b51c5a8c34618830c2),(222,p 0x5cb5245a9034618830c2),(370,p 0x2e5a921c318818c2)] [])
theorem t82398_ok : checkTreeNode 12 85 11 [1,2,0,6,7,9,5,10,8,0,4] [] [] t82398 = true := by
  decide +kernel
def t82397 : CertTree := (.conflictDup 2 4 4 6)
theorem t82397_ok : checkTreeNode 12 85 11 [1,2,10,6,7,9,5,0,8,0,4] [] [] t82397 = true := by
  decide +kernel
def t82396 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t82396_ok : checkTreeNode 12 85 11 [1,2,0,6,7,9,5,0,8,0,4] [10] [] t82396 = true := by
  decide +kernel
def t46705 : CertTree := (.branch false t82460 [(2,t82461),(4,t82462),(5,t82463)])
theorem t46705_ok : checkTreeNode 12 85 10 [1,2,0,6,0,0,5,9,8,7,4] [] [] t46705 = true := by
  dsimp only [t46705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82460_ok,t82461_ok,t82462_ok,t82463_ok]
  decide +kernel
def t46704 : CertTree := (.branch false t82456 [(2,t82457),(4,t82458),(7,t82459)])
theorem t46704_ok : checkTreeNode 12 85 10 [1,2,0,6,0,9,5,0,8,7,4] [] [] t46704 = true := by
  dsimp only [t46704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82456_ok,t82457_ok,t82458_ok,t82459_ok]
  decide +kernel
def t46703 : CertTree := (.conflictDup 3 5 8 10)
theorem t46703_ok : checkTreeNode 12 85 10 [1,2,0,6,9,0,5,0,8,7,4] [] [] t46703 = true := by
  decide +kernel
def t46702 : CertTree := (.conflictDup 1 3 9 11)
theorem t46702_ok : checkTreeNode 12 85 10 [1,2,9,6,0,0,5,0,8,7,4] [] [] t46702 = true := by
  decide +kernel
def t46701 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t46701_ok : checkTreeNode 12 85 10 [1,2,0,6,0,0,5,0,8,7,4] [9] [] t46701 = true := by
  decide +kernel
def t46700 : CertTree := (.branch false t82452 [(2,t82453),(4,t82454),(5,t82455)])
theorem t46700_ok : checkTreeNode 12 85 10 [1,2,0,6,0,0,5,8,9,7,4] [] [] t46700 = true := by
  dsimp only [t46700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82452_ok,t82453_ok,t82454_ok,t82455_ok]
  decide +kernel
def t46699 : CertTree := (.branch false t82448 [(2,t82449),(4,t82450),(8,t82451)])
theorem t46699_ok : checkTreeNode 12 85 10 [1,2,0,6,0,9,5,8,0,7,4] [] [] t46699 = true := by
  dsimp only [t46699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82448_ok,t82449_ok,t82450_ok,t82451_ok]
  decide +kernel
def t46698 : CertTree := (.branch false t82444 [(2,t82445),(5,t82446),(8,t82447)])
theorem t46698_ok : checkTreeNode 12 85 10 [1,2,0,6,9,0,5,8,0,7,4] [] [] t46698 = true := by
  dsimp only [t46698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82444_ok,t82445_ok,t82446_ok,t82447_ok]
  decide +kernel
def t46697 : CertTree := (.conflictDup 1 3 9 11)
theorem t46697_ok : checkTreeNode 12 85 10 [1,2,9,6,0,0,5,8,0,7,4] [] [] t46697 = true := by
  decide +kernel
def t46696 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t46696_ok : checkTreeNode 12 85 10 [1,2,0,6,0,0,5,8,0,7,4] [9] [] t46696 = true := by
  decide +kernel
def t46695 : CertTree := (.branch false t82440 [(2,t82441),(4,t82442),(7,t82443)])
theorem t46695_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,5,0,9,7,4] [] [] t46695 = true := by
  dsimp only [t46695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82440_ok,t82441_ok,t82442_ok,t82443_ok]
  decide +kernel
def t46694 : CertTree := (.branch false t82436 [(2,t82437),(4,t82438),(8,t82439)])
theorem t46694_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,5,9,0,7,4] [] [] t46694 = true := by
  dsimp only [t46694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82436_ok,t82437_ok,t82438_ok,t82439_ok]
  decide +kernel
def t46693 : CertTree := (.branch false t82432 [(2,t82433),(7,t82434),(8,t82435)])
theorem t46693_ok : checkTreeNode 12 85 10 [1,2,0,6,9,8,5,0,0,7,4] [] [] t46693 = true := by
  dsimp only [t46693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82432_ok,t82433_ok,t82434_ok,t82435_ok]
  decide +kernel
def t46692 : CertTree := (.conflictDup 1 3 9 11)
theorem t46692_ok : checkTreeNode 12 85 10 [1,2,9,6,0,8,5,0,0,7,4] [] [] t46692 = true := by
  decide +kernel
def t46691 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t46691_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,5,0,0,7,4] [9] [] t46691 = true := by
  decide +kernel
def t46690 : CertTree := (.branch false t82428 [(2,t82429),(5,t82430),(7,t82431)])
theorem t46690_ok : checkTreeNode 12 85 10 [1,2,0,6,8,0,5,0,9,7,4] [] [] t46690 = true := by
  dsimp only [t46690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82428_ok,t82429_ok,t82430_ok,t82431_ok]
  decide +kernel
def t46689 : CertTree := (.conflictDup 3 5 6 8)
theorem t46689_ok : checkTreeNode 12 85 10 [1,2,0,6,8,0,5,9,0,7,4] [] [] t46689 = true := by
  decide +kernel
def t46688 : CertTree := (.conflictDup 3 5 5 7)
theorem t46688_ok : checkTreeNode 12 85 10 [1,2,0,6,8,9,5,0,0,7,4] [] [] t46688 = true := by
  decide +kernel
def t46687 : CertTree := (.conflictDup 1 3 9 11)
theorem t46687_ok : checkTreeNode 12 85 10 [1,2,9,6,8,0,5,0,0,7,4] [] [] t46687 = true := by
  decide +kernel
def t46686 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t46686_ok : checkTreeNode 12 85 10 [1,2,0,6,8,0,5,0,0,7,4] [9] [] t46686 = true := by
  decide +kernel
def t46685 : CertTree := (.dual 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] [])
theorem t46685_ok : checkTreeNode 12 85 10 [1,2,0,6,0,0,5,9,7,8,4] [] [] t46685 = true := by
  decide +kernel
def t46684 : CertTree := (.branch false t82424 [(2,t82425),(4,t82426),(7,t82427)])
theorem t46684_ok : checkTreeNode 12 85 10 [1,2,0,6,0,9,5,0,7,8,4] [] [] t46684 = true := by
  dsimp only [t46684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82424_ok,t82425_ok,t82426_ok,t82427_ok]
  decide +kernel
def t46683 : CertTree := (.conflictDup 3 5 8 10)
theorem t46683_ok : checkTreeNode 12 85 10 [1,2,0,6,9,0,5,0,7,8,4] [] [] t46683 = true := by
  decide +kernel
def t46682 : CertTree := (.conflictDup 0 3 9 11)
theorem t46682_ok : checkTreeNode 12 85 10 [1,2,9,6,0,0,5,0,7,8,4] [] [] t46682 = true := by
  decide +kernel
def t46681 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t46681_ok : checkTreeNode 12 85 10 [1,2,0,6,0,0,5,0,7,8,4] [9] [] t46681 = true := by
  decide +kernel
def t46680 : CertTree := (.conflictDup 5 7 9 11)
theorem t46680_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,5,0,7,9,4] [] [] t46680 = true := by
  decide +kernel
def t46679 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t46679_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,5,9,7,0,4] [] [] t46679 = true := by
  decide +kernel
def t46678 : CertTree := (.branch false t82420 [(2,t82421),(7,t82422),(9,t82423)])
theorem t46678_ok : checkTreeNode 12 85 10 [1,2,0,6,9,8,5,0,7,0,4] [] [] t46678 = true := by
  dsimp only [t46678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82420_ok,t82421_ok,t82422_ok,t82423_ok]
  decide +kernel
def t46677 : CertTree := (.dual 10000 [(833,p 0x2e5a925c941c420c3c62902946),(834,p 0x172d4926420e21061e3148),(416,p 0xb96a489420314a)] [])
theorem t46677_ok : checkTreeNode 12 85 10 [1,2,9,6,0,8,5,0,7,0,4] [] [] t46677 = true := by
  decide +kernel
def t46676 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t46676_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,5,0,7,0,4] [9] [] t46676 = true := by
  decide +kernel
def t46675 : CertTree := (.branch false t82416 [(2,t82417),(5,t82418),(7,t82419)])
theorem t46675_ok : checkTreeNode 12 85 10 [1,2,0,6,8,0,5,0,7,9,4] [] [] t46675 = true := by
  dsimp only [t46675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82416_ok,t82417_ok,t82418_ok,t82419_ok]
  decide +kernel
def t46674 : CertTree := (.conflictDup 3 5 6 8)
theorem t46674_ok : checkTreeNode 12 85 10 [1,2,0,6,8,0,5,9,7,0,4] [] [] t46674 = true := by
  decide +kernel
def t46673 : CertTree := (.conflictDup 3 5 5 7)
theorem t46673_ok : checkTreeNode 12 85 10 [1,2,0,6,8,9,5,0,7,0,4] [] [] t46673 = true := by
  decide +kernel
def t46672 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t46672_ok : checkTreeNode 12 85 10 [1,2,9,6,8,0,5,0,7,0,4] [] [] t46672 = true := by
  decide +kernel
def t46671 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t46671_ok : checkTreeNode 12 85 10 [1,2,0,6,8,0,5,0,7,0,4] [9] [] t46671 = true := by
  decide +kernel
def t46670 : CertTree := (.conflictDup 5 7 9 11)
theorem t46670_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,5,7,0,9,4] [] [] t46670 = true := by
  decide +kernel
def t46669 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t46669_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,5,7,9,0,4] [] [] t46669 = true := by
  decide +kernel
def t46668 : CertTree := (.dual 10000 [(833,p 0x175cb4a0524e2c518828c2),(417,p 0x175cb4a0524e24418820c2),(1250,p 0x5294)] [])
theorem t46668_ok : checkTreeNode 12 85 10 [1,2,0,6,9,8,5,7,0,0,4] [] [] t46668 = true := by
  decide +kernel
def t46667 : CertTree := (.conflictDup 0 3 6 8)
theorem t46667_ok : checkTreeNode 12 85 10 [1,2,9,6,0,8,5,7,0,0,4] [] [] t46667 = true := by
  decide +kernel
def t46666 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t46666_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,5,7,0,0,4] [9] [] t46666 = true := by
  decide +kernel
def t46665 : CertTree := (.branch false t82412 [(2,t82413),(4,t82414),(7,t82415)])
theorem t46665_ok : checkTreeNode 12 85 10 [1,2,0,6,0,7,5,0,8,9,4] [] [] t46665 = true := by
  dsimp only [t46665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82412_ok,t82413_ok,t82414_ok,t82415_ok]
  decide +kernel
def t46664 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t46664_ok : checkTreeNode 12 85 10 [1,2,0,6,0,7,5,9,8,0,4] [] [] t46664 = true := by
  decide +kernel
def t46663 : CertTree := (.branch false t82408 [(2,t82409),(7,t82410),(9,t82411)])
theorem t46663_ok : checkTreeNode 12 85 10 [1,2,0,6,9,7,5,0,8,0,4] [] [] t46663 = true := by
  dsimp only [t46663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82408_ok,t82409_ok,t82410_ok,t82411_ok]
  decide +kernel
def t46662 : CertTree := (.conflictDup 0 3 5 7)
theorem t46662_ok : checkTreeNode 12 85 10 [1,2,9,6,0,7,5,0,8,0,4] [] [] t46662 = true := by
  decide +kernel
def t46661 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t46661_ok : checkTreeNode 12 85 10 [1,2,0,6,0,7,5,0,8,0,4] [9] [] t46661 = true := by
  decide +kernel
def t46660 : CertTree := (.conflictDup 6 8 9 11)
theorem t46660_ok : checkTreeNode 12 85 10 [1,2,0,6,0,7,5,8,0,9,4] [] [] t46660 = true := by
  decide +kernel
def t46659 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t46659_ok : checkTreeNode 12 85 10 [1,2,0,6,0,7,5,8,9,0,4] [] [] t46659 = true := by
  decide +kernel
def t46658 : CertTree := (.dual 9997 [(109,p 0x2eb96940b49c524c34518828c2),(656,p 0x2eb96940b49c4a4c34518828c2),(109,p 0x2eb96940b49c4a4c2c418820c2),(55,p 0x175cb4a04a4e2c418820c2),(109,p 0x175cb4a04a4e24418820c2),(164,p 0x5a941c318818c2)] [])
theorem t46658_ok : checkTreeNode 12 85 10 [1,2,0,6,9,7,5,8,0,0,4] [] [] t46658 = true := by
  decide +kernel
def t46657 : CertTree := (.conflictDup 0 3 5 7)
theorem t46657_ok : checkTreeNode 12 85 10 [1,2,9,6,0,7,5,8,0,0,4] [] [] t46657 = true := by
  decide +kernel
def t46656 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t46656_ok : checkTreeNode 12 85 10 [1,2,0,6,0,7,5,8,0,0,4] [9] [] t46656 = true := by
  decide +kernel
def t46655 : CertTree := (.branch false t82404 [(2,t82405),(5,t82406),(7,t82407)])
theorem t46655_ok : checkTreeNode 12 85 10 [1,2,0,6,7,0,5,0,9,8,4] [] [] t46655 = true := by
  dsimp only [t46655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82404_ok,t82405_ok,t82406_ok,t82407_ok]
  decide +kernel
def t46654 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t46654_ok : checkTreeNode 12 85 10 [1,2,0,6,7,0,5,9,0,8,4] [] [] t46654 = true := by
  decide +kernel
def t46653 : CertTree := (.branch false t82400 [(2,t82401),(7,t82402),(8,t82403)])
theorem t46653_ok : checkTreeNode 12 85 10 [1,2,0,6,7,9,5,0,0,8,4] [] [] t46653 = true := by
  dsimp only [t46653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82400_ok,t82401_ok,t82402_ok,t82403_ok]
  decide +kernel
def t46652 : CertTree := (.conflictDup 0 3 9 11)
theorem t46652_ok : checkTreeNode 12 85 10 [1,2,9,6,7,0,5,0,0,8,4] [] [] t46652 = true := by
  decide +kernel
def t46651 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t46651_ok : checkTreeNode 12 85 10 [1,2,0,6,7,0,5,0,0,8,4] [9] [] t46651 = true := by
  decide +kernel
def t46650 : CertTree := (.conflictDup 3 5 9 11)
theorem t46650_ok : checkTreeNode 12 85 10 [1,2,0,6,7,0,5,0,8,9,4] [] [] t46650 = true := by
  decide +kernel
def t46649 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t46649_ok : checkTreeNode 12 85 10 [1,2,0,6,7,0,5,9,8,0,4] [] [] t46649 = true := by
  decide +kernel
def t46648 : CertTree := (.branch false t82396 [(2,t82397),(7,t82398),(9,t82399)])
theorem t46648_ok : checkTreeNode 12 85 10 [1,2,0,6,7,9,5,0,8,0,4] [] [] t46648 = true := by
  dsimp only [t46648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82396_ok,t82397_ok,t82398_ok,t82399_ok]
  decide +kernel
def t46647 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t46647_ok : checkTreeNode 12 85 10 [1,2,9,6,7,0,5,0,8,0,4] [] [] t46647 = true := by
  decide +kernel
def t46646 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t46646_ok : checkTreeNode 12 85 10 [1,2,0,6,7,0,5,0,8,0,4] [9] [] t46646 = true := by
  decide +kernel
def t23720 : CertTree := (.branch false t46701 [(2,t46702),(4,t46703),(5,t46704),(7,t46705)])
theorem t23720_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,5,0,8,7,4] [] [] t23720 = true := by
  dsimp only [t23720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46701_ok,t46702_ok,t46703_ok,t46704_ok,t46705_ok]
  decide +kernel
def t23719 : CertTree := (.branch false t46696 [(2,t46697),(4,t46698),(5,t46699),(8,t46700)])
theorem t23719_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,5,8,0,7,4] [] [] t23719 = true := by
  dsimp only [t23719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46696_ok,t46697_ok,t46698_ok,t46699_ok,t46700_ok]
  decide +kernel
def t23718 : CertTree := (.branch false t46691 [(2,t46692),(4,t46693),(7,t46694),(8,t46695)])
theorem t23718_ok : checkTreeNode 12 85 9 [1,2,0,6,0,8,5,0,0,7,4] [] [] t23718 = true := by
  dsimp only [t23718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46691_ok,t46692_ok,t46693_ok,t46694_ok,t46695_ok]
  decide +kernel
def t23717 : CertTree := (.branch false t46686 [(2,t46687),(5,t46688),(7,t46689),(8,t46690)])
theorem t23717_ok : checkTreeNode 12 85 9 [1,2,0,6,8,0,5,0,0,7,4] [] [] t23717 = true := by
  dsimp only [t23717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46686_ok,t46687_ok,t46688_ok,t46689_ok,t46690_ok]
  decide +kernel
def t23716 : CertTree := (.conflictDup 0 3 9 11)
theorem t23716_ok : checkTreeNode 12 85 9 [1,2,8,6,0,0,5,0,0,7,4] [] [] t23716 = true := by
  decide +kernel
def t23715 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t23715_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,5,0,0,7,4] [8] [] t23715 = true := by
  decide +kernel
def t23714 : CertTree := (.branch false t46681 [(2,t46682),(4,t46683),(5,t46684),(7,t46685)])
theorem t23714_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,5,0,7,8,4] [] [] t23714 = true := by
  dsimp only [t23714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46681_ok,t46682_ok,t46683_ok,t46684_ok,t46685_ok]
  decide +kernel
def t23713 : CertTree := (.dual 10000 [(256,p 0x172d4916a40b51c9a239482c518828c2),(513,p 0x172d4916a40b51c99e39482c518828c2),(257,p 0x172d4916a40b51c99e394824418820c2),(256,p 0xb96a48b52089e314824418820c2)] [])
theorem t23713_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,5,8,7,0,4] [] [] t23713 = true := by
  decide +kernel
def t23712 : CertTree := (.branch false t46676 [(2,t46677),(4,t46678),(7,t46679),(9,t46680)])
theorem t23712_ok : checkTreeNode 12 85 9 [1,2,0,6,0,8,5,0,7,0,4] [] [] t23712 = true := by
  dsimp only [t23712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46676_ok,t46677_ok,t46678_ok,t46679_ok,t46680_ok]
  decide +kernel
def t23711 : CertTree := (.branch false t46671 [(2,t46672),(5,t46673),(7,t46674),(9,t46675)])
theorem t23711_ok : checkTreeNode 12 85 9 [1,2,0,6,8,0,5,0,7,0,4] [] [] t23711 = true := by
  dsimp only [t23711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46671_ok,t46672_ok,t46673_ok,t46674_ok,t46675_ok]
  decide +kernel
def t23710 : CertTree := (.dual 10002 [(55,p 0x172d492e5a0e4d11ca40c51862883142),(164,p 0x172d492e5a0e4d11ca40c51852882942),(54,p 0x172d492e4a0e45118a40c51852882942),(765,p 0x5cb524b9283913c62902946),(55,p 0x5cb524a9083913c62902946),(492,p 0x2e5a9244841c79a2948),(328,p 0x5a9421081e294a),(218,p 0x5a9421081a294a)] [])
theorem t23710_ok : checkTreeNode 12 85 9 [1,2,8,6,0,0,5,0,7,0,4] [] [] t23710 = true := by
  decide +kernel
def t23709 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t23709_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,5,0,7,0,4] [8] [] t23709 = true := by
  decide +kernel
def t23708 : CertTree := (.conflictDup 6 8 9 11)
theorem t23708_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,5,7,0,8,4] [] [] t23708 = true := by
  decide +kernel
def t23707 : CertTree := (.dual 10000 [(256,p 0x172d4916a40b51c9a239482c518828c2),(513,p 0x172d4916a40b51c99e39482c518828c2),(257,p 0x172d4916a40b51c99e394824418820c2),(256,p 0xb96a48b52089e314824418820c2)] [])
theorem t23707_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,5,7,8,0,4] [] [] t23707 = true := by
  decide +kernel
def t23706 : CertTree := (.branch false t46666 [(2,t46667),(4,t46668),(8,t46669),(9,t46670)])
theorem t23706_ok : checkTreeNode 12 85 9 [1,2,0,6,0,8,5,7,0,0,4] [] [] t23706 = true := by
  dsimp only [t23706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46666_ok,t46667_ok,t46668_ok,t46669_ok,t46670_ok]
  decide +kernel
def t23705 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t23705_ok : checkTreeNode 12 85 9 [1,2,0,6,8,0,5,7,0,0,4] [] [] t23705 = true := by
  decide +kernel
def t23704 : CertTree := (.dual 10000 [(64,p 0x175cb4a04a4e44f18a40c51852882942),(1019,p 0x5d72d281293913c62902946),(63,p 0x5d725281293913c62902946),(128,p 0x175c94a089e2948),(382,p 0x5cb4a479a2948),(382,p 0x1725291a314a),(64,p 0x1525291a314a),(382,p 0x294a1a294a)] [])
theorem t23704_ok : checkTreeNode 12 85 9 [1,2,8,6,0,0,5,7,0,0,4] [] [] t23704 = true := by
  decide +kernel
def t23703 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t23703_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,5,7,0,0,4] [8] [] t23703 = true := by
  decide +kernel
def t23702 : CertTree := (.conflictDup 5 7 9 11)
theorem t23702_ok : checkTreeNode 12 85 9 [1,2,0,6,0,7,5,0,0,8,4] [] [] t23702 = true := by
  decide +kernel
def t23701 : CertTree := (.branch false t46661 [(2,t46662),(4,t46663),(7,t46664),(9,t46665)])
theorem t23701_ok : checkTreeNode 12 85 9 [1,2,0,6,0,7,5,0,8,0,4] [] [] t23701 = true := by
  dsimp only [t23701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46661_ok,t46662_ok,t46663_ok,t46664_ok,t46665_ok]
  decide +kernel
def t23700 : CertTree := (.branch false t46656 [(2,t46657),(4,t46658),(8,t46659),(9,t46660)])
theorem t23700_ok : checkTreeNode 12 85 9 [1,2,0,6,0,7,5,8,0,0,4] [] [] t23700 = true := by
  dsimp only [t23700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46656_ok,t46657_ok,t46658_ok,t46659_ok,t46660_ok]
  decide +kernel
def t23699 : CertTree := (.dual 10005 [(222,p 0x175d72d0716830a4144a083c718838c2),(445,p 0x175d72d0714830941442083c718838c2),(1333,p 0x2a4a52)] [])
theorem t23699_ok : checkTreeNode 12 85 9 [1,2,0,6,8,7,5,0,0,0,4] [] [] t23699 = true := by
  decide +kernel
def t23698 : CertTree := (.dual 10001 [(909,p 0x5d75c941c420c3c62902946),(455,p 0x2eba6420e21061a3148),(454,p 0x175d121071a2948),(455,p 0x174d121071a2948)] [])
theorem t23698_ok : checkTreeNode 12 85 9 [1,2,8,6,0,7,5,0,0,0,4] [] [] t23698 = true := by
  decide +kernel
def t23697 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t23697_ok : checkTreeNode 12 85 9 [1,2,0,6,0,7,5,0,0,0,4] [8] [] t23697 = true := by
  decide +kernel
def t23696 : CertTree := (.branch false t46651 [(2,t46652),(5,t46653),(7,t46654),(8,t46655)])
theorem t23696_ok : checkTreeNode 12 85 9 [1,2,0,6,7,0,5,0,0,8,4] [] [] t23696 = true := by
  dsimp only [t23696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46651_ok,t46652_ok,t46653_ok,t46654_ok,t46655_ok]
  decide +kernel
def t23695 : CertTree := (.branch false t46646 [(2,t46647),(5,t46648),(7,t46649),(9,t46650)])
theorem t23695_ok : checkTreeNode 12 85 9 [1,2,0,6,7,0,5,0,8,0,4] [] [] t23695 = true := by
  dsimp only [t23695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46646_ok,t46647_ok,t46648_ok,t46649_ok,t46650_ok]
  decide +kernel
def t23694 : CertTree := (.conflictDup 3 5 6 8)
theorem t23694_ok : checkTreeNode 12 85 9 [1,2,0,6,7,0,5,8,0,0,4] [] [] t23694 = true := by
  decide +kernel
def t23693 : CertTree := (.conflictDup 3 5 5 7)
theorem t23693_ok : checkTreeNode 12 85 9 [1,2,0,6,7,8,5,0,0,0,4] [] [] t23693 = true := by
  decide +kernel
def t23692 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t23692_ok : checkTreeNode 12 85 9 [1,2,8,6,7,0,5,0,0,0,4] [] [] t23692 = true := by
  decide +kernel
def t23691 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398834518828c2),(1,p 0x2ebae4a0e44731431882c418820c2),(2,p 0x2ebae420e447314318824418820c2),(3,p 0x175d121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t23691_ok : checkTreeNode 12 85 9 [1,2,0,6,7,0,5,0,0,0,4] [8] [] t23691 = true := by
  decide +kernel
def t11343 : CertTree := (.branch false t23715 [(2,t23716),(4,t23717),(5,t23718),(7,t23719),(8,t23720)])
theorem t11343_ok : checkTreeNode 12 85 8 [1,2,0,6,0,0,5,0,0,7,4] [] [] t11343 = true := by
  dsimp only [t11343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23715_ok,t23716_ok,t23717_ok,t23718_ok,t23719_ok,t23720_ok]
  decide +kernel
def t11342 : CertTree := (.branch false t23709 [(2,t23710),(4,t23711),(5,t23712),(7,t23713),(9,t23714)])
theorem t11342_ok : checkTreeNode 12 85 8 [1,2,0,6,0,0,5,0,7,0,4] [] [] t11342 = true := by
  dsimp only [t11342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23709_ok,t23710_ok,t23711_ok,t23712_ok,t23713_ok,t23714_ok]
  decide +kernel
def t11341 : CertTree := (.branch false t23703 [(2,t23704),(4,t23705),(5,t23706),(8,t23707),(9,t23708)])
theorem t11341_ok : checkTreeNode 12 85 8 [1,2,0,6,0,0,5,7,0,0,4] [] [] t11341 = true := by
  dsimp only [t11341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23703_ok,t23704_ok,t23705_ok,t23706_ok,t23707_ok,t23708_ok]
  decide +kernel
def t11340 : CertTree := (.branch false t23697 [(2,t23698),(4,t23699),(7,t23700),(8,t23701),(9,t23702)])
theorem t11340_ok : checkTreeNode 12 85 8 [1,2,0,6,0,7,5,0,0,0,4] [] [] t11340 = true := by
  dsimp only [t11340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23697_ok,t23698_ok,t23699_ok,t23700_ok,t23701_ok,t23702_ok]
  decide +kernel
def t11339 : CertTree := (.branch false t23691 [(2,t23692),(5,t23693),(7,t23694),(8,t23695),(9,t23696)])
theorem t11339_ok : checkTreeNode 12 85 8 [1,2,0,6,7,0,5,0,0,0,4] [] [] t11339 = true := by
  dsimp only [t11339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23691_ok,t23692_ok,t23693_ok,t23694_ok,t23695_ok,t23696_ok]
  decide +kernel
def t11338 : CertTree := (.dual 10000 [(64,p 0x2ebae4a0e44f18a40c51852882942),(1019,p 0xbaeb9283913c62902946),(63,p 0xbae99283913c62902946),(128,p 0x5d74c841c89e2948),(382,p 0x5d744841c79a2948),(382,p 0x5d321081a314a),(64,p 0x55321081a314a),(382,p 0x529421081a294a)] [])
theorem t11338_ok : checkTreeNode 12 85 8 [1,2,7,6,0,0,5,0,0,0,4] [] [] t11338 = true := by
  decide +kernel
def t11337 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a2394834518828c2),(1,p 0x5d75c941c89e31482c418820c2),(2,p 0x5d75c841c89e314824418820c2),(3,p 0x5d744841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t11337_ok : checkTreeNode 12 85 8 [1,2,0,6,0,0,5,0,0,0,4] [7] [] t11337 = true := by
  decide +kernel
def t4574 : CertTree := (.branch false t11337 [(2,t11338),(4,t11339),(5,t11340),(7,t11341),(8,t11342),(9,t11343)])
theorem t4574_ok : checkTreeNode 12 85 7 [1,2,0,6,0,0,5,0,0,0,4] [] [] t4574 = true := by
  dsimp only [t4574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11337_ok,t11338_ok,t11339_ok,t11340_ok,t11341_ok,t11342_ok,t11343_ok]
  decide +kernel
end Pure12L85
