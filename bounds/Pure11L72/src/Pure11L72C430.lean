import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t221102 : CertTree := (.conflictDup 1 4 7 10)
theorem t221102_ok : checkTreeNode 11 72 15 [1,3,8,14,5,2,13,9,10,6] [] [] t221102 = true := by
  decide +kernel
def t221101 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t221101_ok : checkTreeNode 11 72 15 [1,3,8,0,5,2,13,9,10,6] [14] [] t221101 = true := by
  decide +kernel
def t209401 : CertTree := (.conflictDup 5 7 8 10)
theorem t209401_ok : checkTreeNode 11 72 14 [1,3,8,0,5,2,13,10,9,6] [] [] t209401 = true := by
  decide +kernel
def t209400 : CertTree := (.conflictDup 0 4 7 10)
theorem t209400_ok : checkTreeNode 11 72 14 [1,3,8,13,5,2,0,10,9,6] [] [] t209400 = true := by
  decide +kernel
def t209399 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t209399_ok : checkTreeNode 11 72 14 [1,3,8,0,5,2,0,10,9,6] [13] [] t209399 = true := by
  decide +kernel
def t209398 : CertTree := (.branch false t221101 [(3,t221102)])
theorem t209398_ok : checkTreeNode 11 72 14 [1,3,8,0,5,2,13,9,10,6] [] [] t209398 = true := by
  dsimp only [t209398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221101_ok,t221102_ok]
  decide +kernel
def t209397 : CertTree := (.conflictDup 0 4 7 10)
theorem t209397_ok : checkTreeNode 11 72 14 [1,3,8,13,5,2,0,9,10,6] [] [] t209397 = true := by
  decide +kernel
def t209396 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t209396_ok : checkTreeNode 11 72 14 [1,3,8,0,5,2,0,9,10,6] [13] [] t209396 = true := by
  decide +kernel
def t187027 : CertTree := (.conflictDup 3 6 6 8)
theorem t187027_ok : checkTreeNode 11 72 13 [1,3,0,12,5,2,9,10,8,6] [] [] t187027 = true := by
  decide +kernel
def t187026 : CertTree := (.conflictDup 0 3 4 7)
theorem t187026_ok : checkTreeNode 11 72 13 [1,3,12,0,5,2,9,10,8,6] [] [] t187026 = true := by
  decide +kernel
def t187025 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t187025_ok : checkTreeNode 11 72 13 [1,3,0,0,5,2,9,10,8,6] [12] [] t187025 = true := by
  decide +kernel
def t187024 : CertTree := (.conflictDup 3 7 7 10)
theorem t187024_ok : checkTreeNode 11 72 13 [1,3,0,10,5,2,9,12,8,6] [] [] t187024 = true := by
  decide +kernel
def t187023 : CertTree := (.conflictDup 0 3 4 7)
theorem t187023_ok : checkTreeNode 11 72 13 [1,3,12,10,5,2,9,0,8,6] [] [] t187023 = true := by
  decide +kernel
def t187022 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t187022_ok : checkTreeNode 11 72 13 [1,3,0,10,5,2,9,0,8,6] [12] [] t187022 = true := by
  decide +kernel
def t187021 : CertTree := (.conflictDup 1 5 6 9)
theorem t187021_ok : checkTreeNode 11 72 13 [1,3,10,11,5,2,12,8,9,6] [] [] t187021 = true := by
  decide +kernel
def t187020 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t187020_ok : checkTreeNode 11 72 13 [1,3,10,11,5,2,0,8,9,6] [12] [] t187020 = true := by
  decide +kernel
def t187019 : CertTree := (.branch false t209399 [(3,t209400),(6,t209401)])
theorem t187019_ok : checkTreeNode 11 72 13 [1,3,8,0,5,2,0,10,9,6] [] [] t187019 = true := by
  dsimp only [t187019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209399_ok,t209400_ok,t209401_ok]
  decide +kernel
def t187018 : CertTree := (.branch false t209396 [(3,t209397),(6,t209398)])
theorem t187018_ok : checkTreeNode 11 72 13 [1,3,8,0,5,2,0,9,10,6] [] [] t187018 = true := by
  dsimp only [t187018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209396_ok,t209397_ok,t209398_ok]
  decide +kernel
def t155872 : CertTree := (.branch false t187025 [(2,t187026),(3,t187027)])
theorem t155872_ok : checkTreeNode 11 72 12 [1,3,0,0,5,2,9,10,8,6] [] [] t155872 = true := by
  dsimp only [t155872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187025_ok,t187026_ok,t187027_ok]
  decide +kernel
def t155871 : CertTree := (.branch false t187022 [(2,t187023),(7,t187024)])
theorem t155871_ok : checkTreeNode 11 72 12 [1,3,0,10,5,2,9,0,8,6] [] [] t155871 = true := by
  dsimp only [t155871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187022_ok,t187023_ok,t187024_ok]
  decide +kernel
def t155870 : CertTree := (.conflictDup 4 7 7 9)
theorem t155870_ok : checkTreeNode 11 72 12 [1,3,9,0,5,2,11,10,8,6] [] [] t155870 = true := by
  decide +kernel
def t155869 : CertTree := (.conflictDup 0 4 7 10)
theorem t155869_ok : checkTreeNode 11 72 12 [1,3,9,11,5,2,0,10,8,6] [] [] t155869 = true := by
  decide +kernel
def t155868 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t155868_ok : checkTreeNode 11 72 12 [1,3,9,0,5,2,0,10,8,6] [11] [] t155868 = true := by
  decide +kernel
def t155867 : CertTree := (.conflictDup 1 3 5 7)
theorem t155867_ok : checkTreeNode 11 72 12 [1,3,10,0,5,2,11,8,9,6] [] [] t155867 = true := by
  decide +kernel
def t155866 : CertTree := (.branch false t187020 [(6,t187021)])
theorem t155866_ok : checkTreeNode 11 72 12 [1,3,10,11,5,2,0,8,9,6] [] [] t155866 = true := by
  dsimp only [t155866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187020_ok,t187021_ok]
  decide +kernel
def t155865 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t155865_ok : checkTreeNode 11 72 12 [1,3,10,0,5,2,0,8,9,6] [11] [] t155865 = true := by
  decide +kernel
def t155864 : CertTree := (.conflictDup 4 7 7 9)
theorem t155864_ok : checkTreeNode 11 72 12 [1,3,9,0,5,2,11,8,10,6] [] [] t155864 = true := by
  decide +kernel
def t155863 : CertTree := (.conflictDup 3 5 8 10)
theorem t155863_ok : checkTreeNode 11 72 12 [1,3,9,11,5,2,0,8,10,6] [] [] t155863 = true := by
  decide +kernel
def t155862 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t155862_ok : checkTreeNode 11 72 12 [1,3,9,0,5,2,0,8,10,6] [11] [] t155862 = true := by
  decide +kernel
def t155861 : CertTree := (.advance 0 3 t187019)
theorem t155861_ok : checkTreeNode 11 72 12 [1,3,8,0,5,2,0,10,9,6] [] [] t155861 = true := by
  dsimp only [t155861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187019_ok]
  decide +kernel
def t155860 : CertTree := (.advance 0 3 t187018)
theorem t155860_ok : checkTreeNode 11 72 12 [1,3,8,0,5,2,0,9,10,6] [] [] t155860 = true := by
  dsimp only [t155860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187018_ok]
  decide +kernel
def t155859 : CertTree := (.dual 9996 [(833,p 0x34618830c2)] [])
theorem t155859_ok : checkTreeNode 11 72 12 [1,3,0,11,5,2,10,9,6,8] [] [] t155859 = true := by
  decide +kernel
def t155858 : CertTree := (.conflictDup 1 3 8 10)
theorem t155858_ok : checkTreeNode 11 72 12 [1,3,11,0,5,2,10,9,6,8] [] [] t155858 = true := by
  decide +kernel
def t155857 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t155857_ok : checkTreeNode 11 72 12 [1,3,0,0,5,2,10,9,6,8] [11] [] t155857 = true := by
  decide +kernel
def t155856 : CertTree := (.conflictDup 0 3 5 7)
theorem t155856_ok : checkTreeNode 11 72 12 [1,3,9,0,5,2,11,10,6,8] [] [] t155856 = true := by
  decide +kernel
def t155855 : CertTree := (.conflictDup 0 4 7 10)
theorem t155855_ok : checkTreeNode 11 72 12 [1,3,9,11,5,2,0,10,6,8] [] [] t155855 = true := by
  decide +kernel
def t155854 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t155854_ok : checkTreeNode 11 72 12 [1,3,9,0,5,2,0,10,6,8] [11] [] t155854 = true := by
  decide +kernel
def t155853 : CertTree := (.conflictDup 6 8 8 10)
theorem t155853_ok : checkTreeNode 11 72 12 [1,3,10,0,5,2,11,6,9,8] [] [] t155853 = true := by
  decide +kernel
def t155852 : CertTree := (.dual 10003 [(1429,p 0x4c839841ca)] [])
theorem t155852_ok : checkTreeNode 11 72 12 [1,3,10,11,5,2,0,6,9,8] [] [] t155852 = true := by
  decide +kernel
def t155851 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t155851_ok : checkTreeNode 11 72 12 [1,3,10,0,5,2,0,6,9,8] [11] [] t155851 = true := by
  decide +kernel
def t118513 : CertTree := (.conflictDup 4 7 7 9)
theorem t118513_ok : checkTreeNode 11 72 11 [1,3,0,0,5,2,10,9,8,6] [] [] t118513 = true := by
  decide +kernel
def t118512 : CertTree := (.conflictDup 3 6 7 9)
theorem t118512_ok : checkTreeNode 11 72 11 [1,3,0,10,5,2,0,9,8,6] [] [] t118512 = true := by
  decide +kernel
def t118511 : CertTree := (.conflictDup 0 3 8 10)
theorem t118511_ok : checkTreeNode 11 72 11 [1,3,10,0,5,2,0,9,8,6] [] [] t118511 = true := by
  decide +kernel
def t118510 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t118510_ok : checkTreeNode 11 72 11 [1,3,0,0,5,2,0,9,8,6] [10] [] t118510 = true := by
  decide +kernel
def t118509 : CertTree := (.advance 5 7 t155872)
theorem t118509_ok : checkTreeNode 11 72 11 [1,3,0,0,5,2,9,10,8,6] [] [] t118509 = true := by
  dsimp only [t118509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155872_ok]
  decide +kernel
def t118508 : CertTree := (.advance 5 7 t155871)
theorem t118508_ok : checkTreeNode 11 72 11 [1,3,0,10,5,2,9,0,8,6] [] [] t118508 = true := by
  dsimp only [t118508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155871_ok]
  decide +kernel
def t118507 : CertTree := (.conflictDup 0 3 8 10)
theorem t118507_ok : checkTreeNode 11 72 11 [1,3,10,0,5,2,9,0,8,6] [] [] t118507 = true := by
  decide +kernel
def t118506 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t118506_ok : checkTreeNode 11 72 11 [1,3,0,0,5,2,9,0,8,6] [10] [] t118506 = true := by
  decide +kernel
def t118505 : CertTree := (.branch false t155868 [(3,t155869),(6,t155870)])
theorem t118505_ok : checkTreeNode 11 72 11 [1,3,9,0,5,2,0,10,8,6] [] [] t118505 = true := by
  dsimp only [t118505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155868_ok,t155869_ok,t155870_ok]
  decide +kernel
def t118504 : CertTree := (.conflictDup 1 3 5 7)
theorem t118504_ok : checkTreeNode 11 72 11 [1,3,9,0,5,2,10,0,8,6] [] [] t118504 = true := by
  decide +kernel
def t118503 : CertTree := (.dual 10003 [(1429,p 0x2a890730839439c8),(1428,p 0x4210)] [])
theorem t118503_ok : checkTreeNode 11 72 11 [1,3,9,10,5,2,0,0,8,6] [] [] t118503 = true := by
  decide +kernel
def t118502 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t118502_ok : checkTreeNode 11 72 11 [1,3,9,0,5,2,0,0,8,6] [10] [] t118502 = true := by
  decide +kernel
def t118501 : CertTree := (.conflictDup 4 7 7 9)
theorem t118501_ok : checkTreeNode 11 72 11 [1,3,0,0,5,2,10,8,9,6] [] [] t118501 = true := by
  decide +kernel
def t118500 : CertTree := (.conflictDup 3 5 8 10)
theorem t118500_ok : checkTreeNode 11 72 11 [1,3,0,10,5,2,0,8,9,6] [] [] t118500 = true := by
  decide +kernel
def t118499 : CertTree := (.branch false t155865 [(3,t155866),(6,t155867)])
theorem t118499_ok : checkTreeNode 11 72 11 [1,3,10,0,5,2,0,8,9,6] [] [] t118499 = true := by
  dsimp only [t118499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155865_ok,t155866_ok,t155867_ok]
  decide +kernel
def t118498 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t118498_ok : checkTreeNode 11 72 11 [1,3,0,0,5,2,0,8,9,6] [10] [] t118498 = true := by
  decide +kernel
def t118497 : CertTree := (.conflictDup 3 6 8 10)
theorem t118497_ok : checkTreeNode 11 72 11 [1,3,0,9,5,2,0,8,10,6] [] [] t118497 = true := by
  decide +kernel
def t118496 : CertTree := (.dual 12 [(1,p 0x15292814938a4984a4a34618830c2)] [])
theorem t118496_ok : checkTreeNode 11 72 11 [1,3,0,9,5,2,10,8,0,6] [] [] t118496 = true := by
  decide +kernel
def t118495 : CertTree := (.conflictDup 0 3 3 5)
theorem t118495_ok : checkTreeNode 11 72 11 [1,3,10,9,5,2,0,8,0,6] [] [] t118495 = true := by
  decide +kernel
def t118494 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t118494_ok : checkTreeNode 11 72 11 [1,3,0,9,5,2,0,8,0,6] [10] [] t118494 = true := by
  decide +kernel
def t118493 : CertTree := (.branch false t155862 [(3,t155863),(6,t155864)])
theorem t118493_ok : checkTreeNode 11 72 11 [1,3,9,0,5,2,0,8,10,6] [] [] t118493 = true := by
  dsimp only [t118493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155862_ok,t155863_ok,t155864_ok]
  decide +kernel
def t118492 : CertTree := (.conflictDup 1 3 5 7)
theorem t118492_ok : checkTreeNode 11 72 11 [1,3,9,0,5,2,10,8,0,6] [] [] t118492 = true := by
  decide +kernel
def t118491 : CertTree := (.dual 10001 [(2000,p 0x2a525044839839ca),(667,p 0x2a4a50)] [])
theorem t118491_ok : checkTreeNode 11 72 11 [1,3,9,10,5,2,0,8,0,6] [] [] t118491 = true := by
  decide +kernel
def t118490 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t118490_ok : checkTreeNode 11 72 11 [1,3,9,0,5,2,0,8,0,6] [10] [] t118490 = true := by
  decide +kernel
def t118489 : CertTree := (.advance 1 3 t155861)
theorem t118489_ok : checkTreeNode 11 72 11 [1,3,8,0,5,2,0,10,9,6] [] [] t118489 = true := by
  dsimp only [t118489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155861_ok]
  decide +kernel
def t118488 : CertTree := (.conflictDup 0 3 5 7)
theorem t118488_ok : checkTreeNode 11 72 11 [1,3,8,0,5,2,10,0,9,6] [] [] t118488 = true := by
  decide +kernel
def t118487 : CertTree := (.conflictDup 3 5 8 10)
theorem t118487_ok : checkTreeNode 11 72 11 [1,3,8,10,5,2,0,0,9,6] [] [] t118487 = true := by
  decide +kernel
def t118486 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t118486_ok : checkTreeNode 11 72 11 [1,3,8,0,5,2,0,0,9,6] [10] [] t118486 = true := by
  decide +kernel
def t118485 : CertTree := (.advance 1 3 t155860)
theorem t118485_ok : checkTreeNode 11 72 11 [1,3,8,0,5,2,0,9,10,6] [] [] t118485 = true := by
  dsimp only [t118485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155860_ok]
  decide +kernel
def t118484 : CertTree := (.conflictDup 0 3 5 7)
theorem t118484_ok : checkTreeNode 11 72 11 [1,3,8,0,5,2,10,9,0,6] [] [] t118484 = true := by
  decide +kernel
def t118483 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t118483_ok : checkTreeNode 11 72 11 [1,3,8,10,5,2,0,9,0,6] [] [] t118483 = true := by
  decide +kernel
def t118482 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t118482_ok : checkTreeNode 11 72 11 [1,3,8,0,5,2,0,9,0,6] [10] [] t118482 = true := by
  decide +kernel
def t118481 : CertTree := (.branch false t155857 [(2,t155858),(3,t155859)])
theorem t118481_ok : checkTreeNode 11 72 11 [1,3,0,0,5,2,10,9,6,8] [] [] t118481 = true := by
  dsimp only [t118481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155857_ok,t155858_ok,t155859_ok]
  decide +kernel
def t118480 : CertTree := (.conflictDup 3 5 7 9)
theorem t118480_ok : checkTreeNode 11 72 11 [1,3,0,10,5,2,0,9,6,8] [] [] t118480 = true := by
  decide +kernel
def t118479 : CertTree := (.conflictDup 0 3 8 10)
theorem t118479_ok : checkTreeNode 11 72 11 [1,3,10,0,5,2,0,9,6,8] [] [] t118479 = true := by
  decide +kernel
def t118478 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t118478_ok : checkTreeNode 11 72 11 [1,3,0,0,5,2,0,9,6,8] [10] [] t118478 = true := by
  decide +kernel
def t118477 : CertTree := (.conflictDup 4 7 7 9)
theorem t118477_ok : checkTreeNode 11 72 11 [1,3,0,0,5,2,9,10,6,8] [] [] t118477 = true := by
  decide +kernel
def t118476 : CertTree := (.dual 13 [(1,p 0x1529071483094144a083c618830c2)] [])
theorem t118476_ok : checkTreeNode 11 72 11 [1,3,0,10,5,2,9,0,6,8] [] [] t118476 = true := by
  decide +kernel
def t118475 : CertTree := (.conflictDup 0 3 8 10)
theorem t118475_ok : checkTreeNode 11 72 11 [1,3,10,0,5,2,9,0,6,8] [] [] t118475 = true := by
  decide +kernel
def t118474 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t118474_ok : checkTreeNode 11 72 11 [1,3,0,0,5,2,9,0,6,8] [10] [] t118474 = true := by
  decide +kernel
def t118473 : CertTree := (.branch false t155854 [(3,t155855),(6,t155856)])
theorem t118473_ok : checkTreeNode 11 72 11 [1,3,9,0,5,2,0,10,6,8] [] [] t118473 = true := by
  dsimp only [t118473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155854_ok,t155855_ok,t155856_ok]
  decide +kernel
def t118472 : CertTree := (.conflictDup 1 3 5 7)
theorem t118472_ok : checkTreeNode 11 72 11 [1,3,9,0,5,2,10,0,6,8] [] [] t118472 = true := by
  decide +kernel
def t118471 : CertTree := (.dual 10003 [(1429,p 0x2a890730839439c8),(1428,p 0x4210)] [])
theorem t118471_ok : checkTreeNode 11 72 11 [1,3,9,10,5,2,0,0,6,8] [] [] t118471 = true := by
  decide +kernel
def t118470 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t118470_ok : checkTreeNode 11 72 11 [1,3,9,0,5,2,0,0,6,8] [10] [] t118470 = true := by
  decide +kernel
def t118469 : CertTree := (.dual 9997 [(571,p 0xf34618830c2),(858,p 0xd1c318818c2),(285,p 0xe18c4)] [])
theorem t118469_ok : checkTreeNode 11 72 11 [1,3,0,0,5,2,10,8,6,9] [] [] t118469 = true := by
  decide +kernel
def t118468 : CertTree := (.conflictDup 3 5 8 10)
theorem t118468_ok : checkTreeNode 11 72 11 [1,3,0,10,5,2,0,8,6,9] [] [] t118468 = true := by
  decide +kernel
def t118467 : CertTree := (.conflictDup 0 3 7 9)
theorem t118467_ok : checkTreeNode 11 72 11 [1,3,10,0,5,2,0,8,6,9] [] [] t118467 = true := by
  decide +kernel
def t118466 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t118466_ok : checkTreeNode 11 72 11 [1,3,0,0,5,2,0,8,6,9] [10] [] t118466 = true := by
  decide +kernel
def t118465 : CertTree := (.conflictDup 4 7 8 10)
theorem t118465_ok : checkTreeNode 11 72 11 [1,3,0,0,5,2,10,6,9,8] [] [] t118465 = true := by
  decide +kernel
def t118464 : CertTree := (.conflictDup 3 6 8 10)
theorem t118464_ok : checkTreeNode 11 72 11 [1,3,0,10,5,2,0,6,9,8] [] [] t118464 = true := by
  decide +kernel
def t118463 : CertTree := (.branch false t155851 [(3,t155852),(6,t155853)])
theorem t118463_ok : checkTreeNode 11 72 11 [1,3,10,0,5,2,0,6,9,8] [] [] t118463 = true := by
  dsimp only [t118463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155851_ok,t155852_ok,t155853_ok]
  decide +kernel
def t118462 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t118462_ok : checkTreeNode 11 72 11 [1,3,0,0,5,2,0,6,9,8] [10] [] t118462 = true := by
  decide +kernel
def t79941 : CertTree := (.branch false t118510 [(2,t118511),(3,t118512),(6,t118513)])
theorem t79941_ok : checkTreeNode 11 72 10 [1,3,0,0,5,2,0,9,8,6] [] [] t79941 = true := by
  dsimp only [t79941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118510_ok,t118511_ok,t118512_ok,t118513_ok]
  decide +kernel
def t79940 : CertTree := (.branch false t118506 [(2,t118507),(3,t118508),(7,t118509)])
theorem t79940_ok : checkTreeNode 11 72 10 [1,3,0,0,5,2,9,0,8,6] [] [] t79940 = true := by
  dsimp only [t79940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118506_ok,t118507_ok,t118508_ok,t118509_ok]
  decide +kernel
def t79939 : CertTree := (.conflictDup 3 5 8 10)
theorem t79939_ok : checkTreeNode 11 72 10 [1,3,0,9,5,2,0,0,8,6] [] [] t79939 = true := by
  decide +kernel
def t79938 : CertTree := (.branch false t118502 [(3,t118503),(6,t118504),(7,t118505)])
theorem t79938_ok : checkTreeNode 11 72 10 [1,3,9,0,5,2,0,0,8,6] [] [] t79938 = true := by
  dsimp only [t79938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118502_ok,t118503_ok,t118504_ok,t118505_ok]
  decide +kernel
def t79937 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t79937_ok : checkTreeNode 11 72 10 [1,3,0,0,5,2,0,0,8,6] [9] [] t79937 = true := by
  decide +kernel
def t79936 : CertTree := (.branch false t118498 [(2,t118499),(3,t118500),(6,t118501)])
theorem t79936_ok : checkTreeNode 11 72 10 [1,3,0,0,5,2,0,8,9,6] [] [] t79936 = true := by
  dsimp only [t79936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118498_ok,t118499_ok,t118500_ok,t118501_ok]
  decide +kernel
def t79935 : CertTree := (.dual 3 [(1,p 0xa92940d1c318818c2)] [])
theorem t79935_ok : checkTreeNode 11 72 10 [1,3,0,0,5,2,9,8,0,6] [] [] t79935 = true := by
  decide +kernel
def t79934 : CertTree := (.branch false t118494 [(2,t118495),(6,t118496),(8,t118497)])
theorem t79934_ok : checkTreeNode 11 72 10 [1,3,0,9,5,2,0,8,0,6] [] [] t79934 = true := by
  dsimp only [t79934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118494_ok,t118495_ok,t118496_ok,t118497_ok]
  decide +kernel
def t79933 : CertTree := (.branch false t118490 [(3,t118491),(6,t118492),(8,t118493)])
theorem t79933_ok : checkTreeNode 11 72 10 [1,3,9,0,5,2,0,8,0,6] [] [] t79933 = true := by
  dsimp only [t79933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118490_ok,t118491_ok,t118492_ok,t118493_ok]
  decide +kernel
def t79932 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t79932_ok : checkTreeNode 11 72 10 [1,3,0,0,5,2,0,8,0,6] [9] [] t79932 = true := by
  decide +kernel
def t79931 : CertTree := (.conflictDup 4 7 8 10)
theorem t79931_ok : checkTreeNode 11 72 10 [1,3,0,0,5,2,8,0,9,6] [] [] t79931 = true := by
  decide +kernel
def t79930 : CertTree := (.dual 3 [(1,p 0xa92940d1c318818c2)] [])
theorem t79930_ok : checkTreeNode 11 72 10 [1,3,0,0,5,2,8,9,0,6] [] [] t79930 = true := by
  decide +kernel
def t79929 : CertTree := (.dual 10005 [(667,p 0x555290714830a4144a083c718838c2),(666,p 0x2a4210)] [])
theorem t79929_ok : checkTreeNode 11 72 10 [1,3,0,9,5,2,8,0,0,6] [] [] t79929 = true := by
  decide +kernel
def t79928 : CertTree := (.dual 9999 [(588,p 0x555290712830941478c41862083102),(1177,p 0x5484202908),(2941,p 0x264210)] [])
theorem t79928_ok : checkTreeNode 11 72 10 [1,3,9,0,5,2,8,0,0,6] [] [] t79928 = true := by
  decide +kernel
def t79927 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t79927_ok : checkTreeNode 11 72 10 [1,3,0,0,5,2,8,0,0,6] [9] [] t79927 = true := by
  decide +kernel
def t79926 : CertTree := (.conflictDup 3 6 8 10)
theorem t79926_ok : checkTreeNode 11 72 10 [1,3,0,8,5,2,0,0,9,6] [] [] t79926 = true := by
  decide +kernel
def t79925 : CertTree := (.dual 12 [(1,p 0x54a4a0a92730939441c834618830c2)] [])
theorem t79925_ok : checkTreeNode 11 72 10 [1,3,0,8,5,2,0,9,0,6] [] [] t79925 = true := by
  decide +kernel
def t79924 : CertTree := (.dual 10005 [(667,p 0x555290714830a4144a083c718838c2),(666,p 0x2a4210)] [])
theorem t79924_ok : checkTreeNode 11 72 10 [1,3,0,8,5,2,9,0,0,6] [] [] t79924 = true := by
  decide +kernel
def t79923 : CertTree := (.conflictDup 0 3 3 5)
theorem t79923_ok : checkTreeNode 11 72 10 [1,3,9,8,5,2,0,0,0,6] [] [] t79923 = true := by
  decide +kernel
def t79922 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t79922_ok : checkTreeNode 11 72 10 [1,3,0,8,5,2,0,0,0,6] [9] [] t79922 = true := by
  decide +kernel
def t79921 : CertTree := (.branch false t118486 [(3,t118487),(6,t118488),(7,t118489)])
theorem t79921_ok : checkTreeNode 11 72 10 [1,3,8,0,5,2,0,0,9,6] [] [] t79921 = true := by
  dsimp only [t79921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118486_ok,t118487_ok,t118488_ok,t118489_ok]
  decide +kernel
def t79920 : CertTree := (.branch false t118482 [(3,t118483),(6,t118484),(8,t118485)])
theorem t79920_ok : checkTreeNode 11 72 10 [1,3,8,0,5,2,0,9,0,6] [] [] t79920 = true := by
  dsimp only [t79920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118482_ok,t118483_ok,t118484_ok,t118485_ok]
  decide +kernel
def t79919 : CertTree := (.conflictDup 1 3 5 7)
theorem t79919_ok : checkTreeNode 11 72 10 [1,3,8,0,5,2,9,0,0,6] [] [] t79919 = true := by
  decide +kernel
def t79918 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c8),(2,p 0x55554839839ca),(2,p 0x2aa9e39cc),(1,p 0xa4a439ce)] [])
theorem t79918_ok : checkTreeNode 11 72 10 [1,3,8,9,5,2,0,0,0,6] [] [] t79918 = true := by
  decide +kernel
def t79917 : CertTree := (.dual 30 [(1,p 0xaaaa94730839478c41852082902),(2,p 0xaaaa90730739468a41842082102),(2,p 0x5553c73982908),(1,p 0x14948739c2108)] [])
theorem t79917_ok : checkTreeNode 11 72 10 [1,3,8,0,5,2,0,0,0,6] [9] [] t79917 = true := by
  decide +kernel
def t79916 : CertTree := (.branch false t118478 [(2,t118479),(3,t118480),(6,t118481)])
theorem t79916_ok : checkTreeNode 11 72 10 [1,3,0,0,5,2,0,9,6,8] [] [] t79916 = true := by
  dsimp only [t79916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118478_ok,t118479_ok,t118480_ok,t118481_ok]
  decide +kernel
def t79915 : CertTree := (.branch false t118474 [(2,t118475),(3,t118476),(7,t118477)])
theorem t79915_ok : checkTreeNode 11 72 10 [1,3,0,0,5,2,9,0,6,8] [] [] t79915 = true := by
  dsimp only [t79915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118474_ok,t118475_ok,t118476_ok,t118477_ok]
  decide +kernel
def t79914 : CertTree := (.conflictDup 3 5 8 10)
theorem t79914_ok : checkTreeNode 11 72 10 [1,3,0,9,5,2,0,0,6,8] [] [] t79914 = true := by
  decide +kernel
def t79913 : CertTree := (.branch false t118470 [(3,t118471),(6,t118472),(7,t118473)])
theorem t79913_ok : checkTreeNode 11 72 10 [1,3,9,0,5,2,0,0,6,8] [] [] t79913 = true := by
  dsimp only [t79913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118470_ok,t118471_ok,t118472_ok,t118473_ok]
  decide +kernel
def t79912 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t79912_ok : checkTreeNode 11 72 10 [1,3,0,0,5,2,0,0,6,8] [9] [] t79912 = true := by
  decide +kernel
def t79911 : CertTree := (.branch false t118466 [(2,t118467),(3,t118468),(6,t118469)])
theorem t79911_ok : checkTreeNode 11 72 10 [1,3,0,0,5,2,0,8,6,9] [] [] t79911 = true := by
  dsimp only [t79911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118466_ok,t118467_ok,t118468_ok,t118469_ok]
  decide +kernel
def t79910 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t79910_ok : checkTreeNode 11 72 10 [1,3,0,0,5,2,9,8,6,0] [] [] t79910 = true := by
  decide +kernel
def t79909 : CertTree := (.conflictDup 3 5 7 9)
theorem t79909_ok : checkTreeNode 11 72 10 [1,3,0,9,5,2,0,8,6,0] [] [] t79909 = true := by
  decide +kernel
def t79908 : CertTree := (.dual 10003 [(667,p 0xa94a48a520a92730939478c41862083102),(666,p 0x54a52488e73073942908)] [])
theorem t79908_ok : checkTreeNode 11 72 10 [1,3,9,0,5,2,0,8,6,0] [] [] t79908 = true := by
  decide +kernel
def t79907 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t79907_ok : checkTreeNode 11 72 10 [1,3,0,0,5,2,0,8,6,0] [9] [] t79907 = true := by
  decide +kernel
def t79906 : CertTree := (.branch false t118462 [(2,t118463),(3,t118464),(6,t118465)])
theorem t79906_ok : checkTreeNode 11 72 10 [1,3,0,0,5,2,0,6,9,8] [] [] t79906 = true := by
  dsimp only [t79906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118462_ok,t118463_ok,t118464_ok,t118465_ok]
  decide +kernel
def t79905 : CertTree := (.dual 9998 [(333,p 0x54a4a0524e29261492913c618830c2),(1667,p 0xa94940d1c318818c2)] [])
theorem t79905_ok : checkTreeNode 11 72 10 [1,3,0,0,5,2,9,6,0,8] [] [] t79905 = true := by
  decide +kernel
def t79904 : CertTree := (.dual 12 [(1,p 0x54a4a0a92730939441c834618830c2)] [])
theorem t79904_ok : checkTreeNode 11 72 10 [1,3,0,9,5,2,0,6,0,8] [] [] t79904 = true := by
  decide +kernel
def t79903 : CertTree := (.dual 10002 [(682,p 0x54a4a0a94730939488c41862083102),(227,p 0x5494a089073073942908)] [])
theorem t79903_ok : checkTreeNode 11 72 10 [1,3,9,0,5,2,0,6,0,8] [] [] t79903 = true := by
  decide +kernel
def t79902 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t79902_ok : checkTreeNode 11 72 10 [1,3,0,0,5,2,0,6,0,8] [9] [] t79902 = true := by
  decide +kernel
def t46367 : CertTree := (.branch false t79937 [(2,t79938),(3,t79939),(6,t79940),(7,t79941)])
theorem t46367_ok : checkTreeNode 11 72 9 [1,3,0,0,5,2,0,0,8,6] [] [] t46367 = true := by
  dsimp only [t46367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79937_ok,t79938_ok,t79939_ok,t79940_ok,t79941_ok]
  decide +kernel
def t46366 : CertTree := (.branch false t79932 [(2,t79933),(3,t79934),(6,t79935),(8,t79936)])
theorem t46366_ok : checkTreeNode 11 72 9 [1,3,0,0,5,2,0,8,0,6] [] [] t46366 = true := by
  dsimp only [t46366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79932_ok,t79933_ok,t79934_ok,t79935_ok,t79936_ok]
  decide +kernel
def t46365 : CertTree := (.branch false t79927 [(2,t79928),(3,t79929),(7,t79930),(8,t79931)])
theorem t46365_ok : checkTreeNode 11 72 9 [1,3,0,0,5,2,8,0,0,6] [] [] t46365 = true := by
  dsimp only [t46365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79927_ok,t79928_ok,t79929_ok,t79930_ok,t79931_ok]
  decide +kernel
def t46364 : CertTree := (.branch false t79922 [(2,t79923),(6,t79924),(7,t79925),(8,t79926)])
theorem t46364_ok : checkTreeNode 11 72 9 [1,3,0,8,5,2,0,0,0,6] [] [] t46364 = true := by
  dsimp only [t46364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79922_ok,t79923_ok,t79924_ok,t79925_ok,t79926_ok]
  decide +kernel
def t46363 : CertTree := (.branch false t79917 [(3,t79918),(6,t79919),(7,t79920),(8,t79921)])
theorem t46363_ok : checkTreeNode 11 72 9 [1,3,8,0,5,2,0,0,0,6] [] [] t46363 = true := by
  dsimp only [t46363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79917_ok,t79918_ok,t79919_ok,t79920_ok,t79921_ok]
  decide +kernel
def t46362 : CertTree := (.dual 30 [(1,p 0x1555528e610728f34518828c2),(2,p 0x1555520e60e728d2c418820c2),(2,p 0xaaa78e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t46362_ok : checkTreeNode 11 72 9 [1,3,0,0,5,2,0,0,0,6] [8] [] t46362 = true := by
  decide +kernel
def t46361 : CertTree := (.branch false t79912 [(2,t79913),(3,t79914),(6,t79915),(7,t79916)])
theorem t46361_ok : checkTreeNode 11 72 9 [1,3,0,0,5,2,0,0,6,8] [] [] t46361 = true := by
  dsimp only [t46361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79912_ok,t79913_ok,t79914_ok,t79915_ok,t79916_ok]
  decide +kernel
def t46360 : CertTree := (.branch false t79907 [(2,t79908),(3,t79909),(6,t79910),(9,t79911)])
theorem t46360_ok : checkTreeNode 11 72 9 [1,3,0,0,5,2,0,8,6,0] [] [] t46360 = true := by
  dsimp only [t46360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79907_ok,t79908_ok,t79909_ok,t79910_ok,t79911_ok]
  decide +kernel
def t46359 : CertTree := (.dual 10003 [(667,p 0x1529492a520e290612828f34618830c2),(666,p 0x54a524990838b1c318818c2)] [])
theorem t46359_ok : checkTreeNode 11 72 9 [1,3,0,0,5,2,8,0,6,0] [] [] t46359 = true := by
  decide +kernel
def t46358 : CertTree := (.dual 12 [(1,p 0x1529492aa92730939441c834618830c2)] [])
theorem t46358_ok : checkTreeNode 11 72 9 [1,3,0,8,5,2,0,0,6,0] [] [] t46358 = true := by
  decide +kernel
def t46357 : CertTree := (.dual 9998 [(769,p 0x1529492aa92730939478c41862083102),(1539,p 0x294a2239ce)] [])
theorem t46357_ok : checkTreeNode 11 72 9 [1,3,8,0,5,2,0,0,6,0] [] [] t46357 = true := by
  decide +kernel
def t46356 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f34518828c2),(2,p 0x2a529255520e60e728d2c418820c2),(2,p 0x1529492a78e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t46356_ok : checkTreeNode 11 72 9 [1,3,0,0,5,2,0,0,6,0] [8] [] t46356 = true := by
  decide +kernel
def t46355 : CertTree := (.branch false t79902 [(2,t79903),(3,t79904),(6,t79905),(8,t79906)])
theorem t46355_ok : checkTreeNode 11 72 9 [1,3,0,0,5,2,0,6,0,8] [] [] t46355 = true := by
  dsimp only [t46355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79902_ok,t79903_ok,t79904_ok,t79905_ok,t79906_ok]
  decide +kernel
def t46354 : CertTree := (.dual 13 [(1,p 0x15294914a41528e614728f34618830c2)] [])
theorem t46354_ok : checkTreeNode 11 72 9 [1,3,0,0,5,2,0,6,8,0] [] [] t46354 = true := by
  decide +kernel
def t46353 : CertTree := (.dual 30 [(1,p 0xaaa5250292714930f34518828c2),(2,p 0x555292814938d2c418820c2),(2,p 0x2aa94940b1c318818c2),(1,p 0x54a4a42108),(9,p 0x5294)] [])
theorem t46353_ok : checkTreeNode 11 72 9 [1,3,0,0,5,2,8,6,0,0] [] [] t46353 = true := by
  decide +kernel
def t46352 : CertTree := (.dual 42 [(1,p 0x1554a4a0a94730839439c834618830c2),(2,p 0x1554a4a0a94730839439c834518828c2),(1,p 0x1554a4a0992730839439c834518828c2)] [])
theorem t46352_ok : checkTreeNode 11 72 9 [1,3,0,8,5,2,0,6,0,0] [] [] t46352 = true := by
  decide +kernel
def t46351 : CertTree := (.dual 9998 [(769,p 0x1554a4a0a92730939478c41862083102),(1539,p 0x5494a439ce)] [])
theorem t46351_ok : checkTreeNode 11 72 9 [1,3,8,0,5,2,0,6,0,0] [] [] t46351 = true := by
  decide +kernel
def t46350 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f34518828c2),(2,p 0x2aa94941520e60e728d2c418820c2),(2,p 0x1554a4a078e730b1c318818c2),(1,p 0xa94948739c2108),(9,p 0x5294)] [])
theorem t46350_ok : checkTreeNode 11 72 9 [1,3,0,0,5,2,0,6,0,0] [8] [] t46350 = true := by
  decide +kernel
def t23043 : CertTree := (.branch false t46362 [(2,t46363),(3,t46364),(6,t46365),(7,t46366),(8,t46367)])
theorem t23043_ok : checkTreeNode 11 72 8 [1,3,0,0,5,2,0,0,0,6] [] [] t23043 = true := by
  dsimp only [t23043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46362_ok,t46363_ok,t46364_ok,t46365_ok,t46366_ok,t46367_ok]
  decide +kernel
def t23042 : CertTree := (.branch false t46356 [(2,t46357),(3,t46358),(6,t46359),(7,t46360),(9,t46361)])
theorem t23042_ok : checkTreeNode 11 72 8 [1,3,0,0,5,2,0,0,6,0] [] [] t23042 = true := by
  dsimp only [t23042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46356_ok,t46357_ok,t46358_ok,t46359_ok,t46360_ok,t46361_ok]
  decide +kernel
def t23041 : CertTree := (.branch false t46350 [(2,t46351),(3,t46352),(6,t46353),(8,t46354),(9,t46355)])
theorem t23041_ok : checkTreeNode 11 72 8 [1,3,0,0,5,2,0,6,0,0] [] [] t23041 = true := by
  dsimp only [t23041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46350_ok,t46351_ok,t46352_ok,t46353_ok,t46354_ok,t46355_ok]
  decide +kernel
def t8911 : CertTree := (.advance 4 6 t23043)
theorem t8911_ok : checkTreeNode 11 72 7 [1,3,0,0,5,2,0,0,0,6] [] [] t8911 = true := by
  dsimp only [t8911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23043_ok]
  decide +kernel
def t8910 : CertTree := (.advance 4 6 t23042)
theorem t8910_ok : checkTreeNode 11 72 7 [1,3,0,0,5,2,0,0,6,0] [] [] t8910 = true := by
  dsimp only [t8910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23042_ok]
  decide +kernel
def t8909 : CertTree := (.advance 4 6 t23041)
theorem t8909_ok : checkTreeNode 11 72 7 [1,3,0,0,5,2,0,6,0,0] [] [] t8909 = true := by
  dsimp only [t8909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23041_ok]
  decide +kernel
def t8908 : CertTree := (.dual 9998 [(526,p 0x2aaaa520e29061482913c618830c2),(1053,p 0xaaa990838b1c318818c2),(1579,p 0x2a4a52)] [])
theorem t8908_ok : checkTreeNode 11 72 7 [1,3,0,0,5,2,6,0,0,0] [] [] t8908 = true := by
  decide +kernel
def t8907 : CertTree := (.dual 9998 [(833,p 0x2aaaaa92730839441c834618830c2),(834,p 0x2a9a239ce),(833,p 0xaa64210),(2500,p 0x2a4a52)] [])
theorem t8907_ok : checkTreeNode 11 72 7 [1,3,0,6,5,2,0,0,0,0] [] [] t8907 = true := by
  decide +kernel
def t8906 : CertTree := (.dual 10004 [(667,p 0x2aaaa992730839478c41862083102),(1333,p 0x155533c73982108),(2000,p 0xaa64210),(3333,p 0x5294)] [])
theorem t8906_ok : checkTreeNode 11 72 7 [1,3,6,0,5,2,0,0,0,0] [] [] t8906 = true := by
  decide +kernel
def t8905 : CertTree := (.dual 30 [(1,p 0x55555528e610728f34518828c2),(2,p 0x55555520e60e728d2c418820c2),(2,p 0x2aaaa78e730b1c318818c2),(1,p 0xa94948739c2108),(9,p 0x5294)] [])
theorem t8905_ok : checkTreeNode 11 72 7 [1,3,0,0,5,2,0,0,0,0] [6] [] t8905 = true := by
  decide +kernel
def t2687 : CertTree := (.branch false t8905 [(2,t8906),(3,t8907),(6,t8908),(7,t8909),(8,t8910),(9,t8911)])
theorem t2687_ok : checkTreeNode 11 72 6 [1,3,0,0,5,2,0,0,0,0] [] [] t2687 = true := by
  dsimp only [t2687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8905_ok,t8906_ok,t8907_ok,t8908_ok,t8909_ok,t8910_ok,t8911_ok]
  decide +kernel
end Pure11L72
