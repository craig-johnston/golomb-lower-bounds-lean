import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207331 : CertTree := (.conflictDup 4 7 7 9)
theorem t207331_ok : checkTreeNode 12 85 15 [3,1,0,10,8,5,7,14,6,9,2] [] [] t207331 = true := by
  decide +kernel
def t207330 : CertTree := (.conflictDup 1 3 8 10)
theorem t207330_ok : checkTreeNode 12 85 15 [3,1,14,10,8,5,7,0,6,9,2] [] [] t207330 = true := by
  decide +kernel
def t207329 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207329_ok : checkTreeNode 12 85 15 [3,1,0,10,8,5,7,0,6,9,2] [14] [] t207329 = true := by
  decide +kernel
def t199865 : CertTree := (.branch false t207329 [(2,t207330),(7,t207331)])
theorem t199865_ok : checkTreeNode 12 85 14 [3,1,0,10,8,5,7,0,6,9,2] [] [] t199865 = true := by
  dsimp only [t199865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207329_ok,t207330_ok,t207331_ok]
  decide +kernel
def t182685 : CertTree := (.advance 4 6 t199865)
theorem t182685_ok : checkTreeNode 12 85 13 [3,1,0,10,8,5,7,0,6,9,2] [] [] t182685 = true := by
  dsimp only [t182685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199865_ok]
  decide +kernel
def t152440 : CertTree := (.dual 3 [(1,p 0x1a29481c318818c2)] [])
theorem t152440_ok : checkTreeNode 12 85 12 [3,1,0,10,0,5,11,8,6,7,2] [] [] t152440 = true := by
  decide +kernel
def t152439 : CertTree := (.conflictDup 3 5 7 10)
theorem t152439_ok : checkTreeNode 12 85 12 [3,1,0,10,11,5,0,8,6,7,2] [] [] t152439 = true := by
  decide +kernel
def t152438 : CertTree := (.conflictDup 0 3 8 11)
theorem t152438_ok : checkTreeNode 12 85 12 [3,1,11,10,0,5,0,8,6,7,2] [] [] t152438 = true := by
  decide +kernel
def t152437 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t152437_ok : checkTreeNode 12 85 12 [3,1,0,10,0,5,0,8,6,7,2] [11] [] t152437 = true := by
  decide +kernel
def t152436 : CertTree := (.conflictDup 5 7 7 9)
theorem t152436_ok : checkTreeNode 12 85 12 [3,1,0,8,0,5,11,10,6,7,2] [] [] t152436 = true := by
  decide +kernel
def t152435 : CertTree := (.conflictDup 4 6 7 9)
theorem t152435_ok : checkTreeNode 12 85 12 [3,1,0,8,11,5,0,10,6,7,2] [] [] t152435 = true := by
  decide +kernel
def t152434 : CertTree := (.conflictDup 0 3 8 11)
theorem t152434_ok : checkTreeNode 12 85 12 [3,1,11,8,0,5,0,10,6,7,2] [] [] t152434 = true := by
  decide +kernel
def t152433 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t152433_ok : checkTreeNode 12 85 12 [3,1,0,8,0,5,0,10,6,7,2] [11] [] t152433 = true := by
  decide +kernel
def t152432 : CertTree := (.conflictDup 5 7 8 11)
theorem t152432_ok : checkTreeNode 12 85 12 [3,1,0,9,0,5,11,7,6,8,2] [] [] t152432 = true := by
  decide +kernel
def t152431 : CertTree := (.conflictDup 4 6 8 11)
theorem t152431_ok : checkTreeNode 12 85 12 [3,1,0,9,11,5,0,7,6,8,2] [] [] t152431 = true := by
  decide +kernel
def t152430 : CertTree := (.conflictDup 1 4 7 10)
theorem t152430_ok : checkTreeNode 12 85 12 [3,1,11,9,0,5,0,7,6,8,2] [] [] t152430 = true := by
  decide +kernel
def t152429 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t152429_ok : checkTreeNode 12 85 12 [3,1,0,9,0,5,0,7,6,8,2] [11] [] t152429 = true := by
  decide +kernel
def t152428 : CertTree := (.conflictDup 6 8 8 11)
theorem t152428_ok : checkTreeNode 12 85 12 [3,1,0,8,9,5,11,7,6,10,2] [] [] t152428 = true := by
  decide +kernel
def t152427 : CertTree := (.conflictDup 1 3 9 11)
theorem t152427_ok : checkTreeNode 12 85 12 [3,1,11,8,9,5,0,7,6,10,2] [] [] t152427 = true := by
  decide +kernel
def t152426 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t152426_ok : checkTreeNode 12 85 12 [3,1,0,8,9,5,0,7,6,10,2] [11] [] t152426 = true := by
  decide +kernel
def t152425 : CertTree := (.conflictDup 7 9 9 11)
theorem t152425_ok : checkTreeNode 12 85 12 [3,1,8,0,10,5,0,7,6,11,2] [] [] t152425 = true := by
  decide +kernel
def t152424 : CertTree := (.dual 20 [(1,p 0xb96a48b52078c41862083102),(7,p 0xb5282108)] [])
theorem t152424_ok : checkTreeNode 12 85 12 [3,1,8,0,10,5,11,7,6,0,2] [] [] t152424 = true := by
  decide +kernel
def t152423 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t152423_ok : checkTreeNode 12 85 12 [3,1,8,11,10,5,0,7,6,0,2] [] [] t152423 = true := by
  decide +kernel
def t152422 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t152422_ok : checkTreeNode 12 85 12 [3,1,8,0,10,5,0,7,6,0,2] [11] [] t152422 = true := by
  decide +kernel
def t152421 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t152421_ok : checkTreeNode 12 85 12 [3,1,0,9,0,5,7,11,6,8,2] [] [] t152421 = true := by
  decide +kernel
def t152420 : CertTree := (.conflictDup 4 6 8 11)
theorem t152420_ok : checkTreeNode 12 85 12 [3,1,0,9,11,5,7,0,6,8,2] [] [] t152420 = true := by
  decide +kernel
def t152419 : CertTree := (.conflictDup 1 3 5 7)
theorem t152419_ok : checkTreeNode 12 85 12 [3,1,11,9,0,5,7,0,6,8,2] [] [] t152419 = true := by
  decide +kernel
def t152418 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t152418_ok : checkTreeNode 12 85 12 [3,1,0,9,0,5,7,0,6,8,2] [11] [] t152418 = true := by
  decide +kernel
def t152417 : CertTree := (.advance 5 7 t182685)
theorem t152417_ok : checkTreeNode 12 85 12 [3,1,0,10,8,5,7,0,6,9,2] [] [] t152417 = true := by
  dsimp only [t152417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182685_ok]
  decide +kernel
def t152416 : CertTree := (.conflictDup 5 7 8 11)
theorem t152416_ok : checkTreeNode 12 85 12 [3,1,0,0,7,5,11,9,6,8,2] [] [] t152416 = true := by
  decide +kernel
def t152415 : CertTree := (.conflictDup 3 6 7 10)
theorem t152415_ok : checkTreeNode 12 85 12 [3,1,0,11,7,5,0,9,6,8,2] [] [] t152415 = true := by
  decide +kernel
def t152414 : CertTree := (.conflictDup 0 3 7 9)
theorem t152414_ok : checkTreeNode 12 85 12 [3,1,11,0,7,5,0,9,6,8,2] [] [] t152414 = true := by
  decide +kernel
def t152413 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t152413_ok : checkTreeNode 12 85 12 [3,1,0,0,7,5,0,9,6,8,2] [11] [] t152413 = true := by
  decide +kernel
def t152412 : CertTree := (.conflictDup 0 3 9 11)
theorem t152412_ok : checkTreeNode 12 85 12 [3,1,9,0,7,5,0,8,6,11,2] [] [] t152412 = true := by
  decide +kernel
def t152411 : CertTree := (.dual 20 [(1,p 0xb96a48b52078c41862083102),(7,p 0xb5282108)] [])
theorem t152411_ok : checkTreeNode 12 85 12 [3,1,9,0,7,5,11,8,6,0,2] [] [] t152411 = true := by
  decide +kernel
def t152410 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t152410_ok : checkTreeNode 12 85 12 [3,1,9,11,7,5,0,8,6,0,2] [] [] t152410 = true := by
  decide +kernel
def t152409 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t152409_ok : checkTreeNode 12 85 12 [3,1,9,0,7,5,0,8,6,0,2] [11] [] t152409 = true := by
  decide +kernel
def t152408 : CertTree := (.conflictDup 5 7 8 11)
theorem t152408_ok : checkTreeNode 12 85 12 [3,1,0,7,0,5,11,9,6,8,2] [] [] t152408 = true := by
  decide +kernel
def t152407 : CertTree := (.conflictDup 4 6 8 11)
theorem t152407_ok : checkTreeNode 12 85 12 [3,1,0,7,11,5,0,9,6,8,2] [] [] t152407 = true := by
  decide +kernel
def t152406 : CertTree := (.conflictDup 0 3 7 9)
theorem t152406_ok : checkTreeNode 12 85 12 [3,1,11,7,0,5,0,9,6,8,2] [] [] t152406 = true := by
  decide +kernel
def t152405 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t152405_ok : checkTreeNode 12 85 12 [3,1,0,7,0,5,0,9,6,8,2] [11] [] t152405 = true := by
  decide +kernel
def t152404 : CertTree := (.conflictDup 3 7 7 11)
theorem t152404_ok : checkTreeNode 12 85 12 [3,1,0,7,8,5,9,11,6,10,2] [] [] t152404 = true := by
  decide +kernel
def t152403 : CertTree := (.conflictDup 1 3 9 11)
theorem t152403_ok : checkTreeNode 12 85 12 [3,1,11,7,8,5,9,0,6,10,2] [] [] t152403 = true := by
  decide +kernel
def t152402 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t152402_ok : checkTreeNode 12 85 12 [3,1,0,7,8,5,9,0,6,10,2] [11] [] t152402 = true := by
  decide +kernel
def t112840 : CertTree := (.conflictDup 5 7 8 11)
theorem t112840_ok : checkTreeNode 12 85 11 [3,1,0,0,0,5,10,8,6,7,2] [] [] t112840 = true := by
  decide +kernel
def t112839 : CertTree := (.conflictDup 4 6 8 11)
theorem t112839_ok : checkTreeNode 12 85 11 [3,1,0,0,10,5,0,8,6,7,2] [] [] t112839 = true := by
  decide +kernel
def t112838 : CertTree := (.branch false t152437 [(2,t152438),(4,t152439),(6,t152440)])
theorem t112838_ok : checkTreeNode 12 85 11 [3,1,0,10,0,5,0,8,6,7,2] [] [] t112838 = true := by
  dsimp only [t112838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152437_ok,t152438_ok,t152439_ok,t152440_ok]
  decide +kernel
def t112837 : CertTree := (.conflictDup 0 3 7 9)
theorem t112837_ok : checkTreeNode 12 85 11 [3,1,10,0,0,5,0,8,6,7,2] [] [] t112837 = true := by
  decide +kernel
def t112836 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t112836_ok : checkTreeNode 12 85 11 [3,1,0,0,0,5,0,8,6,7,2] [10] [] t112836 = true := by
  decide +kernel
def t112835 : CertTree := (.branch false t152433 [(2,t152434),(4,t152435),(6,t152436)])
theorem t112835_ok : checkTreeNode 12 85 11 [3,1,0,8,0,5,0,10,6,7,2] [] [] t112835 = true := by
  dsimp only [t112835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152433_ok,t152434_ok,t152435_ok,t152436_ok]
  decide +kernel
def t112834 : CertTree := (.conflictDup 5 7 8 11)
theorem t112834_ok : checkTreeNode 12 85 11 [3,1,0,8,0,5,10,0,6,7,2] [] [] t112834 = true := by
  decide +kernel
def t112833 : CertTree := (.conflictDup 4 6 8 11)
theorem t112833_ok : checkTreeNode 12 85 11 [3,1,0,8,10,5,0,0,6,7,2] [] [] t112833 = true := by
  decide +kernel
def t112832 : CertTree := (.dual 2 [(1,p 0x133c7398314a)] [])
theorem t112832_ok : checkTreeNode 12 85 11 [3,1,10,8,0,5,0,0,6,7,2] [] [] t112832 = true := by
  decide +kernel
def t112831 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t112831_ok : checkTreeNode 12 85 11 [3,1,0,8,0,5,0,0,6,7,2] [10] [] t112831 = true := by
  decide +kernel
def t112830 : CertTree := (.branch false t152429 [(2,t152430),(4,t152431),(6,t152432)])
theorem t112830_ok : checkTreeNode 12 85 11 [3,1,0,9,0,5,0,7,6,8,2] [] [] t112830 = true := by
  dsimp only [t112830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152429_ok,t152430_ok,t152431_ok,t152432_ok]
  decide +kernel
def t112829 : CertTree := (.conflictDup 6 8 8 11)
theorem t112829_ok : checkTreeNode 12 85 11 [3,1,0,8,0,5,10,7,6,9,2] [] [] t112829 = true := by
  decide +kernel
def t112828 : CertTree := (.conflictDup 4 6 8 10)
theorem t112828_ok : checkTreeNode 12 85 11 [3,1,0,8,10,5,0,7,6,9,2] [] [] t112828 = true := by
  decide +kernel
def t112827 : CertTree := (.conflictDup 1 3 9 11)
theorem t112827_ok : checkTreeNode 12 85 11 [3,1,10,8,0,5,0,7,6,9,2] [] [] t112827 = true := by
  decide +kernel
def t112826 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t112826_ok : checkTreeNode 12 85 11 [3,1,0,8,0,5,0,7,6,9,2] [10] [] t112826 = true := by
  decide +kernel
def t112825 : CertTree := (.branch false t152426 [(2,t152427),(6,t152428)])
theorem t112825_ok : checkTreeNode 12 85 11 [3,1,0,8,9,5,0,7,6,10,2] [] [] t112825 = true := by
  dsimp only [t112825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152426_ok,t152427_ok,t152428_ok]
  decide +kernel
def t112824 : CertTree := (.conflictDup 3 5 6 8)
theorem t112824_ok : checkTreeNode 12 85 11 [3,1,0,8,9,5,10,7,6,0,2] [] [] t112824 = true := by
  decide +kernel
def t112823 : CertTree := (.conflictDup 0 3 4 6)
theorem t112823_ok : checkTreeNode 12 85 11 [3,1,10,8,9,5,0,7,6,0,2] [] [] t112823 = true := by
  decide +kernel
def t112822 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t112822_ok : checkTreeNode 12 85 11 [3,1,0,8,9,5,0,7,6,0,2] [10] [] t112822 = true := by
  decide +kernel
def t112821 : CertTree := (.conflictDup 0 3 9 11)
theorem t112821_ok : checkTreeNode 12 85 11 [3,1,8,0,0,5,0,7,6,10,2] [] [] t112821 = true := by
  decide +kernel
def t112820 : CertTree := (.dual 10000 [(64,p 0x2e5a922d481e68c41852082902),(1019,p 0x2e5a922d481e68a41842082102),(63,p 0x172d491e68a41842082102),(128,p 0x172d491e58841842082102),(382,p 0x172d491a2908),(382,p 0x2d4a1a2108),(64,p 0xa528314a),(382,p 0xa528294a)] [])
theorem t112820_ok : checkTreeNode 12 85 11 [3,1,8,0,0,5,10,7,6,0,2] [] [] t112820 = true := by
  decide +kernel
def t112819 : CertTree := (.branch false t152422 [(3,t152423),(6,t152424),(9,t152425)])
theorem t112819_ok : checkTreeNode 12 85 11 [3,1,8,0,10,5,0,7,6,0,2] [] [] t112819 = true := by
  dsimp only [t112819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152422_ok,t152423_ok,t152424_ok,t152425_ok]
  decide +kernel
def t112818 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3c62902946)] [])
theorem t112818_ok : checkTreeNode 12 85 11 [3,1,8,10,0,5,0,7,6,0,2] [] [] t112818 = true := by
  decide +kernel
def t112817 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t112817_ok : checkTreeNode 12 85 11 [3,1,8,0,0,5,0,7,6,0,2] [10] [] t112817 = true := by
  decide +kernel
def t112816 : CertTree := (.branch false t152418 [(2,t152419),(4,t152420),(7,t152421)])
theorem t112816_ok : checkTreeNode 12 85 11 [3,1,0,9,0,5,7,0,6,8,2] [] [] t112816 = true := by
  dsimp only [t112816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152418_ok,t152419_ok,t152420_ok,t152421_ok]
  decide +kernel
def t112815 : CertTree := (.conflictDup 6 8 8 11)
theorem t112815_ok : checkTreeNode 12 85 11 [3,1,0,0,8,5,7,10,6,9,2] [] [] t112815 = true := by
  decide +kernel
def t112814 : CertTree := (.advance 9 11 t152417)
theorem t112814_ok : checkTreeNode 12 85 11 [3,1,0,10,8,5,7,0,6,9,2] [] [] t112814 = true := by
  dsimp only [t112814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152417_ok]
  decide +kernel
def t112813 : CertTree := (.conflictDup 1 3 9 11)
theorem t112813_ok : checkTreeNode 12 85 11 [3,1,10,0,8,5,7,0,6,9,2] [] [] t112813 = true := by
  decide +kernel
def t112812 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t112812_ok : checkTreeNode 12 85 11 [3,1,0,0,8,5,7,0,6,9,2] [10] [] t112812 = true := by
  decide +kernel
def t112811 : CertTree := (.conflictDup 5 7 9 11)
theorem t112811_ok : checkTreeNode 12 85 11 [3,1,0,9,8,5,7,0,6,10,2] [] [] t112811 = true := by
  decide +kernel
def t112810 : CertTree := (.conflictDup 3 5 6 8)
theorem t112810_ok : checkTreeNode 12 85 11 [3,1,0,9,8,5,7,10,6,0,2] [] [] t112810 = true := by
  decide +kernel
def t112809 : CertTree := (.conflictDup 1 4 4 7)
theorem t112809_ok : checkTreeNode 12 85 11 [3,1,10,9,8,5,7,0,6,0,2] [] [] t112809 = true := by
  decide +kernel
def t112808 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t112808_ok : checkTreeNode 12 85 11 [3,1,0,9,8,5,7,0,6,0,2] [10] [] t112808 = true := by
  decide +kernel
def t112807 : CertTree := (.conflictDup 6 8 8 11)
theorem t112807_ok : checkTreeNode 12 85 11 [3,1,0,8,0,5,7,10,6,9,2] [] [] t112807 = true := by
  decide +kernel
def t112806 : CertTree := (.conflictDup 4 6 8 10)
theorem t112806_ok : checkTreeNode 12 85 11 [3,1,0,8,10,5,7,0,6,9,2] [] [] t112806 = true := by
  decide +kernel
def t112805 : CertTree := (.conflictDup 1 3 9 11)
theorem t112805_ok : checkTreeNode 12 85 11 [3,1,10,8,0,5,7,0,6,9,2] [] [] t112805 = true := by
  decide +kernel
def t112804 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t112804_ok : checkTreeNode 12 85 11 [3,1,0,8,0,5,7,0,6,9,2] [10] [] t112804 = true := by
  decide +kernel
def t112803 : CertTree := (.conflictDup 5 7 9 11)
theorem t112803_ok : checkTreeNode 12 85 11 [3,1,0,8,9,5,7,0,6,10,2] [] [] t112803 = true := by
  decide +kernel
def t112802 : CertTree := (.conflictDup 3 5 6 8)
theorem t112802_ok : checkTreeNode 12 85 11 [3,1,0,8,9,5,7,10,6,0,2] [] [] t112802 = true := by
  decide +kernel
def t112801 : CertTree := (.conflictDup 0 3 4 6)
theorem t112801_ok : checkTreeNode 12 85 11 [3,1,10,8,9,5,7,0,6,0,2] [] [] t112801 = true := by
  decide +kernel
def t112800 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t112800_ok : checkTreeNode 12 85 11 [3,1,0,8,9,5,7,0,6,0,2] [10] [] t112800 = true := by
  decide +kernel
def t112799 : CertTree := (.branch false t152413 [(2,t152414),(3,t152415),(6,t152416)])
theorem t112799_ok : checkTreeNode 12 85 11 [3,1,0,0,7,5,0,9,6,8,2] [] [] t112799 = true := by
  dsimp only [t112799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152413_ok,t152414_ok,t152415_ok,t152416_ok]
  decide +kernel
def t112798 : CertTree := (.conflictDup 5 7 8 10)
theorem t112798_ok : checkTreeNode 12 85 11 [3,1,0,0,7,5,10,8,6,9,2] [] [] t112798 = true := by
  decide +kernel
def t112797 : CertTree := (.conflictDup 3 5 8 11)
theorem t112797_ok : checkTreeNode 12 85 11 [3,1,0,10,7,5,0,8,6,9,2] [] [] t112797 = true := by
  decide +kernel
def t112796 : CertTree := (.conflictDup 1 3 9 11)
theorem t112796_ok : checkTreeNode 12 85 11 [3,1,10,0,7,5,0,8,6,9,2] [] [] t112796 = true := by
  decide +kernel
def t112795 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t112795_ok : checkTreeNode 12 85 11 [3,1,0,0,7,5,0,8,6,9,2] [10] [] t112795 = true := by
  decide +kernel
def t112794 : CertTree := (.conflictDup 4 6 9 11)
theorem t112794_ok : checkTreeNode 12 85 11 [3,1,0,9,7,5,0,8,6,10,2] [] [] t112794 = true := by
  decide +kernel
def t112793 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t112793_ok : checkTreeNode 12 85 11 [3,1,0,9,7,5,10,8,6,0,2] [] [] t112793 = true := by
  decide +kernel
def t112792 : CertTree := (.conflictDup 0 3 7 9)
theorem t112792_ok : checkTreeNode 12 85 11 [3,1,10,9,7,5,0,8,6,0,2] [] [] t112792 = true := by
  decide +kernel
def t112791 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t112791_ok : checkTreeNode 12 85 11 [3,1,0,9,7,5,0,8,6,0,2] [10] [] t112791 = true := by
  decide +kernel
def t112790 : CertTree := (.branch false t152409 [(3,t152410),(6,t152411),(9,t152412)])
theorem t112790_ok : checkTreeNode 12 85 11 [3,1,9,0,7,5,0,8,6,0,2] [] [] t112790 = true := by
  dsimp only [t112790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152409_ok,t152410_ok,t152411_ok,t152412_ok]
  decide +kernel
def t112789 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t112789_ok : checkTreeNode 12 85 11 [3,1,0,0,7,5,8,10,6,9,2] [] [] t112789 = true := by
  decide +kernel
def t112788 : CertTree := (.conflictDup 3 5 8 11)
theorem t112788_ok : checkTreeNode 12 85 11 [3,1,0,10,7,5,8,0,6,9,2] [] [] t112788 = true := by
  decide +kernel
def t112787 : CertTree := (.conflictDup 1 3 9 11)
theorem t112787_ok : checkTreeNode 12 85 11 [3,1,10,0,7,5,8,0,6,9,2] [] [] t112787 = true := by
  decide +kernel
def t112786 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t112786_ok : checkTreeNode 12 85 11 [3,1,0,0,7,5,8,0,6,9,2] [10] [] t112786 = true := by
  decide +kernel
def t112785 : CertTree := (.conflictDup 4 6 9 11)
theorem t112785_ok : checkTreeNode 12 85 11 [3,1,0,9,7,5,8,0,6,10,2] [] [] t112785 = true := by
  decide +kernel
def t112784 : CertTree := (.conflictDup 3 5 7 9)
theorem t112784_ok : checkTreeNode 12 85 11 [3,1,0,9,7,5,8,10,6,0,2] [] [] t112784 = true := by
  decide +kernel
def t112783 : CertTree := (.conflictDup 1 4 4 7)
theorem t112783_ok : checkTreeNode 12 85 11 [3,1,10,9,7,5,8,0,6,0,2] [] [] t112783 = true := by
  decide +kernel
def t112782 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t112782_ok : checkTreeNode 12 85 11 [3,1,0,9,7,5,8,0,6,0,2] [10] [] t112782 = true := by
  decide +kernel
def t112781 : CertTree := (.conflictDup 4 6 9 11)
theorem t112781_ok : checkTreeNode 12 85 11 [3,1,0,8,7,5,9,0,6,10,2] [] [] t112781 = true := by
  decide +kernel
def t112780 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t112780_ok : checkTreeNode 12 85 11 [3,1,0,8,7,5,9,10,6,0,2] [] [] t112780 = true := by
  decide +kernel
def t112779 : CertTree := (.conflictDup 0 3 5 7)
theorem t112779_ok : checkTreeNode 12 85 11 [3,1,10,8,7,5,9,0,6,0,2] [] [] t112779 = true := by
  decide +kernel
def t112778 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t112778_ok : checkTreeNode 12 85 11 [3,1,0,8,7,5,9,0,6,0,2] [10] [] t112778 = true := by
  decide +kernel
def t112777 : CertTree := (.branch false t152405 [(2,t152406),(4,t152407),(6,t152408)])
theorem t112777_ok : checkTreeNode 12 85 11 [3,1,0,7,0,5,0,9,6,8,2] [] [] t112777 = true := by
  dsimp only [t112777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152405_ok,t152406_ok,t152407_ok,t152408_ok]
  decide +kernel
def t112776 : CertTree := (.conflictDup 5 7 8 10)
theorem t112776_ok : checkTreeNode 12 85 11 [3,1,0,7,0,5,10,8,6,9,2] [] [] t112776 = true := by
  decide +kernel
def t112775 : CertTree := (.conflictDup 3 5 8 11)
theorem t112775_ok : checkTreeNode 12 85 11 [3,1,0,7,10,5,0,8,6,9,2] [] [] t112775 = true := by
  decide +kernel
def t112774 : CertTree := (.conflictDup 1 3 9 11)
theorem t112774_ok : checkTreeNode 12 85 11 [3,1,10,7,0,5,0,8,6,9,2] [] [] t112774 = true := by
  decide +kernel
def t112773 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t112773_ok : checkTreeNode 12 85 11 [3,1,0,7,0,5,0,8,6,9,2] [10] [] t112773 = true := by
  decide +kernel
def t112772 : CertTree := (.dual 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] [])
theorem t112772_ok : checkTreeNode 12 85 11 [3,1,0,7,0,5,8,10,6,9,2] [] [] t112772 = true := by
  decide +kernel
def t112771 : CertTree := (.conflictDup 3 5 8 11)
theorem t112771_ok : checkTreeNode 12 85 11 [3,1,0,7,10,5,8,0,6,9,2] [] [] t112771 = true := by
  decide +kernel
def t112770 : CertTree := (.conflictDup 1 3 9 11)
theorem t112770_ok : checkTreeNode 12 85 11 [3,1,10,7,0,5,8,0,6,9,2] [] [] t112770 = true := by
  decide +kernel
def t112769 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t112769_ok : checkTreeNode 12 85 11 [3,1,0,7,0,5,8,0,6,9,2] [10] [] t112769 = true := by
  decide +kernel
def t112768 : CertTree := (.conflictDup 3 5 8 10)
theorem t112768_ok : checkTreeNode 12 85 11 [3,1,0,7,9,5,8,0,6,10,2] [] [] t112768 = true := by
  decide +kernel
def t112767 : CertTree := (.conflictDup 3 5 7 9)
theorem t112767_ok : checkTreeNode 12 85 11 [3,1,0,7,9,5,8,10,6,0,2] [] [] t112767 = true := by
  decide +kernel
def t112766 : CertTree := (.conflictDup 0 3 4 6)
theorem t112766_ok : checkTreeNode 12 85 11 [3,1,10,7,9,5,8,0,6,0,2] [] [] t112766 = true := by
  decide +kernel
def t112765 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t112765_ok : checkTreeNode 12 85 11 [3,1,0,7,9,5,8,0,6,0,2] [10] [] t112765 = true := by
  decide +kernel
def t112764 : CertTree := (.branch false t152402 [(2,t152403),(7,t152404)])
theorem t112764_ok : checkTreeNode 12 85 11 [3,1,0,7,8,5,9,0,6,10,2] [] [] t112764 = true := by
  dsimp only [t112764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152402_ok,t152403_ok,t152404_ok]
  decide +kernel
def t112763 : CertTree := (.dual 10001 [(127,p 0x2e5a922d4816a38b518528a3c718838c2),(126,p 0x172d4916a40b51c5a8c34618830c2),(253,p 0x5cb5245a902c418820c2),(633,p 0x5cb5245a9024418820c2),(507,p 0x172d490e18c4)] [])
theorem t112763_ok : checkTreeNode 12 85 11 [3,1,0,7,8,5,9,10,6,0,2] [] [] t112763 = true := by
  decide +kernel
def t112762 : CertTree := (.conflictDup 0 3 5 7)
theorem t112762_ok : checkTreeNode 12 85 11 [3,1,10,7,8,5,9,0,6,0,2] [] [] t112762 = true := by
  decide +kernel
def t112761 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t112761_ok : checkTreeNode 12 85 11 [3,1,0,7,8,5,9,0,6,0,2] [10] [] t112761 = true := by
  decide +kernel
def t112760 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t112760_ok : checkTreeNode 12 85 11 [3,1,7,0,0,5,0,9,6,10,2] [] [] t112760 = true := by
  decide +kernel
def t112759 : CertTree := (.conflictDup 5 7 7 9)
theorem t112759_ok : checkTreeNode 12 85 11 [3,1,7,0,0,5,10,9,6,0,2] [] [] t112759 = true := by
  decide +kernel
def t112758 : CertTree := (.conflictDup 4 6 7 9)
theorem t112758_ok : checkTreeNode 12 85 11 [3,1,7,0,10,5,0,9,6,0,2] [] [] t112758 = true := by
  decide +kernel
def t112757 : CertTree := (.dual 10000 [(64,p 0xb96a48b520990730f18a40c51852882942),(1019,p 0x2e5a922d482641cc3c62902946),(63,p 0x172d492641cc3c62902946),(128,p 0xb96a49120e61e2948),(382,p 0xb96a4911ce61a2948),(382,p 0x16a50739c314a),(64,p 0x14a50739c314a),(382,p 0x14a50739c294a)] [])
theorem t112757_ok : checkTreeNode 12 85 11 [3,1,7,10,0,5,0,9,6,0,2] [] [] t112757 = true := by
  decide +kernel
def t112756 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t112756_ok : checkTreeNode 12 85 11 [3,1,7,0,0,5,0,9,6,0,2] [10] [] t112756 = true := by
  decide +kernel
def t112755 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t112755_ok : checkTreeNode 12 85 11 [3,1,7,0,9,5,0,0,6,10,2] [] [] t112755 = true := by
  decide +kernel
def t112754 : CertTree := (.dual 16 [(1,p 0xb96a48b520992730839468c41862082902),(3,p 0x5a943c73982108),(2,p 0x16a50739c2108)] [])
theorem t112754_ok : checkTreeNode 12 85 11 [3,1,7,0,9,5,0,10,6,0,2] [] [] t112754 = true := by
  decide +kernel
def t112753 : CertTree := (.dual 20 [(1,p 0xb96a497250712830841478c41862083102),(7,p 0x16a5084202108)] [])
theorem t112753_ok : checkTreeNode 12 85 11 [3,1,7,0,9,5,10,0,6,0,2] [] [] t112753 = true := by
  decide +kernel
def t112752 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t112752_ok : checkTreeNode 12 85 11 [3,1,7,10,9,5,0,0,6,0,2] [] [] t112752 = true := by
  decide +kernel
def t112751 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t112751_ok : checkTreeNode 12 85 11 [3,1,7,0,9,5,0,0,6,0,2] [10] [] t112751 = true := by
  decide +kernel
def t74193 : CertTree := (.branch false t112836 [(2,t112837),(3,t112838),(4,t112839),(6,t112840)])
theorem t74193_ok : checkTreeNode 12 85 10 [3,1,0,0,0,5,0,8,6,7,2] [] [] t74193 = true := by
  dsimp only [t74193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112836_ok,t112837_ok,t112838_ok,t112839_ok,t112840_ok]
  decide +kernel
def t74192 : CertTree := (.branch false t112831 [(2,t112832),(4,t112833),(6,t112834),(7,t112835)])
theorem t74192_ok : checkTreeNode 12 85 10 [3,1,0,8,0,5,0,0,6,7,2] [] [] t74192 = true := by
  dsimp only [t74192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112831_ok,t112832_ok,t112833_ok,t112834_ok,t112835_ok]
  decide +kernel
def t74191 : CertTree := (.conflictDup 6 8 8 11)
theorem t74191_ok : checkTreeNode 12 85 10 [3,1,0,0,0,5,9,7,6,8,2] [] [] t74191 = true := by
  decide +kernel
def t74190 : CertTree := (.conflictDup 4 6 8 10)
theorem t74190_ok : checkTreeNode 12 85 10 [3,1,0,0,9,5,0,7,6,8,2] [] [] t74190 = true := by
  decide +kernel
def t74189 : CertTree := (.advance 9 11 t112830)
theorem t74189_ok : checkTreeNode 12 85 10 [3,1,0,9,0,5,0,7,6,8,2] [] [] t74189 = true := by
  dsimp only [t74189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112830_ok]
  decide +kernel
def t74188 : CertTree := (.conflictDup 1 3 9 11)
theorem t74188_ok : checkTreeNode 12 85 10 [3,1,9,0,0,5,0,7,6,8,2] [] [] t74188 = true := by
  decide +kernel
def t74187 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t74187_ok : checkTreeNode 12 85 10 [3,1,0,0,0,5,0,7,6,8,2] [9] [] t74187 = true := by
  decide +kernel
def t74186 : CertTree := (.branch false t112826 [(2,t112827),(4,t112828),(6,t112829)])
theorem t74186_ok : checkTreeNode 12 85 10 [3,1,0,8,0,5,0,7,6,9,2] [] [] t74186 = true := by
  dsimp only [t74186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112826_ok,t112827_ok,t112828_ok,t112829_ok]
  decide +kernel
def t74185 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t74185_ok : checkTreeNode 12 85 10 [3,1,0,8,0,5,9,7,6,0,2] [] [] t74185 = true := by
  decide +kernel
def t74184 : CertTree := (.branch false t112822 [(2,t112823),(6,t112824),(9,t112825)])
theorem t74184_ok : checkTreeNode 12 85 10 [3,1,0,8,9,5,0,7,6,0,2] [] [] t74184 = true := by
  dsimp only [t74184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112822_ok,t112823_ok,t112824_ok,t112825_ok]
  decide +kernel
def t74183 : CertTree := (.conflictDup 0 3 7 9)
theorem t74183_ok : checkTreeNode 12 85 10 [3,1,9,8,0,5,0,7,6,0,2] [] [] t74183 = true := by
  decide +kernel
def t74182 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t74182_ok : checkTreeNode 12 85 10 [3,1,0,8,0,5,0,7,6,0,2] [9] [] t74182 = true := by
  decide +kernel
def t74181 : CertTree := (.branch false t112817 [(3,t112818),(4,t112819),(6,t112820),(9,t112821)])
theorem t74181_ok : checkTreeNode 12 85 10 [3,1,8,0,0,5,0,7,6,0,2] [] [] t74181 = true := by
  dsimp only [t74181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112817_ok,t112818_ok,t112819_ok,t112820_ok,t112821_ok]
  decide +kernel
def t74180 : CertTree := (.conflictDup 6 8 8 11)
theorem t74180_ok : checkTreeNode 12 85 10 [3,1,0,0,0,5,7,9,6,8,2] [] [] t74180 = true := by
  decide +kernel
def t74179 : CertTree := (.conflictDup 4 6 8 10)
theorem t74179_ok : checkTreeNode 12 85 10 [3,1,0,0,9,5,7,0,6,8,2] [] [] t74179 = true := by
  decide +kernel
def t74178 : CertTree := (.advance 9 11 t112816)
theorem t74178_ok : checkTreeNode 12 85 10 [3,1,0,9,0,5,7,0,6,8,2] [] [] t74178 = true := by
  dsimp only [t74178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112816_ok]
  decide +kernel
def t74177 : CertTree := (.conflictDup 1 3 9 11)
theorem t74177_ok : checkTreeNode 12 85 10 [3,1,9,0,0,5,7,0,6,8,2] [] [] t74177 = true := by
  decide +kernel
def t74176 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t74176_ok : checkTreeNode 12 85 10 [3,1,0,0,0,5,7,0,6,8,2] [9] [] t74176 = true := by
  decide +kernel
def t74175 : CertTree := (.branch false t112812 [(2,t112813),(3,t112814),(7,t112815)])
theorem t74175_ok : checkTreeNode 12 85 10 [3,1,0,0,8,5,7,0,6,9,2] [] [] t74175 = true := by
  dsimp only [t74175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112812_ok,t112813_ok,t112814_ok,t112815_ok]
  decide +kernel
def t74174 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t74174_ok : checkTreeNode 12 85 10 [3,1,0,0,8,5,7,9,6,0,2] [] [] t74174 = true := by
  decide +kernel
def t74173 : CertTree := (.branch false t112808 [(2,t112809),(7,t112810),(9,t112811)])
theorem t74173_ok : checkTreeNode 12 85 10 [3,1,0,9,8,5,7,0,6,0,2] [] [] t74173 = true := by
  dsimp only [t74173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112808_ok,t112809_ok,t112810_ok,t112811_ok]
  decide +kernel
def t74172 : CertTree := (.conflictDup 0 3 4 6)
theorem t74172_ok : checkTreeNode 12 85 10 [3,1,9,0,8,5,7,0,6,0,2] [] [] t74172 = true := by
  decide +kernel
def t74171 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t74171_ok : checkTreeNode 12 85 10 [3,1,0,0,8,5,7,0,6,0,2] [9] [] t74171 = true := by
  decide +kernel
def t74170 : CertTree := (.branch false t112804 [(2,t112805),(4,t112806),(7,t112807)])
theorem t74170_ok : checkTreeNode 12 85 10 [3,1,0,8,0,5,7,0,6,9,2] [] [] t74170 = true := by
  dsimp only [t74170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112804_ok,t112805_ok,t112806_ok,t112807_ok]
  decide +kernel
def t74169 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t74169_ok : checkTreeNode 12 85 10 [3,1,0,8,0,5,7,9,6,0,2] [] [] t74169 = true := by
  decide +kernel
def t74168 : CertTree := (.branch false t112800 [(2,t112801),(7,t112802),(9,t112803)])
theorem t74168_ok : checkTreeNode 12 85 10 [3,1,0,8,9,5,7,0,6,0,2] [] [] t74168 = true := by
  dsimp only [t74168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112800_ok,t112801_ok,t112802_ok,t112803_ok]
  decide +kernel
def t74167 : CertTree := (.dual 10001 [(1667,p 0x172d49264a0e21061e3148),(1666,p 0x16a508420294a)] [])
theorem t74167_ok : checkTreeNode 12 85 10 [3,1,9,8,0,5,7,0,6,0,2] [] [] t74167 = true := by
  decide +kernel
def t74166 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t74166_ok : checkTreeNode 12 85 10 [3,1,0,8,0,5,7,0,6,0,2] [9] [] t74166 = true := by
  decide +kernel
def t74165 : CertTree := (.advance 9 11 t112799)
theorem t74165_ok : checkTreeNode 12 85 10 [3,1,0,0,7,5,0,9,6,8,2] [] [] t74165 = true := by
  dsimp only [t74165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112799_ok]
  decide +kernel
def t74164 : CertTree := (.conflictDup 5 7 8 10)
theorem t74164_ok : checkTreeNode 12 85 10 [3,1,0,0,7,5,9,0,6,8,2] [] [] t74164 = true := by
  decide +kernel
def t74163 : CertTree := (.conflictDup 3 5 8 11)
theorem t74163_ok : checkTreeNode 12 85 10 [3,1,0,9,7,5,0,0,6,8,2] [] [] t74163 = true := by
  decide +kernel
def t74162 : CertTree := (.conflictDup 1 3 9 11)
theorem t74162_ok : checkTreeNode 12 85 10 [3,1,9,0,7,5,0,0,6,8,2] [] [] t74162 = true := by
  decide +kernel
def t74161 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t74161_ok : checkTreeNode 12 85 10 [3,1,0,0,7,5,0,0,6,8,2] [9] [] t74161 = true := by
  decide +kernel
def t74160 : CertTree := (.branch false t112795 [(2,t112796),(3,t112797),(6,t112798)])
theorem t74160_ok : checkTreeNode 12 85 10 [3,1,0,0,7,5,0,8,6,9,2] [] [] t74160 = true := by
  dsimp only [t74160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112795_ok,t112796_ok,t112797_ok,t112798_ok]
  decide +kernel
def t74159 : CertTree := (.conflictDup 5 7 7 9)
theorem t74159_ok : checkTreeNode 12 85 10 [3,1,0,0,7,5,9,8,6,0,2] [] [] t74159 = true := by
  decide +kernel
def t74158 : CertTree := (.branch false t112791 [(2,t112792),(6,t112793),(9,t112794)])
theorem t74158_ok : checkTreeNode 12 85 10 [3,1,0,9,7,5,0,8,6,0,2] [] [] t74158 = true := by
  dsimp only [t74158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112791_ok,t112792_ok,t112793_ok,t112794_ok]
  decide +kernel
def t74157 : CertTree := (.advance 1 3 t112790)
theorem t74157_ok : checkTreeNode 12 85 10 [3,1,9,0,7,5,0,8,6,0,2] [] [] t74157 = true := by
  dsimp only [t74157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112790_ok]
  decide +kernel
def t74156 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t74156_ok : checkTreeNode 12 85 10 [3,1,0,0,7,5,0,8,6,0,2] [9] [] t74156 = true := by
  decide +kernel
def t74155 : CertTree := (.branch false t112786 [(2,t112787),(3,t112788),(7,t112789)])
theorem t74155_ok : checkTreeNode 12 85 10 [3,1,0,0,7,5,8,0,6,9,2] [] [] t74155 = true := by
  dsimp only [t74155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112786_ok,t112787_ok,t112788_ok,t112789_ok]
  decide +kernel
def t74154 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t74154_ok : checkTreeNode 12 85 10 [3,1,0,0,7,5,8,9,6,0,2] [] [] t74154 = true := by
  decide +kernel
def t74153 : CertTree := (.branch false t112782 [(2,t112783),(7,t112784),(9,t112785)])
theorem t74153_ok : checkTreeNode 12 85 10 [3,1,0,9,7,5,8,0,6,0,2] [] [] t74153 = true := by
  dsimp only [t74153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112782_ok,t112783_ok,t112784_ok,t112785_ok]
  decide +kernel
def t74152 : CertTree := (.conflictDup 0 3 5 7)
theorem t74152_ok : checkTreeNode 12 85 10 [3,1,9,0,7,5,8,0,6,0,2] [] [] t74152 = true := by
  decide +kernel
def t74151 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t74151_ok : checkTreeNode 12 85 10 [3,1,0,0,7,5,8,0,6,0,2] [9] [] t74151 = true := by
  decide +kernel
def t74150 : CertTree := (.conflictDup 3 5 8 10)
theorem t74150_ok : checkTreeNode 12 85 10 [3,1,0,8,7,5,0,0,6,9,2] [] [] t74150 = true := by
  decide +kernel
def t74149 : CertTree := (.conflictDup 3 5 7 9)
theorem t74149_ok : checkTreeNode 12 85 10 [3,1,0,8,7,5,0,9,6,0,2] [] [] t74149 = true := by
  decide +kernel
def t74148 : CertTree := (.branch false t112778 [(2,t112779),(7,t112780),(9,t112781)])
theorem t74148_ok : checkTreeNode 12 85 10 [3,1,0,8,7,5,9,0,6,0,2] [] [] t74148 = true := by
  dsimp only [t74148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112778_ok,t112779_ok,t112780_ok,t112781_ok]
  decide +kernel
def t74147 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t74147_ok : checkTreeNode 12 85 10 [3,1,9,8,7,5,0,0,6,0,2] [] [] t74147 = true := by
  decide +kernel
def t74146 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t74146_ok : checkTreeNode 12 85 10 [3,1,0,8,7,5,0,0,6,0,2] [9] [] t74146 = true := by
  decide +kernel
def t74145 : CertTree := (.advance 9 11 t112777)
theorem t74145_ok : checkTreeNode 12 85 10 [3,1,0,7,0,5,0,9,6,8,2] [] [] t74145 = true := by
  dsimp only [t74145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112777_ok]
  decide +kernel
def t74144 : CertTree := (.conflictDup 5 7 8 10)
theorem t74144_ok : checkTreeNode 12 85 10 [3,1,0,7,0,5,9,0,6,8,2] [] [] t74144 = true := by
  decide +kernel
def t74143 : CertTree := (.conflictDup 3 5 8 11)
theorem t74143_ok : checkTreeNode 12 85 10 [3,1,0,7,9,5,0,0,6,8,2] [] [] t74143 = true := by
  decide +kernel
def t74142 : CertTree := (.conflictDup 1 3 9 11)
theorem t74142_ok : checkTreeNode 12 85 10 [3,1,9,7,0,5,0,0,6,8,2] [] [] t74142 = true := by
  decide +kernel
def t74141 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t74141_ok : checkTreeNode 12 85 10 [3,1,0,7,0,5,0,0,6,8,2] [9] [] t74141 = true := by
  decide +kernel
def t74140 : CertTree := (.branch false t112773 [(2,t112774),(4,t112775),(6,t112776)])
theorem t74140_ok : checkTreeNode 12 85 10 [3,1,0,7,0,5,0,8,6,9,2] [] [] t74140 = true := by
  dsimp only [t74140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112773_ok,t112774_ok,t112775_ok,t112776_ok]
  decide +kernel
def t74139 : CertTree := (.conflictDup 5 7 7 9)
theorem t74139_ok : checkTreeNode 12 85 10 [3,1,0,7,0,5,9,8,6,0,2] [] [] t74139 = true := by
  decide +kernel
def t74138 : CertTree := (.conflictDup 4 6 7 9)
theorem t74138_ok : checkTreeNode 12 85 10 [3,1,0,7,9,5,0,8,6,0,2] [] [] t74138 = true := by
  decide +kernel
def t74137 : CertTree := (.dual 48 [(2,p 0xb96a48b520b9273111ca40c51852882942),(1,p 0x2e5a922d482641cc3c62902946),(2,p 0x172d4916a41120e61e3148),(3,p 0xb96a4911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t74137_ok : checkTreeNode 12 85 10 [3,1,9,7,0,5,0,8,6,0,2] [] [] t74137 = true := by
  decide +kernel
def t74136 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t74136_ok : checkTreeNode 12 85 10 [3,1,0,7,0,5,0,8,6,0,2] [9] [] t74136 = true := by
  decide +kernel
def t74135 : CertTree := (.branch false t112769 [(2,t112770),(4,t112771),(7,t112772)])
theorem t74135_ok : checkTreeNode 12 85 10 [3,1,0,7,0,5,8,0,6,9,2] [] [] t74135 = true := by
  dsimp only [t74135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112769_ok,t112770_ok,t112771_ok,t112772_ok]
  decide +kernel
def t74134 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t74134_ok : checkTreeNode 12 85 10 [3,1,0,7,0,5,8,9,6,0,2] [] [] t74134 = true := by
  decide +kernel
def t74133 : CertTree := (.branch false t112765 [(2,t112766),(7,t112767),(9,t112768)])
theorem t74133_ok : checkTreeNode 12 85 10 [3,1,0,7,9,5,8,0,6,0,2] [] [] t74133 = true := by
  dsimp only [t74133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112765_ok,t112766_ok,t112767_ok,t112768_ok]
  decide +kernel
def t74132 : CertTree := (.conflictDup 0 3 5 7)
theorem t74132_ok : checkTreeNode 12 85 10 [3,1,9,7,0,5,8,0,6,0,2] [] [] t74132 = true := by
  decide +kernel
def t74131 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t74131_ok : checkTreeNode 12 85 10 [3,1,0,7,0,5,8,0,6,0,2] [9] [] t74131 = true := by
  decide +kernel
def t74130 : CertTree := (.conflictDup 3 5 8 10)
theorem t74130_ok : checkTreeNode 12 85 10 [3,1,0,7,8,5,0,0,6,9,2] [] [] t74130 = true := by
  decide +kernel
def t74129 : CertTree := (.conflictDup 3 5 7 9)
theorem t74129_ok : checkTreeNode 12 85 10 [3,1,0,7,8,5,0,9,6,0,2] [] [] t74129 = true := by
  decide +kernel
def t74128 : CertTree := (.branch false t112761 [(2,t112762),(7,t112763),(9,t112764)])
theorem t74128_ok : checkTreeNode 12 85 10 [3,1,0,7,8,5,9,0,6,0,2] [] [] t74128 = true := by
  dsimp only [t74128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112761_ok,t112762_ok,t112763_ok,t112764_ok]
  decide +kernel
def t74127 : CertTree := (.conflictDup 0 3 4 6)
theorem t74127_ok : checkTreeNode 12 85 10 [3,1,9,7,8,5,0,0,6,0,2] [] [] t74127 = true := by
  decide +kernel
def t74126 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t74126_ok : checkTreeNode 12 85 10 [3,1,0,7,8,5,0,0,6,0,2] [9] [] t74126 = true := by
  decide +kernel
def t74125 : CertTree := (.conflictDup 0 3 9 11)
theorem t74125_ok : checkTreeNode 12 85 10 [3,1,7,0,0,5,0,0,6,9,2] [] [] t74125 = true := by
  decide +kernel
def t74124 : CertTree := (.branch false t112756 [(3,t112757),(4,t112758),(6,t112759),(9,t112760)])
theorem t74124_ok : checkTreeNode 12 85 10 [3,1,7,0,0,5,0,9,6,0,2] [] [] t74124 = true := by
  dsimp only [t74124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112756_ok,t112757_ok,t112758_ok,t112759_ok,t112760_ok]
  decide +kernel
def t74123 : CertTree := (.dual 10001 [(1667,p 0x172d49264a0e21061e58841842082102),(1666,p 0x5a9421081a2108)] [])
theorem t74123_ok : checkTreeNode 12 85 10 [3,1,7,0,0,5,9,0,6,0,2] [] [] t74123 = true := by
  decide +kernel
def t74122 : CertTree := (.branch false t112751 [(3,t112752),(6,t112753),(7,t112754),(9,t112755)])
theorem t74122_ok : checkTreeNode 12 85 10 [3,1,7,0,9,5,0,0,6,0,2] [] [] t74122 = true := by
  dsimp only [t74122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112751_ok,t112752_ok,t112753_ok,t112754_ok,t112755_ok]
  decide +kernel
def t74121 : CertTree := (.dual 100 [(1,p 0x172d492e99273111ca40c51862883142),(11,p 0x5cb524ba641cc3c62902946),(7,p 0x2e5a924511ce61a2948)] [])
theorem t74121_ok : checkTreeNode 12 85 10 [3,1,7,9,0,5,0,0,6,0,2] [] [] t74121 = true := by
  decide +kernel
def t74120 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e62278c41852082902),(1,p 0x2e5a925d320e61e68a41842082102),(2,p 0x2e5a925d120e61e68841842082102),(3,p 0x2e5a924511ce61a2908),(1,p 0x16a5111ce7162108)] [])
theorem t74120_ok : checkTreeNode 12 85 10 [3,1,7,0,0,5,0,0,6,0,2] [9] [] t74120 = true := by
  decide +kernel
def t39952 : CertTree := (.advance 9 11 t74193)
theorem t39952_ok : checkTreeNode 12 85 9 [3,1,0,0,0,5,0,8,6,7,2] [] [] t39952 = true := by
  dsimp only [t39952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74193_ok]
  decide +kernel
def t39951 : CertTree := (.conflictDup 5 7 8 10)
theorem t39951_ok : checkTreeNode 12 85 9 [3,1,0,0,0,5,8,0,6,7,2] [] [] t39951 = true := by
  decide +kernel
def t39950 : CertTree := (.conflictDup 4 6 8 10)
theorem t39950_ok : checkTreeNode 12 85 9 [3,1,0,0,8,5,0,0,6,7,2] [] [] t39950 = true := by
  decide +kernel
def t39949 : CertTree := (.advance 9 11 t74192)
theorem t39949_ok : checkTreeNode 12 85 9 [3,1,0,8,0,5,0,0,6,7,2] [] [] t39949 = true := by
  dsimp only [t39949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74192_ok]
  decide +kernel
def t39948 : CertTree := (.conflictDup 1 3 9 11)
theorem t39948_ok : checkTreeNode 12 85 9 [3,1,8,0,0,5,0,0,6,7,2] [] [] t39948 = true := by
  decide +kernel
def t39947 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t39947_ok : checkTreeNode 12 85 9 [3,1,0,0,0,5,0,0,6,7,2] [8] [] t39947 = true := by
  decide +kernel
def t39946 : CertTree := (.branch false t74187 [(2,t74188),(3,t74189),(4,t74190),(6,t74191)])
theorem t39946_ok : checkTreeNode 12 85 9 [3,1,0,0,0,5,0,7,6,8,2] [] [] t39946 = true := by
  dsimp only [t39946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74187_ok,t74188_ok,t74189_ok,t74190_ok,t74191_ok]
  decide +kernel
def t39945 : CertTree := (.conflictDup 5 7 7 9)
theorem t39945_ok : checkTreeNode 12 85 9 [3,1,0,0,0,5,8,7,6,0,2] [] [] t39945 = true := by
  decide +kernel
def t39944 : CertTree := (.conflictDup 4 6 7 9)
theorem t39944_ok : checkTreeNode 12 85 9 [3,1,0,0,8,5,0,7,6,0,2] [] [] t39944 = true := by
  decide +kernel
def t39943 : CertTree := (.branch false t74182 [(2,t74183),(4,t74184),(6,t74185),(9,t74186)])
theorem t39943_ok : checkTreeNode 12 85 9 [3,1,0,8,0,5,0,7,6,0,2] [] [] t39943 = true := by
  dsimp only [t39943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74182_ok,t74183_ok,t74184_ok,t74185_ok,t74186_ok]
  decide +kernel
def t39942 : CertTree := (.advance 1 3 t74181)
theorem t39942_ok : checkTreeNode 12 85 9 [3,1,8,0,0,5,0,7,6,0,2] [] [] t39942 = true := by
  dsimp only [t39942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74181_ok]
  decide +kernel
def t39941 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t39941_ok : checkTreeNode 12 85 9 [3,1,0,0,0,5,0,7,6,0,2] [8] [] t39941 = true := by
  decide +kernel
def t39940 : CertTree := (.branch false t74176 [(2,t74177),(3,t74178),(4,t74179),(7,t74180)])
theorem t39940_ok : checkTreeNode 12 85 9 [3,1,0,0,0,5,7,0,6,8,2] [] [] t39940 = true := by
  dsimp only [t39940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74176_ok,t74177_ok,t74178_ok,t74179_ok,t74180_ok]
  decide +kernel
def t39939 : CertTree := (.dual 6 [(1,p 0x5cb5245a903cd24418820c2)] [])
theorem t39939_ok : checkTreeNode 12 85 9 [3,1,0,0,0,5,7,8,6,0,2] [] [] t39939 = true := by
  decide +kernel
def t39938 : CertTree := (.branch false t74171 [(2,t74172),(3,t74173),(7,t74174),(9,t74175)])
theorem t39938_ok : checkTreeNode 12 85 9 [3,1,0,0,8,5,7,0,6,0,2] [] [] t39938 = true := by
  dsimp only [t39938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74171_ok,t74172_ok,t74173_ok,t74174_ok,t74175_ok]
  decide +kernel
def t39937 : CertTree := (.branch false t74166 [(2,t74167),(4,t74168),(7,t74169),(9,t74170)])
theorem t39937_ok : checkTreeNode 12 85 9 [3,1,0,8,0,5,7,0,6,0,2] [] [] t39937 = true := by
  dsimp only [t39937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74166_ok,t74167_ok,t74168_ok,t74169_ok,t74170_ok]
  decide +kernel
def t39936 : CertTree := (.conflictDup 0 3 5 7)
theorem t39936_ok : checkTreeNode 12 85 9 [3,1,8,0,0,5,7,0,6,0,2] [] [] t39936 = true := by
  decide +kernel
def t39935 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t39935_ok : checkTreeNode 12 85 9 [3,1,0,0,0,5,7,0,6,0,2] [8] [] t39935 = true := by
  decide +kernel
def t39934 : CertTree := (.branch false t74161 [(2,t74162),(3,t74163),(6,t74164),(7,t74165)])
theorem t39934_ok : checkTreeNode 12 85 9 [3,1,0,0,7,5,0,0,6,8,2] [] [] t39934 = true := by
  dsimp only [t39934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74161_ok,t74162_ok,t74163_ok,t74164_ok,t74165_ok]
  decide +kernel
def t39933 : CertTree := (.branch false t74156 [(2,t74157),(3,t74158),(6,t74159),(9,t74160)])
theorem t39933_ok : checkTreeNode 12 85 9 [3,1,0,0,7,5,0,8,6,0,2] [] [] t39933 = true := by
  dsimp only [t39933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74156_ok,t74157_ok,t74158_ok,t74159_ok,t74160_ok]
  decide +kernel
def t39932 : CertTree := (.branch false t74151 [(2,t74152),(3,t74153),(7,t74154),(9,t74155)])
theorem t39932_ok : checkTreeNode 12 85 9 [3,1,0,0,7,5,8,0,6,0,2] [] [] t39932 = true := by
  dsimp only [t39932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74151_ok,t74152_ok,t74153_ok,t74154_ok,t74155_ok]
  decide +kernel
def t39931 : CertTree := (.branch false t74146 [(2,t74147),(6,t74148),(7,t74149),(9,t74150)])
theorem t39931_ok : checkTreeNode 12 85 9 [3,1,0,8,7,5,0,0,6,0,2] [] [] t39931 = true := by
  dsimp only [t39931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74146_ok,t74147_ok,t74148_ok,t74149_ok,t74150_ok]
  decide +kernel
def t39930 : CertTree := (.conflictDup 0 3 4 6)
theorem t39930_ok : checkTreeNode 12 85 9 [3,1,8,0,7,5,0,0,6,0,2] [] [] t39930 = true := by
  decide +kernel
def t39929 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t39929_ok : checkTreeNode 12 85 9 [3,1,0,0,7,5,0,0,6,0,2] [8] [] t39929 = true := by
  decide +kernel
def t39928 : CertTree := (.branch false t74141 [(2,t74142),(4,t74143),(6,t74144),(7,t74145)])
theorem t39928_ok : checkTreeNode 12 85 9 [3,1,0,7,0,5,0,0,6,8,2] [] [] t39928 = true := by
  dsimp only [t39928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74141_ok,t74142_ok,t74143_ok,t74144_ok,t74145_ok]
  decide +kernel
def t39927 : CertTree := (.branch false t74136 [(2,t74137),(4,t74138),(6,t74139),(9,t74140)])
theorem t39927_ok : checkTreeNode 12 85 9 [3,1,0,7,0,5,0,8,6,0,2] [] [] t39927 = true := by
  dsimp only [t39927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74136_ok,t74137_ok,t74138_ok,t74139_ok,t74140_ok]
  decide +kernel
def t39926 : CertTree := (.branch false t74131 [(2,t74132),(4,t74133),(7,t74134),(9,t74135)])
theorem t39926_ok : checkTreeNode 12 85 9 [3,1,0,7,0,5,8,0,6,0,2] [] [] t39926 = true := by
  dsimp only [t39926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74131_ok,t74132_ok,t74133_ok,t74134_ok,t74135_ok]
  decide +kernel
def t39925 : CertTree := (.branch false t74126 [(2,t74127),(6,t74128),(7,t74129),(9,t74130)])
theorem t39925_ok : checkTreeNode 12 85 9 [3,1,0,7,8,5,0,0,6,0,2] [] [] t39925 = true := by
  dsimp only [t39925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74126_ok,t74127_ok,t74128_ok,t74129_ok,t74130_ok]
  decide +kernel
def t39924 : CertTree := (.dual 100 [(1,p 0x172d492e99273111ca40c51862883142),(11,p 0x5cb524ba641cc3c62902946),(7,p 0x2e5a924511ce61a2948)] [])
theorem t39924_ok : checkTreeNode 12 85 9 [3,1,8,7,0,5,0,0,6,0,2] [] [] t39924 = true := by
  decide +kernel
def t39923 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t39923_ok : checkTreeNode 12 85 9 [3,1,0,7,0,5,0,0,6,0,2] [8] [] t39923 = true := by
  decide +kernel
def t39922 : CertTree := (.branch false t74120 [(3,t74121),(4,t74122),(6,t74123),(7,t74124),(9,t74125)])
theorem t39922_ok : checkTreeNode 12 85 9 [3,1,7,0,0,5,0,0,6,0,2] [] [] t39922 = true := by
  dsimp only [t39922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74120_ok,t74121_ok,t74122_ok,t74123_ok,t74124_ok,t74125_ok]
  decide +kernel
def t19727 : CertTree := (.branch false t39947 [(2,t39948),(3,t39949),(4,t39950),(6,t39951),(7,t39952)])
theorem t19727_ok : checkTreeNode 12 85 8 [3,1,0,0,0,5,0,0,6,7,2] [] [] t19727 = true := by
  dsimp only [t19727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39947_ok,t39948_ok,t39949_ok,t39950_ok,t39951_ok,t39952_ok]
  decide +kernel
def t19726 : CertTree := (.branch false t39941 [(2,t39942),(3,t39943),(4,t39944),(6,t39945),(9,t39946)])
theorem t19726_ok : checkTreeNode 12 85 8 [3,1,0,0,0,5,0,7,6,0,2] [] [] t19726 = true := by
  dsimp only [t19726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39941_ok,t39942_ok,t39943_ok,t39944_ok,t39945_ok,t39946_ok]
  decide +kernel
def t19725 : CertTree := (.branch false t39935 [(2,t39936),(3,t39937),(4,t39938),(7,t39939),(9,t39940)])
theorem t19725_ok : checkTreeNode 12 85 8 [3,1,0,0,0,5,7,0,6,0,2] [] [] t19725 = true := by
  dsimp only [t19725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39935_ok,t39936_ok,t39937_ok,t39938_ok,t39939_ok,t39940_ok]
  decide +kernel
def t19724 : CertTree := (.branch false t39929 [(2,t39930),(3,t39931),(6,t39932),(7,t39933),(9,t39934)])
theorem t19724_ok : checkTreeNode 12 85 8 [3,1,0,0,7,5,0,0,6,0,2] [] [] t19724 = true := by
  dsimp only [t19724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39929_ok,t39930_ok,t39931_ok,t39932_ok,t39933_ok,t39934_ok]
  decide +kernel
def t19723 : CertTree := (.branch false t39923 [(2,t39924),(4,t39925),(6,t39926),(7,t39927),(9,t39928)])
theorem t19723_ok : checkTreeNode 12 85 8 [3,1,0,7,0,5,0,0,6,0,2] [] [] t19723 = true := by
  dsimp only [t19723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39923_ok,t39924_ok,t39925_ok,t39926_ok,t39927_ok,t39928_ok]
  decide +kernel
def t19722 : CertTree := (.advance 1 3 t39922)
theorem t19722_ok : checkTreeNode 12 85 8 [3,1,7,0,0,5,0,0,6,0,2] [] [] t19722 = true := by
  dsimp only [t19722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39922_ok]
  decide +kernel
def t19721 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f34518828c2),(1,p 0x5cb524ba641cc3cd2c418820c2),(2,p 0x5cb524ba241cc3cd24418820c2),(3,p 0x5cb5248a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t19721_ok : checkTreeNode 12 85 8 [3,1,0,0,0,5,0,0,6,0,2] [7] [] t19721 = true := by
  decide +kernel
def t9074 : CertTree := (.dual 10001 [(833,p 0x5d74c941c89e58a41852082102),(834,p 0x5d74c941c89e58841842082102),(1666,p 0x5d321081a294a)] [])
theorem t9074_ok : checkTreeNode 12 85 7 [3,1,6,0,0,0,5,0,0,0,2] [] [] t9074 = true := by
  decide +kernel
def t9073 : CertTree := (.dual 48 [(2,p 0xbaeb96839344f34518828c2),(1,p 0xbaeb9283913cd2c418820c2),(2,p 0xbaeb9083913cd24418820c2),(3,p 0xbae890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t9073_ok : checkTreeNode 12 85 7 [3,1,0,0,0,0,5,0,0,0,2] [6] [] t9073 = true := by
  decide +kernel
def t9071 : CertTree := (.branch false t19721 [(2,t19722),(3,t19723),(4,t19724),(6,t19725),(7,t19726),(9,t19727)])
theorem t9071_ok : checkTreeNode 12 85 7 [3,1,0,0,0,5,0,0,6,0,2] [] [] t9071 = true := by
  dsimp only [t9071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19721_ok,t19722_ok,t19723_ok,t19724_ok,t19725_ok,t19726_ok,t19727_ok]
  decide +kernel
end Pure12L85
