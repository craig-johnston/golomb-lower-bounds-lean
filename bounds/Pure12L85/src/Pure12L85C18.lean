import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t202978 : CertTree := (.conflictDup 4 6 6 8)
theorem t202978_ok : checkTreeNode 12 85 15 [1,5,0,3,12,10,8,14,2,7,4] [] [] t202978 = true := by
  decide +kernel
def t202977 : CertTree := (.conflictDup 1 4 4 6)
theorem t202977_ok : checkTreeNode 12 85 15 [1,5,14,3,12,10,8,0,2,7,4] [] [] t202977 = true := by
  decide +kernel
def t202976 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202976_ok : checkTreeNode 12 85 15 [1,5,0,3,12,10,8,0,2,7,4] [14] [] t202976 = true := by
  decide +kernel
def t202975 : CertTree := (.conflictDup 3 6 7 10)
theorem t202975_ok : checkTreeNode 12 85 15 [1,5,0,3,12,8,10,14,2,7,4] [] [] t202975 = true := by
  decide +kernel
def t202974 : CertTree := (.conflictDup 0 3 4 6)
theorem t202974_ok : checkTreeNode 12 85 15 [1,5,14,3,12,8,10,0,2,7,4] [] [] t202974 = true := by
  decide +kernel
def t202973 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202973_ok : checkTreeNode 12 85 15 [1,5,0,3,12,8,10,0,2,7,4] [14] [] t202973 = true := by
  decide +kernel
def t189977 : CertTree := (.branch false t202976 [(2,t202977),(7,t202978)])
theorem t189977_ok : checkTreeNode 12 85 14 [1,5,0,3,12,10,8,0,2,7,4] [] [] t189977 = true := by
  dsimp only [t189977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202976_ok,t202977_ok,t202978_ok]
  decide +kernel
def t189976 : CertTree := (.branch false t202973 [(2,t202974),(7,t202975)])
theorem t189976_ok : checkTreeNode 12 85 14 [1,5,0,3,12,8,10,0,2,7,4] [] [] t189976 = true := by
  dsimp only [t189976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202973_ok,t202974_ok,t202975_ok]
  decide +kernel
def t163953 : CertTree := (.dual 10002 [(714,p 0x22394834418820c2),(715,p 0x1e314824418820c2)] [])
theorem t163953_ok : checkTreeNode 12 85 13 [1,5,0,3,0,10,8,12,2,7,4] [] [] t163953 = true := by
  decide +kernel
def t163952 : CertTree := (.advance 8 11 t189977)
theorem t163952_ok : checkTreeNode 12 85 13 [1,5,0,3,12,10,8,0,2,7,4] [] [] t163952 = true := by
  dsimp only [t163952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189977_ok]
  decide +kernel
def t163951 : CertTree := (.conflictDup 0 3 5 7)
theorem t163951_ok : checkTreeNode 12 85 13 [1,5,12,3,0,10,8,0,2,7,4] [] [] t163951 = true := by
  decide +kernel
def t163950 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t163950_ok : checkTreeNode 12 85 13 [1,5,0,3,0,10,8,0,2,7,4] [12] [] t163950 = true := by
  decide +kernel
def t163949 : CertTree := (.dual 8 [(1,p 0x1e39482c518820c2)] [])
theorem t163949_ok : checkTreeNode 12 85 13 [1,5,0,3,0,8,10,12,2,7,4] [] [] t163949 = true := by
  decide +kernel
def t163948 : CertTree := (.advance 8 11 t189976)
theorem t163948_ok : checkTreeNode 12 85 13 [1,5,0,3,12,8,10,0,2,7,4] [] [] t163948 = true := by
  dsimp only [t163948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189976_ok]
  decide +kernel
def t163947 : CertTree := (.conflictDup 0 3 5 7)
theorem t163947_ok : checkTreeNode 12 85 13 [1,5,12,3,0,8,10,0,2,7,4] [] [] t163947 = true := by
  decide +kernel
def t163946 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t163946_ok : checkTreeNode 12 85 13 [1,5,0,3,0,8,10,0,2,7,4] [12] [] t163946 = true := by
  decide +kernel
def t126511 : CertTree := (.branch false t163950 [(2,t163951),(4,t163952),(7,t163953)])
theorem t126511_ok : checkTreeNode 12 85 12 [1,5,0,3,0,10,8,0,2,7,4] [] [] t126511 = true := by
  dsimp only [t126511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163950_ok,t163951_ok,t163952_ok,t163953_ok]
  decide +kernel
def t126510 : CertTree := (.branch false t163946 [(2,t163947),(4,t163948),(7,t163949)])
theorem t126510_ok : checkTreeNode 12 85 12 [1,5,0,3,0,8,10,0,2,7,4] [] [] t126510 = true := by
  dsimp only [t126510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163946_ok,t163947_ok,t163948_ok,t163949_ok]
  decide +kernel
def t126509 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t126509_ok : checkTreeNode 12 85 12 [1,5,0,3,0,9,7,11,2,8,4] [] [] t126509 = true := by
  decide +kernel
def t126508 : CertTree := (.conflictDup 3 5 8 11)
theorem t126508_ok : checkTreeNode 12 85 12 [1,5,0,3,11,9,7,0,2,8,4] [] [] t126508 = true := by
  decide +kernel
def t126507 : CertTree := (.conflictDup 2 4 8 11)
theorem t126507_ok : checkTreeNode 12 85 12 [1,5,11,3,0,9,7,0,2,8,4] [] [] t126507 = true := by
  decide +kernel
def t126506 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t126506_ok : checkTreeNode 12 85 12 [1,5,0,3,0,9,7,0,2,8,4] [11] [] t126506 = true := by
  decide +kernel
def t126505 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t126505_ok : checkTreeNode 12 85 12 [1,5,0,3,0,7,9,11,2,8,4] [] [] t126505 = true := by
  decide +kernel
def t126504 : CertTree := (.conflictDup 3 5 8 11)
theorem t126504_ok : checkTreeNode 12 85 12 [1,5,0,3,11,7,9,0,2,8,4] [] [] t126504 = true := by
  decide +kernel
def t126503 : CertTree := (.conflictDup 2 4 8 11)
theorem t126503_ok : checkTreeNode 12 85 12 [1,5,11,3,0,7,9,0,2,8,4] [] [] t126503 = true := by
  decide +kernel
def t126502 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t126502_ok : checkTreeNode 12 85 12 [1,5,0,3,0,7,9,0,2,8,4] [11] [] t126502 = true := by
  decide +kernel
def t89462 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t89462_ok : checkTreeNode 12 85 11 [1,5,0,3,0,0,8,10,2,7,4] [] [] t89462 = true := by
  decide +kernel
def t89461 : CertTree := (.advance 9 11 t126511)
theorem t89461_ok : checkTreeNode 12 85 11 [1,5,0,3,0,10,8,0,2,7,4] [] [] t89461 = true := by
  dsimp only [t89461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126511_ok]
  decide +kernel
def t89460 : CertTree := (.conflictDup 3 5 8 11)
theorem t89460_ok : checkTreeNode 12 85 11 [1,5,0,3,10,0,8,0,2,7,4] [] [] t89460 = true := by
  decide +kernel
def t89459 : CertTree := (.conflictDup 2 4 8 11)
theorem t89459_ok : checkTreeNode 12 85 11 [1,5,10,3,0,0,8,0,2,7,4] [] [] t89459 = true := by
  decide +kernel
def t89458 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t89458_ok : checkTreeNode 12 85 11 [1,5,0,3,0,0,8,0,2,7,4] [10] [] t89458 = true := by
  decide +kernel
def t89457 : CertTree := (.dual 10 [(1,p 0x1320e61a314824418820c2),(1,p 0x1320e61a314824318818c2)] [])
theorem t89457_ok : checkTreeNode 12 85 11 [1,5,0,3,0,8,0,10,2,7,4] [] [] t89457 = true := by
  decide +kernel
def t89456 : CertTree := (.advance 9 11 t126510)
theorem t89456_ok : checkTreeNode 12 85 11 [1,5,0,3,0,8,10,0,2,7,4] [] [] t89456 = true := by
  dsimp only [t89456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126510_ok]
  decide +kernel
def t89455 : CertTree := (.conflictDup 3 5 8 11)
theorem t89455_ok : checkTreeNode 12 85 11 [1,5,0,3,10,8,0,0,2,7,4] [] [] t89455 = true := by
  decide +kernel
def t89454 : CertTree := (.conflictDup 2 4 8 11)
theorem t89454_ok : checkTreeNode 12 85 11 [1,5,10,3,0,8,0,0,2,7,4] [] [] t89454 = true := by
  decide +kernel
def t89453 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t89453_ok : checkTreeNode 12 85 11 [1,5,0,3,0,8,0,0,2,7,4] [10] [] t89453 = true := by
  decide +kernel
def t89452 : CertTree := (.branch false t126506 [(2,t126507),(4,t126508),(7,t126509)])
theorem t89452_ok : checkTreeNode 12 85 11 [1,5,0,3,0,9,7,0,2,8,4] [] [] t89452 = true := by
  dsimp only [t89452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126506_ok,t126507_ok,t126508_ok,t126509_ok]
  decide +kernel
def t89451 : CertTree := (.branch false t126502 [(2,t126503),(4,t126504),(7,t126505)])
theorem t89451_ok : checkTreeNode 12 85 11 [1,5,0,3,0,7,9,0,2,8,4] [] [] t89451 = true := by
  dsimp only [t89451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126502_ok,t126503_ok,t126504_ok,t126505_ok]
  decide +kernel
def t53468 : CertTree := (.conflictDup 6 8 8 11)
theorem t53468_ok : checkTreeNode 12 85 10 [1,6,0,3,0,0,5,9,2,8,4] [] [] t53468 = true := by
  decide +kernel
def t53467 : CertTree := (.conflictDup 5 7 8 11)
theorem t53467_ok : checkTreeNode 12 85 10 [1,6,0,3,0,9,5,0,2,8,4] [] [] t53467 = true := by
  decide +kernel
def t53466 : CertTree := (.conflictDup 3 5 9 11)
theorem t53466_ok : checkTreeNode 12 85 10 [1,6,0,3,9,0,5,0,2,8,4] [] [] t53466 = true := by
  decide +kernel
def t53465 : CertTree := (.conflictDup 2 4 9 11)
theorem t53465_ok : checkTreeNode 12 85 10 [1,6,9,3,0,0,5,0,2,8,4] [] [] t53465 = true := by
  decide +kernel
def t53464 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t53464_ok : checkTreeNode 12 85 10 [1,6,0,3,0,0,5,0,2,8,4] [9] [] t53464 = true := by
  decide +kernel
def t53463 : CertTree := (.dual 10 [(1,p 0x1320e61a314824418820c2),(1,p 0x1320e61a314824318818c2),(2,p 0x294a)] [])
theorem t53463_ok : checkTreeNode 12 85 10 [1,6,0,3,0,5,0,9,2,8,4] [] [] t53463 = true := by
  decide +kernel
def t53462 : CertTree := (.conflictDup 5 7 8 11)
theorem t53462_ok : checkTreeNode 12 85 10 [1,6,0,3,0,5,9,0,2,8,4] [] [] t53462 = true := by
  decide +kernel
def t53461 : CertTree := (.conflictDup 3 5 9 11)
theorem t53461_ok : checkTreeNode 12 85 10 [1,6,0,3,9,5,0,0,2,8,4] [] [] t53461 = true := by
  decide +kernel
def t53460 : CertTree := (.conflictDup 2 4 9 11)
theorem t53460_ok : checkTreeNode 12 85 10 [1,6,9,3,0,5,0,0,2,8,4] [] [] t53460 = true := by
  decide +kernel
def t53459 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t53459_ok : checkTreeNode 12 85 10 [1,6,0,3,0,5,0,0,2,8,4] [9] [] t53459 = true := by
  decide +kernel
def t53458 : CertTree := (.branch false t89458 [(2,t89459),(4,t89460),(5,t89461),(7,t89462)])
theorem t53458_ok : checkTreeNode 12 85 10 [1,5,0,3,0,0,8,0,2,7,4] [] [] t53458 = true := by
  dsimp only [t53458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89458_ok,t89459_ok,t89460_ok,t89461_ok,t89462_ok]
  decide +kernel
def t53457 : CertTree := (.branch false t89453 [(2,t89454),(4,t89455),(6,t89456),(7,t89457)])
theorem t53457_ok : checkTreeNode 12 85 10 [1,5,0,3,0,8,0,0,2,7,4] [] [] t53457 = true := by
  dsimp only [t53457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89453_ok,t89454_ok,t89455_ok,t89456_ok,t89457_ok]
  decide +kernel
def t53456 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t53456_ok : checkTreeNode 12 85 10 [1,5,0,3,0,0,7,9,2,8,4] [] [] t53456 = true := by
  decide +kernel
def t53455 : CertTree := (.advance 8 10 t89452)
theorem t53455_ok : checkTreeNode 12 85 10 [1,5,0,3,0,9,7,0,2,8,4] [] [] t53455 = true := by
  dsimp only [t53455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89452_ok]
  decide +kernel
def t53454 : CertTree := (.conflictDup 3 5 9 11)
theorem t53454_ok : checkTreeNode 12 85 10 [1,5,0,3,9,0,7,0,2,8,4] [] [] t53454 = true := by
  decide +kernel
def t53453 : CertTree := (.conflictDup 2 4 9 11)
theorem t53453_ok : checkTreeNode 12 85 10 [1,5,9,3,0,0,7,0,2,8,4] [] [] t53453 = true := by
  decide +kernel
def t53452 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t53452_ok : checkTreeNode 12 85 10 [1,5,0,3,0,0,7,0,2,8,4] [9] [] t53452 = true := by
  decide +kernel
def t53451 : CertTree := (.conflictDup 5 7 8 11)
theorem t53451_ok : checkTreeNode 12 85 10 [1,5,0,3,0,8,7,0,2,9,4] [] [] t53451 = true := by
  decide +kernel
def t53450 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t53450_ok : checkTreeNode 12 85 10 [1,5,0,3,0,8,7,9,2,0,4] [] [] t53450 = true := by
  decide +kernel
def t53449 : CertTree := (.dual 17 [(1,p 0x2e5a925ca41c4a0c34518828c2),(1,p 0x2e5a925c941c4a0c2c418820c2)] [])
theorem t53449_ok : checkTreeNode 12 85 10 [1,5,0,3,9,8,7,0,2,0,4] [] [] t53449 = true := by
  decide +kernel
def t53448 : CertTree := (.conflictDup 0 3 5 7)
theorem t53448_ok : checkTreeNode 12 85 10 [1,5,9,3,0,8,7,0,2,0,4] [] [] t53448 = true := by
  decide +kernel
def t53447 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t53447_ok : checkTreeNode 12 85 10 [1,5,0,3,0,8,7,0,2,0,4] [9] [] t53447 = true := by
  decide +kernel
def t53446 : CertTree := (.dual 10 [(1,p 0x1320e61a314824418820c2),(1,p 0x1320e61a314824318818c2),(2,p 0x294a)] [])
theorem t53446_ok : checkTreeNode 12 85 10 [1,5,0,3,0,7,0,9,2,8,4] [] [] t53446 = true := by
  decide +kernel
def t53445 : CertTree := (.advance 8 10 t89451)
theorem t53445_ok : checkTreeNode 12 85 10 [1,5,0,3,0,7,9,0,2,8,4] [] [] t53445 = true := by
  dsimp only [t53445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89451_ok]
  decide +kernel
def t53444 : CertTree := (.conflictDup 3 5 9 11)
theorem t53444_ok : checkTreeNode 12 85 10 [1,5,0,3,9,7,0,0,2,8,4] [] [] t53444 = true := by
  decide +kernel
def t53443 : CertTree := (.conflictDup 2 4 9 11)
theorem t53443_ok : checkTreeNode 12 85 10 [1,5,9,3,0,7,0,0,2,8,4] [] [] t53443 = true := by
  decide +kernel
def t53442 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t53442_ok : checkTreeNode 12 85 10 [1,5,0,3,0,7,0,0,2,8,4] [9] [] t53442 = true := by
  decide +kernel
def t53441 : CertTree := (.conflictDup 5 7 8 11)
theorem t53441_ok : checkTreeNode 12 85 10 [1,5,0,3,0,7,8,0,2,9,4] [] [] t53441 = true := by
  decide +kernel
def t53440 : CertTree := (.dual 10001 [(641,p 0x5cb5245a902d4722394834518828c2),(513,p 0x5cb5245a902d471e29482c418820c2),(384,p 0xb528294a)] [])
theorem t53440_ok : checkTreeNode 12 85 10 [1,5,0,3,0,7,8,9,2,0,4] [] [] t53440 = true := by
  decide +kernel
def t53439 : CertTree := (.dual 17 [(1,p 0x2e5a925ca41c4a0c34518828c2),(1,p 0x2e5a925c941c4a0c2c418820c2)] [])
theorem t53439_ok : checkTreeNode 12 85 10 [1,5,0,3,9,7,8,0,2,0,4] [] [] t53439 = true := by
  decide +kernel
def t53438 : CertTree := (.conflictDup 0 3 5 7)
theorem t53438_ok : checkTreeNode 12 85 10 [1,5,9,3,0,7,8,0,2,0,4] [] [] t53438 = true := by
  decide +kernel
def t53437 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t53437_ok : checkTreeNode 12 85 10 [1,5,0,3,0,7,8,0,2,0,4] [9] [] t53437 = true := by
  decide +kernel
def t28418 : CertTree := (.branch false t53464 [(2,t53465),(4,t53466),(5,t53467),(7,t53468)])
theorem t28418_ok : checkTreeNode 12 85 9 [1,6,0,3,0,0,5,0,2,8,4] [] [] t28418 = true := by
  dsimp only [t28418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53464_ok,t53465_ok,t53466_ok,t53467_ok,t53468_ok]
  decide +kernel
def t28417 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c9a2394834518828c2),(1,p 0xb96a48b52089e31482c418820c2),(2,p 0xb96a48b52089e314824418820c2),(3,p 0x5cb52479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t28417_ok : checkTreeNode 12 85 9 [1,6,0,3,0,0,5,8,2,0,4] [] [] t28417 = true := by
  decide +kernel
def t28416 : CertTree := (.dual 10003 [(714,p 0x172d492e4a0e25061e39482c418820c2),(715,p 0x172d492a4a0e21061e39482c418820c2)] [])
theorem t28416_ok : checkTreeNode 12 85 9 [1,6,0,3,0,8,5,0,2,0,4] [] [] t28416 = true := by
  decide +kernel
def t28415 : CertTree := (.dual 9 [(1,p 0x172d492e520e4c731439882c518828c2),(1,p 0x54a524318c)] [])
theorem t28415_ok : checkTreeNode 12 85 9 [1,6,0,3,8,0,5,0,2,0,4] [] [] t28415 = true := by
  decide +kernel
def t28414 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c79e2948)] [])
theorem t28414_ok : checkTreeNode 12 85 9 [1,6,8,3,0,0,5,0,2,0,4] [] [] t28414 = true := by
  decide +kernel
def t28413 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t28413_ok : checkTreeNode 12 85 9 [1,6,0,3,0,0,5,0,2,0,4] [8] [] t28413 = true := by
  decide +kernel
def t28412 : CertTree := (.branch false t53459 [(2,t53460),(4,t53461),(6,t53462),(7,t53463)])
theorem t28412_ok : checkTreeNode 12 85 9 [1,6,0,3,0,5,0,0,2,8,4] [] [] t28412 = true := by
  dsimp only [t28412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53459_ok,t53460_ok,t53461_ok,t53462_ok,t53463_ok]
  decide +kernel
def t28411 : CertTree := (.dual 9997 [(333,p 0x172d4916a4172ce626414834618830c2),(1000,p 0x172d4916a41320e61a314824418820c2),(667,p 0xa528294a)] [])
theorem t28411_ok : checkTreeNode 12 85 9 [1,6,0,3,0,5,0,8,2,0,4] [] [] t28411 = true := by
  decide +kernel
def t28410 : CertTree := (.dual 10003 [(714,p 0x172d492e4a0e25061e39482c418820c2),(715,p 0x172d492a4a0e21061e39482c418820c2)] [])
theorem t28410_ok : checkTreeNode 12 85 9 [1,6,0,3,0,5,8,0,2,0,4] [] [] t28410 = true := by
  decide +kernel
def t28409 : CertTree := (.dual 10001 [(323,p 0x172d492eb94730939441c83c618830c2),(322,p 0x172d492e992730739439c834518828c2),(1290,p 0xb96a4933c739820c6)] [])
theorem t28409_ok : checkTreeNode 12 85 9 [1,6,0,3,8,5,0,0,2,0,4] [] [] t28409 = true := by
  decide +kernel
def t28408 : CertTree := (.dual 10001 [(60,p 0x172d492e990730f1ca40e51852882942),(181,p 0x5cb524ba641cc3c72903946),(964,p 0x5cb524ba641cc3c62902946),(60,p 0x5cb524aa641cc3c62902946),(181,p 0x5cb5249a241cc3c62902946),(120,p 0x2e5a924511ce61a2948),(121,p 0x16a511447398294a)] [])
theorem t28408_ok : checkTreeNode 12 85 9 [1,6,8,3,0,5,0,0,2,0,4] [] [] t28408 = true := by
  decide +kernel
def t28407 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t28407_ok : checkTreeNode 12 85 9 [1,6,0,3,0,5,0,0,2,0,4] [8] [] t28407 = true := by
  decide +kernel
def t28406 : CertTree := (.dual 10003 [(357,p 0x2e9a231482c418820c2),(1072,p 0x2689e31482c418820c2),(357,p 0x1a314a),(357,p 0x294a)] [])
theorem t28406_ok : checkTreeNode 12 85 9 [1,5,0,3,0,0,0,8,2,7,4] [] [] t28406 = true := by
  decide +kernel
def t28405 : CertTree := (.advance 8 10 t53458)
theorem t28405_ok : checkTreeNode 12 85 9 [1,5,0,3,0,0,8,0,2,7,4] [] [] t28405 = true := by
  dsimp only [t28405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53458_ok]
  decide +kernel
def t28404 : CertTree := (.advance 8 10 t53457)
theorem t28404_ok : checkTreeNode 12 85 9 [1,5,0,3,0,8,0,0,2,7,4] [] [] t28404 = true := by
  dsimp only [t28404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53457_ok]
  decide +kernel
def t28403 : CertTree := (.conflictDup 3 5 9 11)
theorem t28403_ok : checkTreeNode 12 85 9 [1,5,0,3,8,0,0,0,2,7,4] [] [] t28403 = true := by
  decide +kernel
def t28402 : CertTree := (.conflictDup 2 4 9 11)
theorem t28402_ok : checkTreeNode 12 85 9 [1,5,8,3,0,0,0,0,2,7,4] [] [] t28402 = true := by
  decide +kernel
def t28401 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t28401_ok : checkTreeNode 12 85 9 [1,5,0,3,0,0,0,0,2,7,4] [8] [] t28401 = true := by
  decide +kernel
def t28400 : CertTree := (.branch false t53452 [(2,t53453),(4,t53454),(5,t53455),(7,t53456)])
theorem t28400_ok : checkTreeNode 12 85 9 [1,5,0,3,0,0,7,0,2,8,4] [] [] t28400 = true := by
  dsimp only [t28400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53452_ok,t53453_ok,t53454_ok,t53455_ok,t53456_ok]
  decide +kernel
def t28399 : CertTree := (.dual 10002 [(417,p 0x172d4916a40b51c9a2394834518828c2),(500,p 0x172d4916a40b51c9a239482c418820c2),(333,p 0x172d4916a40b51c89a29482c418820c2)] [])
theorem t28399_ok : checkTreeNode 12 85 9 [1,5,0,3,0,0,7,8,2,0,4] [] [] t28399 = true := by
  decide +kernel
def t28398 : CertTree := (.branch false t53447 [(2,t53448),(4,t53449),(7,t53450),(9,t53451)])
theorem t28398_ok : checkTreeNode 12 85 9 [1,5,0,3,0,8,7,0,2,0,4] [] [] t28398 = true := by
  dsimp only [t28398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53447_ok,t53448_ok,t53449_ok,t53450_ok,t53451_ok]
  decide +kernel
def t28397 : CertTree := (.dual 9 [(1,p 0x172d492e520e4c731439882c518828c2),(1,p 0x54a524318c)] [])
theorem t28397_ok : checkTreeNode 12 85 9 [1,5,0,3,8,0,7,0,2,0,4] [] [] t28397 = true := by
  decide +kernel
def t28396 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c79e2948)] [])
theorem t28396_ok : checkTreeNode 12 85 9 [1,5,8,3,0,0,7,0,2,0,4] [] [] t28396 = true := by
  decide +kernel
def t28395 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t28395_ok : checkTreeNode 12 85 9 [1,5,0,3,0,0,7,0,2,0,4] [8] [] t28395 = true := by
  decide +kernel
def t28394 : CertTree := (.branch false t53442 [(2,t53443),(4,t53444),(6,t53445),(7,t53446)])
theorem t28394_ok : checkTreeNode 12 85 9 [1,5,0,3,0,7,0,0,2,8,4] [] [] t28394 = true := by
  dsimp only [t28394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53442_ok,t53443_ok,t53444_ok,t53445_ok,t53446_ok]
  decide +kernel
def t28393 : CertTree := (.dual 9997 [(333,p 0x172d4916a4172ce626414834618830c2),(1000,p 0x172d4916a41320e61a314824418820c2),(667,p 0xa528294a)] [])
theorem t28393_ok : checkTreeNode 12 85 9 [1,5,0,3,0,7,0,8,2,0,4] [] [] t28393 = true := by
  decide +kernel
def t28392 : CertTree := (.branch false t53437 [(2,t53438),(4,t53439),(7,t53440),(9,t53441)])
theorem t28392_ok : checkTreeNode 12 85 9 [1,5,0,3,0,7,8,0,2,0,4] [] [] t28392 = true := by
  dsimp only [t28392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53437_ok,t53438_ok,t53439_ok,t53440_ok,t53441_ok]
  decide +kernel
def t28391 : CertTree := (.dual 11 [(1,p 0x172d492ea92730739439c834518828c2),(1,p 0xb96a4933c739818c6)] [])
theorem t28391_ok : checkTreeNode 12 85 9 [1,5,0,3,8,7,0,0,2,0,4] [] [] t28391 = true := by
  decide +kernel
def t28390 : CertTree := (.dual 10001 [(60,p 0x172d492e990730f1ca40e51852882942),(181,p 0x5cb524ba641cc3c72903946),(964,p 0x5cb524ba641cc3c62902946),(60,p 0x5cb524aa641cc3c62902946),(181,p 0x5cb5249a241cc3c62902946),(120,p 0x2e5a924511ce61a2948),(121,p 0x16a511447398294a)] [])
theorem t28390_ok : checkTreeNode 12 85 9 [1,5,8,3,0,7,0,0,2,0,4] [] [] t28390 = true := by
  decide +kernel
def t28389 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t28389_ok : checkTreeNode 12 85 9 [1,5,0,3,0,7,0,0,2,0,4] [8] [] t28389 = true := by
  decide +kernel
def t14331 : CertTree := (.branch false t28413 [(2,t28414),(4,t28415),(5,t28416),(7,t28417),(9,t28418)])
theorem t14331_ok : checkTreeNode 12 85 8 [1,6,0,3,0,0,5,0,2,0,4] [] [] t14331 = true := by
  dsimp only [t14331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28413_ok,t28414_ok,t28415_ok,t28416_ok,t28417_ok,t28418_ok]
  decide +kernel
def t14330 : CertTree := (.dual 48 [(2,p 0x2e49cc4472906962882),(1,p 0x2641cc3c62905922082),(2,p 0x2241cc3c62904922082),(3,p 0x2239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t14330_ok : checkTreeNode 12 85 8 [1,0,0,3,0,5,0,7,2,6,4] [] [] t14330 = true := by
  decide +kernel
def t14329 : CertTree := (.conflictDup 5 7 8 11)
theorem t14329_ok : checkTreeNode 12 85 8 [1,0,0,3,0,5,7,0,2,6,4] [] [] t14329 = true := by
  decide +kernel
def t14328 : CertTree := (.conflictDup 3 5 9 11)
theorem t14328_ok : checkTreeNode 12 85 8 [1,0,0,3,7,5,0,0,2,6,4] [] [] t14328 = true := by
  decide +kernel
def t14327 : CertTree := (.conflictDup 2 4 9 11)
theorem t14327_ok : checkTreeNode 12 85 8 [1,0,7,3,0,5,0,0,2,6,4] [] [] t14327 = true := by
  decide +kernel
def t14326 : CertTree := (.conflictDup 0 2 8 10)
theorem t14326_ok : checkTreeNode 12 85 8 [1,7,0,3,0,5,0,0,2,6,4] [] [] t14326 = true := by
  decide +kernel
def t14325 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t14325_ok : checkTreeNode 12 85 8 [1,0,0,3,0,5,0,0,2,6,4] [7] [] t14325 = true := by
  decide +kernel
def t14324 : CertTree := (.branch false t28407 [(2,t28408),(4,t28409),(6,t28410),(7,t28411),(9,t28412)])
theorem t14324_ok : checkTreeNode 12 85 8 [1,6,0,3,0,5,0,0,2,0,4] [] [] t14324 = true := by
  dsimp only [t14324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28407_ok,t28408_ok,t28409_ok,t28410_ok,t28411_ok,t28412_ok]
  decide +kernel
def t14323 : CertTree := (.branch false t28401 [(2,t28402),(4,t28403),(5,t28404),(6,t28405),(7,t28406)])
theorem t14323_ok : checkTreeNode 12 85 8 [1,5,0,3,0,0,0,0,2,7,4] [] [] t14323 = true := by
  dsimp only [t14323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28401_ok,t28402_ok,t28403_ok,t28404_ok,t28405_ok,t28406_ok]
  decide +kernel
def t14322 : CertTree := (.dual 9999 [(323,p 0x2e5a922d482e9a2394834518828c2),(322,p 0x2e5a922d482e9a231482c518828c2),(645,p 0x2e5a922d482689a314824418820c2),(968,p 0x294a1a294a)] [])
theorem t14322_ok : checkTreeNode 12 85 8 [1,5,0,3,0,0,0,7,2,0,4] [] [] t14322 = true := by
  decide +kernel
def t14321 : CertTree := (.branch false t28395 [(2,t28396),(4,t28397),(5,t28398),(7,t28399),(9,t28400)])
theorem t14321_ok : checkTreeNode 12 85 8 [1,5,0,3,0,0,7,0,2,0,4] [] [] t14321 = true := by
  dsimp only [t14321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28395_ok,t28396_ok,t28397_ok,t28398_ok,t28399_ok,t28400_ok]
  decide +kernel
def t14320 : CertTree := (.branch false t28389 [(2,t28390),(4,t28391),(6,t28392),(7,t28393),(9,t28394)])
theorem t14320_ok : checkTreeNode 12 85 8 [1,5,0,3,0,7,0,0,2,0,4] [] [] t14320 = true := by
  dsimp only [t14320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28389_ok,t28390_ok,t28391_ok,t28392_ok,t28393_ok,t28394_ok]
  decide +kernel
def t14319 : CertTree := (.dual 10001 [(545,p 0x2e5a925d54c7314398834518828c2),(364,p 0x2e5a925d54c731439882c518828c2),(182,p 0x2e5a925d33c731439882c418820c2),(364,p 0x172d492679a318a),(363,p 0x1729491e318c)] [])
theorem t14319_ok : checkTreeNode 12 85 8 [1,5,0,3,7,0,0,0,2,0,4] [] [] t14319 = true := by
  decide +kernel
def t14318 : CertTree := (.dual 48 [(2,p 0x2e5a925d74d11ca40c51852882942),(1,p 0xb96a4974d13c62902946),(2,p 0x5cb524ba289e3148),(3,p 0x5cb5248a279a2948),(1,p 0x2d4a2279a294a)] [])
theorem t14318_ok : checkTreeNode 12 85 8 [1,5,7,3,0,0,0,0,2,0,4] [] [] t14318 = true := by
  decide +kernel
def t14317 : CertTree := (.dual 48 [(2,p 0x5cb524bae9a2394834518828c2),(1,p 0x5cb524ba689e31482c418820c2),(2,p 0x5cb524ba289e314824418820c2),(3,p 0x5cb5248a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t14317_ok : checkTreeNode 12 85 8 [1,5,0,3,0,0,0,0,2,0,4] [7] [] t14317 = true := by
  decide +kernel
def t6609 : CertTree := (.dual 10000 [(1111,p 0xb9683913c72905922082),(556,p 0xf2c529048a1082),(1111,p 0x34529438a1082)] [])
theorem t6609_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,5,0,2,6,4] [] [] t6609 = true := by
  decide +kernel
def t6608 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a3934472906962882),(1,p 0x172d4916a4113c62905922082),(2,p 0x172d4916a4113c62904922082),(3,p 0xb96a48f34529038e1882),(1,p 0x16a50d14a50a1082)] [])
theorem t6608_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,5,6,2,0,4] [] [] t6608 = true := by
  decide +kernel
def t6607 : CertTree := (.dual 10000 [(288,p 0x2e5a925ca41c4a0c3c72905922082),(1058,p 0x2e5a9254941c4a0c3c72905922082),(577,p 0xb96a48529438a1082),(385,p 0x294a0a1082)] [])
theorem t6607_ok : checkTreeNode 12 85 7 [1,0,0,3,0,6,5,0,2,0,4] [] [] t6607 = true := by
  decide +kernel
def t6606 : CertTree := (.dual 10000 [(909,p 0x2e5a925cb41c99062873107962882),(1364,p 0x2d4a0a1082)] [])
theorem t6606_ok : checkTreeNode 12 85 7 [1,0,0,3,6,0,5,0,2,0,4] [] [] t6606 = true := by
  decide +kernel
def t6605 : CertTree := (.dual 10000 [(568,p 0x2e5a925cb41ca9e39481ca3162882),(341,p 0x2e5a925c941c89e314814a3122082),(341,p 0x2e5a924c941c79a294814a3122082),(341,p 0xb96a48f14a50e1882)] [])
theorem t6605_ok : checkTreeNode 12 85 7 [1,0,6,3,0,0,5,0,2,0,4] [] [] t6605 = true := by
  decide +kernel
def t6604 : CertTree := (.advance 0 2 t14331)
theorem t6604_ok : checkTreeNode 12 85 7 [1,6,0,3,0,0,5,0,2,0,4] [] [] t6604 = true := by
  dsimp only [t6604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14331_ok]
  decide +kernel
def t6603 : CertTree := (.dual 48 [(2,p 0x5cb524b9683934472906962882),(1,p 0x5cb524b9283913c62905922082),(2,p 0x5cb524b9083913c62904922082),(3,p 0x5cb524890838f34529038e1882),(1,p 0x2d4a10840d14a50a1082)] [])
theorem t6603_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,5,0,2,0,4] [6] [] t6603 = true := by
  decide +kernel
def t6602 : CertTree := (.branch false t14325 [(1,t14326),(2,t14327),(4,t14328),(6,t14329),(7,t14330)])
theorem t6602_ok : checkTreeNode 12 85 7 [1,0,0,3,0,5,0,0,2,6,4] [] [] t6602 = true := by
  dsimp only [t6602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14325_ok,t14326_ok,t14327_ok,t14328_ok,t14329_ok,t14330_ok]
  decide +kernel
def t6601 : CertTree := (.dual 10003 [(357,p 0x2e5a922d482e49cc4462905922082),(1072,p 0x2e5a922d482641cc3c62905922082),(357,p 0x529418a50a1082),(357,p 0x529414a50a1082)] [])
theorem t6601_ok : checkTreeNode 12 85 7 [1,0,0,3,0,5,0,6,2,0,4] [] [] t6601 = true := by
  decide +kernel
def t6600 : CertTree := (.dual 10000 [(288,p 0x2e5a925ca41c4a0c3c72905922082),(1058,p 0x2e5a9254941c4a0c3c72905922082),(577,p 0xb96a48529438a1082),(385,p 0x294a0a1082)] [])
theorem t6600_ok : checkTreeNode 12 85 7 [1,0,0,3,0,5,6,0,2,0,4] [] [] t6600 = true := by
  decide +kernel
def t6599 : CertTree := (.dual 10002 [(386,p 0x2e5a925d72ce612728939069a3082),(296,p 0x2e5a925d324e60e728739069a3082),(363,p 0xb96a4933c739848a1082),(364,p 0xb96a4913c739848a1082),(364,p 0xb96a48842038a1082)] [])
theorem t6599_ok : checkTreeNode 12 85 7 [1,0,0,3,6,5,0,0,2,0,4] [] [] t6599 = true := by
  decide +kernel
def t6598 : CertTree := (.dual 16 [(1,p 0x2e5a925d324e61e394818a3122082),(1,p 0x2e5a925d320e61e314814a3122082),(1,p 0x5cb52489e39cc18a50e1882)] [])
theorem t6598_ok : checkTreeNode 12 85 7 [1,0,6,3,0,5,0,0,2,0,4] [] [] t6598 = true := by
  decide +kernel
def t6597 : CertTree := (.advance 0 2 t14324)
theorem t6597_ok : checkTreeNode 12 85 7 [1,6,0,3,0,5,0,0,2,0,4] [] [] t6597 = true := by
  dsimp only [t6597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14324_ok]
  decide +kernel
def t6596 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc4472906962882),(1,p 0x5cb524ba641cc3c62905922082),(2,p 0x5cb524ba241cc3c62904922082),(3,p 0x5cb5248a239cc34529038e1882),(1,p 0x2d4a2239ce14a50a1082)] [])
theorem t6596_ok : checkTreeNode 12 85 7 [1,0,0,3,0,5,0,0,2,0,4] [6] [] t6596 = true := by
  decide +kernel
def t6595 : CertTree := (.branch false t14317 [(2,t14318),(4,t14319),(5,t14320),(6,t14321),(7,t14322),(9,t14323)])
theorem t6595_ok : checkTreeNode 12 85 7 [1,5,0,3,0,0,0,0,2,0,4] [] [] t6595 = true := by
  dsimp only [t6595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14317_ok,t14318_ok,t14319_ok,t14320_ok,t14321_ok,t14322_ok,t14323_ok]
  decide +kernel
def t2488 : CertTree := (.dual 2 [(1,p 0x133cf2c529048a1082)] [])
theorem t2488_ok : checkTreeNode 12 85 6 [1,0,0,3,0,0,0,0,2,5,4] [] [] t2488 = true := by
  decide +kernel
def t2487 : CertTree := (.dual 10003 [(476,p 0x5cb5245a905533c72905922082),(953,p 0x5cb5245a904d13c62905922082),(476,p 0x5a9434b14a40a1082)] [])
theorem t2487_ok : checkTreeNode 12 85 6 [1,0,0,3,0,0,0,5,2,0,4] [] [] t2487 = true := by
  decide +kernel
def t2486 : CertTree := (.branch false t6603 [(1,t6604),(2,t6605),(4,t6606),(5,t6607),(7,t6608),(9,t6609)])
theorem t2486_ok : checkTreeNode 12 85 6 [1,0,0,3,0,0,5,0,2,0,4] [] [] t2486 = true := by
  dsimp only [t2486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6603_ok,t6604_ok,t6605_ok,t6606_ok,t6607_ok,t6608_ok,t6609_ok]
  decide +kernel
def t2485 : CertTree := (.branch false t6596 [(1,t6597),(2,t6598),(4,t6599),(6,t6600),(7,t6601),(9,t6602)])
theorem t2485_ok : checkTreeNode 12 85 6 [1,0,0,3,0,5,0,0,2,0,4] [] [] t2485 = true := by
  dsimp only [t2485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6596_ok,t6597_ok,t6598_ok,t6599_ok,t6600_ok,t6601_ok,t6602_ok]
  decide +kernel
def t2484 : CertTree := (.dual 10004 [(455,p 0x5cb524bae99062873106962882),(606,p 0x5cb524ba688e62873105962882),(101,p 0xb96a4933cd18c50a1082),(353,p 0xb96a4913cd18c50a1082),(101,p 0x2e5a9244f18c60a1082),(101,p 0x2e529244f18c60a1082),(101,p 0x16a50f18c60a1082)] [])
theorem t2484_ok : checkTreeNode 12 85 6 [1,0,0,3,5,0,0,0,2,0,4] [] [] t2484 = true := by
  decide +kernel
def t2483 : CertTree := (.dual 10002 [(140,p 0x5cb524baa99e39481ca3162882),(1224,p 0x5cb524ba689e314814a3122082),(174,p 0x5cb52489e79a314814a3122082),(245,p 0x2e5a923cf14a50a1082)] [])
theorem t2483_ok : checkTreeNode 12 85 6 [1,0,5,3,0,0,0,0,2,0,4] [] [] t2483 = true := by
  decide +kernel
def t2482 : CertTree := (.advance 0 2 t6595)
theorem t2482_ok : checkTreeNode 12 85 6 [1,5,0,3,0,0,0,0,2,0,4] [] [] t2482 = true := by
  dsimp only [t2482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6595_ok]
  decide +kernel
def t2481 : CertTree := (.dual 48 [(2,p 0xb96a4975d34472906962882),(1,p 0xb96a4974d13c62905922082),(2,p 0xb96a4974513c62904922082),(3,p 0xb96a49144f34529038e1882),(1,p 0x16a5113cd14a50a1082)] [])
theorem t2481_ok : checkTreeNode 12 85 6 [1,0,0,3,0,0,0,0,2,0,4] [5] [] t2481 = true := by
  decide +kernel
def t755 : CertTree := (.branch false t2481 [(1,t2482),(2,t2483),(4,t2484),(5,t2485),(6,t2486),(7,t2487),(9,t2488)])
theorem t755_ok : checkTreeNode 12 85 5 [1,0,0,3,0,0,0,0,2,0,4] [] [] t755 = true := by
  dsimp only [t755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2481_ok,t2482_ok,t2483_ok,t2484_ok,t2485_ok,t2486_ok,t2487_ok,t2488_ok]
  decide +kernel
def t754 : CertTree := (.dual 10002 [(682,p 0x172d6a16b4975513c72905922082),(454,p 0x172d6a16b4974cf3c72905922082),(228,p 0x172d6a16b49744f3462905922082),(227,p 0x172d6a16b4953cf34629048a1082),(682,p 0xb96b50f18c60a1082)] [])
theorem t754_ok : checkTreeNode 12 85 5 [1,0,0,3,0,0,0,0,2,4,0] [] [] t754 = true := by
  decide +kernel
def t753 : CertTree := (.dual 10000 [(526,p 0x175cb5245a905533c72905922082),(790,p 0x175cb5245a904cf3c72905922082),(131,p 0x175cb524529044f3462904922082),(132,p 0x2eb96a48f34b14a40a1082),(395,p 0x2e529418c60a1082)] [])
theorem t753_ok : checkTreeNode 12 85 5 [1,0,0,3,0,0,0,4,2,0,0] [] [] t753 = true := by
  decide +kernel
def t752 : CertTree := (.dual 10000 [(526,p 0x175cb524b9483933c72905922082),(790,p 0x175cb524b92838f3c72905922082),(131,p 0x175cb524a90838f3462904922082),(132,p 0xbae5a9234b14a40a1082),(395,p 0x2e529418c60a1082)] [])
theorem t752_ok : checkTreeNode 12 85 5 [1,0,0,3,0,0,4,0,2,0,0] [] [] t752 = true := by
  decide +kernel
def t751 : CertTree := (.dual 10003 [(1429,p 0x175cb524ba641cc3c72905922082),(1428,p 0x5ca5281084)] [])
theorem t751_ok : checkTreeNode 12 85 5 [1,0,0,3,0,4,0,0,2,0,0] [] [] t751 = true := by
  decide +kernel
def t750 : CertTree := (.dual 10000 [(526,p 0x175cb524baa98e62873105922082),(790,p 0x175cb524ba678e62873105922082),(131,p 0x175cb524aa278c62863104922082),(132,p 0x2eb96a48f18c60a1082),(395,p 0x2e529418c60a1082)] [])
theorem t750_ok : checkTreeNode 12 85 5 [1,0,0,3,4,0,0,0,2,0,0] [] [] t750 = true := by
  decide +kernel
def t749 : CertTree := (.dual 10000 [(526,p 0x175cb524baa99e394814a3122082),(790,p 0x175cb524ba679e394814a3122082),(131,p 0xbae5a925513cd18a4122082),(132,p 0x2eb96a48f34b14a40a1082),(395,p 0x2e529418c60a1082)] [])
theorem t749_ok : checkTreeNode 12 85 5 [1,0,4,3,0,0,0,0,2,0,0] [] [] t749 = true := by
  decide +kernel
def t748 : CertTree := (.dual 8 [(1,p 0x175cb524baa89e39482c518820c2),(1,p 0x5ca528318c),(3,p 0x5ad6)] [])
theorem t748_ok : checkTreeNode 12 85 5 [1,4,0,3,0,0,0,0,2,0,0] [] [] t748 = true := by
  decide +kernel
def t747 : CertTree := (.dual 48 [(2,p 0x2eb96a4975d34472906962882),(1,p 0x2eb96a4974d13c62905922082),(2,p 0x2eb96a4974513c62904922082),(3,p 0x2eb96a49144f34529038e1882),(1,p 0xb96a5113cd14a50a1082),(15,p 0x5ad6)] [])
theorem t747_ok : checkTreeNode 12 85 5 [1,0,0,3,0,0,0,0,2,0,0] [4] [] t747 = true := by
  decide +kernel
def t133 : CertTree := (.branch false t747 [(1,t748),(2,t749),(4,t750),(5,t751),(6,t752),(7,t753),(9,t754),(10,t755)])
theorem t133_ok : checkTreeNode 12 85 4 [1,0,0,3,0,0,0,0,2,0,0] [] [] t133 = true := by
  dsimp only [t133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t747_ok,t748_ok,t749_ok,t750_ok,t751_ok,t752_ok,t753_ok,t754_ok,t755_ok]
  decide +kernel
end Pure12L85
