import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t205540 : CertTree := (.conflictDup 5 7 8 10)
theorem t205540_ok : checkTreeNode 12 85 15 [1,6,0,5,10,3,14,4,8,9,2] [] [] t205540 = true := by
  decide +kernel
def t205539 : CertTree := (.conflictDup 2 4 8 11)
theorem t205539_ok : checkTreeNode 12 85 15 [1,6,14,5,10,3,0,4,8,9,2] [] [] t205539 = true := by
  decide +kernel
def t205538 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t205538_ok : checkTreeNode 12 85 15 [1,6,0,5,10,3,0,4,8,9,2] [14] [] t205538 = true := by
  decide +kernel
def t195303 : CertTree := (.conflictDup 1 4 8 11)
theorem t195303_ok : checkTreeNode 12 85 14 [1,9,7,5,0,3,11,4,13,6,2] [] [] t195303 = true := by
  decide +kernel
def t195302 : CertTree := (.conflictDup 3 5 5 8)
theorem t195302_ok : checkTreeNode 12 85 14 [1,9,7,5,13,3,11,4,0,6,2] [] [] t195302 = true := by
  decide +kernel
def t195301 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t195301_ok : checkTreeNode 12 85 14 [1,9,7,5,0,3,11,4,0,6,2] [13] [] t195301 = true := by
  decide +kernel
def t195300 : CertTree := (.conflictDup 4 7 7 11)
theorem t195300_ok : checkTreeNode 12 85 14 [1,6,0,5,9,3,13,4,11,8,2] [] [] t195300 = true := by
  decide +kernel
def t195299 : CertTree := (.conflictDup 1 3 8 10)
theorem t195299_ok : checkTreeNode 12 85 14 [1,6,13,5,9,3,0,4,11,8,2] [] [] t195299 = true := by
  decide +kernel
def t195298 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t195298_ok : checkTreeNode 12 85 14 [1,6,0,5,9,3,0,4,11,8,2] [13] [] t195298 = true := by
  decide +kernel
def t195297 : CertTree := (.branch false t205538 [(2,t205539),(6,t205540)])
theorem t195297_ok : checkTreeNode 12 85 14 [1,6,0,5,10,3,0,4,8,9,2] [] [] t195297 = true := by
  dsimp only [t195297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205538_ok,t205539_ok,t205540_ok]
  decide +kernel
def t174350 : CertTree := (.branch false t195301 [(4,t195302),(8,t195303)])
theorem t174350_ok : checkTreeNode 12 85 13 [1,9,7,5,0,3,11,4,0,6,2] [] [] t174350 = true := by
  dsimp only [t174350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195301_ok,t195302_ok,t195303_ok]
  decide +kernel
def t174349 : CertTree := (.branch false t195298 [(2,t195299),(6,t195300)])
theorem t174349_ok : checkTreeNode 12 85 13 [1,6,0,5,9,3,0,4,11,8,2] [] [] t174349 = true := by
  dsimp only [t174349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195298_ok,t195299_ok,t195300_ok]
  decide +kernel
def t174348 : CertTree := (.advance 4 6 t195297)
theorem t174348_ok : checkTreeNode 12 85 13 [1,6,0,5,10,3,0,4,8,9,2] [] [] t174348 = true := by
  dsimp only [t174348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195297_ok]
  decide +kernel
def t140445 : CertTree := (.conflictDup 0 3 8 10)
theorem t140445_ok : checkTreeNode 12 85 12 [1,9,7,5,0,3,0,4,11,6,2] [] [] t140445 = true := by
  decide +kernel
def t140444 : CertTree := (.advance 2 4 t174350)
theorem t140444_ok : checkTreeNode 12 85 12 [1,9,7,5,0,3,11,4,0,6,2] [] [] t140444 = true := by
  dsimp only [t140444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174350_ok]
  decide +kernel
def t140443 : CertTree := (.conflictDup 1 3 3 5)
theorem t140443_ok : checkTreeNode 12 85 12 [1,9,7,5,11,3,0,4,0,6,2] [] [] t140443 = true := by
  decide +kernel
def t140442 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t140442_ok : checkTreeNode 12 85 12 [1,9,7,5,0,3,0,4,0,6,2] [11] [] t140442 = true := by
  decide +kernel
def t140441 : CertTree := (.conflictDup 3 6 8 10)
theorem t140441_ok : checkTreeNode 12 85 12 [1,7,0,5,9,3,0,4,6,11,2] [] [] t140441 = true := by
  decide +kernel
def t140440 : CertTree := (.conflictDup 3 5 5 7)
theorem t140440_ok : checkTreeNode 12 85 12 [1,7,0,5,9,3,11,4,6,0,2] [] [] t140440 = true := by
  decide +kernel
def t140439 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t140439_ok : checkTreeNode 12 85 12 [1,7,11,5,9,3,0,4,6,0,2] [] [] t140439 = true := by
  decide +kernel
def t140438 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t140438_ok : checkTreeNode 12 85 12 [1,7,0,5,9,3,0,4,6,0,2] [11] [] t140438 = true := by
  decide +kernel
def t140437 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t140437_ok : checkTreeNode 12 85 12 [1,6,0,5,0,3,11,4,9,8,2] [] [] t140437 = true := by
  decide +kernel
def t140436 : CertTree := (.conflictDup 3 6 8 11)
theorem t140436_ok : checkTreeNode 12 85 12 [1,6,0,5,11,3,0,4,9,8,2] [] [] t140436 = true := by
  decide +kernel
def t140435 : CertTree := (.conflictDup 1 3 8 10)
theorem t140435_ok : checkTreeNode 12 85 12 [1,6,11,5,0,3,0,4,9,8,2] [] [] t140435 = true := by
  decide +kernel
def t140434 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t140434_ok : checkTreeNode 12 85 12 [1,6,0,5,0,3,0,4,9,8,2] [11] [] t140434 = true := by
  decide +kernel
def t140433 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t140433_ok : checkTreeNode 12 85 12 [1,6,0,5,0,3,9,4,11,8,2] [] [] t140433 = true := by
  decide +kernel
def t140432 : CertTree := (.conflictDup 3 5 5 8)
theorem t140432_ok : checkTreeNode 12 85 12 [1,6,0,5,11,3,9,4,0,8,2] [] [] t140432 = true := by
  decide +kernel
def t140431 : CertTree := (.conflictDup 2 4 5 8)
theorem t140431_ok : checkTreeNode 12 85 12 [1,6,11,5,0,3,9,4,0,8,2] [] [] t140431 = true := by
  decide +kernel
def t140430 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t140430_ok : checkTreeNode 12 85 12 [1,6,0,5,0,3,9,4,0,8,2] [11] [] t140430 = true := by
  decide +kernel
def t140429 : CertTree := (.advance 4 6 t174349)
theorem t140429_ok : checkTreeNode 12 85 12 [1,6,0,5,9,3,0,4,11,8,2] [] [] t140429 = true := by
  dsimp only [t140429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174349_ok]
  decide +kernel
def t140428 : CertTree := (.conflictDup 3 5 5 7)
theorem t140428_ok : checkTreeNode 12 85 12 [1,6,0,5,9,3,11,4,0,8,2] [] [] t140428 = true := by
  decide +kernel
def t140427 : CertTree := (.conflictDup 1 3 3 6)
theorem t140427_ok : checkTreeNode 12 85 12 [1,6,11,5,9,3,0,4,0,8,2] [] [] t140427 = true := by
  decide +kernel
def t140426 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t140426_ok : checkTreeNode 12 85 12 [1,6,0,5,9,3,0,4,0,8,2] [11] [] t140426 = true := by
  decide +kernel
def t140425 : CertTree := (.advance 7 9 t174348)
theorem t140425_ok : checkTreeNode 12 85 12 [1,6,0,5,10,3,0,4,8,9,2] [] [] t140425 = true := by
  dsimp only [t140425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174348_ok]
  decide +kernel
def t140424 : CertTree := (.conflictDup 1 4 7 10)
theorem t140424_ok : checkTreeNode 12 85 12 [1,9,5,7,0,3,0,4,11,6,2] [] [] t140424 = true := by
  decide +kernel
def t140423 : CertTree := (.conflictDup 0 3 6 8)
theorem t140423_ok : checkTreeNode 12 85 12 [1,9,5,7,0,3,11,4,0,6,2] [] [] t140423 = true := by
  decide +kernel
def t140422 : CertTree := (.conflictDup 1 3 4 6)
theorem t140422_ok : checkTreeNode 12 85 12 [1,9,5,7,11,3,0,4,0,6,2] [] [] t140422 = true := by
  decide +kernel
def t140421 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t140421_ok : checkTreeNode 12 85 12 [1,9,5,7,0,3,0,4,0,6,2] [11] [] t140421 = true := by
  decide +kernel
def t101575 : CertTree := (.branch false t140442 [(4,t140443),(6,t140444),(8,t140445)])
theorem t101575_ok : checkTreeNode 12 85 11 [1,9,7,5,0,3,0,4,0,6,2] [] [] t101575 = true := by
  dsimp only [t101575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140442_ok,t140443_ok,t140444_ok,t140445_ok]
  decide +kernel
def t101574 : CertTree := (.branch false t140438 [(2,t140439),(6,t140440),(9,t140441)])
theorem t101574_ok : checkTreeNode 12 85 11 [1,7,0,5,9,3,0,4,6,0,2] [] [] t101574 = true := by
  dsimp only [t101574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140438_ok,t140439_ok,t140440_ok,t140441_ok]
  decide +kernel
def t101573 : CertTree := (.branch false t140434 [(2,t140435),(4,t140436),(6,t140437)])
theorem t101573_ok : checkTreeNode 12 85 11 [1,6,0,5,0,3,0,4,9,8,2] [] [] t101573 = true := by
  dsimp only [t101573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140434_ok,t140435_ok,t140436_ok,t140437_ok]
  decide +kernel
def t101572 : CertTree := (.branch false t140430 [(2,t140431),(4,t140432),(8,t140433)])
theorem t101572_ok : checkTreeNode 12 85 11 [1,6,0,5,0,3,9,4,0,8,2] [] [] t101572 = true := by
  dsimp only [t101572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140430_ok,t140431_ok,t140432_ok,t140433_ok]
  decide +kernel
def t101571 : CertTree := (.branch false t140426 [(2,t140427),(6,t140428),(8,t140429)])
theorem t101571_ok : checkTreeNode 12 85 11 [1,6,0,5,9,3,0,4,0,8,2] [] [] t101571 = true := by
  dsimp only [t101571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140426_ok,t140427_ok,t140428_ok,t140429_ok]
  decide +kernel
def t101570 : CertTree := (.conflictDup 5 8 8 10)
theorem t101570_ok : checkTreeNode 12 85 11 [1,6,0,5,0,3,10,4,8,9,2] [] [] t101570 = true := by
  decide +kernel
def t101569 : CertTree := (.advance 9 11 t140425)
theorem t101569_ok : checkTreeNode 12 85 11 [1,6,0,5,10,3,0,4,8,9,2] [] [] t101569 = true := by
  dsimp only [t101569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140425_ok]
  decide +kernel
def t101568 : CertTree := (.conflictDup 0 3 8 10)
theorem t101568_ok : checkTreeNode 12 85 11 [1,6,10,5,0,3,0,4,8,9,2] [] [] t101568 = true := by
  decide +kernel
def t101567 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t101567_ok : checkTreeNode 12 85 11 [1,6,0,5,0,3,0,4,8,9,2] [10] [] t101567 = true := by
  decide +kernel
def t101566 : CertTree := (.branch false t140421 [(4,t140422),(6,t140423),(8,t140424)])
theorem t101566_ok : checkTreeNode 12 85 11 [1,9,5,7,0,3,0,4,0,6,2] [] [] t101566 = true := by
  dsimp only [t101566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140421_ok,t140422_ok,t140423_ok,t140424_ok]
  decide +kernel
def t101565 : CertTree := (.conflictDup 1 3 9 11)
theorem t101565_ok : checkTreeNode 12 85 11 [1,7,5,0,6,3,0,4,0,10,2] [] [] t101565 = true := by
  decide +kernel
def t101564 : CertTree := (.dual 10 [(1,p 0xb96a48b520992730839468c41852082902),(2,p 0xb52839ce)] [])
theorem t101564_ok : checkTreeNode 12 85 11 [1,7,5,0,6,3,0,4,10,0,2] [] [] t101564 = true := by
  decide +kernel
def t101563 : CertTree := (.conflictDup 0 3 5 7)
theorem t101563_ok : checkTreeNode 12 85 11 [1,7,5,0,6,3,10,4,0,0,2] [] [] t101563 = true := by
  decide +kernel
def t101562 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t101562_ok : checkTreeNode 12 85 11 [1,7,5,10,6,3,0,4,0,0,2] [] [] t101562 = true := by
  decide +kernel
def t101561 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t101561_ok : checkTreeNode 12 85 11 [1,7,5,0,6,3,0,4,0,0,2] [10] [] t101561 = true := by
  decide +kernel
def t63636 : CertTree := (.conflictDup 3 6 8 10)
theorem t63636_ok : checkTreeNode 12 85 10 [1,0,0,5,7,3,0,4,9,6,2] [] [] t63636 = true := by
  decide +kernel
def t63635 : CertTree := (.conflictDup 3 5 5 7)
theorem t63635_ok : checkTreeNode 12 85 10 [1,0,0,5,7,3,9,4,0,6,2] [] [] t63635 = true := by
  decide +kernel
def t63634 : CertTree := (.dual 10001 [(536,p 0x2e5a505c939841ca1ce4162882),(357,p 0x2e5a504c839841ca1ce4162882),(357,p 0xb9694111ce6162882)] [])
theorem t63634_ok : checkTreeNode 12 85 10 [1,0,9,5,7,3,0,4,0,6,2] [] [] t63634 = true := by
  decide +kernel
def t63633 : CertTree := (.conflictDup 0 2 4 6)
theorem t63633_ok : checkTreeNode 12 85 10 [1,9,0,5,7,3,0,4,0,6,2] [] [] t63633 = true := by
  decide +kernel
def t63632 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t63632_ok : checkTreeNode 12 85 10 [1,0,0,5,7,3,0,4,0,6,2] [9] [] t63632 = true := by
  decide +kernel
def t63631 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t63631_ok : checkTreeNode 12 85 10 [1,0,7,5,0,3,0,4,9,6,2] [] [] t63631 = true := by
  decide +kernel
def t63630 : CertTree := (.conflictDup 2 4 5 7)
theorem t63630_ok : checkTreeNode 12 85 10 [1,0,7,5,0,3,9,4,0,6,2] [] [] t63630 = true := by
  decide +kernel
def t63629 : CertTree := (.conflictDup 2 4 4 6)
theorem t63629_ok : checkTreeNode 12 85 10 [1,0,7,5,9,3,0,4,0,6,2] [] [] t63629 = true := by
  decide +kernel
def t63628 : CertTree := (.advance 0 2 t101575)
theorem t63628_ok : checkTreeNode 12 85 10 [1,9,7,5,0,3,0,4,0,6,2] [] [] t63628 = true := by
  dsimp only [t63628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101575_ok]
  decide +kernel
def t63627 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t63627_ok : checkTreeNode 12 85 10 [1,0,7,5,0,3,0,4,0,6,2] [9] [] t63627 = true := by
  decide +kernel
def t63626 : CertTree := (.dual 20 [(3,p 0x1320e61a314824418820c2),(1,p 0x2641cc34629020c6),(4,p 0x294a)] [])
theorem t63626_ok : checkTreeNode 12 85 10 [1,7,0,5,0,3,0,4,6,9,2] [] [] t63626 = true := by
  decide +kernel
def t63625 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t63625_ok : checkTreeNode 12 85 10 [1,7,0,5,0,3,9,4,6,0,2] [] [] t63625 = true := by
  decide +kernel
def t63624 : CertTree := (.advance 7 9 t101574)
theorem t63624_ok : checkTreeNode 12 85 10 [1,7,0,5,9,3,0,4,6,0,2] [] [] t63624 = true := by
  dsimp only [t63624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101574_ok]
  decide +kernel
def t63623 : CertTree := (.dual 10001 [(455,p 0xb96a48b520992730f18a40c51852882942),(454,p 0x2e5a922d482641cc3462902946),(909,p 0x172d4914a41320e61a3148)] [])
theorem t63623_ok : checkTreeNode 12 85 10 [1,7,9,5,0,3,0,4,6,0,2] [] [] t63623 = true := by
  decide +kernel
def t63622 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t63622_ok : checkTreeNode 12 85 10 [1,7,0,5,0,3,0,4,6,0,2] [9] [] t63622 = true := by
  decide +kernel
def t63621 : CertTree := (.advance 9 11 t101573)
theorem t63621_ok : checkTreeNode 12 85 10 [1,6,0,5,0,3,0,4,9,8,2] [] [] t63621 = true := by
  dsimp only [t63621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101573_ok]
  decide +kernel
def t63620 : CertTree := (.advance 9 11 t101572)
theorem t63620_ok : checkTreeNode 12 85 10 [1,6,0,5,0,3,9,4,0,8,2] [] [] t63620 = true := by
  dsimp only [t63620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101572_ok]
  decide +kernel
def t63619 : CertTree := (.advance 9 11 t101571)
theorem t63619_ok : checkTreeNode 12 85 10 [1,6,0,5,9,3,0,4,0,8,2] [] [] t63619 = true := by
  dsimp only [t63619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101571_ok]
  decide +kernel
def t63618 : CertTree := (.dual 4 [(1,p 0xb92941120e61a3148)] [])
theorem t63618_ok : checkTreeNode 12 85 10 [1,6,9,5,0,3,0,4,0,8,2] [] [] t63618 = true := by
  decide +kernel
def t63617 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t63617_ok : checkTreeNode 12 85 10 [1,6,0,5,0,3,0,4,0,8,2] [9] [] t63617 = true := by
  decide +kernel
def t63616 : CertTree := (.branch false t101567 [(2,t101568),(4,t101569),(6,t101570)])
theorem t63616_ok : checkTreeNode 12 85 10 [1,6,0,5,0,3,0,4,8,9,2] [] [] t63616 = true := by
  dsimp only [t63616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101567_ok,t101568_ok,t101569_ok,t101570_ok]
  decide +kernel
def t63615 : CertTree := (.conflictDup 5 7 7 9)
theorem t63615_ok : checkTreeNode 12 85 10 [1,6,0,5,0,3,9,4,8,0,2] [] [] t63615 = true := by
  decide +kernel
def t63614 : CertTree := (.conflictDup 4 6 7 9)
theorem t63614_ok : checkTreeNode 12 85 10 [1,6,0,5,9,3,0,4,8,0,2] [] [] t63614 = true := by
  decide +kernel
def t63613 : CertTree := (.dual 10001 [(455,p 0xb96a48b520992730f18a40c51852882942),(454,p 0x2e5a922d482641cc3462902946),(909,p 0x172d4914a41320e61a3148)] [])
theorem t63613_ok : checkTreeNode 12 85 10 [1,6,9,5,0,3,0,4,8,0,2] [] [] t63613 = true := by
  decide +kernel
def t63612 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t63612_ok : checkTreeNode 12 85 10 [1,6,0,5,0,3,0,4,8,0,2] [9] [] t63612 = true := by
  decide +kernel
def t63611 : CertTree := (.conflictDup 5 7 9 11)
theorem t63611_ok : checkTreeNode 12 85 10 [1,6,0,5,0,3,8,4,0,9,2] [] [] t63611 = true := by
  decide +kernel
def t63610 : CertTree := (.dual 16 [(1,p 0xb96a48b5205a8e2d4626414834418820c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t63610_ok : checkTreeNode 12 85 10 [1,6,0,5,0,3,8,4,9,0,2] [] [] t63610 = true := by
  decide +kernel
def t63609 : CertTree := (.conflictDup 4 6 6 8)
theorem t63609_ok : checkTreeNode 12 85 10 [1,6,0,5,9,3,8,4,0,0,2] [] [] t63609 = true := by
  decide +kernel
def t63608 : CertTree := (.conflictDup 1 3 5 8)
theorem t63608_ok : checkTreeNode 12 85 10 [1,6,9,5,0,3,8,4,0,0,2] [] [] t63608 = true := by
  decide +kernel
def t63607 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t63607_ok : checkTreeNode 12 85 10 [1,6,0,5,0,3,8,4,0,0,2] [9] [] t63607 = true := by
  decide +kernel
def t63606 : CertTree := (.conflictDup 4 6 9 11)
theorem t63606_ok : checkTreeNode 12 85 10 [1,6,0,5,8,3,0,4,0,9,2] [] [] t63606 = true := by
  decide +kernel
def t63605 : CertTree := (.conflictDup 3 5 7 9)
theorem t63605_ok : checkTreeNode 12 85 10 [1,6,0,5,8,3,0,4,9,0,2] [] [] t63605 = true := by
  decide +kernel
def t63604 : CertTree := (.conflictDup 3 5 6 8)
theorem t63604_ok : checkTreeNode 12 85 10 [1,6,0,5,8,3,9,4,0,0,2] [] [] t63604 = true := by
  decide +kernel
def t63603 : CertTree := (.conflictDup 0 3 3 6)
theorem t63603_ok : checkTreeNode 12 85 10 [1,6,9,5,8,3,0,4,0,0,2] [] [] t63603 = true := by
  decide +kernel
def t63602 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t63602_ok : checkTreeNode 12 85 10 [1,6,0,5,8,3,0,4,0,0,2] [9] [] t63602 = true := by
  decide +kernel
def t63601 : CertTree := (.dual 10 [(2,p 0x1120e60e728d14830e1882),(1,p 0xa1082)] [])
theorem t63601_ok : checkTreeNode 12 85 10 [1,0,5,0,7,3,0,4,9,6,2] [] [] t63601 = true := by
  decide +kernel
def t63600 : CertTree := (.dual 9999 [(597,p 0x5cb4a05a4e2d2616929120831a3082),(149,p 0x5cb4a04a4e18840e1882),(1194,p 0xa1082)] [])
theorem t63600_ok : checkTreeNode 12 85 10 [1,0,5,0,7,3,9,4,0,6,2] [] [] t63600 = true := by
  decide +kernel
def t63599 : CertTree := (.dual 10001 [(278,p 0x2e5a505c939841ca1ce4162882),(555,p 0x172d282641cc1ce5162882),(556,p 0x172d282241cc1ce5122082)] [])
theorem t63599_ok : checkTreeNode 12 85 10 [1,0,5,9,7,3,0,4,0,6,2] [] [] t63599 = true := by
  decide +kernel
def t63598 : CertTree := (.conflictDup 0 2 4 6)
theorem t63598_ok : checkTreeNode 12 85 10 [1,9,5,0,7,3,0,4,0,6,2] [] [] t63598 = true := by
  decide +kernel
def t63597 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t63597_ok : checkTreeNode 12 85 10 [1,0,5,0,7,3,0,4,0,6,2] [9] [] t63597 = true := by
  decide +kernel
def t63596 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t63596_ok : checkTreeNode 12 85 10 [1,0,5,7,0,3,0,4,9,6,2] [] [] t63596 = true := by
  decide +kernel
def t63595 : CertTree := (.conflictDup 2 4 5 7)
theorem t63595_ok : checkTreeNode 12 85 10 [1,0,5,7,0,3,9,4,0,6,2] [] [] t63595 = true := by
  decide +kernel
def t63594 : CertTree := (.conflictDup 2 4 4 6)
theorem t63594_ok : checkTreeNode 12 85 10 [1,0,5,7,9,3,0,4,0,6,2] [] [] t63594 = true := by
  decide +kernel
def t63593 : CertTree := (.advance 0 2 t101566)
theorem t63593_ok : checkTreeNode 12 85 10 [1,9,5,7,0,3,0,4,0,6,2] [] [] t63593 = true := by
  dsimp only [t63593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101566_ok]
  decide +kernel
def t63592 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t63592_ok : checkTreeNode 12 85 10 [1,0,5,7,0,3,0,4,0,6,2] [9] [] t63592 = true := by
  decide +kernel
def t63591 : CertTree := (.branch false t101561 [(3,t101562),(6,t101563),(8,t101564),(9,t101565)])
theorem t63591_ok : checkTreeNode 12 85 10 [1,7,5,0,6,3,0,4,0,0,2] [] [] t63591 = true := by
  dsimp only [t63591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101561_ok,t101562_ok,t101563_ok,t101564_ok,t101565_ok]
  decide +kernel
def t63590 : CertTree := (.dual 2 [(1,p 0x3c73986922106)] [])
theorem t63590_ok : checkTreeNode 12 85 10 [1,6,5,0,0,3,0,4,9,8,2] [] [] t63590 = true := by
  decide +kernel
def t63589 : CertTree := (.conflictDup 0 3 5 7)
theorem t63589_ok : checkTreeNode 12 85 10 [1,6,5,0,0,3,9,4,0,8,2] [] [] t63589 = true := by
  decide +kernel
def t63588 : CertTree := (.conflictDup 0 3 4 6)
theorem t63588_ok : checkTreeNode 12 85 10 [1,6,5,0,9,3,0,4,0,8,2] [] [] t63588 = true := by
  decide +kernel
def t63587 : CertTree := (.dual 10000 [(476,p 0x172d282241cc3c62903146),(476,p 0x172d282241cc3462902946),(1429,p 0xa92941120e61a2948)] [])
theorem t63587_ok : checkTreeNode 12 85 10 [1,6,5,9,0,3,0,4,0,8,2] [] [] t63587 = true := by
  decide +kernel
def t63586 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t63586_ok : checkTreeNode 12 85 10 [1,6,5,0,0,3,0,4,0,8,2] [9] [] t63586 = true := by
  decide +kernel
def t33964 : CertTree := (.branch false t63632 [(1,t63633),(2,t63634),(6,t63635),(8,t63636)])
theorem t33964_ok : checkTreeNode 12 85 9 [1,0,0,5,7,3,0,4,0,6,2] [] [] t33964 = true := by
  dsimp only [t33964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63632_ok,t63633_ok,t63634_ok,t63635_ok,t63636_ok]
  decide +kernel
def t33963 : CertTree := (.branch false t63627 [(1,t63628),(4,t63629),(6,t63630),(8,t63631)])
theorem t33963_ok : checkTreeNode 12 85 9 [1,0,7,5,0,3,0,4,0,6,2] [] [] t33963 = true := by
  dsimp only [t33963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63627_ok,t63628_ok,t63629_ok,t63630_ok,t63631_ok]
  decide +kernel
def t33962 : CertTree := (.branch false t63622 [(2,t63623),(4,t63624),(6,t63625),(9,t63626)])
theorem t33962_ok : checkTreeNode 12 85 9 [1,7,0,5,0,3,0,4,6,0,2] [] [] t33962 = true := by
  dsimp only [t33962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63622_ok,t63623_ok,t63624_ok,t63625_ok,t63626_ok]
  decide +kernel
def t33961 : CertTree := (.dual 10002 [(357,p 0x172ce62241481ca31a3082),(179,p 0x1320e61e314814a3122082),(893,p 0x890730d18a4122082)] [])
theorem t33961_ok : checkTreeNode 12 85 9 [1,0,6,5,0,3,0,4,8,7,2] [] [] t33961 = true := by
  decide +kernel
def t33960 : CertTree := (.conflictDup 2 4 5 7)
theorem t33960_ok : checkTreeNode 12 85 9 [1,0,6,5,0,3,8,4,0,7,2] [] [] t33960 = true := by
  decide +kernel
def t33959 : CertTree := (.conflictDup 2 4 4 6)
theorem t33959_ok : checkTreeNode 12 85 9 [1,0,6,5,8,3,0,4,0,7,2] [] [] t33959 = true := by
  decide +kernel
def t33958 : CertTree := (.conflictDup 0 2 9 11)
theorem t33958_ok : checkTreeNode 12 85 9 [1,8,6,5,0,3,0,4,0,7,2] [] [] t33958 = true := by
  decide +kernel
def t33957 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t33957_ok : checkTreeNode 12 85 9 [1,0,6,5,0,3,0,4,0,7,2] [8] [] t33957 = true := by
  decide +kernel
def t33956 : CertTree := (.branch false t63617 [(2,t63618),(4,t63619),(6,t63620),(8,t63621)])
theorem t33956_ok : checkTreeNode 12 85 9 [1,6,0,5,0,3,0,4,0,8,2] [] [] t33956 = true := by
  dsimp only [t33956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63617_ok,t63618_ok,t63619_ok,t63620_ok,t63621_ok]
  decide +kernel
def t33955 : CertTree := (.branch false t63612 [(2,t63613),(4,t63614),(6,t63615),(9,t63616)])
theorem t33955_ok : checkTreeNode 12 85 9 [1,6,0,5,0,3,0,4,8,0,2] [] [] t33955 = true := by
  dsimp only [t33955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63612_ok,t63613_ok,t63614_ok,t63615_ok,t63616_ok]
  decide +kernel
def t33954 : CertTree := (.branch false t63607 [(2,t63608),(4,t63609),(8,t63610),(9,t63611)])
theorem t33954_ok : checkTreeNode 12 85 9 [1,6,0,5,0,3,8,4,0,0,2] [] [] t33954 = true := by
  dsimp only [t33954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63607_ok,t63608_ok,t63609_ok,t63610_ok,t63611_ok]
  decide +kernel
def t33953 : CertTree := (.branch false t63602 [(2,t63603),(6,t63604),(8,t63605),(9,t63606)])
theorem t33953_ok : checkTreeNode 12 85 9 [1,6,0,5,8,3,0,4,0,0,2] [] [] t33953 = true := by
  dsimp only [t33953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63602_ok,t63603_ok,t63604_ok,t63605_ok,t63606_ok]
  decide +kernel
def t33952 : CertTree := (.dual 16 [(1,p 0x5d72d282241cc3462903146),(1,p 0x2eb92941120e61a3148),(1,p 0x2eb92941120e61a2948),(1,p 0x2e992941120e61a2948)] [])
theorem t33952_ok : checkTreeNode 12 85 9 [1,6,8,5,0,3,0,4,0,0,2] [] [] t33952 = true := by
  decide +kernel
def t33951 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t33951_ok : checkTreeNode 12 85 9 [1,6,0,5,0,3,0,4,0,0,2] [8] [] t33951 = true := by
  decide +kernel
def t33950 : CertTree := (.branch false t63597 [(1,t63598),(3,t63599),(6,t63600),(8,t63601)])
theorem t33950_ok : checkTreeNode 12 85 9 [1,0,5,0,7,3,0,4,0,6,2] [] [] t33950 = true := by
  dsimp only [t33950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63597_ok,t63598_ok,t63599_ok,t63600_ok,t63601_ok]
  decide +kernel
def t33949 : CertTree := (.branch false t63592 [(1,t63593),(4,t63594),(6,t63595),(8,t63596)])
theorem t33949_ok : checkTreeNode 12 85 9 [1,0,5,7,0,3,0,4,0,6,2] [] [] t33949 = true := by
  dsimp only [t33949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63592_ok,t63593_ok,t63594_ok,t63595_ok,t63596_ok]
  decide +kernel
def t33948 : CertTree := (.advance 4 6 t63591)
theorem t33948_ok : checkTreeNode 12 85 9 [1,7,5,0,6,3,0,4,0,0,2] [] [] t33948 = true := by
  dsimp only [t33948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63591_ok]
  decide +kernel
def t33947 : CertTree := (.dual 10002 [(357,p 0x172ce62241481ca31a3082),(179,p 0x1320e61e314814a3122082),(893,p 0x890730d18a4122082)] [])
theorem t33947_ok : checkTreeNode 12 85 9 [1,0,5,6,0,3,0,4,8,7,2] [] [] t33947 = true := by
  decide +kernel
def t33946 : CertTree := (.conflictDup 2 4 5 7)
theorem t33946_ok : checkTreeNode 12 85 9 [1,0,5,6,0,3,8,4,0,7,2] [] [] t33946 = true := by
  decide +kernel
def t33945 : CertTree := (.conflictDup 2 4 4 6)
theorem t33945_ok : checkTreeNode 12 85 9 [1,0,5,6,8,3,0,4,0,7,2] [] [] t33945 = true := by
  decide +kernel
def t33944 : CertTree := (.conflictDup 0 2 9 11)
theorem t33944_ok : checkTreeNode 12 85 9 [1,8,5,6,0,3,0,4,0,7,2] [] [] t33944 = true := by
  decide +kernel
def t33943 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t33943_ok : checkTreeNode 12 85 9 [1,0,5,6,0,3,0,4,0,7,2] [8] [] t33943 = true := by
  decide +kernel
def t33942 : CertTree := (.branch false t63586 [(3,t63587),(4,t63588),(6,t63589),(8,t63590)])
theorem t33942_ok : checkTreeNode 12 85 9 [1,6,5,0,0,3,0,4,0,8,2] [] [] t33942 = true := by
  dsimp only [t33942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63586_ok,t63587_ok,t63588_ok,t63589_ok,t63590_ok]
  decide +kernel
def t33941 : CertTree := (.conflictDup 0 3 7 9)
theorem t33941_ok : checkTreeNode 12 85 9 [1,6,5,0,0,3,0,4,8,0,2] [] [] t33941 = true := by
  decide +kernel
def t33940 : CertTree := (.conflictDup 0 3 6 8)
theorem t33940_ok : checkTreeNode 12 85 9 [1,6,5,0,0,3,8,4,0,0,2] [] [] t33940 = true := by
  decide +kernel
def t33939 : CertTree := (.conflictDup 1 3 4 6)
theorem t33939_ok : checkTreeNode 12 85 9 [1,6,5,0,8,3,0,4,0,0,2] [] [] t33939 = true := by
  decide +kernel
def t33938 : CertTree := (.dual 16 [(1,p 0x5d72d282241cc3462903146),(1,p 0x2eb92941120e61a3148),(1,p 0x2eb92941120e61a2948),(1,p 0x2e992941120e61a2948)] [])
theorem t33938_ok : checkTreeNode 12 85 9 [1,6,5,8,0,3,0,4,0,0,2] [] [] t33938 = true := by
  decide +kernel
def t33937 : CertTree := (.dual 48 [(2,p 0x2eb96941724e62278c41852082902),(1,p 0x2eb96941320e61e68a41842082102),(2,p 0x2eb96941120e61e68841842082102),(3,p 0xb9694911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t33937_ok : checkTreeNode 12 85 9 [1,6,5,0,0,3,0,4,0,0,2] [8] [] t33937 = true := by
  decide +kernel
def t17102 : CertTree := (.dual 10000 [(417,p 0x2649cc3c62905922082),(416,p 0x2641cc3c62905922082),(417,p 0x2641cc3462904922082),(833,p 0x2239cc34629048a1082),(417,p 0xa1082)] [])
theorem t17102_ok : checkTreeNode 12 85 8 [1,0,0,5,0,3,0,4,7,6,2] [] [] t17102 = true := by
  decide +kernel
def t17101 : CertTree := (.dual 9998 [(333,p 0xb96940b49c5a4c44829079a3082),(500,p 0xb96940b49c5a4c4482906922082),(834,p 0x48a1082),(1000,p 0xa1082)] [])
theorem t17101_ok : checkTreeNode 12 85 8 [1,0,0,5,0,3,7,4,0,6,2] [] [] t17101 = true := by
  decide +kernel
def t17100 : CertTree := (.advance 9 11 t33964)
theorem t17100_ok : checkTreeNode 12 85 8 [1,0,0,5,7,3,0,4,0,6,2] [] [] t17100 = true := by
  dsimp only [t17100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33964_ok]
  decide +kernel
def t17099 : CertTree := (.advance 9 11 t33963)
theorem t17099_ok : checkTreeNode 12 85 8 [1,0,7,5,0,3,0,4,0,6,2] [] [] t17099 = true := by
  dsimp only [t17099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33963_ok]
  decide +kernel
def t17098 : CertTree := (.conflictDup 0 2 9 11)
theorem t17098_ok : checkTreeNode 12 85 8 [1,7,0,5,0,3,0,4,0,6,2] [] [] t17098 = true := by
  decide +kernel
def t17097 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t17097_ok : checkTreeNode 12 85 8 [1,0,0,5,0,3,0,4,0,6,2] [7] [] t17097 = true := by
  decide +kernel
def t17096 : CertTree := (.dual 10000 [(417,p 0x2649cc3c62905922082),(416,p 0x2641cc3c62905922082),(417,p 0x2641cc3462904922082),(833,p 0x2239cc34629048a1082),(417,p 0xa1082)] [])
theorem t17096_ok : checkTreeNode 12 85 8 [1,0,0,5,0,3,0,4,6,7,2] [] [] t17096 = true := by
  decide +kernel
def t17095 : CertTree := (.conflictDup 5 7 7 9)
theorem t17095_ok : checkTreeNode 12 85 8 [1,0,0,5,0,3,7,4,6,0,2] [] [] t17095 = true := by
  decide +kernel
def t17094 : CertTree := (.conflictDup 4 6 7 9)
theorem t17094_ok : checkTreeNode 12 85 8 [1,0,0,5,7,3,0,4,6,0,2] [] [] t17094 = true := by
  decide +kernel
def t17093 : CertTree := (.dual 6 [(1,p 0x172d4916a41320e61e314814a3122082)] [])
theorem t17093_ok : checkTreeNode 12 85 8 [1,0,7,5,0,3,0,4,6,0,2] [] [] t17093 = true := by
  decide +kernel
def t17092 : CertTree := (.advance 0 2 t33962)
theorem t17092_ok : checkTreeNode 12 85 8 [1,7,0,5,0,3,0,4,6,0,2] [] [] t17092 = true := by
  dsimp only [t17092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33962_ok]
  decide +kernel
def t17091 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc4472906962882),(1,p 0x2e5a922d482641cc3c62905922082),(2,p 0x2e5a922d482241cc3c62904922082),(3,p 0x172d492239cc34529038e1882),(1,p 0xb52839ce14a50a1082)] [])
theorem t17091_ok : checkTreeNode 12 85 8 [1,0,0,5,0,3,0,4,6,0,2] [7] [] t17091 = true := by
  decide +kernel
def t17090 : CertTree := (.branch false t33957 [(1,t33958),(4,t33959),(6,t33960),(8,t33961)])
theorem t17090_ok : checkTreeNode 12 85 8 [1,0,6,5,0,3,0,4,0,7,2] [] [] t17090 = true := by
  dsimp only [t17090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33957_ok,t33958_ok,t33959_ok,t33960_ok,t33961_ok]
  decide +kernel
def t17089 : CertTree := (.conflictDup 2 4 7 9)
theorem t17089_ok : checkTreeNode 12 85 8 [1,0,6,5,0,3,0,4,7,0,2] [] [] t17089 = true := by
  decide +kernel
def t17088 : CertTree := (.conflictDup 2 4 6 8)
theorem t17088_ok : checkTreeNode 12 85 8 [1,0,6,5,0,3,7,4,0,0,2] [] [] t17088 = true := by
  decide +kernel
def t17087 : CertTree := (.dual 48 [(2,p 0xbae5a505c939841ca1ce4162882),(1,p 0x5d72d282641cc1ce5122082),(2,p 0x5d72d282241cc1ce5122082),(3,p 0xb9694911ce60e1882),(1,p 0x5a941ce70a1082)] [])
theorem t17087_ok : checkTreeNode 12 85 8 [1,0,6,5,7,3,0,4,0,0,2] [] [] t17087 = true := by
  decide +kernel
def t17086 : CertTree := (.dual 10001 [(1667,p 0x5d725282241cc3462902946),(833,p 0xbae4a50448398314a)] [])
theorem t17086_ok : checkTreeNode 12 85 8 [1,7,6,5,0,3,0,4,0,0,2] [] [] t17086 = true := by
  decide +kernel
def t17085 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394818a3162882),(1,p 0x2eb96941320e61e314814a3122082),(2,p 0x175cb4a0890730f18a4122082),(3,p 0x5cb4a488e730d14a40e1882),(1,p 0xb52839ce14a50a1082)] [])
theorem t17085_ok : checkTreeNode 12 85 8 [1,0,6,5,0,3,0,4,0,0,2] [7] [] t17085 = true := by
  decide +kernel
def t17084 : CertTree := (.branch false t33951 [(2,t33952),(4,t33953),(6,t33954),(8,t33955),(9,t33956)])
theorem t17084_ok : checkTreeNode 12 85 8 [1,6,0,5,0,3,0,4,0,0,2] [] [] t17084 = true := by
  dsimp only [t17084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33951_ok,t33952_ok,t33953_ok,t33954_ok,t33955_ok,t33956_ok]
  decide +kernel
def t17083 : CertTree := (.dual 10000 [(556,p 0x2641cc3cd1483122082),(555,p 0x2641cc3cd14830e1882),(1111,p 0x2239cc34b10830e1882)] [])
theorem t17083_ok : checkTreeNode 12 85 8 [1,0,5,0,0,3,0,4,7,6,2] [] [] t17083 = true := by
  decide +kernel
def t17082 : CertTree := (.dual 9998 [(312,p 0xb96940b49c5a4c44f1c83162882),(417,p 0xb96940b49c5a4c44f1883122082),(1250,p 0x4a5234910830e1882)] [])
theorem t17082_ok : checkTreeNode 12 85 8 [1,0,5,0,0,3,7,4,0,6,2] [] [] t17082 = true := by
  decide +kernel
def t17081 : CertTree := (.advance 9 11 t33950)
theorem t17081_ok : checkTreeNode 12 85 8 [1,0,5,0,7,3,0,4,0,6,2] [] [] t17081 = true := by
  dsimp only [t17081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33950_ok]
  decide +kernel
def t17080 : CertTree := (.advance 9 11 t33949)
theorem t17080_ok : checkTreeNode 12 85 8 [1,0,5,7,0,3,0,4,0,6,2] [] [] t17080 = true := by
  dsimp only [t17080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33949_ok]
  decide +kernel
def t17079 : CertTree := (.conflictDup 0 2 9 11)
theorem t17079_ok : checkTreeNode 12 85 8 [1,7,5,0,0,3,0,4,0,6,2] [] [] t17079 = true := by
  decide +kernel
def t17078 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t17078_ok : checkTreeNode 12 85 8 [1,0,5,0,0,3,0,4,0,6,2] [7] [] t17078 = true := by
  decide +kernel
def t17077 : CertTree := (.conflictDup 4 6 9 11)
theorem t17077_ok : checkTreeNode 12 85 8 [1,0,5,0,6,3,0,4,0,7,2] [] [] t17077 = true := by
  decide +kernel
def t17076 : CertTree := (.dual 8 [(1,p 0x172d4916a41324e610728d1883122082),(1,p 0x2d4a0a1082)] [])
theorem t17076_ok : checkTreeNode 12 85 8 [1,0,5,0,6,3,0,4,7,0,2] [] [] t17076 = true := by
  decide +kernel
def t17075 : CertTree := (.dual 10002 [(625,p 0x175cb4a05a4e2d2614929120831a3082),(938,p 0x1725290e1882)] [])
theorem t17075_ok : checkTreeNode 12 85 8 [1,0,5,0,6,3,7,4,0,0,2] [] [] t17075 = true := by
  decide +kernel
def t17074 : CertTree := (.dual 48 [(2,p 0xbae5a505c939841ca1ce4162882),(1,p 0x5d72d282641cc1ce5122082),(2,p 0x5d72d282241cc1ce5122082),(3,p 0xb9694911ce60e1882),(1,p 0x5a941ce70a1082)] [])
theorem t17074_ok : checkTreeNode 12 85 8 [1,0,5,7,6,3,0,4,0,0,2] [] [] t17074 = true := by
  decide +kernel
def t17073 : CertTree := (.advance 0 2 t33948)
theorem t17073_ok : checkTreeNode 12 85 8 [1,7,5,0,6,3,0,4,0,0,2] [] [] t17073 = true := by
  dsimp only [t17073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33948_ok]
  decide +kernel
def t17072 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f1883162882),(1,p 0x2eb96941320e60e728d1483122082),(2,p 0x2eb96941120e60e728d1083122082),(3,p 0x172d292239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t17072_ok : checkTreeNode 12 85 8 [1,0,5,0,6,3,0,4,0,0,2] [7] [] t17072 = true := by
  decide +kernel
def t17071 : CertTree := (.branch false t33943 [(1,t33944),(4,t33945),(6,t33946),(8,t33947)])
theorem t17071_ok : checkTreeNode 12 85 8 [1,0,5,6,0,3,0,4,0,7,2] [] [] t17071 = true := by
  dsimp only [t17071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33943_ok,t33944_ok,t33945_ok,t33946_ok,t33947_ok]
  decide +kernel
def t17070 : CertTree := (.conflictDup 2 4 7 9)
theorem t17070_ok : checkTreeNode 12 85 8 [1,0,5,6,0,3,0,4,7,0,2] [] [] t17070 = true := by
  decide +kernel
def t17069 : CertTree := (.conflictDup 2 4 6 8)
theorem t17069_ok : checkTreeNode 12 85 8 [1,0,5,6,0,3,7,4,0,0,2] [] [] t17069 = true := by
  decide +kernel
def t17068 : CertTree := (.dual 48 [(2,p 0xbae5a505c939841ca1ce4162882),(1,p 0x5d72d282641cc1ce5122082),(2,p 0x5d72d282241cc1ce5122082),(3,p 0xb9694911ce60e1882),(1,p 0x5a941ce70a1082)] [])
theorem t17068_ok : checkTreeNode 12 85 8 [1,0,5,6,7,3,0,4,0,0,2] [] [] t17068 = true := by
  decide +kernel
def t17067 : CertTree := (.dual 10001 [(1667,p 0x5d725282241cc3462902946),(833,p 0xbae4a50448398314a)] [])
theorem t17067_ok : checkTreeNode 12 85 8 [1,7,5,6,0,3,0,4,0,0,2] [] [] t17067 = true := by
  decide +kernel
def t17066 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394818a3162882),(1,p 0x2eb96941320e61e314814a3122082),(2,p 0x175cb4a0890730f18a4122082),(3,p 0x5cb4a488e730d14a40e1882),(1,p 0xb52839ce14a50a1082)] [])
theorem t17066_ok : checkTreeNode 12 85 8 [1,0,5,6,0,3,0,4,0,0,2] [7] [] t17066 = true := by
  decide +kernel
def t17065 : CertTree := (.branch false t33937 [(3,t33938),(4,t33939),(6,t33940),(8,t33941),(9,t33942)])
theorem t17065_ok : checkTreeNode 12 85 8 [1,6,5,0,0,3,0,4,0,0,2] [] [] t17065 = true := by
  dsimp only [t17065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33937_ok,t33938_ok,t33939_ok,t33940_ok,t33941_ok,t33942_ok]
  decide +kernel
def t7964 : CertTree := (.branch false t17097 [(1,t17098),(2,t17099),(4,t17100),(6,t17101),(8,t17102)])
theorem t7964_ok : checkTreeNode 12 85 7 [1,0,0,5,0,3,0,4,0,6,2] [] [] t7964 = true := by
  dsimp only [t7964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17097_ok,t17098_ok,t17099_ok,t17100_ok,t17101_ok,t17102_ok]
  decide +kernel
def t7963 : CertTree := (.branch false t17091 [(1,t17092),(2,t17093),(4,t17094),(6,t17095),(9,t17096)])
theorem t7963_ok : checkTreeNode 12 85 7 [1,0,0,5,0,3,0,4,6,0,2] [] [] t7963 = true := by
  dsimp only [t7963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17091_ok,t17092_ok,t17093_ok,t17094_ok,t17095_ok,t17096_ok]
  decide +kernel
def t7962 : CertTree := (.dual 9998 [(833,p 0x2eb96940b49c5a4c4482906962882),(834,p 0xb52848a1082)] [])
theorem t7962_ok : checkTreeNode 12 85 7 [1,0,0,5,0,3,6,4,0,0,2] [] [] t7962 = true := by
  decide +kernel
def t7961 : CertTree := (.dual 10000 [(278,p 0x2eb96941324e610728839069a3082),(555,p 0x2eb96941324e61072873906922082),(278,p 0x2eb96941320e61072873906922082),(93,p 0x5d725280a1082),(1018,p 0x1725290a1082)] [])
theorem t7961_ok : checkTreeNode 12 85 7 [1,0,0,5,6,3,0,4,0,0,2] [] [] t7961 = true := by
  decide +kernel
def t7960 : CertTree := (.branch false t17085 [(1,t17086),(4,t17087),(6,t17088),(8,t17089),(9,t17090)])
theorem t7960_ok : checkTreeNode 12 85 7 [1,0,6,5,0,3,0,4,0,0,2] [] [] t7960 = true := by
  dsimp only [t7960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17085_ok,t17086_ok,t17087_ok,t17088_ok,t17089_ok,t17090_ok]
  decide +kernel
def t7959 : CertTree := (.advance 0 2 t17084)
theorem t7959_ok : checkTreeNode 12 85 7 [1,6,0,5,0,3,0,4,0,0,2] [] [] t7959 = true := by
  dsimp only [t7959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17084_ok]
  decide +kernel
def t7958 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc4472906962882),(1,p 0x5d72d282641cc3c62905922082),(2,p 0x5d72d282241cc3c62904922082),(3,p 0x172d292239cc34529038e1882),(1,p 0xb52839ce14a50a1082)] [])
theorem t7958_ok : checkTreeNode 12 85 7 [1,0,0,5,0,3,0,4,0,0,2] [6] [] t7958 = true := by
  decide +kernel
def t7957 : CertTree := (.branch false t17078 [(1,t17079),(3,t17080),(4,t17081),(6,t17082),(8,t17083)])
theorem t7957_ok : checkTreeNode 12 85 7 [1,0,5,0,0,3,0,4,0,6,2] [] [] t7957 = true := by
  dsimp only [t7957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17078_ok,t17079_ok,t17080_ok,t17081_ok,t17082_ok,t17083_ok]
  decide +kernel
def t7956 : CertTree := (.dual 10000 [(769,p 0x2e5a922d482649cc44d1883122082),(385,p 0x2e5a922d482649cc3cd1483122082),(384,p 0x2e5a922d482239cc34910830e1882),(385,p 0x16a50d10840e1882)] [])
theorem t7956_ok : checkTreeNode 12 85 7 [1,0,5,0,0,3,0,4,6,0,2] [] [] t7956 = true := by
  decide +kernel
def t7955 : CertTree := (.dual 10000 [(273,p 0x2eb96940b49c5a4c4512083162882),(454,p 0x2eb96940b49c5a4c44d1883122082),(1273,p 0x2e4a5234910830e1882)] [])
theorem t7955_ok : checkTreeNode 12 85 7 [1,0,5,0,0,3,6,4,0,0,2] [] [] t7955 = true := by
  decide +kernel
def t7954 : CertTree := (.branch false t17072 [(1,t17073),(3,t17074),(6,t17075),(8,t17076),(9,t17077)])
theorem t7954_ok : checkTreeNode 12 85 7 [1,0,5,0,6,3,0,4,0,0,2] [] [] t7954 = true := by
  dsimp only [t7954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17072_ok,t17073_ok,t17074_ok,t17075_ok,t17076_ok,t17077_ok]
  decide +kernel
def t7953 : CertTree := (.branch false t17066 [(1,t17067),(4,t17068),(6,t17069),(8,t17070),(9,t17071)])
theorem t7953_ok : checkTreeNode 12 85 7 [1,0,5,6,0,3,0,4,0,0,2] [] [] t7953 = true := by
  dsimp only [t7953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17066_ok,t17067_ok,t17068_ok,t17069_ok,t17070_ok,t17071_ok]
  decide +kernel
def t7952 : CertTree := (.advance 0 2 t17065)
theorem t7952_ok : checkTreeNode 12 85 7 [1,6,5,0,0,3,0,4,0,0,2] [] [] t7952 = true := by
  dsimp only [t7952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17065_ok]
  decide +kernel
def t7951 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f1883162882),(1,p 0x5d72d282641cc3cd1483122082),(2,p 0x5d72d282241cc3cd1083122082),(3,p 0x5cb4a488e730d14840e1882),(1,p 0x2d4a0e738b10840a1082)] [])
theorem t7951_ok : checkTreeNode 12 85 7 [1,0,5,0,0,3,0,4,0,0,2] [6] [] t7951 = true := by
  decide +kernel
def t3046 : CertTree := (.branch false t7958 [(1,t7959),(2,t7960),(4,t7961),(6,t7962),(8,t7963),(9,t7964)])
theorem t3046_ok : checkTreeNode 12 85 6 [1,0,0,5,0,3,0,4,0,0,2] [] [] t3046 = true := by
  dsimp only [t3046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7958_ok,t7959_ok,t7960_ok,t7961_ok,t7962_ok,t7963_ok,t7964_ok]
  decide +kernel
def t3045 : CertTree := (.branch false t7951 [(1,t7952),(3,t7953),(4,t7954),(6,t7955),(8,t7956),(9,t7957)])
theorem t3045_ok : checkTreeNode 12 85 6 [1,0,5,0,0,3,0,4,0,0,2] [] [] t3045 = true := by
  dsimp only [t3045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7951_ok,t7952_ok,t7953_ok,t7954_ok,t7955_ok,t7956_ok,t7957_ok]
  decide +kernel
end Pure12L85
