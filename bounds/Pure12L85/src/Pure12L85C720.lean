import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210075 : CertTree := (.conflictDup 3 5 7 9)
theorem t210075_ok : checkTreeNode 12 85 16 [4,1,0,8,10,6,7,15,3,9,2] [] [] t210075 = true := by
  decide +kernel
def t210074 : CertTree := (.conflictDup 2 4 4 7)
theorem t210074_ok : checkTreeNode 12 85 16 [4,1,15,8,10,6,7,0,3,9,2] [] [] t210074 = true := by
  decide +kernel
def t210073 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t210073_ok : checkTreeNode 12 85 16 [4,1,0,8,10,6,7,0,3,9,2] [15] [] t210073 = true := by
  decide +kernel
def t210072 : CertTree := (.conflictDup 5 7 7 9)
theorem t210072_ok : checkTreeNode 12 85 16 [4,1,0,7,6,10,8,15,3,9,2] [] [] t210072 = true := by
  decide +kernel
def t210071 : CertTree := (.conflictDup 1 3 4 6)
theorem t210071_ok : checkTreeNode 12 85 16 [4,1,15,7,6,10,8,0,3,9,2] [] [] t210071 = true := by
  decide +kernel
def t210070 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t210070_ok : checkTreeNode 12 85 16 [4,1,0,7,6,10,8,0,3,9,2] [15] [] t210070 = true := by
  decide +kernel
def t207624 : CertTree := (.branch false t210073 [(2,t210074),(7,t210075)])
theorem t207624_ok : checkTreeNode 12 85 15 [4,1,0,8,10,6,7,0,3,9,2] [] [] t207624 = true := by
  dsimp only [t207624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210073_ok,t210074_ok,t210075_ok]
  decide +kernel
def t207623 : CertTree := (.conflictDup 4 7 7 11)
theorem t207623_ok : checkTreeNode 12 85 15 [4,1,0,7,12,6,9,14,3,8,2] [] [] t207623 = true := by
  decide +kernel
def t207622 : CertTree := (.conflictDup 1 3 5 7)
theorem t207622_ok : checkTreeNode 12 85 15 [4,1,14,7,12,6,9,0,3,8,2] [] [] t207622 = true := by
  decide +kernel
def t207621 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207621_ok : checkTreeNode 12 85 15 [4,1,0,7,12,6,9,0,3,8,2] [14] [] t207621 = true := by
  decide +kernel
def t207620 : CertTree := (.conflictDup 3 6 7 11)
theorem t207620_ok : checkTreeNode 12 85 15 [4,1,0,9,6,12,7,14,3,8,2] [] [] t207620 = true := by
  decide +kernel
def t207619 : CertTree := (.conflictDup 0 3 5 7)
theorem t207619_ok : checkTreeNode 12 85 15 [4,1,14,9,6,12,7,0,3,8,2] [] [] t207619 = true := by
  decide +kernel
def t207618 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207618_ok : checkTreeNode 12 85 15 [4,1,0,9,6,12,7,0,3,8,2] [14] [] t207618 = true := by
  decide +kernel
def t207617 : CertTree := (.branch false t210070 [(2,t210071),(7,t210072)])
theorem t207617_ok : checkTreeNode 12 85 15 [4,1,0,7,6,10,8,0,3,9,2] [] [] t207617 = true := by
  dsimp only [t207617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210070_ok,t210071_ok,t210072_ok]
  decide +kernel
def t200764 : CertTree := (.advance 8 11 t207624)
theorem t200764_ok : checkTreeNode 12 85 14 [4,1,0,8,10,6,7,0,3,9,2] [] [] t200764 = true := by
  dsimp only [t200764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207624_ok]
  decide +kernel
def t200763 : CertTree := (.branch false t207621 [(2,t207622),(7,t207623)])
theorem t200763_ok : checkTreeNode 12 85 14 [4,1,0,7,12,6,9,0,3,8,2] [] [] t200763 = true := by
  dsimp only [t200763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207621_ok,t207622_ok,t207623_ok]
  decide +kernel
def t200762 : CertTree := (.branch false t207618 [(2,t207619),(7,t207620)])
theorem t200762_ok : checkTreeNode 12 85 14 [4,1,0,9,6,12,7,0,3,8,2] [] [] t200762 = true := by
  dsimp only [t200762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207618_ok,t207619_ok,t207620_ok]
  decide +kernel
def t200761 : CertTree := (.advance 8 11 t207617)
theorem t200761_ok : checkTreeNode 12 85 14 [4,1,0,7,6,10,8,0,3,9,2] [] [] t200761 = true := by
  dsimp only [t200761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207617_ok]
  decide +kernel
def t184741 : CertTree := (.advance 5 7 t200764)
theorem t184741_ok : checkTreeNode 12 85 13 [4,1,0,8,10,6,7,0,3,9,2] [] [] t184741 = true := by
  dsimp only [t184741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200764_ok]
  decide +kernel
def t184740 : CertTree := (.conflictDup 5 7 7 9)
theorem t184740_ok : checkTreeNode 12 85 13 [4,1,0,7,0,6,9,12,3,8,2] [] [] t184740 = true := by
  decide +kernel
def t184739 : CertTree := (.advance 8 11 t200763)
theorem t184739_ok : checkTreeNode 12 85 13 [4,1,0,7,12,6,9,0,3,8,2] [] [] t184739 = true := by
  dsimp only [t184739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200763_ok]
  decide +kernel
def t184738 : CertTree := (.conflictDup 1 3 8 11)
theorem t184738_ok : checkTreeNode 12 85 13 [4,1,12,7,0,6,9,0,3,8,2] [] [] t184738 = true := by
  decide +kernel
def t184737 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t184737_ok : checkTreeNode 12 85 13 [4,1,0,7,0,6,9,0,3,8,2] [12] [] t184737 = true := by
  decide +kernel
def t184736 : CertTree := (.conflictDup 3 5 7 9)
theorem t184736_ok : checkTreeNode 12 85 13 [4,1,0,9,6,0,7,12,3,8,2] [] [] t184736 = true := by
  decide +kernel
def t184735 : CertTree := (.advance 8 11 t200762)
theorem t184735_ok : checkTreeNode 12 85 13 [4,1,0,9,6,12,7,0,3,8,2] [] [] t184735 = true := by
  dsimp only [t184735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200762_ok]
  decide +kernel
def t184734 : CertTree := (.conflictDup 1 3 8 11)
theorem t184734_ok : checkTreeNode 12 85 13 [4,1,12,9,6,0,7,0,3,8,2] [] [] t184734 = true := by
  decide +kernel
def t184733 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t184733_ok : checkTreeNode 12 85 13 [4,1,0,9,6,0,7,0,3,8,2] [12] [] t184733 = true := by
  decide +kernel
def t184732 : CertTree := (.advance 3 5 t200761)
theorem t184732_ok : checkTreeNode 12 85 13 [4,1,0,7,6,10,8,0,3,9,2] [] [] t184732 = true := by
  dsimp only [t184732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200761_ok]
  decide +kernel
def t155367 : CertTree := (.advance 8 10 t184741)
theorem t155367_ok : checkTreeNode 12 85 12 [4,1,0,8,10,6,7,0,3,9,2] [] [] t155367 = true := by
  dsimp only [t155367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184741_ok]
  decide +kernel
def t155366 : CertTree := (.branch false t184737 [(2,t184738),(4,t184739),(7,t184740)])
theorem t155366_ok : checkTreeNode 12 85 12 [4,1,0,7,0,6,9,0,3,8,2] [] [] t155366 = true := by
  dsimp only [t155366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184737_ok,t184738_ok,t184739_ok,t184740_ok]
  decide +kernel
def t155365 : CertTree := (.branch false t184733 [(2,t184734),(5,t184735),(7,t184736)])
theorem t155365_ok : checkTreeNode 12 85 12 [4,1,0,9,6,0,7,0,3,8,2] [] [] t155365 = true := by
  dsimp only [t155365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184733_ok,t184734_ok,t184735_ok,t184736_ok]
  decide +kernel
def t155364 : CertTree := (.advance 8 10 t184732)
theorem t155364_ok : checkTreeNode 12 85 12 [4,1,0,7,6,10,8,0,3,9,2] [] [] t155364 = true := by
  dsimp only [t155364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184732_ok]
  decide +kernel
def t115340 : CertTree := (.conflictDup 5 7 8 10)
theorem t115340_ok : checkTreeNode 12 85 11 [4,1,0,9,8,6,7,0,3,10,2] [] [] t115340 = true := by
  decide +kernel
def t115339 : CertTree := (.conflictDup 5 7 7 9)
theorem t115339_ok : checkTreeNode 12 85 11 [4,1,0,9,8,6,7,10,3,0,2] [] [] t115339 = true := by
  decide +kernel
def t115338 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t115338_ok : checkTreeNode 12 85 11 [4,1,10,9,8,6,7,0,3,0,2] [] [] t115338 = true := by
  decide +kernel
def t115337 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t115337_ok : checkTreeNode 12 85 11 [4,1,0,9,8,6,7,0,3,0,2] [10] [] t115337 = true := by
  decide +kernel
def t115336 : CertTree := (.conflictDup 5 7 7 9)
theorem t115336_ok : checkTreeNode 12 85 11 [4,1,0,8,0,6,7,10,3,9,2] [] [] t115336 = true := by
  decide +kernel
def t115335 : CertTree := (.advance 9 11 t155367)
theorem t115335_ok : checkTreeNode 12 85 11 [4,1,0,8,10,6,7,0,3,9,2] [] [] t115335 = true := by
  dsimp only [t115335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155367_ok]
  decide +kernel
def t115334 : CertTree := (.conflictDup 1 3 9 11)
theorem t115334_ok : checkTreeNode 12 85 11 [4,1,10,8,0,6,7,0,3,9,2] [] [] t115334 = true := by
  decide +kernel
def t115333 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t115333_ok : checkTreeNode 12 85 11 [4,1,0,8,0,6,7,0,3,9,2] [10] [] t115333 = true := by
  decide +kernel
def t115332 : CertTree := (.conflictDup 4 6 8 11)
theorem t115332_ok : checkTreeNode 12 85 11 [4,1,0,8,9,6,7,0,3,10,2] [] [] t115332 = true := by
  decide +kernel
def t115331 : CertTree := (.conflictDup 5 7 7 9)
theorem t115331_ok : checkTreeNode 12 85 11 [4,1,0,8,9,6,7,10,3,0,2] [] [] t115331 = true := by
  decide +kernel
def t115330 : CertTree := (.conflictDup 0 3 4 6)
theorem t115330_ok : checkTreeNode 12 85 11 [4,1,10,8,9,6,7,0,3,0,2] [] [] t115330 = true := by
  decide +kernel
def t115329 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t115329_ok : checkTreeNode 12 85 11 [4,1,0,8,9,6,7,0,3,0,2] [10] [] t115329 = true := by
  decide +kernel
def t115328 : CertTree := (.conflictDup 4 6 8 10)
theorem t115328_ok : checkTreeNode 12 85 11 [4,1,0,9,7,6,0,8,3,10,2] [] [] t115328 = true := by
  decide +kernel
def t115327 : CertTree := (.conflictDup 3 5 5 7)
theorem t115327_ok : checkTreeNode 12 85 11 [4,1,0,9,7,6,10,8,3,0,2] [] [] t115327 = true := by
  decide +kernel
def t115326 : CertTree := (.conflictDup 1 3 7 9)
theorem t115326_ok : checkTreeNode 12 85 11 [4,1,10,9,7,6,0,8,3,0,2] [] [] t115326 = true := by
  decide +kernel
def t115325 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t115325_ok : checkTreeNode 12 85 11 [4,1,0,9,7,6,0,8,3,0,2] [10] [] t115325 = true := by
  decide +kernel
def t115324 : CertTree := (.conflictDup 4 6 8 10)
theorem t115324_ok : checkTreeNode 12 85 11 [4,1,0,9,7,6,8,0,3,10,2] [] [] t115324 = true := by
  decide +kernel
def t115323 : CertTree := (.conflictDup 4 6 7 9)
theorem t115323_ok : checkTreeNode 12 85 11 [4,1,0,9,7,6,8,10,3,0,2] [] [] t115323 = true := by
  decide +kernel
def t115322 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t115322_ok : checkTreeNode 12 85 11 [4,1,10,9,7,6,8,0,3,0,2] [] [] t115322 = true := by
  decide +kernel
def t115321 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t115321_ok : checkTreeNode 12 85 11 [4,1,0,9,7,6,8,0,3,0,2] [10] [] t115321 = true := by
  decide +kernel
def t115320 : CertTree := (.conflictDup 7 9 9 11)
theorem t115320_ok : checkTreeNode 12 85 11 [4,1,0,8,7,6,0,9,3,10,2] [] [] t115320 = true := by
  decide +kernel
def t115319 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t115319_ok : checkTreeNode 12 85 11 [4,1,0,8,7,6,10,9,3,0,2] [] [] t115319 = true := by
  decide +kernel
def t115318 : CertTree := (.conflictDup 0 3 3 5)
theorem t115318_ok : checkTreeNode 12 85 11 [4,1,10,8,7,6,0,9,3,0,2] [] [] t115318 = true := by
  decide +kernel
def t115317 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t115317_ok : checkTreeNode 12 85 11 [4,1,0,8,7,6,0,9,3,0,2] [10] [] t115317 = true := by
  decide +kernel
def t115316 : CertTree := (.advance 8 10 t155366)
theorem t115316_ok : checkTreeNode 12 85 11 [4,1,0,7,0,6,9,0,3,8,2] [] [] t115316 = true := by
  dsimp only [t115316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155366_ok]
  decide +kernel
def t115315 : CertTree := (.conflictDup 4 6 8 11)
theorem t115315_ok : checkTreeNode 12 85 11 [4,1,0,7,9,6,8,0,3,10,2] [] [] t115315 = true := by
  decide +kernel
def t115314 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t115314_ok : checkTreeNode 12 85 11 [4,1,0,7,9,6,8,10,3,0,2] [] [] t115314 = true := by
  decide +kernel
def t115313 : CertTree := (.conflictDup 0 3 4 6)
theorem t115313_ok : checkTreeNode 12 85 11 [4,1,10,7,9,6,8,0,3,0,2] [] [] t115313 = true := by
  decide +kernel
def t115312 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t115312_ok : checkTreeNode 12 85 11 [4,1,0,7,9,6,8,0,3,0,2] [10] [] t115312 = true := by
  decide +kernel
def t115311 : CertTree := (.conflictDup 7 9 9 11)
theorem t115311_ok : checkTreeNode 12 85 11 [4,1,0,7,8,6,0,9,3,10,2] [] [] t115311 = true := by
  decide +kernel
def t115310 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t115310_ok : checkTreeNode 12 85 11 [4,1,0,7,8,6,10,9,3,0,2] [] [] t115310 = true := by
  decide +kernel
def t115309 : CertTree := (.conflictDup 0 3 3 5)
theorem t115309_ok : checkTreeNode 12 85 11 [4,1,10,7,8,6,0,9,3,0,2] [] [] t115309 = true := by
  decide +kernel
def t115308 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t115308_ok : checkTreeNode 12 85 11 [4,1,0,7,8,6,0,9,3,0,2] [10] [] t115308 = true := by
  decide +kernel
def t115307 : CertTree := (.advance 8 10 t155365)
theorem t115307_ok : checkTreeNode 12 85 11 [4,1,0,9,6,0,7,0,3,8,2] [] [] t115307 = true := by
  dsimp only [t115307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155365_ok]
  decide +kernel
def t115306 : CertTree := (.conflictDup 4 6 8 11)
theorem t115306_ok : checkTreeNode 12 85 11 [4,1,0,8,6,9,7,0,3,10,2] [] [] t115306 = true := by
  decide +kernel
def t115305 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t115305_ok : checkTreeNode 12 85 11 [4,1,0,8,6,9,7,10,3,0,2] [] [] t115305 = true := by
  decide +kernel
def t115304 : CertTree := (.conflictDup 0 3 4 6)
theorem t115304_ok : checkTreeNode 12 85 11 [4,1,10,8,6,9,7,0,3,0,2] [] [] t115304 = true := by
  decide +kernel
def t115303 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t115303_ok : checkTreeNode 12 85 11 [4,1,0,8,6,9,7,0,3,0,2] [10] [] t115303 = true := by
  decide +kernel
def t115302 : CertTree := (.conflictDup 3 5 8 11)
theorem t115302_ok : checkTreeNode 12 85 11 [4,1,0,9,6,7,0,8,3,10,2] [] [] t115302 = true := by
  decide +kernel
def t115301 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t115301_ok : checkTreeNode 12 85 11 [4,1,0,9,6,7,10,8,3,0,2] [] [] t115301 = true := by
  decide +kernel
def t115300 : CertTree := (.conflictDup 1 3 7 9)
theorem t115300_ok : checkTreeNode 12 85 11 [4,1,10,9,6,7,0,8,3,0,2] [] [] t115300 = true := by
  decide +kernel
def t115299 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t115299_ok : checkTreeNode 12 85 11 [4,1,0,9,6,7,0,8,3,0,2] [10] [] t115299 = true := by
  decide +kernel
def t115298 : CertTree := (.conflictDup 7 9 9 11)
theorem t115298_ok : checkTreeNode 12 85 11 [4,1,0,8,6,7,0,9,3,10,2] [] [] t115298 = true := by
  decide +kernel
def t115297 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t115297_ok : checkTreeNode 12 85 11 [4,1,0,8,6,7,10,9,3,0,2] [] [] t115297 = true := by
  decide +kernel
def t115296 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t115296_ok : checkTreeNode 12 85 11 [4,1,10,8,6,7,0,9,3,0,2] [] [] t115296 = true := by
  decide +kernel
def t115295 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t115295_ok : checkTreeNode 12 85 11 [4,1,0,8,6,7,0,9,3,0,2] [10] [] t115295 = true := by
  decide +kernel
def t115294 : CertTree := (.conflictDup 4 6 8 10)
theorem t115294_ok : checkTreeNode 12 85 11 [4,1,0,8,6,7,9,0,3,10,2] [] [] t115294 = true := by
  decide +kernel
def t115293 : CertTree := (.conflictDup 4 6 7 9)
theorem t115293_ok : checkTreeNode 12 85 11 [4,1,0,8,6,7,9,10,3,0,2] [] [] t115293 = true := by
  decide +kernel
def t115292 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t115292_ok : checkTreeNode 12 85 11 [4,1,10,8,6,7,9,0,3,0,2] [] [] t115292 = true := by
  decide +kernel
def t115291 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t115291_ok : checkTreeNode 12 85 11 [4,1,0,8,6,7,9,0,3,0,2] [10] [] t115291 = true := by
  decide +kernel
def t115290 : CertTree := (.conflictDup 3 5 7 9)
theorem t115290_ok : checkTreeNode 12 85 11 [4,1,0,7,6,0,8,10,3,9,2] [] [] t115290 = true := by
  decide +kernel
def t115289 : CertTree := (.advance 9 11 t155364)
theorem t115289_ok : checkTreeNode 12 85 11 [4,1,0,7,6,10,8,0,3,9,2] [] [] t115289 = true := by
  dsimp only [t115289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155364_ok]
  decide +kernel
def t115288 : CertTree := (.conflictDup 1 3 9 11)
theorem t115288_ok : checkTreeNode 12 85 11 [4,1,10,7,6,0,8,0,3,9,2] [] [] t115288 = true := by
  decide +kernel
def t115287 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t115287_ok : checkTreeNode 12 85 11 [4,1,0,7,6,0,8,0,3,9,2] [10] [] t115287 = true := by
  decide +kernel
def t115286 : CertTree := (.conflictDup 4 6 8 11)
theorem t115286_ok : checkTreeNode 12 85 11 [4,1,0,7,6,9,8,0,3,10,2] [] [] t115286 = true := by
  decide +kernel
def t115285 : CertTree := (.conflictDup 3 5 7 9)
theorem t115285_ok : checkTreeNode 12 85 11 [4,1,0,7,6,9,8,10,3,0,2] [] [] t115285 = true := by
  decide +kernel
def t115284 : CertTree := (.conflictDup 2 4 5 7)
theorem t115284_ok : checkTreeNode 12 85 11 [4,1,10,7,6,9,8,0,3,0,2] [] [] t115284 = true := by
  decide +kernel
def t115283 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t115283_ok : checkTreeNode 12 85 11 [4,1,0,7,6,9,8,0,3,0,2] [10] [] t115283 = true := by
  decide +kernel
def t115282 : CertTree := (.conflictDup 7 9 9 11)
theorem t115282_ok : checkTreeNode 12 85 11 [4,1,0,7,6,8,0,9,3,10,2] [] [] t115282 = true := by
  decide +kernel
def t115281 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t115281_ok : checkTreeNode 12 85 11 [4,1,0,7,6,8,10,9,3,0,2] [] [] t115281 = true := by
  decide +kernel
def t115280 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t115280_ok : checkTreeNode 12 85 11 [4,1,10,7,6,8,0,9,3,0,2] [] [] t115280 = true := by
  decide +kernel
def t115279 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t115279_ok : checkTreeNode 12 85 11 [4,1,0,7,6,8,0,9,3,0,2] [10] [] t115279 = true := by
  decide +kernel
def t115278 : CertTree := (.conflictDup 3 5 8 10)
theorem t115278_ok : checkTreeNode 12 85 11 [4,1,0,7,6,8,9,0,3,10,2] [] [] t115278 = true := by
  decide +kernel
def t115277 : CertTree := (.conflictDup 3 5 7 9)
theorem t115277_ok : checkTreeNode 12 85 11 [4,1,0,7,6,8,9,10,3,0,2] [] [] t115277 = true := by
  decide +kernel
def t115276 : CertTree := (.conflictDup 2 4 5 7)
theorem t115276_ok : checkTreeNode 12 85 11 [4,1,10,7,6,8,9,0,3,0,2] [] [] t115276 = true := by
  decide +kernel
def t115275 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t115275_ok : checkTreeNode 12 85 11 [4,1,0,7,6,8,9,0,3,0,2] [10] [] t115275 = true := by
  decide +kernel
def t76111 : CertTree := (.conflictDup 4 6 8 11)
theorem t76111_ok : checkTreeNode 12 85 10 [4,1,0,0,8,6,7,0,3,9,2] [] [] t76111 = true := by
  decide +kernel
def t76110 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t76110_ok : checkTreeNode 12 85 10 [4,1,0,0,8,6,7,9,3,0,2] [] [] t76110 = true := by
  decide +kernel
def t76109 : CertTree := (.branch false t115337 [(2,t115338),(7,t115339),(9,t115340)])
theorem t76109_ok : checkTreeNode 12 85 10 [4,1,0,9,8,6,7,0,3,0,2] [] [] t76109 = true := by
  dsimp only [t76109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115337_ok,t115338_ok,t115339_ok,t115340_ok]
  decide +kernel
def t76108 : CertTree := (.conflictDup 0 3 4 6)
theorem t76108_ok : checkTreeNode 12 85 10 [4,1,9,0,8,6,7,0,3,0,2] [] [] t76108 = true := by
  decide +kernel
def t76107 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t76107_ok : checkTreeNode 12 85 10 [4,1,0,0,8,6,7,0,3,0,2] [9] [] t76107 = true := by
  decide +kernel
def t76106 : CertTree := (.branch false t115333 [(2,t115334),(4,t115335),(7,t115336)])
theorem t76106_ok : checkTreeNode 12 85 10 [4,1,0,8,0,6,7,0,3,9,2] [] [] t76106 = true := by
  dsimp only [t76106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115333_ok,t115334_ok,t115335_ok,t115336_ok]
  decide +kernel
def t76105 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t76105_ok : checkTreeNode 12 85 10 [4,1,0,8,0,6,7,9,3,0,2] [] [] t76105 = true := by
  decide +kernel
def t76104 : CertTree := (.branch false t115329 [(2,t115330),(7,t115331),(9,t115332)])
theorem t76104_ok : checkTreeNode 12 85 10 [4,1,0,8,9,6,7,0,3,0,2] [] [] t76104 = true := by
  dsimp only [t76104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115329_ok,t115330_ok,t115331_ok,t115332_ok]
  decide +kernel
def t76103 : CertTree := (.dual 10001 [(1667,p 0x172d49264a0e21061e3148),(1666,p 0x16a508420294a)] [])
theorem t76103_ok : checkTreeNode 12 85 10 [4,1,9,8,0,6,7,0,3,0,2] [] [] t76103 = true := by
  decide +kernel
def t76102 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t76102_ok : checkTreeNode 12 85 10 [4,1,0,8,0,6,7,0,3,0,2] [9] [] t76102 = true := by
  decide +kernel
def t76101 : CertTree := (.conflictDup 7 9 9 11)
theorem t76101_ok : checkTreeNode 12 85 10 [4,1,0,0,7,6,0,8,3,9,2] [] [] t76101 = true := by
  decide +kernel
def t76100 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t76100_ok : checkTreeNode 12 85 10 [4,1,0,0,7,6,9,8,3,0,2] [] [] t76100 = true := by
  decide +kernel
def t76099 : CertTree := (.branch false t115325 [(2,t115326),(6,t115327),(9,t115328)])
theorem t76099_ok : checkTreeNode 12 85 10 [4,1,0,9,7,6,0,8,3,0,2] [] [] t76099 = true := by
  dsimp only [t76099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115325_ok,t115326_ok,t115327_ok,t115328_ok]
  decide +kernel
def t76098 : CertTree := (.dual 10 [(1,p 0xb96a48b520992730839468a41852082102),(2,p 0x16a50739c2108)] [])
theorem t76098_ok : checkTreeNode 12 85 10 [4,1,9,0,7,6,0,8,3,0,2] [] [] t76098 = true := by
  decide +kernel
def t76097 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t76097_ok : checkTreeNode 12 85 10 [4,1,0,0,7,6,0,8,3,0,2] [9] [] t76097 = true := by
  decide +kernel
def t76096 : CertTree := (.conflictDup 5 7 8 11)
theorem t76096_ok : checkTreeNode 12 85 10 [4,1,0,0,7,6,8,0,3,9,2] [] [] t76096 = true := by
  decide +kernel
def t76095 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t76095_ok : checkTreeNode 12 85 10 [4,1,0,0,7,6,8,9,3,0,2] [] [] t76095 = true := by
  decide +kernel
def t76094 : CertTree := (.branch false t115321 [(2,t115322),(7,t115323),(9,t115324)])
theorem t76094_ok : checkTreeNode 12 85 10 [4,1,0,9,7,6,8,0,3,0,2] [] [] t76094 = true := by
  dsimp only [t76094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115321_ok,t115322_ok,t115323_ok,t115324_ok]
  decide +kernel
def t76093 : CertTree := (.conflictDup 0 3 5 7)
theorem t76093_ok : checkTreeNode 12 85 10 [4,1,9,0,7,6,8,0,3,0,2] [] [] t76093 = true := by
  decide +kernel
def t76092 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t76092_ok : checkTreeNode 12 85 10 [4,1,0,0,7,6,8,0,3,0,2] [9] [] t76092 = true := by
  decide +kernel
def t76091 : CertTree := (.dual 2 [(1,p 0x4cf1ce60e18c4)] [])
theorem t76091_ok : checkTreeNode 12 85 10 [4,1,0,8,7,6,0,0,3,9,2] [] [] t76091 = true := by
  decide +kernel
def t76090 : CertTree := (.branch false t115317 [(2,t115318),(6,t115319),(9,t115320)])
theorem t76090_ok : checkTreeNode 12 85 10 [4,1,0,8,7,6,0,9,3,0,2] [] [] t76090 = true := by
  dsimp only [t76090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115317_ok,t115318_ok,t115319_ok,t115320_ok]
  decide +kernel
def t76089 : CertTree := (.conflictDup 3 5 5 7)
theorem t76089_ok : checkTreeNode 12 85 10 [4,1,0,8,7,6,9,0,3,0,2] [] [] t76089 = true := by
  decide +kernel
def t76088 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t76088_ok : checkTreeNode 12 85 10 [4,1,9,8,7,6,0,0,3,0,2] [] [] t76088 = true := by
  decide +kernel
def t76087 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t76087_ok : checkTreeNode 12 85 10 [4,1,0,8,7,6,0,0,3,0,2] [9] [] t76087 = true := by
  decide +kernel
def t76086 : CertTree := (.dual 5 [(1,p 0x1320e61a314824418818c2),(1,p 0x294a)] [])
theorem t76086_ok : checkTreeNode 12 85 10 [4,1,0,7,0,6,0,9,3,8,2] [] [] t76086 = true := by
  decide +kernel
def t76085 : CertTree := (.advance 9 11 t115316)
theorem t76085_ok : checkTreeNode 12 85 10 [4,1,0,7,0,6,9,0,3,8,2] [] [] t76085 = true := by
  dsimp only [t76085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115316_ok]
  decide +kernel
def t76084 : CertTree := (.dual 2 [(1,p 0x4cf1ce60e18c4)] [])
theorem t76084_ok : checkTreeNode 12 85 10 [4,1,0,7,9,6,0,0,3,8,2] [] [] t76084 = true := by
  decide +kernel
def t76083 : CertTree := (.conflictDup 1 3 9 11)
theorem t76083_ok : checkTreeNode 12 85 10 [4,1,9,7,0,6,0,0,3,8,2] [] [] t76083 = true := by
  decide +kernel
def t76082 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t76082_ok : checkTreeNode 12 85 10 [4,1,0,7,0,6,0,0,3,8,2] [9] [] t76082 = true := by
  decide +kernel
def t76081 : CertTree := (.conflictDup 5 7 8 11)
theorem t76081_ok : checkTreeNode 12 85 10 [4,1,0,7,0,6,8,0,3,9,2] [] [] t76081 = true := by
  decide +kernel
def t76080 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t76080_ok : checkTreeNode 12 85 10 [4,1,0,7,0,6,8,9,3,0,2] [] [] t76080 = true := by
  decide +kernel
def t76079 : CertTree := (.branch false t115312 [(2,t115313),(7,t115314),(9,t115315)])
theorem t76079_ok : checkTreeNode 12 85 10 [4,1,0,7,9,6,8,0,3,0,2] [] [] t76079 = true := by
  dsimp only [t76079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115312_ok,t115313_ok,t115314_ok,t115315_ok]
  decide +kernel
def t76078 : CertTree := (.conflictDup 0 3 5 7)
theorem t76078_ok : checkTreeNode 12 85 10 [4,1,9,7,0,6,8,0,3,0,2] [] [] t76078 = true := by
  decide +kernel
def t76077 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t76077_ok : checkTreeNode 12 85 10 [4,1,0,7,0,6,8,0,3,0,2] [9] [] t76077 = true := by
  decide +kernel
def t76076 : CertTree := (.conflictDup 4 6 8 11)
theorem t76076_ok : checkTreeNode 12 85 10 [4,1,0,7,8,6,0,0,3,9,2] [] [] t76076 = true := by
  decide +kernel
def t76075 : CertTree := (.branch false t115308 [(2,t115309),(6,t115310),(9,t115311)])
theorem t76075_ok : checkTreeNode 12 85 10 [4,1,0,7,8,6,0,9,3,0,2] [] [] t76075 = true := by
  dsimp only [t76075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115308_ok,t115309_ok,t115310_ok,t115311_ok]
  decide +kernel
def t76074 : CertTree := (.conflictDup 3 5 5 7)
theorem t76074_ok : checkTreeNode 12 85 10 [4,1,0,7,8,6,9,0,3,0,2] [] [] t76074 = true := by
  decide +kernel
def t76073 : CertTree := (.conflictDup 0 3 4 6)
theorem t76073_ok : checkTreeNode 12 85 10 [4,1,9,7,8,6,0,0,3,0,2] [] [] t76073 = true := by
  decide +kernel
def t76072 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t76072_ok : checkTreeNode 12 85 10 [4,1,0,7,8,6,0,0,3,0,2] [9] [] t76072 = true := by
  decide +kernel
def t76071 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t76071_ok : checkTreeNode 12 85 10 [4,1,0,0,6,0,7,9,3,8,2] [] [] t76071 = true := by
  decide +kernel
def t76070 : CertTree := (.dual 2 [(1,p 0x942058e18c4)] [])
theorem t76070_ok : checkTreeNode 12 85 10 [4,1,0,0,6,9,7,0,3,8,2] [] [] t76070 = true := by
  decide +kernel
def t76069 : CertTree := (.advance 9 11 t115307)
theorem t76069_ok : checkTreeNode 12 85 10 [4,1,0,9,6,0,7,0,3,8,2] [] [] t76069 = true := by
  dsimp only [t76069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115307_ok]
  decide +kernel
def t76068 : CertTree := (.conflictDup 1 3 9 11)
theorem t76068_ok : checkTreeNode 12 85 10 [4,1,9,0,6,0,7,0,3,8,2] [] [] t76068 = true := by
  decide +kernel
def t76067 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t76067_ok : checkTreeNode 12 85 10 [4,1,0,0,6,0,7,0,3,8,2] [9] [] t76067 = true := by
  decide +kernel
def t76066 : CertTree := (.conflictDup 4 6 8 11)
theorem t76066_ok : checkTreeNode 12 85 10 [4,1,0,0,6,8,7,0,3,9,2] [] [] t76066 = true := by
  decide +kernel
def t76065 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t76065_ok : checkTreeNode 12 85 10 [4,1,0,0,6,8,7,9,3,0,2] [] [] t76065 = true := by
  decide +kernel
def t76064 : CertTree := (.conflictDup 3 5 5 7)
theorem t76064_ok : checkTreeNode 12 85 10 [4,1,0,9,6,8,7,0,3,0,2] [] [] t76064 = true := by
  decide +kernel
def t76063 : CertTree := (.conflictDup 0 3 4 6)
theorem t76063_ok : checkTreeNode 12 85 10 [4,1,9,0,6,8,7,0,3,0,2] [] [] t76063 = true := by
  decide +kernel
def t76062 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t76062_ok : checkTreeNode 12 85 10 [4,1,0,0,6,8,7,0,3,0,2] [9] [] t76062 = true := by
  decide +kernel
def t76061 : CertTree := (.conflictDup 3 5 8 11)
theorem t76061_ok : checkTreeNode 12 85 10 [4,1,0,8,6,0,7,0,3,9,2] [] [] t76061 = true := by
  decide +kernel
def t76060 : CertTree := (.dual 9999 [(833,p 0xb96a48b5205a8e4c931439882c518828c2),(278,p 0xb96a48b5205a8e44731431882c518828c2)] [])
theorem t76060_ok : checkTreeNode 12 85 10 [4,1,0,8,6,0,7,9,3,0,2] [] [] t76060 = true := by
  decide +kernel
def t76059 : CertTree := (.branch false t115303 [(2,t115304),(7,t115305),(9,t115306)])
theorem t76059_ok : checkTreeNode 12 85 10 [4,1,0,8,6,9,7,0,3,0,2] [] [] t76059 = true := by
  dsimp only [t76059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115303_ok,t115304_ok,t115305_ok,t115306_ok]
  decide +kernel
def t76058 : CertTree := (.conflictDup 0 3 3 5)
theorem t76058_ok : checkTreeNode 12 85 10 [4,1,9,8,6,0,7,0,3,0,2] [] [] t76058 = true := by
  decide +kernel
def t76057 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t76057_ok : checkTreeNode 12 85 10 [4,1,0,8,6,0,7,0,3,0,2] [9] [] t76057 = true := by
  decide +kernel
def t76056 : CertTree := (.conflictDup 7 9 9 11)
theorem t76056_ok : checkTreeNode 12 85 10 [4,1,0,0,6,7,0,8,3,9,2] [] [] t76056 = true := by
  decide +kernel
def t76055 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t76055_ok : checkTreeNode 12 85 10 [4,1,0,0,6,7,9,8,3,0,2] [] [] t76055 = true := by
  decide +kernel
def t76054 : CertTree := (.branch false t115299 [(2,t115300),(6,t115301),(9,t115302)])
theorem t76054_ok : checkTreeNode 12 85 10 [4,1,0,9,6,7,0,8,3,0,2] [] [] t76054 = true := by
  dsimp only [t76054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115299_ok,t115300_ok,t115301_ok,t115302_ok]
  decide +kernel
def t76053 : CertTree := (.dual 10 [(1,p 0xb96a48b520992730839468a41852082102),(2,p 0x16a50739c2108)] [])
theorem t76053_ok : checkTreeNode 12 85 10 [4,1,9,0,6,7,0,8,3,0,2] [] [] t76053 = true := by
  decide +kernel
def t76052 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t76052_ok : checkTreeNode 12 85 10 [4,1,0,0,6,7,0,8,3,0,2] [9] [] t76052 = true := by
  decide +kernel
def t76051 : CertTree := (.dual 2 [(1,p 0x942058e18c4)] [])
theorem t76051_ok : checkTreeNode 12 85 10 [4,1,0,0,6,7,8,0,3,9,2] [] [] t76051 = true := by
  decide +kernel
def t76050 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t76050_ok : checkTreeNode 12 85 10 [4,1,0,0,6,7,8,9,3,0,2] [] [] t76050 = true := by
  decide +kernel
def t76049 : CertTree := (.conflictDup 3 5 5 7)
theorem t76049_ok : checkTreeNode 12 85 10 [4,1,0,9,6,7,8,0,3,0,2] [] [] t76049 = true := by
  decide +kernel
def t76048 : CertTree := (.dual 10001 [(577,p 0xb96a4972d0712830941478c41862083102),(192,p 0x2e5a924c941c2908),(962,p 0xb96a4894202908),(192,p 0xb96a4894202108)] [])
theorem t76048_ok : checkTreeNode 12 85 10 [4,1,9,0,6,7,8,0,3,0,2] [] [] t76048 = true := by
  decide +kernel
def t76047 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t76047_ok : checkTreeNode 12 85 10 [4,1,0,0,6,7,8,0,3,0,2] [9] [] t76047 = true := by
  decide +kernel
def t76046 : CertTree := (.conflictDup 3 5 8 11)
theorem t76046_ok : checkTreeNode 12 85 10 [4,1,0,8,6,7,0,0,3,9,2] [] [] t76046 = true := by
  decide +kernel
def t76045 : CertTree := (.branch false t115295 [(2,t115296),(6,t115297),(9,t115298)])
theorem t76045_ok : checkTreeNode 12 85 10 [4,1,0,8,6,7,0,9,3,0,2] [] [] t76045 = true := by
  dsimp only [t76045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115295_ok,t115296_ok,t115297_ok,t115298_ok]
  decide +kernel
def t76044 : CertTree := (.branch false t115291 [(2,t115292),(7,t115293),(9,t115294)])
theorem t76044_ok : checkTreeNode 12 85 10 [4,1,0,8,6,7,9,0,3,0,2] [] [] t76044 = true := by
  dsimp only [t76044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115291_ok,t115292_ok,t115293_ok,t115294_ok]
  decide +kernel
def t76043 : CertTree := (.conflictDup 0 3 3 5)
theorem t76043_ok : checkTreeNode 12 85 10 [4,1,9,8,6,7,0,0,3,0,2] [] [] t76043 = true := by
  decide +kernel
def t76042 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t76042_ok : checkTreeNode 12 85 10 [4,1,0,8,6,7,0,0,3,0,2] [9] [] t76042 = true := by
  decide +kernel
def t76041 : CertTree := (.branch false t115287 [(2,t115288),(5,t115289),(7,t115290)])
theorem t76041_ok : checkTreeNode 12 85 10 [4,1,0,7,6,0,8,0,3,9,2] [] [] t76041 = true := by
  dsimp only [t76041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115287_ok,t115288_ok,t115289_ok,t115290_ok]
  decide +kernel
def t76040 : CertTree := (.dual 9999 [(833,p 0xb96a48b5205a8e4c931439882c518828c2),(278,p 0xb96a48b5205a8e44731431882c518828c2)] [])
theorem t76040_ok : checkTreeNode 12 85 10 [4,1,0,7,6,0,8,9,3,0,2] [] [] t76040 = true := by
  decide +kernel
def t76039 : CertTree := (.branch false t115283 [(2,t115284),(7,t115285),(9,t115286)])
theorem t76039_ok : checkTreeNode 12 85 10 [4,1,0,7,6,9,8,0,3,0,2] [] [] t76039 = true := by
  dsimp only [t76039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115283_ok,t115284_ok,t115285_ok,t115286_ok]
  decide +kernel
def t76038 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t76038_ok : checkTreeNode 12 85 10 [4,1,9,7,6,0,8,0,3,0,2] [] [] t76038 = true := by
  decide +kernel
def t76037 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t76037_ok : checkTreeNode 12 85 10 [4,1,0,7,6,0,8,0,3,0,2] [9] [] t76037 = true := by
  decide +kernel
def t76036 : CertTree := (.conflictDup 4 6 8 11)
theorem t76036_ok : checkTreeNode 12 85 10 [4,1,0,7,6,8,0,0,3,9,2] [] [] t76036 = true := by
  decide +kernel
def t76035 : CertTree := (.branch false t115279 [(2,t115280),(6,t115281),(9,t115282)])
theorem t76035_ok : checkTreeNode 12 85 10 [4,1,0,7,6,8,0,9,3,0,2] [] [] t76035 = true := by
  dsimp only [t76035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115279_ok,t115280_ok,t115281_ok,t115282_ok]
  decide +kernel
def t76034 : CertTree := (.branch false t115275 [(2,t115276),(7,t115277),(9,t115278)])
theorem t76034_ok : checkTreeNode 12 85 10 [4,1,0,7,6,8,9,0,3,0,2] [] [] t76034 = true := by
  dsimp only [t76034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115275_ok,t115276_ok,t115277_ok,t115278_ok]
  decide +kernel
def t76033 : CertTree := (.conflictDup 0 3 4 6)
theorem t76033_ok : checkTreeNode 12 85 10 [4,1,9,7,6,8,0,0,3,0,2] [] [] t76033 = true := by
  decide +kernel
def t76032 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t76032_ok : checkTreeNode 12 85 10 [4,1,0,7,6,8,0,0,3,0,2] [9] [] t76032 = true := by
  decide +kernel
def t41056 : CertTree := (.conflictDup 5 7 8 11)
theorem t41056_ok : checkTreeNode 12 85 9 [4,1,0,0,0,6,7,0,3,8,2] [] [] t41056 = true := by
  decide +kernel
def t41055 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t41055_ok : checkTreeNode 12 85 9 [4,1,0,0,0,6,7,8,3,0,2] [] [] t41055 = true := by
  decide +kernel
def t41054 : CertTree := (.branch false t76107 [(2,t76108),(3,t76109),(7,t76110),(9,t76111)])
theorem t41054_ok : checkTreeNode 12 85 9 [4,1,0,0,8,6,7,0,3,0,2] [] [] t41054 = true := by
  dsimp only [t41054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76107_ok,t76108_ok,t76109_ok,t76110_ok,t76111_ok]
  decide +kernel
def t41053 : CertTree := (.branch false t76102 [(2,t76103),(4,t76104),(7,t76105),(9,t76106)])
theorem t41053_ok : checkTreeNode 12 85 9 [4,1,0,8,0,6,7,0,3,0,2] [] [] t41053 = true := by
  dsimp only [t41053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76102_ok,t76103_ok,t76104_ok,t76105_ok,t76106_ok]
  decide +kernel
def t41052 : CertTree := (.conflictDup 0 3 5 7)
theorem t41052_ok : checkTreeNode 12 85 9 [4,1,8,0,0,6,7,0,3,0,2] [] [] t41052 = true := by
  decide +kernel
def t41051 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t41051_ok : checkTreeNode 12 85 9 [4,1,0,0,0,6,7,0,3,0,2] [8] [] t41051 = true := by
  decide +kernel
def t41050 : CertTree := (.conflictDup 4 6 8 11)
theorem t41050_ok : checkTreeNode 12 85 9 [4,1,0,0,7,6,0,0,3,8,2] [] [] t41050 = true := by
  decide +kernel
def t41049 : CertTree := (.branch false t76097 [(2,t76098),(3,t76099),(6,t76100),(9,t76101)])
theorem t41049_ok : checkTreeNode 12 85 9 [4,1,0,0,7,6,0,8,3,0,2] [] [] t41049 = true := by
  dsimp only [t41049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76097_ok,t76098_ok,t76099_ok,t76100_ok,t76101_ok]
  decide +kernel
def t41048 : CertTree := (.branch false t76092 [(2,t76093),(3,t76094),(7,t76095),(9,t76096)])
theorem t41048_ok : checkTreeNode 12 85 9 [4,1,0,0,7,6,8,0,3,0,2] [] [] t41048 = true := by
  dsimp only [t41048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76092_ok,t76093_ok,t76094_ok,t76095_ok,t76096_ok]
  decide +kernel
def t41047 : CertTree := (.branch false t76087 [(2,t76088),(6,t76089),(7,t76090),(9,t76091)])
theorem t41047_ok : checkTreeNode 12 85 9 [4,1,0,8,7,6,0,0,3,0,2] [] [] t41047 = true := by
  dsimp only [t41047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76087_ok,t76088_ok,t76089_ok,t76090_ok,t76091_ok]
  decide +kernel
def t41046 : CertTree := (.conflictDup 0 3 4 6)
theorem t41046_ok : checkTreeNode 12 85 9 [4,1,8,0,7,6,0,0,3,0,2] [] [] t41046 = true := by
  decide +kernel
def t41045 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t41045_ok : checkTreeNode 12 85 9 [4,1,0,0,7,6,0,0,3,0,2] [8] [] t41045 = true := by
  decide +kernel
def t41044 : CertTree := (.branch false t76082 [(2,t76083),(4,t76084),(6,t76085),(7,t76086)])
theorem t41044_ok : checkTreeNode 12 85 9 [4,1,0,7,0,6,0,0,3,8,2] [] [] t41044 = true := by
  dsimp only [t41044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76082_ok,t76083_ok,t76084_ok,t76085_ok,t76086_ok]
  decide +kernel
def t41043 : CertTree := (.dual 6 [(1,p 0x172d4916a41320e61e314824418820c2)] [])
theorem t41043_ok : checkTreeNode 12 85 9 [4,1,0,7,0,6,0,8,3,0,2] [] [] t41043 = true := by
  decide +kernel
def t41042 : CertTree := (.branch false t76077 [(2,t76078),(4,t76079),(7,t76080),(9,t76081)])
theorem t41042_ok : checkTreeNode 12 85 9 [4,1,0,7,0,6,8,0,3,0,2] [] [] t41042 = true := by
  dsimp only [t41042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76077_ok,t76078_ok,t76079_ok,t76080_ok,t76081_ok]
  decide +kernel
def t41041 : CertTree := (.branch false t76072 [(2,t76073),(6,t76074),(7,t76075),(9,t76076)])
theorem t41041_ok : checkTreeNode 12 85 9 [4,1,0,7,8,6,0,0,3,0,2] [] [] t41041 = true := by
  dsimp only [t41041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76072_ok,t76073_ok,t76074_ok,t76075_ok,t76076_ok]
  decide +kernel
def t41040 : CertTree := (.dual 100 [(1,p 0x172d492e99273111ca40c51862883142),(11,p 0x5cb524ba641cc3c62902946),(7,p 0x2e5a924511ce61a2948)] [])
theorem t41040_ok : checkTreeNode 12 85 9 [4,1,8,7,0,6,0,0,3,0,2] [] [] t41040 = true := by
  decide +kernel
def t41039 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t41039_ok : checkTreeNode 12 85 9 [4,1,0,7,0,6,0,0,3,0,2] [8] [] t41039 = true := by
  decide +kernel
def t41038 : CertTree := (.branch false t76067 [(2,t76068),(3,t76069),(5,t76070),(7,t76071)])
theorem t41038_ok : checkTreeNode 12 85 9 [4,1,0,0,6,0,7,0,3,8,2] [] [] t41038 = true := by
  dsimp only [t41038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76067_ok,t76068_ok,t76069_ok,t76070_ok,t76071_ok]
  decide +kernel
def t41037 : CertTree := (.dual 10001 [(476,p 0x172d4916a40b51c992628f2c518828c2),(476,p 0x172d4916a40b51c990628d2c518828c2),(477,p 0xb96a48a52078c628b1c318818c2)] [])
theorem t41037_ok : checkTreeNode 12 85 9 [4,1,0,0,6,0,7,8,3,0,2] [] [] t41037 = true := by
  decide +kernel
def t41036 : CertTree := (.branch false t76062 [(2,t76063),(3,t76064),(7,t76065),(9,t76066)])
theorem t41036_ok : checkTreeNode 12 85 9 [4,1,0,0,6,8,7,0,3,0,2] [] [] t41036 = true := by
  dsimp only [t41036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76062_ok,t76063_ok,t76064_ok,t76065_ok,t76066_ok]
  decide +kernel
def t41035 : CertTree := (.branch false t76057 [(2,t76058),(5,t76059),(7,t76060),(9,t76061)])
theorem t41035_ok : checkTreeNode 12 85 9 [4,1,0,8,6,0,7,0,3,0,2] [] [] t41035 = true := by
  dsimp only [t41035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76057_ok,t76058_ok,t76059_ok,t76060_ok,t76061_ok]
  decide +kernel
def t41034 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a2c420c2104)] [])
theorem t41034_ok : checkTreeNode 12 85 9 [4,1,8,0,6,0,7,0,3,0,2] [] [] t41034 = true := by
  decide +kernel
def t41033 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t41033_ok : checkTreeNode 12 85 9 [4,1,0,0,6,0,7,0,3,0,2] [8] [] t41033 = true := by
  decide +kernel
def t41032 : CertTree := (.conflictDup 4 6 8 11)
theorem t41032_ok : checkTreeNode 12 85 9 [4,1,0,0,6,7,0,0,3,8,2] [] [] t41032 = true := by
  decide +kernel
def t41031 : CertTree := (.branch false t76052 [(2,t76053),(3,t76054),(6,t76055),(9,t76056)])
theorem t41031_ok : checkTreeNode 12 85 9 [4,1,0,0,6,7,0,8,3,0,2] [] [] t41031 = true := by
  dsimp only [t41031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76052_ok,t76053_ok,t76054_ok,t76055_ok,t76056_ok]
  decide +kernel
def t41030 : CertTree := (.branch false t76047 [(2,t76048),(3,t76049),(7,t76050),(9,t76051)])
theorem t41030_ok : checkTreeNode 12 85 9 [4,1,0,0,6,7,8,0,3,0,2] [] [] t41030 = true := by
  dsimp only [t41030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76047_ok,t76048_ok,t76049_ok,t76050_ok,t76051_ok]
  decide +kernel
def t41029 : CertTree := (.branch false t76042 [(2,t76043),(6,t76044),(7,t76045),(9,t76046)])
theorem t41029_ok : checkTreeNode 12 85 9 [4,1,0,8,6,7,0,0,3,0,2] [] [] t41029 = true := by
  dsimp only [t41029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76042_ok,t76043_ok,t76044_ok,t76045_ok,t76046_ok]
  decide +kernel
def t41028 : CertTree := (.conflictDup 0 3 4 6)
theorem t41028_ok : checkTreeNode 12 85 9 [4,1,8,0,6,7,0,0,3,0,2] [] [] t41028 = true := by
  decide +kernel
def t41027 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t41027_ok : checkTreeNode 12 85 9 [4,1,0,0,6,7,0,0,3,0,2] [8] [] t41027 = true := by
  decide +kernel
def t41026 : CertTree := (.conflictDup 3 5 8 11)
theorem t41026_ok : checkTreeNode 12 85 9 [4,1,0,7,6,0,0,0,3,8,2] [] [] t41026 = true := by
  decide +kernel
def t41025 : CertTree := (.dual 5002 [(235,p 0x172d4916a4174c9314398834618828c2),(43,p 0x172d4916a4174c831439882c518828c2),(406,p 0x172d4916a4133c6314318824418818c2),(85,p 0x5cb52479a318a)] [])
theorem t41025_ok : checkTreeNode 12 85 9 [4,1,0,7,6,0,0,8,3,0,2] [] [] t41025 = true := by
  decide +kernel
def t41024 : CertTree := (.branch false t76037 [(2,t76038),(5,t76039),(7,t76040),(9,t76041)])
theorem t41024_ok : checkTreeNode 12 85 9 [4,1,0,7,6,0,8,0,3,0,2] [] [] t41024 = true := by
  dsimp only [t41024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76037_ok,t76038_ok,t76039_ok,t76040_ok,t76041_ok]
  decide +kernel
def t41023 : CertTree := (.branch false t76032 [(2,t76033),(6,t76034),(7,t76035),(9,t76036)])
theorem t41023_ok : checkTreeNode 12 85 9 [4,1,0,7,6,8,0,0,3,0,2] [] [] t41023 = true := by
  dsimp only [t41023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76032_ok,t76033_ok,t76034_ok,t76035_ok,t76036_ok]
  decide +kernel
def t41022 : CertTree := (.conflictDup 0 3 3 5)
theorem t41022_ok : checkTreeNode 12 85 9 [4,1,8,7,6,0,0,0,3,0,2] [] [] t41022 = true := by
  decide +kernel
def t41021 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t41021_ok : checkTreeNode 12 85 9 [4,1,0,7,6,0,0,0,3,0,2] [8] [] t41021 = true := by
  decide +kernel
def t20159 : CertTree := (.dual 5 [(1,p 0x99e39cc34b1c318818c2),(1,p 0x4cf1ce61648e18c4),(1,p 0x111ce7162108)] [])
theorem t20159_ok : checkTreeNode 12 85 8 [4,1,0,0,0,6,0,0,3,7,2] [] [] t20159 = true := by
  decide +kernel
def t20158 : CertTree := (.dual 10001 [(526,p 0x2e5a922d482649cc3cd2c418820c2),(527,p 0x2e5a922d482641cc3cd2c418820c2),(526,p 0x2e5a922d482641cc3cd24418818c2),(526,p 0xa528294a)] [])
theorem t20158_ok : checkTreeNode 12 85 8 [4,1,0,0,0,6,0,7,3,0,2] [] [] t20158 = true := by
  decide +kernel
def t20157 : CertTree := (.branch false t41051 [(2,t41052),(3,t41053),(4,t41054),(7,t41055),(9,t41056)])
theorem t20157_ok : checkTreeNode 12 85 8 [4,1,0,0,0,6,7,0,3,0,2] [] [] t20157 = true := by
  dsimp only [t20157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41051_ok,t41052_ok,t41053_ok,t41054_ok,t41055_ok,t41056_ok]
  decide +kernel
def t20156 : CertTree := (.branch false t41045 [(2,t41046),(3,t41047),(6,t41048),(7,t41049),(9,t41050)])
theorem t20156_ok : checkTreeNode 12 85 8 [4,1,0,0,7,6,0,0,3,0,2] [] [] t20156 = true := by
  dsimp only [t20156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41045_ok,t41046_ok,t41047_ok,t41048_ok,t41049_ok,t41050_ok]
  decide +kernel
def t20155 : CertTree := (.branch false t41039 [(2,t41040),(4,t41041),(6,t41042),(7,t41043),(9,t41044)])
theorem t20155_ok : checkTreeNode 12 85 8 [4,1,0,7,0,6,0,0,3,0,2] [] [] t20155 = true := by
  dsimp only [t20155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41039_ok,t41040_ok,t41041_ok,t41042_ok,t41043_ok,t41044_ok]
  decide +kernel
def t20154 : CertTree := (.dual 10000 [(882,p 0x2e5a925d324e61e68a41852082102),(589,p 0x172d492688e730f2c420c2104),(588,p 0x2e5a924cf1ce61a2108),(294,p 0x739c294a)] [])
theorem t20154_ok : checkTreeNode 12 85 8 [4,1,7,0,0,6,0,0,3,0,2] [] [] t20154 = true := by
  decide +kernel
def t20153 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f34518828c2),(1,p 0x5cb524ba641cc3cd2c418820c2),(2,p 0x5cb524ba241cc3cd24418820c2),(3,p 0x5cb5248a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t20153_ok : checkTreeNode 12 85 8 [4,1,0,0,0,6,0,0,3,0,2] [7] [] t20153 = true := by
  decide +kernel
def t20152 : CertTree := (.dual 2 [(1,p 0x4cf34631458e18c4)] [])
theorem t20152_ok : checkTreeNode 12 85 8 [4,1,0,0,6,0,0,0,3,7,2] [] [] t20152 = true := by
  decide +kernel
def t20151 : CertTree := (.dual 10003 [(556,p 0x2e5a922d482698e628d2c518820c2),(833,p 0x2e5a922d482688e628d24418818c2),(278,p 0x2e5a922d482678c628d24418818c2)] [])
theorem t20151_ok : checkTreeNode 12 85 8 [4,1,0,0,6,0,0,7,3,0,2] [] [] t20151 = true := by
  decide +kernel
def t20150 : CertTree := (.branch false t41033 [(2,t41034),(3,t41035),(5,t41036),(7,t41037),(9,t41038)])
theorem t20150_ok : checkTreeNode 12 85 8 [4,1,0,0,6,0,7,0,3,0,2] [] [] t20150 = true := by
  dsimp only [t20150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41033_ok,t41034_ok,t41035_ok,t41036_ok,t41037_ok,t41038_ok]
  decide +kernel
def t20149 : CertTree := (.branch false t41027 [(2,t41028),(3,t41029),(6,t41030),(7,t41031),(9,t41032)])
theorem t20149_ok : checkTreeNode 12 85 8 [4,1,0,0,6,7,0,0,3,0,2] [] [] t20149 = true := by
  dsimp only [t20149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41027_ok,t41028_ok,t41029_ok,t41030_ok,t41031_ok,t41032_ok]
  decide +kernel
def t20148 : CertTree := (.branch false t41021 [(2,t41022),(5,t41023),(6,t41024),(7,t41025),(9,t41026)])
theorem t20148_ok : checkTreeNode 12 85 8 [4,1,0,7,6,0,0,0,3,0,2] [] [] t20148 = true := by
  dsimp only [t20148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41021_ok,t41022_ok,t41023_ok,t41024_ok,t41025_ok,t41026_ok]
  decide +kernel
def t20147 : CertTree := (.dual 10001 [(357,p 0x2e5a925d34c831468a41852082902),(357,p 0x2e5a925d344731468a41852082902),(715,p 0x172d492699e398a2c420c2104),(714,p 0x2e5a924cf3c63142108)] [])
theorem t20147_ok : checkTreeNode 12 85 8 [4,1,7,0,6,0,0,0,3,0,2] [] [] t20147 = true := by
  decide +kernel
def t20146 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f34518828c2),(1,p 0x5cb524ba688e628d2c418820c2),(2,p 0x5cb524ba288e628d24418820c2),(3,p 0x5cb5248a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t20146_ok : checkTreeNode 12 85 8 [4,1,0,0,6,0,0,0,3,0,2] [7] [] t20146 = true := by
  decide +kernel
def t9163 : CertTree := (.branch false t20153 [(2,t20154),(3,t20155),(4,t20156),(6,t20157),(7,t20158),(9,t20159)])
theorem t9163_ok : checkTreeNode 12 85 7 [4,1,0,0,0,6,0,0,3,0,2] [] [] t9163 = true := by
  dsimp only [t9163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20153_ok,t20154_ok,t20155_ok,t20156_ok,t20157_ok,t20158_ok,t20159_ok]
  decide +kernel
def t9162 : CertTree := (.branch false t20146 [(2,t20147),(3,t20148),(5,t20149),(6,t20150),(7,t20151),(9,t20152)])
theorem t9162_ok : checkTreeNode 12 85 7 [4,1,0,0,6,0,0,0,3,0,2] [] [] t9162 = true := by
  dsimp only [t9162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20146_ok,t20147_ok,t20148_ok,t20149_ok,t20150_ok,t20151_ok,t20152_ok]
  decide +kernel
end Pure12L85
