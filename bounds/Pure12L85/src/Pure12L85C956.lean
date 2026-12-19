import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210781 : CertTree := (.conflictDup 1 3 7 9)
theorem t210781_ok : checkTreeNode 12 85 17 [1,6,16,8,11,9,4,10,12,3,2] [] [] t210781 = true := by
  decide +kernel
def t210780 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210780_ok : checkTreeNode 12 85 17 [1,6,0,8,11,9,4,10,12,3,2] [16] [] t210780 = true := by
  decide +kernel
def t209881 : CertTree := (.branch false t210780 [(2,t210781)])
theorem t209881_ok : checkTreeNode 12 85 16 [1,6,0,8,11,9,4,10,12,3,2] [] [] t209881 = true := by
  dsimp only [t209881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210780_ok,t210781_ok]
  decide +kernel
def t209865 : CertTree := (.conflictDup 0 3 7 11)
theorem t209865_ok : checkTreeNode 12 85 16 [1,6,15,10,14,4,12,9,8,3,2] [] [] t209865 = true := by
  decide +kernel
def t209864 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t209864_ok : checkTreeNode 12 85 16 [1,6,0,10,14,4,12,9,8,3,2] [15] [] t209864 = true := by
  decide +kernel
def t206820 : CertTree := (.advance 8 10 t209881)
theorem t206820_ok : checkTreeNode 12 85 15 [1,6,0,8,11,9,4,10,12,3,2] [] [] t206820 = true := by
  dsimp only [t206820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209881_ok]
  decide +kernel
def t206729 : CertTree := (.branch false t209864 [(2,t209865)])
theorem t206729_ok : checkTreeNode 12 85 15 [1,6,0,10,14,4,12,9,8,3,2] [] [] t206729 = true := by
  dsimp only [t206729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209864_ok,t209865_ok]
  decide +kernel
def t206728 : CertTree := (.conflictDup 1 3 7 10)
theorem t206728_ok : checkTreeNode 12 85 15 [1,6,14,10,0,4,12,9,8,3,2] [] [] t206728 = true := by
  decide +kernel
def t206727 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t206727_ok : checkTreeNode 12 85 15 [1,6,0,10,0,4,12,9,8,3,2] [14] [] t206727 = true := by
  decide +kernel
def t206726 : CertTree := (.conflictDup 3 5 7 11)
theorem t206726_ok : checkTreeNode 12 85 15 [1,6,0,9,14,4,12,10,8,3,2] [] [] t206726 = true := by
  decide +kernel
def t206725 : CertTree := (.conflictDup 2 4 7 11)
theorem t206725_ok : checkTreeNode 12 85 15 [1,6,14,9,0,4,12,10,8,3,2] [] [] t206725 = true := by
  decide +kernel
def t206724 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t206724_ok : checkTreeNode 12 85 15 [1,6,0,9,0,4,12,10,8,3,2] [14] [] t206724 = true := by
  decide +kernel
def t197916 : CertTree := (.conflictDup 4 6 7 10)
theorem t197916_ok : checkTreeNode 12 85 14 [1,6,0,8,10,13,4,11,9,3,2] [] [] t197916 = true := by
  decide +kernel
def t197915 : CertTree := (.conflictDup 0 3 7 9)
theorem t197915_ok : checkTreeNode 12 85 14 [1,6,13,8,10,0,4,11,9,3,2] [] [] t197915 = true := by
  decide +kernel
def t197914 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t197914_ok : checkTreeNode 12 85 14 [1,6,0,8,10,0,4,11,9,3,2] [13] [] t197914 = true := by
  decide +kernel
def t197913 : CertTree := (.conflictDup 4 7 7 10)
theorem t197913_ok : checkTreeNode 12 85 14 [1,6,0,8,10,11,4,13,9,3,2] [] [] t197913 = true := by
  decide +kernel
def t197912 : CertTree := (.conflictDup 2 4 4 6)
theorem t197912_ok : checkTreeNode 12 85 14 [1,6,13,8,10,11,4,0,9,3,2] [] [] t197912 = true := by
  decide +kernel
def t197911 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t197911_ok : checkTreeNode 12 85 14 [1,6,0,8,10,11,4,0,9,3,2] [13] [] t197911 = true := by
  decide +kernel
def t197910 : CertTree := (.advance 6 8 t206820)
theorem t197910_ok : checkTreeNode 12 85 14 [1,6,0,8,11,9,4,10,12,3,2] [] [] t197910 = true := by
  dsimp only [t197910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206820_ok]
  decide +kernel
def t197693 : CertTree := (.branch false t206727 [(2,t206728),(4,t206729)])
theorem t197693_ok : checkTreeNode 12 85 14 [1,6,0,10,0,4,12,9,8,3,2] [] [] t197693 = true := by
  dsimp only [t197693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206727_ok,t206728_ok,t206729_ok]
  decide +kernel
def t197692 : CertTree := (.branch false t206724 [(2,t206725),(4,t206726)])
theorem t197692_ok : checkTreeNode 12 85 14 [1,6,0,9,0,4,12,10,8,3,2] [] [] t197692 = true := by
  dsimp only [t197692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206724_ok,t206725_ok,t206726_ok]
  decide +kernel
def t178526 : CertTree := (.branch false t197914 [(2,t197915),(5,t197916)])
theorem t178526_ok : checkTreeNode 12 85 13 [1,6,0,8,10,0,4,11,9,3,2] [] [] t178526 = true := by
  dsimp only [t178526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197914_ok,t197915_ok,t197916_ok]
  decide +kernel
def t178525 : CertTree := (.branch false t197911 [(2,t197912),(7,t197913)])
theorem t178525_ok : checkTreeNode 12 85 13 [1,6,0,8,10,11,4,0,9,3,2] [] [] t178525 = true := by
  dsimp only [t178525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197911_ok,t197912_ok,t197913_ok]
  decide +kernel
def t178524 : CertTree := (.conflictDup 4 6 7 9)
theorem t178524_ok : checkTreeNode 12 85 13 [1,6,0,8,11,10,4,9,12,3,2] [] [] t178524 = true := by
  decide +kernel
def t178523 : CertTree := (.conflictDup 0 3 3 5)
theorem t178523_ok : checkTreeNode 12 85 13 [1,6,12,8,11,10,4,9,0,3,2] [] [] t178523 = true := by
  decide +kernel
def t178522 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t178522_ok : checkTreeNode 12 85 13 [1,6,0,8,11,10,4,9,0,3,2] [12] [] t178522 = true := by
  decide +kernel
def t178521 : CertTree := (.conflictDup 1 3 8 11)
theorem t178521_ok : checkTreeNode 12 85 13 [1,6,11,8,0,10,4,9,12,3,2] [] [] t178521 = true := by
  decide +kernel
def t178520 : CertTree := (.conflictDup 0 4 4 7)
theorem t178520_ok : checkTreeNode 12 85 13 [1,6,11,8,12,10,4,9,0,3,2] [] [] t178520 = true := by
  decide +kernel
def t178519 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t178519_ok : checkTreeNode 12 85 13 [1,6,11,8,0,10,4,9,0,3,2] [12] [] t178519 = true := by
  decide +kernel
def t178518 : CertTree := (.conflictDup 5 7 8 11)
theorem t178518_ok : checkTreeNode 12 85 13 [1,6,0,8,10,12,4,9,11,3,2] [] [] t178518 = true := by
  decide +kernel
def t178517 : CertTree := (.conflictDup 2 4 7 9)
theorem t178517_ok : checkTreeNode 12 85 13 [1,6,12,8,10,0,4,9,11,3,2] [] [] t178517 = true := by
  decide +kernel
def t178516 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t178516_ok : checkTreeNode 12 85 13 [1,6,0,8,10,0,4,9,11,3,2] [12] [] t178516 = true := by
  decide +kernel
def t178515 : CertTree := (.conflictDup 5 7 8 10)
theorem t178515_ok : checkTreeNode 12 85 13 [1,6,0,8,10,11,4,9,12,3,2] [] [] t178515 = true := by
  decide +kernel
def t178514 : CertTree := (.conflictDup 1 3 3 5)
theorem t178514_ok : checkTreeNode 12 85 13 [1,6,12,8,10,11,4,9,0,3,2] [] [] t178514 = true := by
  decide +kernel
def t178513 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t178513_ok : checkTreeNode 12 85 13 [1,6,0,8,10,11,4,9,0,3,2] [12] [] t178513 = true := by
  decide +kernel
def t178512 : CertTree := (.conflictDup 0 3 8 11)
theorem t178512_ok : checkTreeNode 12 85 13 [1,6,10,8,11,0,4,9,12,3,2] [] [] t178512 = true := by
  decide +kernel
def t178511 : CertTree := (.conflictDup 0 4 5 8)
theorem t178511_ok : checkTreeNode 12 85 13 [1,6,10,8,11,12,4,9,0,3,2] [] [] t178511 = true := by
  decide +kernel
def t178510 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t178510_ok : checkTreeNode 12 85 13 [1,6,10,8,11,0,4,9,0,3,2] [12] [] t178510 = true := by
  decide +kernel
def t178509 : CertTree := (.advance 5 7 t197910)
theorem t178509_ok : checkTreeNode 12 85 13 [1,6,0,8,11,9,4,10,12,3,2] [] [] t178509 = true := by
  dsimp only [t178509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197910_ok]
  decide +kernel
def t178508 : CertTree := (.conflictDup 2 4 4 6)
theorem t178508_ok : checkTreeNode 12 85 13 [1,6,12,8,11,9,4,10,0,3,2] [] [] t178508 = true := by
  decide +kernel
def t178507 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t178507_ok : checkTreeNode 12 85 13 [1,6,0,8,11,9,4,10,0,3,2] [12] [] t178507 = true := by
  decide +kernel
def t178506 : CertTree := (.conflictDup 1 3 8 11)
theorem t178506_ok : checkTreeNode 12 85 13 [1,6,11,8,0,9,4,10,12,3,2] [] [] t178506 = true := by
  decide +kernel
def t178505 : CertTree := (.conflictDup 1 4 4 7)
theorem t178505_ok : checkTreeNode 12 85 13 [1,6,11,8,12,9,4,10,0,3,2] [] [] t178505 = true := by
  decide +kernel
def t178504 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t178504_ok : checkTreeNode 12 85 13 [1,6,11,8,0,9,4,10,0,3,2] [12] [] t178504 = true := by
  decide +kernel
def t178503 : CertTree := (.conflictDup 6 8 8 11)
theorem t178503_ok : checkTreeNode 12 85 13 [1,6,0,8,10,9,4,12,11,3,2] [] [] t178503 = true := by
  decide +kernel
def t178502 : CertTree := (.conflictDup 0 3 4 6)
theorem t178502_ok : checkTreeNode 12 85 13 [1,6,12,8,10,9,4,0,11,3,2] [] [] t178502 = true := by
  decide +kernel
def t178501 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t178501_ok : checkTreeNode 12 85 13 [1,6,0,8,10,9,4,0,11,3,2] [12] [] t178501 = true := by
  decide +kernel
def t178500 : CertTree := (.conflictDup 6 8 8 10)
theorem t178500_ok : checkTreeNode 12 85 13 [1,6,0,8,10,9,4,11,12,3,2] [] [] t178500 = true := by
  decide +kernel
def t178499 : CertTree := (.conflictDup 0 3 4 6)
theorem t178499_ok : checkTreeNode 12 85 13 [1,6,12,8,10,9,4,11,0,3,2] [] [] t178499 = true := by
  decide +kernel
def t178498 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t178498_ok : checkTreeNode 12 85 13 [1,6,0,8,10,9,4,11,0,3,2] [12] [] t178498 = true := by
  decide +kernel
def t178497 : CertTree := (.conflictDup 3 5 8 11)
theorem t178497_ok : checkTreeNode 12 85 13 [1,6,0,8,9,11,4,10,12,3,2] [] [] t178497 = true := by
  decide +kernel
def t178496 : CertTree := (.conflictDup 2 4 4 6)
theorem t178496_ok : checkTreeNode 12 85 13 [1,6,12,8,9,11,4,10,0,3,2] [] [] t178496 = true := by
  decide +kernel
def t178495 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t178495_ok : checkTreeNode 12 85 13 [1,6,0,8,9,11,4,10,0,3,2] [12] [] t178495 = true := by
  decide +kernel
def t178494 : CertTree := (.conflictDup 3 5 8 11)
theorem t178494_ok : checkTreeNode 12 85 13 [1,6,0,8,9,10,4,11,12,3,2] [] [] t178494 = true := by
  decide +kernel
def t178493 : CertTree := (.conflictDup 0 3 4 6)
theorem t178493_ok : checkTreeNode 12 85 13 [1,6,12,8,9,10,4,11,0,3,2] [] [] t178493 = true := by
  decide +kernel
def t178492 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t178492_ok : checkTreeNode 12 85 13 [1,6,0,8,9,10,4,11,0,3,2] [12] [] t178492 = true := by
  decide +kernel
def t178491 : CertTree := (.conflictDup 2 4 8 11)
theorem t178491_ok : checkTreeNode 12 85 13 [1,6,9,8,11,0,4,10,12,3,2] [] [] t178491 = true := by
  decide +kernel
def t178490 : CertTree := (.conflictDup 0 3 5 7)
theorem t178490_ok : checkTreeNode 12 85 13 [1,6,9,8,11,12,4,10,0,3,2] [] [] t178490 = true := by
  decide +kernel
def t178489 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t178489_ok : checkTreeNode 12 85 13 [1,6,9,8,11,0,4,10,0,3,2] [12] [] t178489 = true := by
  decide +kernel
def t178488 : CertTree := (.conflictDup 2 4 8 11)
theorem t178488_ok : checkTreeNode 12 85 13 [1,6,9,8,11,10,4,0,12,3,2] [] [] t178488 = true := by
  decide +kernel
def t178487 : CertTree := (.conflictDup 0 3 6 8)
theorem t178487_ok : checkTreeNode 12 85 13 [1,6,9,8,11,10,4,12,0,3,2] [] [] t178487 = true := by
  decide +kernel
def t178486 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t178486_ok : checkTreeNode 12 85 13 [1,6,9,8,11,10,4,0,0,3,2] [12] [] t178486 = true := by
  decide +kernel
def t178485 : CertTree := (.conflictDup 0 3 8 10)
theorem t178485_ok : checkTreeNode 12 85 13 [1,6,8,11,10,0,4,9,12,3,2] [] [] t178485 = true := by
  decide +kernel
def t178484 : CertTree := (.conflictDup 1 4 5 8)
theorem t178484_ok : checkTreeNode 12 85 13 [1,6,8,11,10,12,4,9,0,3,2] [] [] t178484 = true := by
  decide +kernel
def t178483 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t178483_ok : checkTreeNode 12 85 13 [1,6,8,11,10,0,4,9,0,3,2] [12] [] t178483 = true := by
  decide +kernel
def t178482 : CertTree := (.conflictDup 0 3 8 10)
theorem t178482_ok : checkTreeNode 12 85 13 [1,6,8,10,11,0,4,9,12,3,2] [] [] t178482 = true := by
  decide +kernel
def t178481 : CertTree := (.conflictDup 0 4 5 8)
theorem t178481_ok : checkTreeNode 12 85 13 [1,6,8,10,11,12,4,9,0,3,2] [] [] t178481 = true := by
  decide +kernel
def t178480 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t178480_ok : checkTreeNode 12 85 13 [1,6,8,10,11,0,4,9,0,3,2] [12] [] t178480 = true := by
  decide +kernel
def t178139 : CertTree := (.advance 8 11 t197693)
theorem t178139_ok : checkTreeNode 12 85 13 [1,6,0,10,0,4,12,9,8,3,2] [] [] t178139 = true := by
  dsimp only [t178139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197693_ok]
  decide +kernel
def t178138 : CertTree := (.conflictDup 3 5 7 11)
theorem t178138_ok : checkTreeNode 12 85 13 [1,6,0,10,12,4,0,9,8,3,2] [] [] t178138 = true := by
  decide +kernel
def t178137 : CertTree := (.conflictDup 2 4 7 11)
theorem t178137_ok : checkTreeNode 12 85 13 [1,6,12,10,0,4,0,9,8,3,2] [] [] t178137 = true := by
  decide +kernel
def t178136 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t178136_ok : checkTreeNode 12 85 13 [1,6,0,10,0,4,0,9,8,3,2] [12] [] t178136 = true := by
  decide +kernel
def t178135 : CertTree := (.advance 8 11 t197692)
theorem t178135_ok : checkTreeNode 12 85 13 [1,6,0,9,0,4,12,10,8,3,2] [] [] t178135 = true := by
  dsimp only [t178135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197692_ok]
  decide +kernel
def t178134 : CertTree := (.conflictDup 3 5 7 10)
theorem t178134_ok : checkTreeNode 12 85 13 [1,6,0,9,12,4,0,10,8,3,2] [] [] t178134 = true := by
  decide +kernel
def t178133 : CertTree := (.conflictDup 2 4 7 10)
theorem t178133_ok : checkTreeNode 12 85 13 [1,6,12,9,0,4,0,10,8,3,2] [] [] t178133 = true := by
  decide +kernel
def t178132 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t178132_ok : checkTreeNode 12 85 13 [1,6,0,9,0,4,0,10,8,3,2] [12] [] t178132 = true := by
  decide +kernel
def t145844 : CertTree := (.advance 8 10 t178526)
theorem t145844_ok : checkTreeNode 12 85 12 [1,6,0,8,10,0,4,11,9,3,2] [] [] t145844 = true := by
  dsimp only [t145844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178526_ok]
  decide +kernel
def t145843 : CertTree := (.advance 8 10 t178525)
theorem t145843_ok : checkTreeNode 12 85 12 [1,6,0,8,10,11,4,0,9,3,2] [] [] t145843 = true := by
  dsimp only [t145843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178525_ok]
  decide +kernel
def t145842 : CertTree := (.conflictDup 0 3 3 5)
theorem t145842_ok : checkTreeNode 12 85 12 [1,6,11,8,10,0,4,0,9,3,2] [] [] t145842 = true := by
  decide +kernel
def t145841 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t145841_ok : checkTreeNode 12 85 12 [1,6,0,8,10,0,4,0,9,3,2] [11] [] t145841 = true := by
  decide +kernel
def t145840 : CertTree := (.conflictDup 5 7 8 10)
theorem t145840_ok : checkTreeNode 12 85 12 [1,6,0,8,0,10,4,9,11,3,2] [] [] t145840 = true := by
  decide +kernel
def t145839 : CertTree := (.branch false t178522 [(2,t178523),(8,t178524)])
theorem t145839_ok : checkTreeNode 12 85 12 [1,6,0,8,11,10,4,9,0,3,2] [] [] t145839 = true := by
  dsimp only [t145839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178522_ok,t178523_ok,t178524_ok]
  decide +kernel
def t145838 : CertTree := (.branch false t178519 [(4,t178520),(8,t178521)])
theorem t145838_ok : checkTreeNode 12 85 12 [1,6,11,8,0,10,4,9,0,3,2] [] [] t145838 = true := by
  dsimp only [t145838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178519_ok,t178520_ok,t178521_ok]
  decide +kernel
def t145837 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t145837_ok : checkTreeNode 12 85 12 [1,6,0,8,0,10,4,9,0,3,2] [11] [] t145837 = true := by
  decide +kernel
def t145836 : CertTree := (.branch false t178516 [(2,t178517),(5,t178518)])
theorem t145836_ok : checkTreeNode 12 85 12 [1,6,0,8,10,0,4,9,11,3,2] [] [] t145836 = true := by
  dsimp only [t145836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178516_ok,t178517_ok,t178518_ok]
  decide +kernel
def t145835 : CertTree := (.branch false t178513 [(2,t178514),(8,t178515)])
theorem t145835_ok : checkTreeNode 12 85 12 [1,6,0,8,10,11,4,9,0,3,2] [] [] t145835 = true := by
  dsimp only [t145835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178513_ok,t178514_ok,t178515_ok]
  decide +kernel
def t145834 : CertTree := (.conflictDup 0 3 3 5)
theorem t145834_ok : checkTreeNode 12 85 12 [1,6,11,8,10,0,4,9,0,3,2] [] [] t145834 = true := by
  decide +kernel
def t145833 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t145833_ok : checkTreeNode 12 85 12 [1,6,0,8,10,0,4,9,0,3,2] [11] [] t145833 = true := by
  decide +kernel
def t145832 : CertTree := (.conflictDup 1 3 8 11)
theorem t145832_ok : checkTreeNode 12 85 12 [1,6,10,8,0,0,4,9,11,3,2] [] [] t145832 = true := by
  decide +kernel
def t145831 : CertTree := (.conflictDup 1 4 5 8)
theorem t145831_ok : checkTreeNode 12 85 12 [1,6,10,8,0,11,4,9,0,3,2] [] [] t145831 = true := by
  decide +kernel
def t145830 : CertTree := (.branch false t178510 [(5,t178511),(8,t178512)])
theorem t145830_ok : checkTreeNode 12 85 12 [1,6,10,8,11,0,4,9,0,3,2] [] [] t145830 = true := by
  dsimp only [t145830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178510_ok,t178511_ok,t178512_ok]
  decide +kernel
def t145829 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t145829_ok : checkTreeNode 12 85 12 [1,6,10,8,0,0,4,9,0,3,2] [11] [] t145829 = true := by
  decide +kernel
def t145828 : CertTree := (.conflictDup 6 8 8 10)
theorem t145828_ok : checkTreeNode 12 85 12 [1,6,0,8,0,9,4,10,11,3,2] [] [] t145828 = true := by
  decide +kernel
def t145827 : CertTree := (.branch false t178507 [(2,t178508),(8,t178509)])
theorem t145827_ok : checkTreeNode 12 85 12 [1,6,0,8,11,9,4,10,0,3,2] [] [] t145827 = true := by
  dsimp only [t145827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178507_ok,t178508_ok,t178509_ok]
  decide +kernel
def t145826 : CertTree := (.branch false t178504 [(4,t178505),(8,t178506)])
theorem t145826_ok : checkTreeNode 12 85 12 [1,6,11,8,0,9,4,10,0,3,2] [] [] t145826 = true := by
  dsimp only [t145826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178504_ok,t178505_ok,t178506_ok]
  decide +kernel
def t145825 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t145825_ok : checkTreeNode 12 85 12 [1,6,0,8,0,9,4,10,0,3,2] [11] [] t145825 = true := by
  decide +kernel
def t145824 : CertTree := (.branch false t178501 [(2,t178502),(7,t178503)])
theorem t145824_ok : checkTreeNode 12 85 12 [1,6,0,8,10,9,4,0,11,3,2] [] [] t145824 = true := by
  dsimp only [t145824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178501_ok,t178502_ok,t178503_ok]
  decide +kernel
def t145823 : CertTree := (.branch false t178498 [(2,t178499),(8,t178500)])
theorem t145823_ok : checkTreeNode 12 85 12 [1,6,0,8,10,9,4,11,0,3,2] [] [] t145823 = true := by
  dsimp only [t145823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178498_ok,t178499_ok,t178500_ok]
  decide +kernel
def t145822 : CertTree := (.conflictDup 2 4 4 6)
theorem t145822_ok : checkTreeNode 12 85 12 [1,6,11,8,10,9,4,0,0,3,2] [] [] t145822 = true := by
  decide +kernel
def t145821 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t145821_ok : checkTreeNode 12 85 12 [1,6,0,8,10,9,4,0,0,3,2] [11] [] t145821 = true := by
  decide +kernel
def t145820 : CertTree := (.conflictDup 1 3 8 11)
theorem t145820_ok : checkTreeNode 12 85 12 [1,6,10,8,0,9,4,0,11,3,2] [] [] t145820 = true := by
  decide +kernel
def t145819 : CertTree := (.conflictDup 1 4 5 8)
theorem t145819_ok : checkTreeNode 12 85 12 [1,6,10,8,0,9,4,11,0,3,2] [] [] t145819 = true := by
  decide +kernel
def t145818 : CertTree := (.conflictDup 1 4 4 7)
theorem t145818_ok : checkTreeNode 12 85 12 [1,6,10,8,11,9,4,0,0,3,2] [] [] t145818 = true := by
  decide +kernel
def t145817 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t145817_ok : checkTreeNode 12 85 12 [1,6,10,8,0,9,4,0,0,3,2] [11] [] t145817 = true := by
  decide +kernel
def t145816 : CertTree := (.conflictDup 6 8 8 11)
theorem t145816_ok : checkTreeNode 12 85 12 [1,6,0,8,9,0,4,11,10,3,2] [] [] t145816 = true := by
  decide +kernel
def t145815 : CertTree := (.conflictDup 5 7 8 11)
theorem t145815_ok : checkTreeNode 12 85 12 [1,6,0,8,9,11,4,0,10,3,2] [] [] t145815 = true := by
  decide +kernel
def t145814 : CertTree := (.conflictDup 1 3 3 5)
theorem t145814_ok : checkTreeNode 12 85 12 [1,6,11,8,9,0,4,0,10,3,2] [] [] t145814 = true := by
  decide +kernel
def t145813 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t145813_ok : checkTreeNode 12 85 12 [1,6,0,8,9,0,4,0,10,3,2] [11] [] t145813 = true := by
  decide +kernel
def t145812 : CertTree := (.conflictDup 6 8 8 10)
theorem t145812_ok : checkTreeNode 12 85 12 [1,6,0,8,9,0,4,10,11,3,2] [] [] t145812 = true := by
  decide +kernel
def t145811 : CertTree := (.branch false t178495 [(2,t178496),(8,t178497)])
theorem t145811_ok : checkTreeNode 12 85 12 [1,6,0,8,9,11,4,10,0,3,2] [] [] t145811 = true := by
  dsimp only [t145811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178495_ok,t178496_ok,t178497_ok]
  decide +kernel
def t145810 : CertTree := (.conflictDup 1 3 3 5)
theorem t145810_ok : checkTreeNode 12 85 12 [1,6,11,8,9,0,4,10,0,3,2] [] [] t145810 = true := by
  decide +kernel
def t145809 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t145809_ok : checkTreeNode 12 85 12 [1,6,0,8,9,0,4,10,0,3,2] [11] [] t145809 = true := by
  decide +kernel
def t145808 : CertTree := (.conflictDup 5 7 8 10)
theorem t145808_ok : checkTreeNode 12 85 12 [1,6,0,8,9,10,4,0,11,3,2] [] [] t145808 = true := by
  decide +kernel
def t145807 : CertTree := (.branch false t178492 [(2,t178493),(8,t178494)])
theorem t145807_ok : checkTreeNode 12 85 12 [1,6,0,8,9,10,4,11,0,3,2] [] [] t145807 = true := by
  dsimp only [t145807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178492_ok,t178493_ok,t178494_ok]
  decide +kernel
def t145806 : CertTree := (.conflictDup 2 4 4 6)
theorem t145806_ok : checkTreeNode 12 85 12 [1,6,11,8,9,10,4,0,0,3,2] [] [] t145806 = true := by
  decide +kernel
def t145805 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t145805_ok : checkTreeNode 12 85 12 [1,6,0,8,9,10,4,0,0,3,2] [11] [] t145805 = true := by
  decide +kernel
def t145804 : CertTree := (.conflictDup 0 3 8 11)
theorem t145804_ok : checkTreeNode 12 85 12 [1,6,9,8,0,0,4,10,11,3,2] [] [] t145804 = true := by
  decide +kernel
def t145803 : CertTree := (.conflictDup 1 3 5 7)
theorem t145803_ok : checkTreeNode 12 85 12 [1,6,9,8,0,11,4,10,0,3,2] [] [] t145803 = true := by
  decide +kernel
def t145802 : CertTree := (.branch false t178489 [(5,t178490),(8,t178491)])
theorem t145802_ok : checkTreeNode 12 85 12 [1,6,9,8,11,0,4,10,0,3,2] [] [] t145802 = true := by
  dsimp only [t145802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178489_ok,t178490_ok,t178491_ok]
  decide +kernel
def t145801 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t145801_ok : checkTreeNode 12 85 12 [1,6,9,8,0,0,4,10,0,3,2] [11] [] t145801 = true := by
  decide +kernel
def t145800 : CertTree := (.conflictDup 0 3 8 11)
theorem t145800_ok : checkTreeNode 12 85 12 [1,6,9,8,0,10,4,0,11,3,2] [] [] t145800 = true := by
  decide +kernel
def t145799 : CertTree := (.conflictDup 1 3 6 8)
theorem t145799_ok : checkTreeNode 12 85 12 [1,6,9,8,0,10,4,11,0,3,2] [] [] t145799 = true := by
  decide +kernel
def t145798 : CertTree := (.branch false t178486 [(7,t178487),(8,t178488)])
theorem t145798_ok : checkTreeNode 12 85 12 [1,6,9,8,11,10,4,0,0,3,2] [] [] t145798 = true := by
  dsimp only [t145798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178486_ok,t178487_ok,t178488_ok]
  decide +kernel
def t145797 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t145797_ok : checkTreeNode 12 85 12 [1,6,9,8,0,10,4,0,0,3,2] [11] [] t145797 = true := by
  decide +kernel
def t145796 : CertTree := (.conflictDup 0 3 8 11)
theorem t145796_ok : checkTreeNode 12 85 12 [1,6,9,8,10,0,4,0,11,3,2] [] [] t145796 = true := by
  decide +kernel
def t145795 : CertTree := (.conflictDup 1 3 6 8)
theorem t145795_ok : checkTreeNode 12 85 12 [1,6,9,8,10,0,4,11,0,3,2] [] [] t145795 = true := by
  decide +kernel
def t145794 : CertTree := (.conflictDup 1 3 5 7)
theorem t145794_ok : checkTreeNode 12 85 12 [1,6,9,8,10,11,4,0,0,3,2] [] [] t145794 = true := by
  decide +kernel
def t145793 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t145793_ok : checkTreeNode 12 85 12 [1,6,9,8,10,0,4,0,0,3,2] [11] [] t145793 = true := by
  decide +kernel
def t145792 : CertTree := (.conflictDup 1 3 8 10)
theorem t145792_ok : checkTreeNode 12 85 12 [1,6,8,0,10,0,4,9,11,3,2] [] [] t145792 = true := by
  decide +kernel
def t145791 : CertTree := (.conflictDup 0 3 5 7)
theorem t145791_ok : checkTreeNode 12 85 12 [1,6,8,0,10,11,4,9,0,3,2] [] [] t145791 = true := by
  decide +kernel
def t145790 : CertTree := (.branch false t178483 [(5,t178484),(8,t178485)])
theorem t145790_ok : checkTreeNode 12 85 12 [1,6,8,11,10,0,4,9,0,3,2] [] [] t145790 = true := by
  dsimp only [t145790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178483_ok,t178484_ok,t178485_ok]
  decide +kernel
def t145789 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t145789_ok : checkTreeNode 12 85 12 [1,6,8,0,10,0,4,9,0,3,2] [11] [] t145789 = true := by
  decide +kernel
def t145788 : CertTree := (.conflictDup 1 3 8 10)
theorem t145788_ok : checkTreeNode 12 85 12 [1,6,8,10,0,0,4,9,11,3,2] [] [] t145788 = true := by
  decide +kernel
def t145787 : CertTree := (.conflictDup 1 4 5 8)
theorem t145787_ok : checkTreeNode 12 85 12 [1,6,8,10,0,11,4,9,0,3,2] [] [] t145787 = true := by
  decide +kernel
def t145786 : CertTree := (.branch false t178480 [(5,t178481),(8,t178482)])
theorem t145786_ok : checkTreeNode 12 85 12 [1,6,8,10,11,0,4,9,0,3,2] [] [] t145786 = true := by
  dsimp only [t145786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178480_ok,t178481_ok,t178482_ok]
  decide +kernel
def t145785 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t145785_ok : checkTreeNode 12 85 12 [1,6,8,10,0,0,4,9,0,3,2] [11] [] t145785 = true := by
  decide +kernel
def t145784 : CertTree := (.conflictDup 1 3 8 10)
theorem t145784_ok : checkTreeNode 12 85 12 [1,6,8,0,10,9,4,0,11,3,2] [] [] t145784 = true := by
  decide +kernel
def t145783 : CertTree := (.conflictDup 0 3 6 8)
theorem t145783_ok : checkTreeNode 12 85 12 [1,6,8,0,10,9,4,11,0,3,2] [] [] t145783 = true := by
  decide +kernel
def t145782 : CertTree := (.conflictDup 2 4 4 6)
theorem t145782_ok : checkTreeNode 12 85 12 [1,6,8,11,10,9,4,0,0,3,2] [] [] t145782 = true := by
  decide +kernel
def t145781 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t145781_ok : checkTreeNode 12 85 12 [1,6,8,0,10,9,4,0,0,3,2] [11] [] t145781 = true := by
  decide +kernel
def t145780 : CertTree := (.conflictDup 1 3 8 10)
theorem t145780_ok : checkTreeNode 12 85 12 [1,6,8,10,0,9,4,0,11,3,2] [] [] t145780 = true := by
  decide +kernel
def t145779 : CertTree := (.conflictDup 0 3 6 8)
theorem t145779_ok : checkTreeNode 12 85 12 [1,6,8,10,0,9,4,11,0,3,2] [] [] t145779 = true := by
  decide +kernel
def t145778 : CertTree := (.conflictDup 1 4 4 7)
theorem t145778_ok : checkTreeNode 12 85 12 [1,6,8,10,11,9,4,0,0,3,2] [] [] t145778 = true := by
  decide +kernel
def t145777 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t145777_ok : checkTreeNode 12 85 12 [1,6,8,10,0,9,4,0,0,3,2] [11] [] t145777 = true := by
  decide +kernel
def t145776 : CertTree := (.conflictDup 1 3 8 10)
theorem t145776_ok : checkTreeNode 12 85 12 [1,6,8,10,9,0,4,0,11,3,2] [] [] t145776 = true := by
  decide +kernel
def t145775 : CertTree := (.conflictDup 0 3 6 8)
theorem t145775_ok : checkTreeNode 12 85 12 [1,6,8,10,9,0,4,11,0,3,2] [] [] t145775 = true := by
  decide +kernel
def t145774 : CertTree := (.conflictDup 0 3 5 7)
theorem t145774_ok : checkTreeNode 12 85 12 [1,6,8,10,9,11,4,0,0,3,2] [] [] t145774 = true := by
  decide +kernel
def t145773 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t145773_ok : checkTreeNode 12 85 12 [1,6,8,10,9,0,4,0,0,3,2] [11] [] t145773 = true := by
  decide +kernel
def t145772 : CertTree := (.conflictDup 1 3 8 10)
theorem t145772_ok : checkTreeNode 12 85 12 [1,6,8,9,10,0,4,0,11,3,2] [] [] t145772 = true := by
  decide +kernel
def t145771 : CertTree := (.conflictDup 0 3 6 8)
theorem t145771_ok : checkTreeNode 12 85 12 [1,6,8,9,10,0,4,11,0,3,2] [] [] t145771 = true := by
  decide +kernel
def t145770 : CertTree := (.conflictDup 0 3 5 7)
theorem t145770_ok : checkTreeNode 12 85 12 [1,6,8,9,10,11,4,0,0,3,2] [] [] t145770 = true := by
  decide +kernel
def t145769 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t145769_ok : checkTreeNode 12 85 12 [1,6,8,9,10,0,4,0,0,3,2] [11] [] t145769 = true := by
  decide +kernel
def t145397 : CertTree := (.branch false t178136 [(2,t178137),(4,t178138),(6,t178139)])
theorem t145397_ok : checkTreeNode 12 85 12 [1,6,0,10,0,4,0,9,8,3,2] [] [] t145397 = true := by
  dsimp only [t145397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178136_ok,t178137_ok,t178138_ok,t178139_ok]
  decide +kernel
def t145396 : CertTree := (.branch false t178132 [(2,t178133),(4,t178134),(6,t178135)])
theorem t145396_ok : checkTreeNode 12 85 12 [1,6,0,9,0,4,0,10,8,3,2] [] [] t145396 = true := by
  dsimp only [t145396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178132_ok,t178133_ok,t178134_ok,t178135_ok]
  decide +kernel
def t106262 : CertTree := (.conflictDup 6 8 8 11)
theorem t106262_ok : checkTreeNode 12 85 11 [1,6,0,8,0,0,4,10,9,3,2] [] [] t106262 = true := by
  decide +kernel
def t106261 : CertTree := (.conflictDup 5 7 8 11)
theorem t106261_ok : checkTreeNode 12 85 11 [1,6,0,8,0,10,4,0,9,3,2] [] [] t106261 = true := by
  decide +kernel
def t106260 : CertTree := (.branch false t145841 [(2,t145842),(5,t145843),(7,t145844)])
theorem t106260_ok : checkTreeNode 12 85 11 [1,6,0,8,10,0,4,0,9,3,2] [] [] t106260 = true := by
  dsimp only [t106260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145841_ok,t145842_ok,t145843_ok,t145844_ok]
  decide +kernel
def t106259 : CertTree := (.dual 2 [(1,p 0x44841c7962948)] [])
theorem t106259_ok : checkTreeNode 12 85 11 [1,6,10,8,0,0,4,0,9,3,2] [] [] t106259 = true := by
  decide +kernel
def t106258 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t106258_ok : checkTreeNode 12 85 11 [1,6,0,8,0,0,4,0,9,3,2] [10] [] t106258 = true := by
  decide +kernel
def t106257 : CertTree := (.conflictDup 6 8 8 10)
theorem t106257_ok : checkTreeNode 12 85 11 [1,6,0,8,0,0,4,9,10,3,2] [] [] t106257 = true := by
  decide +kernel
def t106256 : CertTree := (.branch false t145837 [(2,t145838),(4,t145839),(8,t145840)])
theorem t106256_ok : checkTreeNode 12 85 11 [1,6,0,8,0,10,4,9,0,3,2] [] [] t106256 = true := by
  dsimp only [t106256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145837_ok,t145838_ok,t145839_ok,t145840_ok]
  decide +kernel
def t106255 : CertTree := (.branch false t145833 [(2,t145834),(5,t145835),(8,t145836)])
theorem t106255_ok : checkTreeNode 12 85 11 [1,6,0,8,10,0,4,9,0,3,2] [] [] t106255 = true := by
  dsimp only [t106255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145833_ok,t145834_ok,t145835_ok,t145836_ok]
  decide +kernel
def t106254 : CertTree := (.branch false t145829 [(4,t145830),(5,t145831),(8,t145832)])
theorem t106254_ok : checkTreeNode 12 85 11 [1,6,10,8,0,0,4,9,0,3,2] [] [] t106254 = true := by
  dsimp only [t106254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145829_ok,t145830_ok,t145831_ok,t145832_ok]
  decide +kernel
def t106253 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t106253_ok : checkTreeNode 12 85 11 [1,6,0,8,0,0,4,9,0,3,2] [10] [] t106253 = true := by
  decide +kernel
def t106252 : CertTree := (.conflictDup 5 7 8 10)
theorem t106252_ok : checkTreeNode 12 85 11 [1,6,0,8,0,9,4,0,10,3,2] [] [] t106252 = true := by
  decide +kernel
def t106251 : CertTree := (.branch false t145825 [(2,t145826),(4,t145827),(8,t145828)])
theorem t106251_ok : checkTreeNode 12 85 11 [1,6,0,8,0,9,4,10,0,3,2] [] [] t106251 = true := by
  dsimp only [t106251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145825_ok,t145826_ok,t145827_ok,t145828_ok]
  decide +kernel
def t106250 : CertTree := (.branch false t145821 [(2,t145822),(7,t145823),(8,t145824)])
theorem t106250_ok : checkTreeNode 12 85 11 [1,6,0,8,10,9,4,0,0,3,2] [] [] t106250 = true := by
  dsimp only [t106250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145821_ok,t145822_ok,t145823_ok,t145824_ok]
  decide +kernel
def t106249 : CertTree := (.branch false t145817 [(4,t145818),(7,t145819),(8,t145820)])
theorem t106249_ok : checkTreeNode 12 85 11 [1,6,10,8,0,9,4,0,0,3,2] [] [] t106249 = true := by
  dsimp only [t106249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145817_ok,t145818_ok,t145819_ok,t145820_ok]
  decide +kernel
def t106248 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t106248_ok : checkTreeNode 12 85 11 [1,6,0,8,0,9,4,0,0,3,2] [10] [] t106248 = true := by
  decide +kernel
def t106247 : CertTree := (.branch false t145813 [(2,t145814),(5,t145815),(7,t145816)])
theorem t106247_ok : checkTreeNode 12 85 11 [1,6,0,8,9,0,4,0,10,3,2] [] [] t106247 = true := by
  dsimp only [t106247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145813_ok,t145814_ok,t145815_ok,t145816_ok]
  decide +kernel
def t106246 : CertTree := (.branch false t145809 [(2,t145810),(5,t145811),(8,t145812)])
theorem t106246_ok : checkTreeNode 12 85 11 [1,6,0,8,9,0,4,10,0,3,2] [] [] t106246 = true := by
  dsimp only [t106246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145809_ok,t145810_ok,t145811_ok,t145812_ok]
  decide +kernel
def t106245 : CertTree := (.branch false t145805 [(2,t145806),(7,t145807),(8,t145808)])
theorem t106245_ok : checkTreeNode 12 85 11 [1,6,0,8,9,10,4,0,0,3,2] [] [] t106245 = true := by
  dsimp only [t106245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145805_ok,t145806_ok,t145807_ok,t145808_ok]
  decide +kernel
def t106244 : CertTree := (.conflictDup 0 3 3 5)
theorem t106244_ok : checkTreeNode 12 85 11 [1,6,10,8,9,0,4,0,0,3,2] [] [] t106244 = true := by
  decide +kernel
def t106243 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t106243_ok : checkTreeNode 12 85 11 [1,6,0,8,9,0,4,0,0,3,2] [10] [] t106243 = true := by
  decide +kernel
def t106242 : CertTree := (.conflictDup 1 3 8 11)
theorem t106242_ok : checkTreeNode 12 85 11 [1,6,9,8,0,0,4,0,10,3,2] [] [] t106242 = true := by
  decide +kernel
def t106241 : CertTree := (.branch false t145801 [(4,t145802),(5,t145803),(8,t145804)])
theorem t106241_ok : checkTreeNode 12 85 11 [1,6,9,8,0,0,4,10,0,3,2] [] [] t106241 = true := by
  dsimp only [t106241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145801_ok,t145802_ok,t145803_ok,t145804_ok]
  decide +kernel
def t106240 : CertTree := (.branch false t145797 [(4,t145798),(7,t145799),(8,t145800)])
theorem t106240_ok : checkTreeNode 12 85 11 [1,6,9,8,0,10,4,0,0,3,2] [] [] t106240 = true := by
  dsimp only [t106240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145797_ok,t145798_ok,t145799_ok,t145800_ok]
  decide +kernel
def t106239 : CertTree := (.branch false t145793 [(5,t145794),(7,t145795),(8,t145796)])
theorem t106239_ok : checkTreeNode 12 85 11 [1,6,9,8,10,0,4,0,0,3,2] [] [] t106239 = true := by
  dsimp only [t106239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145793_ok,t145794_ok,t145795_ok,t145796_ok]
  decide +kernel
def t106238 : CertTree := (.dual 48 [(2,p 0xbae5a0e4d11ca40c51852882942),(1,p 0x2eb9283913c62902946),(2,p 0x175c841c89e3148),(3,p 0x1744841c79a2948),(1,p 0x21081a294a)] [])
theorem t106238_ok : checkTreeNode 12 85 11 [1,6,9,8,0,0,4,0,0,3,2] [10] [] t106238 = true := by
  decide +kernel
def t106237 : CertTree := (.conflictDup 0 3 8 11)
theorem t106237_ok : checkTreeNode 12 85 11 [1,6,8,0,0,0,4,9,10,3,2] [] [] t106237 = true := by
  decide +kernel
def t106236 : CertTree := (.conflictDup 1 3 5 7)
theorem t106236_ok : checkTreeNode 12 85 11 [1,6,8,0,0,10,4,9,0,3,2] [] [] t106236 = true := by
  decide +kernel
def t106235 : CertTree := (.branch false t145789 [(3,t145790),(5,t145791),(8,t145792)])
theorem t106235_ok : checkTreeNode 12 85 11 [1,6,8,0,10,0,4,9,0,3,2] [] [] t106235 = true := by
  dsimp only [t106235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145789_ok,t145790_ok,t145791_ok,t145792_ok]
  decide +kernel
def t106234 : CertTree := (.branch false t145785 [(4,t145786),(5,t145787),(8,t145788)])
theorem t106234_ok : checkTreeNode 12 85 11 [1,6,8,10,0,0,4,9,0,3,2] [] [] t106234 = true := by
  dsimp only [t106234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145785_ok,t145786_ok,t145787_ok,t145788_ok]
  decide +kernel
def t106233 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a278c41852082902),(1,p 0xb96940949c89e68a41842082102),(2,p 0x5cb4a089e68841842082102),(3,p 0xb4a479a2908),(1,p 0x6962108)] [])
theorem t106233_ok : checkTreeNode 12 85 11 [1,6,8,0,0,0,4,9,0,3,2] [10] [] t106233 = true := by
  decide +kernel
def t106232 : CertTree := (.conflictDup 0 3 8 11)
theorem t106232_ok : checkTreeNode 12 85 11 [1,6,8,0,0,9,4,0,10,3,2] [] [] t106232 = true := by
  decide +kernel
def t106231 : CertTree := (.conflictDup 1 3 6 8)
theorem t106231_ok : checkTreeNode 12 85 11 [1,6,8,0,0,9,4,10,0,3,2] [] [] t106231 = true := by
  decide +kernel
def t106230 : CertTree := (.branch false t145781 [(3,t145782),(7,t145783),(8,t145784)])
theorem t106230_ok : checkTreeNode 12 85 11 [1,6,8,0,10,9,4,0,0,3,2] [] [] t106230 = true := by
  dsimp only [t106230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145781_ok,t145782_ok,t145783_ok,t145784_ok]
  decide +kernel
def t106229 : CertTree := (.branch false t145777 [(4,t145778),(7,t145779),(8,t145780)])
theorem t106229_ok : checkTreeNode 12 85 11 [1,6,8,10,0,9,4,0,0,3,2] [] [] t106229 = true := by
  dsimp only [t106229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145777_ok,t145778_ok,t145779_ok,t145780_ok]
  decide +kernel
def t106228 : CertTree := (.dual 48 [(2,p 0xbae5a0e25062278c41852082902),(1,p 0xbae4a0e21061e68a41842082102),(2,p 0xbae420e21061e68841842082102),(3,p 0x5d121071a2908),(1,p 0x2108162108)] [])
theorem t106228_ok : checkTreeNode 12 85 11 [1,6,8,0,0,9,4,0,0,3,2] [10] [] t106228 = true := by
  decide +kernel
def t106227 : CertTree := (.conflictDup 0 3 8 11)
theorem t106227_ok : checkTreeNode 12 85 11 [1,6,8,0,9,0,4,0,10,3,2] [] [] t106227 = true := by
  decide +kernel
def t106226 : CertTree := (.conflictDup 1 3 6 8)
theorem t106226_ok : checkTreeNode 12 85 11 [1,6,8,0,9,0,4,10,0,3,2] [] [] t106226 = true := by
  decide +kernel
def t106225 : CertTree := (.conflictDup 1 3 5 7)
theorem t106225_ok : checkTreeNode 12 85 11 [1,6,8,0,9,10,4,0,0,3,2] [] [] t106225 = true := by
  decide +kernel
def t106224 : CertTree := (.branch false t145773 [(5,t145774),(7,t145775),(8,t145776)])
theorem t106224_ok : checkTreeNode 12 85 11 [1,6,8,10,9,0,4,0,0,3,2] [] [] t106224 = true := by
  dsimp only [t106224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145773_ok,t145774_ok,t145775_ok,t145776_ok]
  decide +kernel
def t106223 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t106223_ok : checkTreeNode 12 85 11 [1,6,8,0,9,0,4,0,0,3,2] [10] [] t106223 = true := by
  decide +kernel
def t106222 : CertTree := (.conflictDup 0 3 8 11)
theorem t106222_ok : checkTreeNode 12 85 11 [1,6,8,9,0,0,4,0,10,3,2] [] [] t106222 = true := by
  decide +kernel
def t106221 : CertTree := (.conflictDup 1 3 6 8)
theorem t106221_ok : checkTreeNode 12 85 11 [1,6,8,9,0,0,4,10,0,3,2] [] [] t106221 = true := by
  decide +kernel
def t106220 : CertTree := (.conflictDup 1 3 5 7)
theorem t106220_ok : checkTreeNode 12 85 11 [1,6,8,9,0,10,4,0,0,3,2] [] [] t106220 = true := by
  decide +kernel
def t106219 : CertTree := (.branch false t145769 [(5,t145770),(7,t145771),(8,t145772)])
theorem t106219_ok : checkTreeNode 12 85 11 [1,6,8,9,10,0,4,0,0,3,2] [] [] t106219 = true := by
  dsimp only [t106219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145769_ok,t145770_ok,t145771_ok,t145772_ok]
  decide +kernel
def t106218 : CertTree := (.dual 48 [(2,p 0xbae5a0e4d11ca40c51852882942),(1,p 0x2eb9283913c62902946),(2,p 0x175c841c89e3148),(3,p 0x1744841c79a2948),(1,p 0x21081a294a)] [])
theorem t106218_ok : checkTreeNode 12 85 11 [1,6,8,9,0,0,4,0,0,3,2] [10] [] t106218 = true := by
  decide +kernel
def t105956 : CertTree := (.dual 10000 [(667,p 0x44f24418820c2),(666,p 0x3cd24418820c2),(667,p 0x34b1c318818c2)] [])
theorem t105956_ok : checkTreeNode 12 85 11 [1,6,0,0,0,4,10,9,8,3,2] [] [] t105956 = true := by
  decide +kernel
def t105955 : CertTree := (.dual 1 [(1,p 0x1ce71218c6)] [])
theorem t105955_ok : checkTreeNode 12 85 11 [1,6,0,0,10,4,0,9,8,3,2] [] [] t105955 = true := by
  decide +kernel
def t105954 : CertTree := (.advance 8 10 t145397)
theorem t105954_ok : checkTreeNode 12 85 11 [1,6,0,10,0,4,0,9,8,3,2] [] [] t105954 = true := by
  dsimp only [t105954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145397_ok]
  decide +kernel
def t105953 : CertTree := (.conflictDup 0 3 7 9)
theorem t105953_ok : checkTreeNode 12 85 11 [1,6,10,0,0,4,0,9,8,3,2] [] [] t105953 = true := by
  decide +kernel
def t105952 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t105952_ok : checkTreeNode 12 85 11 [1,6,0,0,0,4,0,9,8,3,2] [10] [] t105952 = true := by
  decide +kernel
def t105951 : CertTree := (.advance 8 10 t145396)
theorem t105951_ok : checkTreeNode 12 85 11 [1,6,0,9,0,4,0,10,8,3,2] [] [] t105951 = true := by
  dsimp only [t105951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145396_ok]
  decide +kernel
def t105950 : CertTree := (.dual 2 [(1,p 0x10840629418c6),(1,p 0x842018c6)] [])
theorem t105950_ok : checkTreeNode 12 85 11 [1,6,0,9,0,4,10,0,8,3,2] [] [] t105950 = true := by
  decide +kernel
def t105949 : CertTree := (.dual 1 [(1,p 0x44739c18c6)] [])
theorem t105949_ok : checkTreeNode 12 85 11 [1,6,0,9,10,4,0,0,8,3,2] [] [] t105949 = true := by
  decide +kernel
def t105948 : CertTree := (.dual 2 [(1,p 0x133c7398314a)] [])
theorem t105948_ok : checkTreeNode 12 85 11 [1,6,10,9,0,4,0,0,8,3,2] [] [] t105948 = true := by
  decide +kernel
def t105947 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t105947_ok : checkTreeNode 12 85 11 [1,6,0,9,0,4,0,0,8,3,2] [10] [] t105947 = true := by
  decide +kernel
def t68335 : CertTree := (.branch false t106258 [(2,t106259),(4,t106260),(5,t106261),(7,t106262)])
theorem t68335_ok : checkTreeNode 12 85 10 [1,6,0,8,0,0,4,0,9,3,2] [] [] t68335 = true := by
  dsimp only [t68335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106258_ok,t106259_ok,t106260_ok,t106261_ok,t106262_ok]
  decide +kernel
def t68334 : CertTree := (.branch false t106253 [(2,t106254),(4,t106255),(5,t106256),(8,t106257)])
theorem t68334_ok : checkTreeNode 12 85 10 [1,6,0,8,0,0,4,9,0,3,2] [] [] t68334 = true := by
  dsimp only [t68334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106253_ok,t106254_ok,t106255_ok,t106256_ok,t106257_ok]
  decide +kernel
def t68333 : CertTree := (.branch false t106248 [(2,t106249),(4,t106250),(7,t106251),(8,t106252)])
theorem t68333_ok : checkTreeNode 12 85 10 [1,6,0,8,0,9,4,0,0,3,2] [] [] t68333 = true := by
  dsimp only [t68333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106248_ok,t106249_ok,t106250_ok,t106251_ok,t106252_ok]
  decide +kernel
def t68332 : CertTree := (.branch false t106243 [(2,t106244),(5,t106245),(7,t106246),(8,t106247)])
theorem t68332_ok : checkTreeNode 12 85 10 [1,6,0,8,9,0,4,0,0,3,2] [] [] t68332 = true := by
  dsimp only [t68332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106243_ok,t106244_ok,t106245_ok,t106246_ok,t106247_ok]
  decide +kernel
def t68331 : CertTree := (.branch false t106238 [(4,t106239),(5,t106240),(7,t106241),(8,t106242)])
theorem t68331_ok : checkTreeNode 12 85 10 [1,6,9,8,0,0,4,0,0,3,2] [] [] t68331 = true := by
  dsimp only [t68331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106238_ok,t106239_ok,t106240_ok,t106241_ok,t106242_ok]
  decide +kernel
def t68330 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t68330_ok : checkTreeNode 12 85 10 [1,6,0,8,0,0,4,0,0,3,2] [9] [] t68330 = true := by
  decide +kernel
def t68329 : CertTree := (.conflictDup 1 3 8 11)
theorem t68329_ok : checkTreeNode 12 85 10 [1,6,8,0,0,0,4,0,9,3,2] [] [] t68329 = true := by
  decide +kernel
def t68328 : CertTree := (.branch false t106233 [(3,t106234),(4,t106235),(5,t106236),(8,t106237)])
theorem t68328_ok : checkTreeNode 12 85 10 [1,6,8,0,0,0,4,9,0,3,2] [] [] t68328 = true := by
  dsimp only [t68328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106233_ok,t106234_ok,t106235_ok,t106236_ok,t106237_ok]
  decide +kernel
def t68327 : CertTree := (.branch false t106228 [(3,t106229),(4,t106230),(7,t106231),(8,t106232)])
theorem t68327_ok : checkTreeNode 12 85 10 [1,6,8,0,0,9,4,0,0,3,2] [] [] t68327 = true := by
  dsimp only [t68327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106228_ok,t106229_ok,t106230_ok,t106231_ok,t106232_ok]
  decide +kernel
def t68326 : CertTree := (.branch false t106223 [(3,t106224),(5,t106225),(7,t106226),(8,t106227)])
theorem t68326_ok : checkTreeNode 12 85 10 [1,6,8,0,9,0,4,0,0,3,2] [] [] t68326 = true := by
  dsimp only [t68326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106223_ok,t106224_ok,t106225_ok,t106226_ok,t106227_ok]
  decide +kernel
def t68325 : CertTree := (.branch false t106218 [(4,t106219),(5,t106220),(7,t106221),(8,t106222)])
theorem t68325_ok : checkTreeNode 12 85 10 [1,6,8,9,0,0,4,0,0,3,2] [] [] t68325 = true := by
  dsimp only [t68325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106218_ok,t106219_ok,t106220_ok,t106221_ok,t106222_ok]
  decide +kernel
def t68324 : CertTree := (.dual 48 [(2,p 0x175cb41c9a278c41852082902),(1,p 0x175c941c89e68a41842082102),(2,p 0x175c841c89e68841842082102),(3,p 0x1744841c79a2908),(1,p 0x84206962108)] [])
theorem t68324_ok : checkTreeNode 12 85 10 [1,6,8,0,0,0,4,0,0,3,2] [9] [] t68324 = true := by
  decide +kernel
def t68015 : CertTree := (.branch false t105952 [(2,t105953),(3,t105954),(4,t105955),(6,t105956)])
theorem t68015_ok : checkTreeNode 12 85 10 [1,6,0,0,0,4,0,9,8,3,2] [] [] t68015 = true := by
  dsimp only [t68015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105952_ok,t105953_ok,t105954_ok,t105955_ok,t105956_ok]
  decide +kernel
def t68014 : CertTree := (.conflictDup 5 7 8 11)
theorem t68014_ok : checkTreeNode 12 85 10 [1,6,0,0,0,4,9,0,8,3,2] [] [] t68014 = true := by
  decide +kernel
def t68013 : CertTree := (.conflictDup 4 6 8 11)
theorem t68013_ok : checkTreeNode 12 85 10 [1,6,0,0,9,4,0,0,8,3,2] [] [] t68013 = true := by
  decide +kernel
def t68012 : CertTree := (.branch false t105947 [(2,t105948),(4,t105949),(6,t105950),(7,t105951)])
theorem t68012_ok : checkTreeNode 12 85 10 [1,6,0,9,0,4,0,0,8,3,2] [] [] t68012 = true := by
  dsimp only [t68012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105947_ok,t105948_ok,t105949_ok,t105950_ok,t105951_ok]
  decide +kernel
def t68011 : CertTree := (.dual 1 [(1,p 0x111ce7162108)] [])
theorem t68011_ok : checkTreeNode 12 85 10 [1,6,9,0,0,4,0,0,8,3,2] [] [] t68011 = true := by
  decide +kernel
def t68010 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t68010_ok : checkTreeNode 12 85 10 [1,6,0,0,0,4,0,0,8,3,2] [9] [] t68010 = true := by
  decide +kernel
def t36690 : CertTree := (.branch false t68330 [(2,t68331),(4,t68332),(5,t68333),(7,t68334),(8,t68335)])
theorem t36690_ok : checkTreeNode 12 85 9 [1,6,0,8,0,0,4,0,0,3,2] [] [] t36690 = true := by
  dsimp only [t36690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68330_ok,t68331_ok,t68332_ok,t68333_ok,t68334_ok,t68335_ok]
  decide +kernel
def t36689 : CertTree := (.branch false t68324 [(3,t68325),(4,t68326),(5,t68327),(7,t68328),(8,t68329)])
theorem t36689_ok : checkTreeNode 12 85 9 [1,6,8,0,0,0,4,0,0,3,2] [] [] t36689 = true := by
  dsimp only [t36689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68324_ok,t68325_ok,t68326_ok,t68327_ok,t68328_ok,t68329_ok]
  decide +kernel
def t36688 : CertTree := (.dual 48 [(2,p 0x2eb96839344f34518828c2),(1,p 0x2eb9283913cd2c418820c2),(2,p 0x2eb9083913cd24418820c2),(3,p 0x2e890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t36688_ok : checkTreeNode 12 85 9 [1,6,0,0,0,0,4,0,0,3,2] [8] [] t36688 = true := by
  decide +kernel
def t36538 : CertTree := (.branch false t68010 [(2,t68011),(3,t68012),(4,t68013),(6,t68014),(7,t68015)])
theorem t36538_ok : checkTreeNode 12 85 9 [1,6,0,0,0,4,0,0,8,3,2] [] [] t36538 = true := by
  dsimp only [t36538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68010_ok,t68011_ok,t68012_ok,t68013_ok,t68014_ok,t68015_ok]
  decide +kernel
end Pure12L85
