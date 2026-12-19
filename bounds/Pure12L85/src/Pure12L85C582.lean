import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209062 : CertTree := (.conflictDup 0 5 6 11)
theorem t209062_ok : checkTreeNode 12 85 16 [1,3,15,9,7,14,10,12,5,6,2] [] [] t209062 = true := by
  decide +kernel
def t209061 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t209061_ok : checkTreeNode 12 85 16 [1,3,0,9,7,14,10,12,5,6,2] [15] [] t209061 = true := by
  decide +kernel
def t209060 : CertTree := (.conflictDup 3 6 7 11)
theorem t209060_ok : checkTreeNode 12 85 16 [1,3,14,9,7,12,10,15,5,6,2] [] [] t209060 = true := by
  decide +kernel
def t209059 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t209059_ok : checkTreeNode 12 85 16 [1,3,14,9,7,12,10,0,5,6,2] [15] [] t209059 = true := by
  decide +kernel
def t209058 : CertTree := (.conflictDup 1 4 7 10)
theorem t209058_ok : checkTreeNode 12 85 16 [1,3,15,7,10,12,9,14,5,6,2] [] [] t209058 = true := by
  decide +kernel
def t209057 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t209057_ok : checkTreeNode 12 85 16 [1,3,0,7,10,12,9,14,5,6,2] [15] [] t209057 = true := by
  decide +kernel
def t209056 : CertTree := (.conflictDup 1 4 7 10)
theorem t209056_ok : checkTreeNode 12 85 16 [1,3,15,7,9,12,10,14,5,6,2] [] [] t209056 = true := by
  decide +kernel
def t209055 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t209055_ok : checkTreeNode 12 85 16 [1,3,0,7,9,12,10,14,5,6,2] [15] [] t209055 = true := by
  decide +kernel
def t209054 : CertTree := (.conflictDup 3 6 7 10)
theorem t209054_ok : checkTreeNode 12 85 16 [1,3,14,7,9,10,12,15,5,6,2] [] [] t209054 = true := by
  decide +kernel
def t209053 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t209053_ok : checkTreeNode 12 85 16 [1,3,14,7,9,10,12,0,5,6,2] [15] [] t209053 = true := by
  decide +kernel
def t204591 : CertTree := (.conflictDup 4 6 7 9)
theorem t204591_ok : checkTreeNode 12 85 15 [1,3,0,12,10,9,7,14,5,6,2] [] [] t204591 = true := by
  decide +kernel
def t204590 : CertTree := (.conflictDup 2 4 4 7)
theorem t204590_ok : checkTreeNode 12 85 15 [1,3,14,12,10,9,7,0,5,6,2] [] [] t204590 = true := by
  decide +kernel
def t204589 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t204589_ok : checkTreeNode 12 85 15 [1,3,0,12,10,9,7,0,5,6,2] [14] [] t204589 = true := by
  decide +kernel
def t204588 : CertTree := (.conflictDup 4 6 6 8)
theorem t204588_ok : checkTreeNode 12 85 15 [1,3,0,10,12,9,7,14,5,6,2] [] [] t204588 = true := by
  decide +kernel
def t204587 : CertTree := (.conflictDup 0 4 4 7)
theorem t204587_ok : checkTreeNode 12 85 15 [1,3,14,10,12,9,7,0,5,6,2] [] [] t204587 = true := by
  decide +kernel
def t204586 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t204586_ok : checkTreeNode 12 85 15 [1,3,0,10,12,9,7,0,5,6,2] [14] [] t204586 = true := by
  decide +kernel
def t204585 : CertTree := (.conflictDup 4 6 7 9)
theorem t204585_ok : checkTreeNode 12 85 15 [1,3,0,12,9,10,7,14,5,6,2] [] [] t204585 = true := by
  decide +kernel
def t204584 : CertTree := (.conflictDup 1 3 5 7)
theorem t204584_ok : checkTreeNode 12 85 15 [1,3,14,12,9,10,7,0,5,6,2] [] [] t204584 = true := by
  decide +kernel
def t204583 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t204583_ok : checkTreeNode 12 85 15 [1,3,0,12,9,10,7,0,5,6,2] [14] [] t204583 = true := by
  decide +kernel
def t204582 : CertTree := (.conflictDup 3 5 6 8)
theorem t204582_ok : checkTreeNode 12 85 15 [1,3,0,9,12,10,7,14,5,6,2] [] [] t204582 = true := by
  decide +kernel
def t204581 : CertTree := (.conflictDup 1 3 5 7)
theorem t204581_ok : checkTreeNode 12 85 15 [1,3,14,9,12,10,7,0,5,6,2] [] [] t204581 = true := by
  decide +kernel
def t204580 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t204580_ok : checkTreeNode 12 85 15 [1,3,0,9,12,10,7,0,5,6,2] [14] [] t204580 = true := by
  decide +kernel
def t204579 : CertTree := (.conflictDup 4 6 6 8)
theorem t204579_ok : checkTreeNode 12 85 15 [1,3,0,10,14,7,9,12,5,6,2] [] [] t204579 = true := by
  decide +kernel
def t204578 : CertTree := (.conflictDup 1 3 7 9)
theorem t204578_ok : checkTreeNode 12 85 15 [1,3,14,10,0,7,9,12,5,6,2] [] [] t204578 = true := by
  decide +kernel
def t204577 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t204577_ok : checkTreeNode 12 85 15 [1,3,0,10,0,7,9,12,5,6,2] [14] [] t204577 = true := by
  decide +kernel
def t204576 : CertTree := (.conflictDup 4 6 7 9)
theorem t204576_ok : checkTreeNode 12 85 15 [1,3,0,10,12,7,9,14,5,6,2] [] [] t204576 = true := by
  decide +kernel
def t204575 : CertTree := (.conflictDup 0 4 4 7)
theorem t204575_ok : checkTreeNode 12 85 15 [1,3,14,10,12,7,9,0,5,6,2] [] [] t204575 = true := by
  decide +kernel
def t204574 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t204574_ok : checkTreeNode 12 85 15 [1,3,0,10,12,7,9,0,5,6,2] [14] [] t204574 = true := by
  decide +kernel
def t204573 : CertTree := (.conflictDup 4 6 7 9)
theorem t204573_ok : checkTreeNode 12 85 15 [1,3,0,9,12,7,10,14,5,6,2] [] [] t204573 = true := by
  decide +kernel
def t204572 : CertTree := (.conflictDup 1 3 5 7)
theorem t204572_ok : checkTreeNode 12 85 15 [1,3,14,9,12,7,10,0,5,6,2] [] [] t204572 = true := by
  decide +kernel
def t204571 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t204571_ok : checkTreeNode 12 85 15 [1,3,0,9,12,7,10,0,5,6,2] [14] [] t204571 = true := by
  decide +kernel
def t204570 : CertTree := (.conflictDup 4 6 7 9)
theorem t204570_ok : checkTreeNode 12 85 15 [1,3,0,10,7,12,9,14,5,6,2] [] [] t204570 = true := by
  decide +kernel
def t204569 : CertTree := (.conflictDup 0 4 4 7)
theorem t204569_ok : checkTreeNode 12 85 15 [1,3,14,10,7,12,9,0,5,6,2] [] [] t204569 = true := by
  decide +kernel
def t204568 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t204568_ok : checkTreeNode 12 85 15 [1,3,0,10,7,12,9,0,5,6,2] [14] [] t204568 = true := by
  decide +kernel
def t204567 : CertTree := (.branch false t209061 [(2,t209062)])
theorem t204567_ok : checkTreeNode 12 85 15 [1,3,0,9,7,14,10,12,5,6,2] [] [] t204567 = true := by
  dsimp only [t204567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209061_ok,t209062_ok]
  decide +kernel
def t204566 : CertTree := (.conflictDup 2 4 7 10)
theorem t204566_ok : checkTreeNode 12 85 15 [1,3,14,9,7,0,10,12,5,6,2] [] [] t204566 = true := by
  decide +kernel
def t204565 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t204565_ok : checkTreeNode 12 85 15 [1,3,0,9,7,0,10,12,5,6,2] [14] [] t204565 = true := by
  decide +kernel
def t204564 : CertTree := (.conflictDup 4 6 7 9)
theorem t204564_ok : checkTreeNode 12 85 15 [1,3,0,9,7,12,10,14,5,6,2] [] [] t204564 = true := by
  decide +kernel
def t204563 : CertTree := (.branch false t209059 [(7,t209060)])
theorem t204563_ok : checkTreeNode 12 85 15 [1,3,14,9,7,12,10,0,5,6,2] [] [] t204563 = true := by
  dsimp only [t204563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209059_ok,t209060_ok]
  decide +kernel
def t204562 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t204562_ok : checkTreeNode 12 85 15 [1,3,0,9,7,12,10,0,5,6,2] [14] [] t204562 = true := by
  decide +kernel
def t204561 : CertTree := (.conflictDup 3 5 6 8)
theorem t204561_ok : checkTreeNode 12 85 15 [1,3,0,7,14,10,9,12,5,6,2] [] [] t204561 = true := by
  decide +kernel
def t204560 : CertTree := (.conflictDup 0 4 7 11)
theorem t204560_ok : checkTreeNode 12 85 15 [1,3,14,7,0,10,9,12,5,6,2] [] [] t204560 = true := by
  decide +kernel
def t204559 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t204559_ok : checkTreeNode 12 85 15 [1,3,0,7,0,10,9,12,5,6,2] [14] [] t204559 = true := by
  decide +kernel
def t204558 : CertTree := (.branch false t209057 [(2,t209058)])
theorem t204558_ok : checkTreeNode 12 85 15 [1,3,0,7,10,12,9,14,5,6,2] [] [] t204558 = true := by
  dsimp only [t204558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209057_ok,t209058_ok]
  decide +kernel
def t204557 : CertTree := (.conflictDup 2 4 5 7)
theorem t204557_ok : checkTreeNode 12 85 15 [1,3,14,7,10,12,9,0,5,6,2] [] [] t204557 = true := by
  decide +kernel
def t204556 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t204556_ok : checkTreeNode 12 85 15 [1,3,0,7,10,12,9,0,5,6,2] [14] [] t204556 = true := by
  decide +kernel
def t204555 : CertTree := (.conflictDup 4 6 7 10)
theorem t204555_ok : checkTreeNode 12 85 15 [1,3,0,7,14,9,10,12,5,6,2] [] [] t204555 = true := by
  decide +kernel
def t204554 : CertTree := (.conflictDup 0 4 7 11)
theorem t204554_ok : checkTreeNode 12 85 15 [1,3,14,7,0,9,10,12,5,6,2] [] [] t204554 = true := by
  decide +kernel
def t204553 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t204553_ok : checkTreeNode 12 85 15 [1,3,0,7,0,9,10,12,5,6,2] [14] [] t204553 = true := by
  decide +kernel
def t204552 : CertTree := (.conflictDup 4 6 7 9)
theorem t204552_ok : checkTreeNode 12 85 15 [1,3,0,7,10,9,12,14,5,6,2] [] [] t204552 = true := by
  decide +kernel
def t204551 : CertTree := (.conflictDup 2 4 5 7)
theorem t204551_ok : checkTreeNode 12 85 15 [1,3,14,7,10,9,12,0,5,6,2] [] [] t204551 = true := by
  decide +kernel
def t204550 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t204550_ok : checkTreeNode 12 85 15 [1,3,0,7,10,9,12,0,5,6,2] [14] [] t204550 = true := by
  decide +kernel
def t204549 : CertTree := (.conflictDup 4 6 7 10)
theorem t204549_ok : checkTreeNode 12 85 15 [1,3,0,7,9,14,10,12,5,6,2] [] [] t204549 = true := by
  decide +kernel
def t204548 : CertTree := (.conflictDup 0 4 7 11)
theorem t204548_ok : checkTreeNode 12 85 15 [1,3,14,7,9,0,10,12,5,6,2] [] [] t204548 = true := by
  decide +kernel
def t204547 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t204547_ok : checkTreeNode 12 85 15 [1,3,0,7,9,0,10,12,5,6,2] [14] [] t204547 = true := by
  decide +kernel
def t204546 : CertTree := (.branch false t209055 [(2,t209056)])
theorem t204546_ok : checkTreeNode 12 85 15 [1,3,0,7,9,12,10,14,5,6,2] [] [] t204546 = true := by
  dsimp only [t204546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209055_ok,t209056_ok]
  decide +kernel
def t204545 : CertTree := (.conflictDup 2 4 4 6)
theorem t204545_ok : checkTreeNode 12 85 15 [1,3,14,7,9,12,10,0,5,6,2] [] [] t204545 = true := by
  decide +kernel
def t204544 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t204544_ok : checkTreeNode 12 85 15 [1,3,0,7,9,12,10,0,5,6,2] [14] [] t204544 = true := by
  decide +kernel
def t204543 : CertTree := (.conflictDup 4 6 7 9)
theorem t204543_ok : checkTreeNode 12 85 15 [1,3,0,7,9,10,12,14,5,6,2] [] [] t204543 = true := by
  decide +kernel
def t204542 : CertTree := (.branch false t209053 [(7,t209054)])
theorem t204542_ok : checkTreeNode 12 85 15 [1,3,14,7,9,10,12,0,5,6,2] [] [] t204542 = true := by
  dsimp only [t204542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209053_ok,t209054_ok]
  decide +kernel
def t204541 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t204541_ok : checkTreeNode 12 85 15 [1,3,0,7,9,10,12,0,5,6,2] [14] [] t204541 = true := by
  decide +kernel
def t193528 : CertTree := (.branch false t204589 [(2,t204590),(7,t204591)])
theorem t193528_ok : checkTreeNode 12 85 14 [1,3,0,12,10,9,7,0,5,6,2] [] [] t193528 = true := by
  dsimp only [t193528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204589_ok,t204590_ok,t204591_ok]
  decide +kernel
def t193527 : CertTree := (.branch false t204586 [(2,t204587),(7,t204588)])
theorem t193527_ok : checkTreeNode 12 85 14 [1,3,0,10,12,9,7,0,5,6,2] [] [] t193527 = true := by
  dsimp only [t193527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204586_ok,t204587_ok,t204588_ok]
  decide +kernel
def t193526 : CertTree := (.branch false t204583 [(2,t204584),(7,t204585)])
theorem t193526_ok : checkTreeNode 12 85 14 [1,3,0,12,9,10,7,0,5,6,2] [] [] t193526 = true := by
  dsimp only [t193526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204583_ok,t204584_ok,t204585_ok]
  decide +kernel
def t193525 : CertTree := (.branch false t204580 [(2,t204581),(7,t204582)])
theorem t193525_ok : checkTreeNode 12 85 14 [1,3,0,9,12,10,7,0,5,6,2] [] [] t193525 = true := by
  dsimp only [t193525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204580_ok,t204581_ok,t204582_ok]
  decide +kernel
def t193524 : CertTree := (.branch false t204577 [(2,t204578),(4,t204579)])
theorem t193524_ok : checkTreeNode 12 85 14 [1,3,0,10,0,7,9,12,5,6,2] [] [] t193524 = true := by
  dsimp only [t193524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204577_ok,t204578_ok,t204579_ok]
  decide +kernel
def t193523 : CertTree := (.branch false t204574 [(2,t204575),(7,t204576)])
theorem t193523_ok : checkTreeNode 12 85 14 [1,3,0,10,12,7,9,0,5,6,2] [] [] t193523 = true := by
  dsimp only [t193523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204574_ok,t204575_ok,t204576_ok]
  decide +kernel
def t193522 : CertTree := (.branch false t204571 [(2,t204572),(7,t204573)])
theorem t193522_ok : checkTreeNode 12 85 14 [1,3,0,9,12,7,10,0,5,6,2] [] [] t193522 = true := by
  dsimp only [t193522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204571_ok,t204572_ok,t204573_ok]
  decide +kernel
def t193521 : CertTree := (.branch false t204568 [(2,t204569),(7,t204570)])
theorem t193521_ok : checkTreeNode 12 85 14 [1,3,0,10,7,12,9,0,5,6,2] [] [] t193521 = true := by
  dsimp only [t193521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204568_ok,t204569_ok,t204570_ok]
  decide +kernel
def t193520 : CertTree := (.branch false t204565 [(2,t204566),(5,t204567)])
theorem t193520_ok : checkTreeNode 12 85 14 [1,3,0,9,7,0,10,12,5,6,2] [] [] t193520 = true := by
  dsimp only [t193520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204565_ok,t204566_ok,t204567_ok]
  decide +kernel
def t193519 : CertTree := (.branch false t204562 [(2,t204563),(7,t204564)])
theorem t193519_ok : checkTreeNode 12 85 14 [1,3,0,9,7,12,10,0,5,6,2] [] [] t193519 = true := by
  dsimp only [t193519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204562_ok,t204563_ok,t204564_ok]
  decide +kernel
def t193518 : CertTree := (.branch false t204559 [(2,t204560),(4,t204561)])
theorem t193518_ok : checkTreeNode 12 85 14 [1,3,0,7,0,10,9,12,5,6,2] [] [] t193518 = true := by
  dsimp only [t193518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204559_ok,t204560_ok,t204561_ok]
  decide +kernel
def t193517 : CertTree := (.branch false t204556 [(2,t204557),(7,t204558)])
theorem t193517_ok : checkTreeNode 12 85 14 [1,3,0,7,10,12,9,0,5,6,2] [] [] t193517 = true := by
  dsimp only [t193517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204556_ok,t204557_ok,t204558_ok]
  decide +kernel
def t193516 : CertTree := (.branch false t204553 [(2,t204554),(4,t204555)])
theorem t193516_ok : checkTreeNode 12 85 14 [1,3,0,7,0,9,10,12,5,6,2] [] [] t193516 = true := by
  dsimp only [t193516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204553_ok,t204554_ok,t204555_ok]
  decide +kernel
def t193515 : CertTree := (.branch false t204550 [(2,t204551),(7,t204552)])
theorem t193515_ok : checkTreeNode 12 85 14 [1,3,0,7,10,9,12,0,5,6,2] [] [] t193515 = true := by
  dsimp only [t193515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204550_ok,t204551_ok,t204552_ok]
  decide +kernel
def t193514 : CertTree := (.branch false t204547 [(2,t204548),(5,t204549)])
theorem t193514_ok : checkTreeNode 12 85 14 [1,3,0,7,9,0,10,12,5,6,2] [] [] t193514 = true := by
  dsimp only [t193514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204547_ok,t204548_ok,t204549_ok]
  decide +kernel
def t193513 : CertTree := (.branch false t204544 [(2,t204545),(7,t204546)])
theorem t193513_ok : checkTreeNode 12 85 14 [1,3,0,7,9,12,10,0,5,6,2] [] [] t193513 = true := by
  dsimp only [t193513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204544_ok,t204545_ok,t204546_ok]
  decide +kernel
def t193512 : CertTree := (.branch false t204541 [(2,t204542),(7,t204543)])
theorem t193512_ok : checkTreeNode 12 85 14 [1,3,0,7,9,10,12,0,5,6,2] [] [] t193512 = true := by
  dsimp only [t193512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204541_ok,t204542_ok,t204543_ok]
  decide +kernel
def t170687 : CertTree := (.conflictDup 4 6 6 8)
theorem t170687_ok : checkTreeNode 12 85 13 [1,3,0,0,10,9,7,12,5,6,2] [] [] t170687 = true := by
  decide +kernel
def t170686 : CertTree := (.advance 8 11 t193528)
theorem t170686_ok : checkTreeNode 12 85 13 [1,3,0,12,10,9,7,0,5,6,2] [] [] t170686 = true := by
  dsimp only [t170686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193528_ok]
  decide +kernel
def t170685 : CertTree := (.conflictDup 0 3 5 7)
theorem t170685_ok : checkTreeNode 12 85 13 [1,3,12,0,10,9,7,0,5,6,2] [] [] t170685 = true := by
  decide +kernel
def t170684 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t170684_ok : checkTreeNode 12 85 13 [1,3,0,0,10,9,7,0,5,6,2] [12] [] t170684 = true := by
  decide +kernel
def t170683 : CertTree := (.dual 10000 [(3333,p 0x294a1c318818c2),(6667,p 0x294a)] [])
theorem t170683_ok : checkTreeNode 12 85 13 [1,3,0,10,0,9,7,12,5,6,2] [] [] t170683 = true := by
  decide +kernel
def t170682 : CertTree := (.advance 8 11 t193527)
theorem t170682_ok : checkTreeNode 12 85 13 [1,3,0,10,12,9,7,0,5,6,2] [] [] t170682 = true := by
  dsimp only [t170682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193527_ok]
  decide +kernel
def t170681 : CertTree := (.conflictDup 0 3 5 7)
theorem t170681_ok : checkTreeNode 12 85 13 [1,3,12,10,0,9,7,0,5,6,2] [] [] t170681 = true := by
  decide +kernel
def t170680 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t170680_ok : checkTreeNode 12 85 13 [1,3,0,10,0,9,7,0,5,6,2] [12] [] t170680 = true := by
  decide +kernel
def t170679 : CertTree := (.conflictDup 5 7 7 9)
theorem t170679_ok : checkTreeNode 12 85 13 [1,3,0,0,9,10,7,12,5,6,2] [] [] t170679 = true := by
  decide +kernel
def t170678 : CertTree := (.advance 8 11 t193526)
theorem t170678_ok : checkTreeNode 12 85 13 [1,3,0,12,9,10,7,0,5,6,2] [] [] t170678 = true := by
  dsimp only [t170678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193526_ok]
  decide +kernel
def t170677 : CertTree := (.dual 2 [(1,p 0x44841c2108),(1,p 0x2108)] [])
theorem t170677_ok : checkTreeNode 12 85 13 [1,3,12,0,9,10,7,0,5,6,2] [] [] t170677 = true := by
  decide +kernel
def t170676 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t170676_ok : checkTreeNode 12 85 13 [1,3,0,0,9,10,7,0,5,6,2] [12] [] t170676 = true := by
  decide +kernel
def t170675 : CertTree := (.conflictDup 3 5 6 8)
theorem t170675_ok : checkTreeNode 12 85 13 [1,3,0,10,9,0,7,12,5,6,2] [] [] t170675 = true := by
  decide +kernel
def t170674 : CertTree := (.conflictDup 3 5 5 7)
theorem t170674_ok : checkTreeNode 12 85 13 [1,3,0,10,9,12,7,0,5,6,2] [] [] t170674 = true := by
  decide +kernel
def t170673 : CertTree := (.dual 1 [(1,p 0x8420318c)] [])
theorem t170673_ok : checkTreeNode 12 85 13 [1,3,12,10,9,0,7,0,5,6,2] [] [] t170673 = true := by
  decide +kernel
def t170672 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t170672_ok : checkTreeNode 12 85 13 [1,3,0,10,9,0,7,0,5,6,2] [12] [] t170672 = true := by
  decide +kernel
def t170671 : CertTree := (.conflictDup 5 7 7 9)
theorem t170671_ok : checkTreeNode 12 85 13 [1,3,0,9,0,10,7,12,5,6,2] [] [] t170671 = true := by
  decide +kernel
def t170670 : CertTree := (.advance 8 11 t193525)
theorem t170670_ok : checkTreeNode 12 85 13 [1,3,0,9,12,10,7,0,5,6,2] [] [] t170670 = true := by
  dsimp only [t170670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193525_ok]
  decide +kernel
def t170669 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t170669_ok : checkTreeNode 12 85 13 [1,3,12,9,0,10,7,0,5,6,2] [] [] t170669 = true := by
  decide +kernel
def t170668 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t170668_ok : checkTreeNode 12 85 13 [1,3,0,9,0,10,7,0,5,6,2] [12] [] t170668 = true := by
  decide +kernel
def t170667 : CertTree := (.conflictDup 3 5 6 8)
theorem t170667_ok : checkTreeNode 12 85 13 [1,3,0,9,10,0,7,12,5,6,2] [] [] t170667 = true := by
  decide +kernel
def t170666 : CertTree := (.conflictDup 3 5 5 7)
theorem t170666_ok : checkTreeNode 12 85 13 [1,3,0,9,10,12,7,0,5,6,2] [] [] t170666 = true := by
  decide +kernel
def t170665 : CertTree := (.dual 1 [(1,p 0x8420318c)] [])
theorem t170665_ok : checkTreeNode 12 85 13 [1,3,12,9,10,0,7,0,5,6,2] [] [] t170665 = true := by
  decide +kernel
def t170664 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t170664_ok : checkTreeNode 12 85 13 [1,3,0,9,10,0,7,0,5,6,2] [12] [] t170664 = true := by
  decide +kernel
def t170663 : CertTree := (.advance 8 11 t193524)
theorem t170663_ok : checkTreeNode 12 85 13 [1,3,0,10,0,7,9,12,5,6,2] [] [] t170663 = true := by
  dsimp only [t170663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193524_ok]
  decide +kernel
def t170662 : CertTree := (.advance 8 11 t193523)
theorem t170662_ok : checkTreeNode 12 85 13 [1,3,0,10,12,7,9,0,5,6,2] [] [] t170662 = true := by
  dsimp only [t170662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193523_ok]
  decide +kernel
def t170661 : CertTree := (.conflictDup 0 3 5 7)
theorem t170661_ok : checkTreeNode 12 85 13 [1,3,12,10,0,7,9,0,5,6,2] [] [] t170661 = true := by
  decide +kernel
def t170660 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t170660_ok : checkTreeNode 12 85 13 [1,3,0,10,0,7,9,0,5,6,2] [12] [] t170660 = true := by
  decide +kernel
def t170659 : CertTree := (.conflictDup 5 7 7 9)
theorem t170659_ok : checkTreeNode 12 85 13 [1,3,0,9,0,7,10,12,5,6,2] [] [] t170659 = true := by
  decide +kernel
def t170658 : CertTree := (.advance 8 11 t193522)
theorem t170658_ok : checkTreeNode 12 85 13 [1,3,0,9,12,7,10,0,5,6,2] [] [] t170658 = true := by
  dsimp only [t170658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193522_ok]
  decide +kernel
def t170657 : CertTree := (.dual 4 [(1,p 0x25081a2948),(1,p 0x9420294a)] [])
theorem t170657_ok : checkTreeNode 12 85 13 [1,3,12,9,0,7,10,0,5,6,2] [] [] t170657 = true := by
  decide +kernel
def t170656 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t170656_ok : checkTreeNode 12 85 13 [1,3,0,9,0,7,10,0,5,6,2] [12] [] t170656 = true := by
  decide +kernel
def t170655 : CertTree := (.conflictDup 4 6 7 9)
theorem t170655_ok : checkTreeNode 12 85 13 [1,3,0,9,10,7,0,12,5,6,2] [] [] t170655 = true := by
  decide +kernel
def t170654 : CertTree := (.conflictDup 3 5 5 7)
theorem t170654_ok : checkTreeNode 12 85 13 [1,3,0,9,10,7,12,0,5,6,2] [] [] t170654 = true := by
  decide +kernel
def t170653 : CertTree := (.dual 1 [(1,p 0x2239ce)] [])
theorem t170653_ok : checkTreeNode 12 85 13 [1,3,12,9,10,7,0,0,5,6,2] [] [] t170653 = true := by
  decide +kernel
def t170652 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t170652_ok : checkTreeNode 12 85 13 [1,3,0,9,10,7,0,0,5,6,2] [12] [] t170652 = true := by
  decide +kernel
def t170651 : CertTree := (.conflictDup 4 6 7 9)
theorem t170651_ok : checkTreeNode 12 85 13 [1,3,0,0,7,10,9,12,5,6,2] [] [] t170651 = true := by
  decide +kernel
def t170650 : CertTree := (.conflictDup 3 5 5 7)
theorem t170650_ok : checkTreeNode 12 85 13 [1,3,0,12,7,10,9,0,5,6,2] [] [] t170650 = true := by
  decide +kernel
def t170649 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t170649_ok : checkTreeNode 12 85 13 [1,3,12,0,7,10,9,0,5,6,2] [] [] t170649 = true := by
  decide +kernel
def t170648 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t170648_ok : checkTreeNode 12 85 13 [1,3,0,0,7,10,9,0,5,6,2] [12] [] t170648 = true := by
  decide +kernel
def t170647 : CertTree := (.conflictDup 3 5 7 9)
theorem t170647_ok : checkTreeNode 12 85 13 [1,3,0,10,7,0,9,12,5,6,2] [] [] t170647 = true := by
  decide +kernel
def t170646 : CertTree := (.advance 8 11 t193521)
theorem t170646_ok : checkTreeNode 12 85 13 [1,3,0,10,7,12,9,0,5,6,2] [] [] t170646 = true := by
  dsimp only [t170646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193521_ok]
  decide +kernel
def t170645 : CertTree := (.dual 1 [(1,p 0x8420318c)] [])
theorem t170645_ok : checkTreeNode 12 85 13 [1,3,12,10,7,0,9,0,5,6,2] [] [] t170645 = true := by
  decide +kernel
def t170644 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t170644_ok : checkTreeNode 12 85 13 [1,3,0,10,7,0,9,0,5,6,2] [12] [] t170644 = true := by
  decide +kernel
def t170643 : CertTree := (.advance 8 11 t193520)
theorem t170643_ok : checkTreeNode 12 85 13 [1,3,0,9,7,0,10,12,5,6,2] [] [] t170643 = true := by
  dsimp only [t170643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193520_ok]
  decide +kernel
def t170642 : CertTree := (.advance 8 11 t193519)
theorem t170642_ok : checkTreeNode 12 85 13 [1,3,0,9,7,12,10,0,5,6,2] [] [] t170642 = true := by
  dsimp only [t170642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193519_ok]
  decide +kernel
def t170641 : CertTree := (.conflictDup 0 3 3 5)
theorem t170641_ok : checkTreeNode 12 85 13 [1,3,12,9,7,0,10,0,5,6,2] [] [] t170641 = true := by
  decide +kernel
def t170640 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t170640_ok : checkTreeNode 12 85 13 [1,3,0,9,7,0,10,0,5,6,2] [12] [] t170640 = true := by
  decide +kernel
def t170639 : CertTree := (.advance 8 11 t193518)
theorem t170639_ok : checkTreeNode 12 85 13 [1,3,0,7,0,10,9,12,5,6,2] [] [] t170639 = true := by
  dsimp only [t170639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193518_ok]
  decide +kernel
def t170638 : CertTree := (.conflictDup 3 5 5 7)
theorem t170638_ok : checkTreeNode 12 85 13 [1,3,0,7,12,10,9,0,5,6,2] [] [] t170638 = true := by
  decide +kernel
def t170637 : CertTree := (.conflictDup 2 4 5 7)
theorem t170637_ok : checkTreeNode 12 85 13 [1,3,12,7,0,10,9,0,5,6,2] [] [] t170637 = true := by
  decide +kernel
def t170636 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t170636_ok : checkTreeNode 12 85 13 [1,3,0,7,0,10,9,0,5,6,2] [12] [] t170636 = true := by
  decide +kernel
def t170635 : CertTree := (.conflictDup 3 5 7 9)
theorem t170635_ok : checkTreeNode 12 85 13 [1,3,0,7,10,0,9,12,5,6,2] [] [] t170635 = true := by
  decide +kernel
def t170634 : CertTree := (.advance 8 11 t193517)
theorem t170634_ok : checkTreeNode 12 85 13 [1,3,0,7,10,12,9,0,5,6,2] [] [] t170634 = true := by
  dsimp only [t170634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193517_ok]
  decide +kernel
def t170633 : CertTree := (.dual 1 [(1,p 0x8420318c)] [])
theorem t170633_ok : checkTreeNode 12 85 13 [1,3,12,7,10,0,9,0,5,6,2] [] [] t170633 = true := by
  decide +kernel
def t170632 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t170632_ok : checkTreeNode 12 85 13 [1,3,0,7,10,0,9,0,5,6,2] [12] [] t170632 = true := by
  decide +kernel
def t170631 : CertTree := (.advance 8 11 t193516)
theorem t170631_ok : checkTreeNode 12 85 13 [1,3,0,7,0,9,10,12,5,6,2] [] [] t170631 = true := by
  dsimp only [t170631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193516_ok]
  decide +kernel
def t170630 : CertTree := (.conflictDup 3 5 5 7)
theorem t170630_ok : checkTreeNode 12 85 13 [1,3,0,7,12,9,10,0,5,6,2] [] [] t170630 = true := by
  decide +kernel
def t170629 : CertTree := (.conflictDup 2 4 5 7)
theorem t170629_ok : checkTreeNode 12 85 13 [1,3,12,7,0,9,10,0,5,6,2] [] [] t170629 = true := by
  decide +kernel
def t170628 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t170628_ok : checkTreeNode 12 85 13 [1,3,0,7,0,9,10,0,5,6,2] [12] [] t170628 = true := by
  decide +kernel
def t170627 : CertTree := (.conflictDup 3 5 7 9)
theorem t170627_ok : checkTreeNode 12 85 13 [1,3,0,7,10,9,0,12,5,6,2] [] [] t170627 = true := by
  decide +kernel
def t170626 : CertTree := (.advance 8 11 t193515)
theorem t170626_ok : checkTreeNode 12 85 13 [1,3,0,7,10,9,12,0,5,6,2] [] [] t170626 = true := by
  dsimp only [t170626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193515_ok]
  decide +kernel
def t170625 : CertTree := (.conflictDup 2 4 4 6)
theorem t170625_ok : checkTreeNode 12 85 13 [1,3,12,7,10,9,0,0,5,6,2] [] [] t170625 = true := by
  decide +kernel
def t170624 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t170624_ok : checkTreeNode 12 85 13 [1,3,0,7,10,9,0,0,5,6,2] [12] [] t170624 = true := by
  decide +kernel
def t170623 : CertTree := (.advance 8 11 t193514)
theorem t170623_ok : checkTreeNode 12 85 13 [1,3,0,7,9,0,10,12,5,6,2] [] [] t170623 = true := by
  dsimp only [t170623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193514_ok]
  decide +kernel
def t170622 : CertTree := (.advance 8 11 t193513)
theorem t170622_ok : checkTreeNode 12 85 13 [1,3,0,7,9,12,10,0,5,6,2] [] [] t170622 = true := by
  dsimp only [t170622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193513_ok]
  decide +kernel
def t170621 : CertTree := (.conflictDup 0 3 3 5)
theorem t170621_ok : checkTreeNode 12 85 13 [1,3,12,7,9,0,10,0,5,6,2] [] [] t170621 = true := by
  decide +kernel
def t170620 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t170620_ok : checkTreeNode 12 85 13 [1,3,0,7,9,0,10,0,5,6,2] [12] [] t170620 = true := by
  decide +kernel
def t170619 : CertTree := (.dual 10000 [(3333,p 0x39ce1c318818c2),(6667,p 0x39ce)] [])
theorem t170619_ok : checkTreeNode 12 85 13 [1,3,0,7,9,10,0,12,5,6,2] [] [] t170619 = true := by
  decide +kernel
def t170618 : CertTree := (.advance 8 11 t193512)
theorem t170618_ok : checkTreeNode 12 85 13 [1,3,0,7,9,10,12,0,5,6,2] [] [] t170618 = true := by
  dsimp only [t170618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193512_ok]
  decide +kernel
def t170617 : CertTree := (.conflictDup 2 4 4 6)
theorem t170617_ok : checkTreeNode 12 85 13 [1,3,12,7,9,10,0,0,5,6,2] [] [] t170617 = true := by
  decide +kernel
def t170616 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t170616_ok : checkTreeNode 12 85 13 [1,3,0,7,9,10,0,0,5,6,2] [12] [] t170616 = true := by
  decide +kernel
def t135600 : CertTree := (.branch false t170684 [(2,t170685),(3,t170686),(7,t170687)])
theorem t135600_ok : checkTreeNode 12 85 12 [1,3,0,0,10,9,7,0,5,6,2] [] [] t135600 = true := by
  dsimp only [t135600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170684_ok,t170685_ok,t170686_ok,t170687_ok]
  decide +kernel
def t135599 : CertTree := (.branch false t170680 [(2,t170681),(4,t170682),(7,t170683)])
theorem t135599_ok : checkTreeNode 12 85 12 [1,3,0,10,0,9,7,0,5,6,2] [] [] t135599 = true := by
  dsimp only [t135599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170680_ok,t170681_ok,t170682_ok,t170683_ok]
  decide +kernel
def t135598 : CertTree := (.branch false t170676 [(2,t170677),(3,t170678),(7,t170679)])
theorem t135598_ok : checkTreeNode 12 85 12 [1,3,0,0,9,10,7,0,5,6,2] [] [] t135598 = true := by
  dsimp only [t135598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170676_ok,t170677_ok,t170678_ok,t170679_ok]
  decide +kernel
def t135597 : CertTree := (.branch false t170672 [(2,t170673),(5,t170674),(7,t170675)])
theorem t135597_ok : checkTreeNode 12 85 12 [1,3,0,10,9,0,7,0,5,6,2] [] [] t135597 = true := by
  dsimp only [t135597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170672_ok,t170673_ok,t170674_ok,t170675_ok]
  decide +kernel
def t135596 : CertTree := (.branch false t170668 [(2,t170669),(4,t170670),(7,t170671)])
theorem t135596_ok : checkTreeNode 12 85 12 [1,3,0,9,0,10,7,0,5,6,2] [] [] t135596 = true := by
  dsimp only [t135596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170668_ok,t170669_ok,t170670_ok,t170671_ok]
  decide +kernel
def t135595 : CertTree := (.branch false t170664 [(2,t170665),(5,t170666),(7,t170667)])
theorem t135595_ok : checkTreeNode 12 85 12 [1,3,0,9,10,0,7,0,5,6,2] [] [] t135595 = true := by
  dsimp only [t135595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170664_ok,t170665_ok,t170666_ok,t170667_ok]
  decide +kernel
def t135594 : CertTree := (.branch false t170660 [(2,t170661),(4,t170662),(7,t170663)])
theorem t135594_ok : checkTreeNode 12 85 12 [1,3,0,10,0,7,9,0,5,6,2] [] [] t135594 = true := by
  dsimp only [t135594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170660_ok,t170661_ok,t170662_ok,t170663_ok]
  decide +kernel
def t135593 : CertTree := (.branch false t170656 [(2,t170657),(4,t170658),(7,t170659)])
theorem t135593_ok : checkTreeNode 12 85 12 [1,3,0,9,0,7,10,0,5,6,2] [] [] t135593 = true := by
  dsimp only [t135593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170656_ok,t170657_ok,t170658_ok,t170659_ok]
  decide +kernel
def t135592 : CertTree := (.branch false t170652 [(2,t170653),(6,t170654),(7,t170655)])
theorem t135592_ok : checkTreeNode 12 85 12 [1,3,0,9,10,7,0,0,5,6,2] [] [] t135592 = true := by
  dsimp only [t135592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170652_ok,t170653_ok,t170654_ok,t170655_ok]
  decide +kernel
def t135591 : CertTree := (.branch false t170648 [(2,t170649),(3,t170650),(7,t170651)])
theorem t135591_ok : checkTreeNode 12 85 12 [1,3,0,0,7,10,9,0,5,6,2] [] [] t135591 = true := by
  dsimp only [t135591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170648_ok,t170649_ok,t170650_ok,t170651_ok]
  decide +kernel
def t135590 : CertTree := (.branch false t170644 [(2,t170645),(5,t170646),(7,t170647)])
theorem t135590_ok : checkTreeNode 12 85 12 [1,3,0,10,7,0,9,0,5,6,2] [] [] t135590 = true := by
  dsimp only [t135590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170644_ok,t170645_ok,t170646_ok,t170647_ok]
  decide +kernel
def t135589 : CertTree := (.branch false t170640 [(2,t170641),(5,t170642),(7,t170643)])
theorem t135589_ok : checkTreeNode 12 85 12 [1,3,0,9,7,0,10,0,5,6,2] [] [] t135589 = true := by
  dsimp only [t135589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170640_ok,t170641_ok,t170642_ok,t170643_ok]
  decide +kernel
def t135588 : CertTree := (.branch false t170636 [(2,t170637),(4,t170638),(7,t170639)])
theorem t135588_ok : checkTreeNode 12 85 12 [1,3,0,7,0,10,9,0,5,6,2] [] [] t135588 = true := by
  dsimp only [t135588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170636_ok,t170637_ok,t170638_ok,t170639_ok]
  decide +kernel
def t135587 : CertTree := (.branch false t170632 [(2,t170633),(5,t170634),(7,t170635)])
theorem t135587_ok : checkTreeNode 12 85 12 [1,3,0,7,10,0,9,0,5,6,2] [] [] t135587 = true := by
  dsimp only [t135587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170632_ok,t170633_ok,t170634_ok,t170635_ok]
  decide +kernel
def t135586 : CertTree := (.branch false t170628 [(2,t170629),(4,t170630),(7,t170631)])
theorem t135586_ok : checkTreeNode 12 85 12 [1,3,0,7,0,9,10,0,5,6,2] [] [] t135586 = true := by
  dsimp only [t135586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170628_ok,t170629_ok,t170630_ok,t170631_ok]
  decide +kernel
def t135585 : CertTree := (.branch false t170624 [(2,t170625),(6,t170626),(7,t170627)])
theorem t135585_ok : checkTreeNode 12 85 12 [1,3,0,7,10,9,0,0,5,6,2] [] [] t135585 = true := by
  dsimp only [t135585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170624_ok,t170625_ok,t170626_ok,t170627_ok]
  decide +kernel
def t135584 : CertTree := (.branch false t170620 [(2,t170621),(5,t170622),(7,t170623)])
theorem t135584_ok : checkTreeNode 12 85 12 [1,3,0,7,9,0,10,0,5,6,2] [] [] t135584 = true := by
  dsimp only [t135584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170620_ok,t170621_ok,t170622_ok,t170623_ok]
  decide +kernel
def t135583 : CertTree := (.branch false t170616 [(2,t170617),(6,t170618),(7,t170619)])
theorem t135583_ok : checkTreeNode 12 85 12 [1,3,0,7,9,10,0,0,5,6,2] [] [] t135583 = true := by
  dsimp only [t135583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170616_ok,t170617_ok,t170618_ok,t170619_ok]
  decide +kernel
def t97513 : CertTree := (.dual 3 [(1,p 0x34b1c318818c2)] [])
theorem t97513_ok : checkTreeNode 12 85 11 [1,3,0,0,0,9,7,10,5,6,2] [] [] t97513 = true := by
  decide +kernel
def t97512 : CertTree := (.advance 8 10 t135600)
theorem t97512_ok : checkTreeNode 12 85 11 [1,3,0,0,10,9,7,0,5,6,2] [] [] t97512 = true := by
  dsimp only [t97512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135600_ok]
  decide +kernel
def t97511 : CertTree := (.advance 8 10 t135599)
theorem t97511_ok : checkTreeNode 12 85 11 [1,3,0,10,0,9,7,0,5,6,2] [] [] t97511 = true := by
  dsimp only [t97511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135599_ok]
  decide +kernel
def t97510 : CertTree := (.conflictDup 1 3 8 11)
theorem t97510_ok : checkTreeNode 12 85 11 [1,3,10,0,0,9,7,0,5,6,2] [] [] t97510 = true := by
  decide +kernel
def t97509 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t97509_ok : checkTreeNode 12 85 11 [1,3,0,0,0,9,7,0,5,6,2] [10] [] t97509 = true := by
  decide +kernel
def t97508 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t97508_ok : checkTreeNode 12 85 11 [1,3,0,0,9,0,7,10,5,6,2] [] [] t97508 = true := by
  decide +kernel
def t97507 : CertTree := (.advance 8 10 t135598)
theorem t97507_ok : checkTreeNode 12 85 11 [1,3,0,0,9,10,7,0,5,6,2] [] [] t97507 = true := by
  dsimp only [t97507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135598_ok]
  decide +kernel
def t97506 : CertTree := (.advance 8 10 t135597)
theorem t97506_ok : checkTreeNode 12 85 11 [1,3,0,10,9,0,7,0,5,6,2] [] [] t97506 = true := by
  dsimp only [t97506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135597_ok]
  decide +kernel
def t97505 : CertTree := (.conflictDup 1 3 8 11)
theorem t97505_ok : checkTreeNode 12 85 11 [1,3,10,0,9,0,7,0,5,6,2] [] [] t97505 = true := by
  decide +kernel
def t97504 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t97504_ok : checkTreeNode 12 85 11 [1,3,0,0,9,0,7,0,5,6,2] [10] [] t97504 = true := by
  decide +kernel
def t97503 : CertTree := (.dual 1 [(1,p 0x34529418c6)] [])
theorem t97503_ok : checkTreeNode 12 85 11 [1,3,0,9,0,0,7,10,5,6,2] [] [] t97503 = true := by
  decide +kernel
def t97502 : CertTree := (.advance 8 10 t135596)
theorem t97502_ok : checkTreeNode 12 85 11 [1,3,0,9,0,10,7,0,5,6,2] [] [] t97502 = true := by
  dsimp only [t97502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135596_ok]
  decide +kernel
def t97501 : CertTree := (.advance 8 10 t135595)
theorem t97501_ok : checkTreeNode 12 85 11 [1,3,0,9,10,0,7,0,5,6,2] [] [] t97501 = true := by
  dsimp only [t97501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135595_ok]
  decide +kernel
def t97500 : CertTree := (.conflictDup 1 3 8 11)
theorem t97500_ok : checkTreeNode 12 85 11 [1,3,10,9,0,0,7,0,5,6,2] [] [] t97500 = true := by
  decide +kernel
def t97499 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t97499_ok : checkTreeNode 12 85 11 [1,3,0,9,0,0,7,0,5,6,2] [10] [] t97499 = true := by
  decide +kernel
def t97498 : CertTree := (.dual 3 [(1,p 0x34b1c318818c2)] [])
theorem t97498_ok : checkTreeNode 12 85 11 [1,3,0,0,0,7,9,10,5,6,2] [] [] t97498 = true := by
  decide +kernel
def t97497 : CertTree := (.dual 10000 [(3333,p 0x1284091c318818c2),(3334,p 0x84202108),(3333,p 0x2108)] [])
theorem t97497_ok : checkTreeNode 12 85 11 [1,3,0,0,10,7,9,0,5,6,2] [] [] t97497 = true := by
  decide +kernel
def t97496 : CertTree := (.advance 8 10 t135594)
theorem t97496_ok : checkTreeNode 12 85 11 [1,3,0,10,0,7,9,0,5,6,2] [] [] t97496 = true := by
  dsimp only [t97496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135594_ok]
  decide +kernel
def t97495 : CertTree := (.conflictDup 1 3 8 11)
theorem t97495_ok : checkTreeNode 12 85 11 [1,3,10,0,0,7,9,0,5,6,2] [] [] t97495 = true := by
  decide +kernel
def t97494 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t97494_ok : checkTreeNode 12 85 11 [1,3,0,0,0,7,9,0,5,6,2] [10] [] t97494 = true := by
  decide +kernel
def t97493 : CertTree := (.dual 1 [(1,p 0xe738529418c6)] [])
theorem t97493_ok : checkTreeNode 12 85 11 [1,3,0,9,0,7,0,10,5,6,2] [] [] t97493 = true := by
  decide +kernel
def t97492 : CertTree := (.advance 8 10 t135593)
theorem t97492_ok : checkTreeNode 12 85 11 [1,3,0,9,0,7,10,0,5,6,2] [] [] t97492 = true := by
  dsimp only [t97492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135593_ok]
  decide +kernel
def t97491 : CertTree := (.advance 8 10 t135592)
theorem t97491_ok : checkTreeNode 12 85 11 [1,3,0,9,10,7,0,0,5,6,2] [] [] t97491 = true := by
  dsimp only [t97491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135592_ok]
  decide +kernel
def t97490 : CertTree := (.conflictDup 1 3 8 11)
theorem t97490_ok : checkTreeNode 12 85 11 [1,3,10,9,0,7,0,0,5,6,2] [] [] t97490 = true := by
  decide +kernel
def t97489 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t97489_ok : checkTreeNode 12 85 11 [1,3,0,9,0,7,0,0,5,6,2] [10] [] t97489 = true := by
  decide +kernel
def t97488 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t97488_ok : checkTreeNode 12 85 11 [1,3,0,0,7,0,9,10,5,6,2] [] [] t97488 = true := by
  decide +kernel
def t97487 : CertTree := (.advance 8 10 t135591)
theorem t97487_ok : checkTreeNode 12 85 11 [1,3,0,0,7,10,9,0,5,6,2] [] [] t97487 = true := by
  dsimp only [t97487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135591_ok]
  decide +kernel
def t97486 : CertTree := (.advance 8 10 t135590)
theorem t97486_ok : checkTreeNode 12 85 11 [1,3,0,10,7,0,9,0,5,6,2] [] [] t97486 = true := by
  dsimp only [t97486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135590_ok]
  decide +kernel
def t97485 : CertTree := (.conflictDup 1 3 8 11)
theorem t97485_ok : checkTreeNode 12 85 11 [1,3,10,0,7,0,9,0,5,6,2] [] [] t97485 = true := by
  decide +kernel
def t97484 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t97484_ok : checkTreeNode 12 85 11 [1,3,0,0,7,0,9,0,5,6,2] [10] [] t97484 = true := by
  decide +kernel
def t97483 : CertTree := (.dual 1 [(1,p 0x3c631818c6)] [])
theorem t97483_ok : checkTreeNode 12 85 11 [1,3,0,9,7,0,0,10,5,6,2] [] [] t97483 = true := by
  decide +kernel
def t97482 : CertTree := (.advance 8 10 t135589)
theorem t97482_ok : checkTreeNode 12 85 11 [1,3,0,9,7,0,10,0,5,6,2] [] [] t97482 = true := by
  dsimp only [t97482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135589_ok]
  decide +kernel
def t97481 : CertTree := (.dual 10000 [(3333,p 0x2639ce1c318818c2),(3334,p 0x2239ce),(3333,p 0x39ce)] [])
theorem t97481_ok : checkTreeNode 12 85 11 [1,3,0,9,7,10,0,0,5,6,2] [] [] t97481 = true := by
  decide +kernel
def t97480 : CertTree := (.conflictDup 1 3 8 11)
theorem t97480_ok : checkTreeNode 12 85 11 [1,3,10,9,7,0,0,0,5,6,2] [] [] t97480 = true := by
  decide +kernel
def t97479 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t97479_ok : checkTreeNode 12 85 11 [1,3,0,9,7,0,0,0,5,6,2] [10] [] t97479 = true := by
  decide +kernel
def t97478 : CertTree := (.dual 1 [(1,p 0x34529418c6)] [])
theorem t97478_ok : checkTreeNode 12 85 11 [1,3,0,7,0,0,9,10,5,6,2] [] [] t97478 = true := by
  decide +kernel
def t97477 : CertTree := (.advance 8 10 t135588)
theorem t97477_ok : checkTreeNode 12 85 11 [1,3,0,7,0,10,9,0,5,6,2] [] [] t97477 = true := by
  dsimp only [t97477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135588_ok]
  decide +kernel
def t97476 : CertTree := (.advance 8 10 t135587)
theorem t97476_ok : checkTreeNode 12 85 11 [1,3,0,7,10,0,9,0,5,6,2] [] [] t97476 = true := by
  dsimp only [t97476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135587_ok]
  decide +kernel
def t97475 : CertTree := (.conflictDup 1 3 8 11)
theorem t97475_ok : checkTreeNode 12 85 11 [1,3,10,7,0,0,9,0,5,6,2] [] [] t97475 = true := by
  decide +kernel
def t97474 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t97474_ok : checkTreeNode 12 85 11 [1,3,0,7,0,0,9,0,5,6,2] [10] [] t97474 = true := by
  decide +kernel
def t97473 : CertTree := (.dual 1 [(1,p 0xe738529418c6)] [])
theorem t97473_ok : checkTreeNode 12 85 11 [1,3,0,7,0,9,0,10,5,6,2] [] [] t97473 = true := by
  decide +kernel
def t97472 : CertTree := (.advance 8 10 t135586)
theorem t97472_ok : checkTreeNode 12 85 11 [1,3,0,7,0,9,10,0,5,6,2] [] [] t97472 = true := by
  dsimp only [t97472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135586_ok]
  decide +kernel
def t97471 : CertTree := (.advance 8 10 t135585)
theorem t97471_ok : checkTreeNode 12 85 11 [1,3,0,7,10,9,0,0,5,6,2] [] [] t97471 = true := by
  dsimp only [t97471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135585_ok]
  decide +kernel
def t97470 : CertTree := (.conflictDup 1 3 8 11)
theorem t97470_ok : checkTreeNode 12 85 11 [1,3,10,7,0,9,0,0,5,6,2] [] [] t97470 = true := by
  decide +kernel
def t97469 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t97469_ok : checkTreeNode 12 85 11 [1,3,0,7,0,9,0,0,5,6,2] [10] [] t97469 = true := by
  decide +kernel
def t97468 : CertTree := (.dual 1 [(1,p 0x3c631818c6)] [])
theorem t97468_ok : checkTreeNode 12 85 11 [1,3,0,7,9,0,0,10,5,6,2] [] [] t97468 = true := by
  decide +kernel
def t97467 : CertTree := (.advance 8 10 t135584)
theorem t97467_ok : checkTreeNode 12 85 11 [1,3,0,7,9,0,10,0,5,6,2] [] [] t97467 = true := by
  dsimp only [t97467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135584_ok]
  decide +kernel
def t97466 : CertTree := (.advance 8 10 t135583)
theorem t97466_ok : checkTreeNode 12 85 11 [1,3,0,7,9,10,0,0,5,6,2] [] [] t97466 = true := by
  dsimp only [t97466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135583_ok]
  decide +kernel
def t97465 : CertTree := (.conflictDup 1 3 8 11)
theorem t97465_ok : checkTreeNode 12 85 11 [1,3,10,7,9,0,0,0,5,6,2] [] [] t97465 = true := by
  decide +kernel
def t97464 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t97464_ok : checkTreeNode 12 85 11 [1,3,0,7,9,0,0,0,5,6,2] [10] [] t97464 = true := by
  decide +kernel
def t59887 : CertTree := (.dual 3 [(1,p 0xf34b1c318818c2)] [])
theorem t59887_ok : checkTreeNode 12 85 10 [1,3,0,0,0,0,7,9,5,6,2] [] [] t59887 = true := by
  decide +kernel
def t59886 : CertTree := (.branch false t97509 [(2,t97510),(3,t97511),(4,t97512),(7,t97513)])
theorem t59886_ok : checkTreeNode 12 85 10 [1,3,0,0,0,9,7,0,5,6,2] [] [] t59886 = true := by
  dsimp only [t59886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97509_ok,t97510_ok,t97511_ok,t97512_ok,t97513_ok]
  decide +kernel
def t59885 : CertTree := (.branch false t97504 [(2,t97505),(3,t97506),(5,t97507),(7,t97508)])
theorem t59885_ok : checkTreeNode 12 85 10 [1,3,0,0,9,0,7,0,5,6,2] [] [] t59885 = true := by
  dsimp only [t59885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97504_ok,t97505_ok,t97506_ok,t97507_ok,t97508_ok]
  decide +kernel
def t59884 : CertTree := (.branch false t97499 [(2,t97500),(4,t97501),(5,t97502),(7,t97503)])
theorem t59884_ok : checkTreeNode 12 85 10 [1,3,0,9,0,0,7,0,5,6,2] [] [] t59884 = true := by
  dsimp only [t59884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97499_ok,t97500_ok,t97501_ok,t97502_ok,t97503_ok]
  decide +kernel
def t59883 : CertTree := (.conflictDup 0 3 8 11)
theorem t59883_ok : checkTreeNode 12 85 10 [1,3,9,0,0,0,7,0,5,6,2] [] [] t59883 = true := by
  decide +kernel
def t59882 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t59882_ok : checkTreeNode 12 85 10 [1,3,0,0,0,0,7,0,5,6,2] [9] [] t59882 = true := by
  decide +kernel
def t59881 : CertTree := (.dual 3 [(1,p 0x2239cc34b1c318818c2)] [])
theorem t59881_ok : checkTreeNode 12 85 10 [1,3,0,0,0,7,0,9,5,6,2] [] [] t59881 = true := by
  decide +kernel
def t59880 : CertTree := (.branch false t97494 [(2,t97495),(3,t97496),(4,t97497),(7,t97498)])
theorem t59880_ok : checkTreeNode 12 85 10 [1,3,0,0,0,7,9,0,5,6,2] [] [] t59880 = true := by
  dsimp only [t59880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97494_ok,t97495_ok,t97496_ok,t97497_ok,t97498_ok]
  decide +kernel
def t59879 : CertTree := (.dual 10000 [(3333,p 0x2678e730b1c318818c2),(3334,p 0x44739c2108)] [])
theorem t59879_ok : checkTreeNode 12 85 10 [1,3,0,0,9,7,0,0,5,6,2] [] [] t59879 = true := by
  decide +kernel
def t59878 : CertTree := (.branch false t97489 [(2,t97490),(4,t97491),(6,t97492),(7,t97493)])
theorem t59878_ok : checkTreeNode 12 85 10 [1,3,0,9,0,7,0,0,5,6,2] [] [] t59878 = true := by
  dsimp only [t59878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97489_ok,t97490_ok,t97491_ok,t97492_ok,t97493_ok]
  decide +kernel
def t59877 : CertTree := (.conflictDup 0 3 8 11)
theorem t59877_ok : checkTreeNode 12 85 10 [1,3,9,0,0,7,0,0,5,6,2] [] [] t59877 = true := by
  decide +kernel
def t59876 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t59876_ok : checkTreeNode 12 85 10 [1,3,0,0,0,7,0,0,5,6,2] [9] [] t59876 = true := by
  decide +kernel
def t59875 : CertTree := (.dual 3 [(1,p 0x2278c628b1c318818c2)] [])
theorem t59875_ok : checkTreeNode 12 85 10 [1,3,0,0,7,0,0,9,5,6,2] [] [] t59875 = true := by
  decide +kernel
def t59874 : CertTree := (.branch false t97484 [(2,t97485),(3,t97486),(5,t97487),(7,t97488)])
theorem t59874_ok : checkTreeNode 12 85 10 [1,3,0,0,7,0,9,0,5,6,2] [] [] t59874 = true := by
  dsimp only [t59874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97484_ok,t97485_ok,t97486_ok,t97487_ok,t97488_ok]
  decide +kernel
def t59873 : CertTree := (.dual 10000 [(3333,p 0x2678e730b1c318818c2),(3334,p 0x44739c2108)] [])
theorem t59873_ok : checkTreeNode 12 85 10 [1,3,0,0,7,9,0,0,5,6,2] [] [] t59873 = true := by
  decide +kernel
def t59872 : CertTree := (.branch false t97479 [(2,t97480),(5,t97481),(6,t97482),(7,t97483)])
theorem t59872_ok : checkTreeNode 12 85 10 [1,3,0,9,7,0,0,0,5,6,2] [] [] t59872 = true := by
  dsimp only [t59872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97479_ok,t97480_ok,t97481_ok,t97482_ok,t97483_ok]
  decide +kernel
def t59871 : CertTree := (.conflictDup 0 3 8 11)
theorem t59871_ok : checkTreeNode 12 85 10 [1,3,9,0,7,0,0,0,5,6,2] [] [] t59871 = true := by
  decide +kernel
def t59870 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t59870_ok : checkTreeNode 12 85 10 [1,3,0,0,7,0,0,0,5,6,2] [9] [] t59870 = true := by
  decide +kernel
def t59869 : CertTree := (.dual 10002 [(1667,p 0x2679a294824418820c2),(3333,p 0x79a294a)] [])
theorem t59869_ok : checkTreeNode 12 85 10 [1,3,0,7,0,0,0,9,5,6,2] [] [] t59869 = true := by
  decide +kernel
def t59868 : CertTree := (.branch false t97474 [(2,t97475),(4,t97476),(5,t97477),(7,t97478)])
theorem t59868_ok : checkTreeNode 12 85 10 [1,3,0,7,0,0,9,0,5,6,2] [] [] t59868 = true := by
  dsimp only [t59868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97474_ok,t97475_ok,t97476_ok,t97477_ok,t97478_ok]
  decide +kernel
def t59867 : CertTree := (.branch false t97469 [(2,t97470),(4,t97471),(6,t97472),(7,t97473)])
theorem t59867_ok : checkTreeNode 12 85 10 [1,3,0,7,0,9,0,0,5,6,2] [] [] t59867 = true := by
  dsimp only [t59867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97469_ok,t97470_ok,t97471_ok,t97472_ok,t97473_ok]
  decide +kernel
def t59866 : CertTree := (.branch false t97464 [(2,t97465),(5,t97466),(6,t97467),(7,t97468)])
theorem t59866_ok : checkTreeNode 12 85 10 [1,3,0,7,9,0,0,0,5,6,2] [] [] t59866 = true := by
  dsimp only [t59866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97464_ok,t97465_ok,t97466_ok,t97467_ok,t97468_ok]
  decide +kernel
def t59865 : CertTree := (.conflictDup 0 3 8 11)
theorem t59865_ok : checkTreeNode 12 85 10 [1,3,9,7,0,0,0,0,5,6,2] [] [] t59865 = true := by
  decide +kernel
def t59864 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t59864_ok : checkTreeNode 12 85 10 [1,3,0,7,0,0,0,0,5,6,2] [9] [] t59864 = true := by
  decide +kernel
def t31670 : CertTree := (.branch false t59882 [(2,t59883),(3,t59884),(4,t59885),(5,t59886),(7,t59887)])
theorem t31670_ok : checkTreeNode 12 85 9 [1,3,0,0,0,0,7,0,5,6,2] [] [] t31670 = true := by
  dsimp only [t31670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59882_ok,t59883_ok,t59884_ok,t59885_ok,t59886_ok,t59887_ok]
  decide +kernel
def t31669 : CertTree := (.branch false t59876 [(2,t59877),(3,t59878),(4,t59879),(6,t59880),(7,t59881)])
theorem t31669_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,0,0,5,6,2] [] [] t31669 = true := by
  dsimp only [t31669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59876_ok,t59877_ok,t59878_ok,t59879_ok,t59880_ok,t59881_ok]
  decide +kernel
def t31668 : CertTree := (.branch false t59870 [(2,t59871),(3,t59872),(5,t59873),(6,t59874),(7,t59875)])
theorem t31668_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,0,0,5,6,2] [] [] t31668 = true := by
  dsimp only [t31668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59870_ok,t59871_ok,t59872_ok,t59873_ok,t59874_ok,t59875_ok]
  decide +kernel
def t31667 : CertTree := (.branch false t59864 [(2,t59865),(4,t59866),(5,t59867),(6,t59868),(7,t59869)])
theorem t31667_ok : checkTreeNode 12 85 9 [1,3,0,7,0,0,0,0,5,6,2] [] [] t31667 = true := by
  dsimp only [t31667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59864_ok,t59865_ok,t59866_ok,t59867_ok,t59868_ok,t59869_ok]
  decide +kernel
def t15721 : CertTree := (.dual 3 [(1,p 0x44f34b1c318818c2)] [])
theorem t15721_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,0,7,5,6,2] [] [] t15721 = true := by
  decide +kernel
def t15720 : CertTree := (.advance 9 11 t31670)
theorem t15720_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,7,0,5,6,2] [] [] t15720 = true := by
  dsimp only [t15720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31670_ok]
  decide +kernel
def t15719 : CertTree := (.advance 9 11 t31669)
theorem t15719_ok : checkTreeNode 12 85 8 [1,3,0,0,0,7,0,0,5,6,2] [] [] t15719 = true := by
  dsimp only [t15719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31669_ok]
  decide +kernel
def t15718 : CertTree := (.advance 9 11 t31668)
theorem t15718_ok : checkTreeNode 12 85 8 [1,3,0,0,7,0,0,0,5,6,2] [] [] t15718 = true := by
  dsimp only [t15718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31668_ok]
  decide +kernel
def t15717 : CertTree := (.advance 9 11 t31667)
theorem t15717_ok : checkTreeNode 12 85 8 [1,3,0,7,0,0,0,0,5,6,2] [] [] t15717 = true := by
  dsimp only [t15717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31667_ok]
  decide +kernel
def t15716 : CertTree := (.conflictDup 0 3 8 10)
theorem t15716_ok : checkTreeNode 12 85 8 [1,3,7,0,0,0,0,0,5,6,2] [] [] t15716 = true := by
  decide +kernel
def t15715 : CertTree := (.dual 48 [(2,p 0x175d344f34518828c2),(1,p 0x174d13cd2c418820c2),(2,p 0x174513cd24418820c2),(3,p 0x1144f34b1c318818c2),(1,p 0x89e6962108)] [])
theorem t15715_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,0,0,5,6,2] [7] [] t15715 = true := by
  decide +kernel
def t7440 : CertTree := (.dual 10000 [(64,p 0x5d75d344f18a40c51852882942),(1019,p 0x175d74d13c62902946),(63,p 0x175d34d13c62902946),(128,p 0xbae9a289e2948),(382,p 0xbae8a279a2948),(382,p 0x2e9a279a314a),(64,p 0x2a9a279a314a),(382,p 0x294a2279a294a)] [])
theorem t7440_ok : checkTreeNode 12 85 7 [1,4,6,3,0,0,0,0,0,0,2] [] [] t7440 = true := by
  decide +kernel
def t7439 : CertTree := (.dual 48 [(2,p 0xbaebae9a2394834518828c2),(1,p 0xbaeba689e31482c418820c2),(2,p 0xbaeba289e314824418820c2),(3,p 0xbae8a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t7439_ok : checkTreeNode 12 85 7 [1,4,0,3,0,0,0,0,0,0,2] [6] [] t7439 = true := by
  decide +kernel
def t7256 : CertTree := (.dual 1 [(1,p 0x2279a59218c6)] [])
theorem t7256_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,0,0,6,5,2] [] [] t7256 = true := by
  decide +kernel
def t7250 : CertTree := (.dual 10000 [(3333,p 0x2e89e6962108),(6667,p 0x89e6962108)] [])
theorem t7250_ok : checkTreeNode 12 85 7 [1,3,6,0,0,0,0,0,0,5,2] [] [] t7250 = true := by
  decide +kernel
def t7249 : CertTree := (.dual 48 [(2,p 0x5d75d344f34518828c2),(1,p 0x5d74d13cd2c418820c2),(2,p 0x5d74513cd24418820c2),(3,p 0x5d144f34b1c318818c2),(1,p 0x89e6962108)] [])
theorem t7249_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,0,0,0,5,2] [6] [] t7249 = true := by
  decide +kernel
def t7248 : CertTree := (.branch false t15715 [(2,t15716),(3,t15717),(4,t15718),(5,t15719),(6,t15720),(7,t15721)])
theorem t7248_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,0,0,5,6,2] [] [] t7248 = true := by
  dsimp only [t7248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15715_ok,t15716_ok,t15717_ok,t15718_ok,t15719_ok,t15720_ok,t15721_ok]
  decide +kernel
end Pure12L85
