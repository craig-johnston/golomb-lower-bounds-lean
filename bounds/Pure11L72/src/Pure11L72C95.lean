import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230365 : CertTree := (.conflictDup 1 5 6 10)
theorem t230365_ok : checkTreeNode 11 72 19 [1,6,10,12,2,9,4,18,3,5] [] [] t230365 = true := by
  decide +kernel
def t230364 : CertTree := (.dual 12 [(1,p 0xa94838a418520a)] [])
theorem t230364_ok : checkTreeNode 11 72 19 [1,6,10,12,2,9,4,0,3,5] [18] [] t230364 = true := by
  decide +kernel
def t229897 : CertTree := (.branch false t230364 [(7,t230365)])
theorem t229897_ok : checkTreeNode 11 72 18 [1,6,10,12,2,9,4,0,3,5] [] [] t229897 = true := by
  dsimp only [t229897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230364_ok,t230365_ok]
  decide +kernel
def t228630 : CertTree := (.advance 0 3 t229897)
theorem t228630_ok : checkTreeNode 11 72 17 [1,6,10,12,2,9,4,0,3,5] [] [] t228630 = true := by
  dsimp only [t228630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229897_ok]
  decide +kernel
def t226120 : CertTree := (.advance 1 3 t228630)
theorem t226120_ok : checkTreeNode 11 72 16 [1,6,10,12,2,9,4,0,3,5] [] [] t226120 = true := by
  dsimp only [t226120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228630_ok]
  decide +kernel
def t226119 : CertTree := (.conflictDup 2 4 6 9)
theorem t226119_ok : checkTreeNode 11 72 16 [1,6,13,9,2,10,4,15,3,5] [] [] t226119 = true := by
  decide +kernel
def t226118 : CertTree := (.dual 13 [(1,p 0x15290714830a4144208)] [])
theorem t226118_ok : checkTreeNode 11 72 16 [1,6,13,9,2,10,4,0,3,5] [15] [] t226118 = true := by
  decide +kernel
def t220963 : CertTree := (.conflictDup 3 6 6 9)
theorem t220963_ok : checkTreeNode 11 72 15 [1,6,0,10,2,9,4,14,3,5] [] [] t220963 = true := by
  decide +kernel
def t220962 : CertTree := (.conflictDup 0 3 3 6)
theorem t220962_ok : checkTreeNode 11 72 15 [1,6,14,10,2,9,4,0,3,5] [] [] t220962 = true := by
  decide +kernel
def t220961 : CertTree := (.dual 10 [(1,p 0xa9483894184a0a34518828c2)] [])
theorem t220961_ok : checkTreeNode 11 72 15 [1,6,0,10,2,9,4,0,3,5] [14] [] t220961 = true := by
  decide +kernel
def t220960 : CertTree := (.advance 4 7 t226120)
theorem t220960_ok : checkTreeNode 11 72 15 [1,6,10,12,2,9,4,0,3,5] [] [] t220960 = true := by
  dsimp only [t220960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226120_ok]
  decide +kernel
def t220959 : CertTree := (.branch false t226118 [(7,t226119)])
theorem t220959_ok : checkTreeNode 11 72 15 [1,6,13,9,2,10,4,0,3,5] [] [] t220959 = true := by
  dsimp only [t220959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226118_ok,t226119_ok]
  decide +kernel
def t209115 : CertTree := (.branch false t220961 [(2,t220962),(7,t220963)])
theorem t209115_ok : checkTreeNode 11 72 14 [1,6,0,10,2,9,4,0,3,5] [] [] t209115 = true := by
  dsimp only [t209115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220961_ok,t220962_ok,t220963_ok]
  decide +kernel
def t209114 : CertTree := (.advance 3 5 t220960)
theorem t209114_ok : checkTreeNode 11 72 14 [1,6,10,12,2,9,4,0,3,5] [] [] t209114 = true := by
  dsimp only [t209114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220960_ok]
  decide +kernel
def t209113 : CertTree := (.conflictDup 3 6 7 10)
theorem t209113_ok : checkTreeNode 11 72 14 [1,6,0,9,2,10,4,13,3,5] [] [] t209113 = true := by
  decide +kernel
def t209112 : CertTree := (.advance 5 7 t220959)
theorem t209112_ok : checkTreeNode 11 72 14 [1,6,13,9,2,10,4,0,3,5] [] [] t209112 = true := by
  dsimp only [t209112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220959_ok]
  decide +kernel
def t209111 : CertTree := (.dual 14 [(1,p 0x15290714830a4144a083c618830c2)] [])
theorem t209111_ok : checkTreeNode 11 72 14 [1,6,0,9,2,10,4,0,3,5] [13] [] t209111 = true := by
  decide +kernel
def t209110 : CertTree := (.conflictDup 4 7 7 9)
theorem t209110_ok : checkTreeNode 11 72 14 [1,5,0,7,2,10,4,13,3,8] [] [] t209110 = true := by
  decide +kernel
def t209109 : CertTree := (.conflictDup 0 3 3 6)
theorem t209109_ok : checkTreeNode 11 72 14 [1,5,13,7,2,10,4,0,3,8] [] [] t209109 = true := by
  decide +kernel
def t209108 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t209108_ok : checkTreeNode 11 72 14 [1,5,0,7,2,10,4,0,3,8] [13] [] t209108 = true := by
  decide +kernel
def t186504 : CertTree := (.advance 5 7 t209115)
theorem t186504_ok : checkTreeNode 11 72 13 [1,6,0,10,2,9,4,0,3,5] [] [] t186504 = true := by
  dsimp only [t186504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209115_ok]
  decide +kernel
def t186503 : CertTree := (.conflictDup 4 7 7 9)
theorem t186503_ok : checkTreeNode 11 72 13 [1,6,10,0,2,9,4,12,3,5] [] [] t186503 = true := by
  decide +kernel
def t186502 : CertTree := (.advance 5 7 t209114)
theorem t186502_ok : checkTreeNode 11 72 13 [1,6,10,12,2,9,4,0,3,5] [] [] t186502 = true := by
  dsimp only [t186502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209114_ok]
  decide +kernel
def t186501 : CertTree := (.dual 5 [(1,p 0x54841c3108),(1,p 0x84202908)] [])
theorem t186501_ok : checkTreeNode 11 72 13 [1,6,10,0,2,9,4,0,3,5] [12] [] t186501 = true := by
  decide +kernel
def t186500 : CertTree := (.conflictDup 4 7 7 10)
theorem t186500_ok : checkTreeNode 11 72 13 [1,6,0,9,2,12,4,10,3,5] [] [] t186500 = true := by
  decide +kernel
def t186499 : CertTree := (.conflictDup 1 3 7 10)
theorem t186499_ok : checkTreeNode 11 72 13 [1,6,12,9,2,0,4,10,3,5] [] [] t186499 = true := by
  decide +kernel
def t186498 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t186498_ok : checkTreeNode 11 72 13 [1,6,0,9,2,0,4,10,3,5] [12] [] t186498 = true := by
  decide +kernel
def t186497 : CertTree := (.branch false t209111 [(2,t209112),(7,t209113)])
theorem t186497_ok : checkTreeNode 11 72 13 [1,6,0,9,2,10,4,0,3,5] [] [] t186497 = true := by
  dsimp only [t186497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209111_ok,t209112_ok,t209113_ok]
  decide +kernel
def t186496 : CertTree := (.conflictDup 2 4 6 9)
theorem t186496_ok : checkTreeNode 11 72 13 [1,6,10,9,2,0,4,12,3,5] [] [] t186496 = true := by
  decide +kernel
def t186495 : CertTree := (.conflictDup 1 3 5 7)
theorem t186495_ok : checkTreeNode 11 72 13 [1,6,10,9,2,12,4,0,3,5] [] [] t186495 = true := by
  decide +kernel
def t186494 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t186494_ok : checkTreeNode 11 72 13 [1,6,10,9,2,0,4,0,3,5] [12] [] t186494 = true := by
  decide +kernel
def t186493 : CertTree := (.conflictDup 3 6 7 10)
theorem t186493_ok : checkTreeNode 11 72 13 [1,5,0,7,2,12,4,10,3,8] [] [] t186493 = true := by
  decide +kernel
def t186492 : CertTree := (.conflictDup 2 5 7 10)
theorem t186492_ok : checkTreeNode 11 72 13 [1,5,12,7,2,0,4,10,3,8] [] [] t186492 = true := by
  decide +kernel
def t186491 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t186491_ok : checkTreeNode 11 72 13 [1,5,0,7,2,0,4,10,3,8] [12] [] t186491 = true := by
  decide +kernel
def t186490 : CertTree := (.branch false t209108 [(2,t209109),(7,t209110)])
theorem t186490_ok : checkTreeNode 11 72 13 [1,5,0,7,2,10,4,0,3,8] [] [] t186490 = true := by
  dsimp only [t186490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209108_ok,t209109_ok,t209110_ok]
  decide +kernel
def t155225 : CertTree := (.advance 3 5 t186504)
theorem t155225_ok : checkTreeNode 11 72 12 [1,6,0,10,2,9,4,0,3,5] [] [] t155225 = true := by
  dsimp only [t155225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186504_ok]
  decide +kernel
def t155224 : CertTree := (.branch false t186501 [(3,t186502),(7,t186503)])
theorem t155224_ok : checkTreeNode 11 72 12 [1,6,10,0,2,9,4,0,3,5] [] [] t155224 = true := by
  dsimp only [t155224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186501_ok,t186502_ok,t186503_ok]
  decide +kernel
def t155223 : CertTree := (.branch false t186498 [(2,t186499),(5,t186500)])
theorem t155223_ok : checkTreeNode 11 72 12 [1,6,0,9,2,0,4,10,3,5] [] [] t155223 = true := by
  dsimp only [t155223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186498_ok,t186499_ok,t186500_ok]
  decide +kernel
def t155222 : CertTree := (.advance 4 6 t186497)
theorem t155222_ok : checkTreeNode 11 72 12 [1,6,0,9,2,10,4,0,3,5] [] [] t155222 = true := by
  dsimp only [t155222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186497_ok]
  decide +kernel
def t155221 : CertTree := (.branch false t186494 [(5,t186495),(7,t186496)])
theorem t155221_ok : checkTreeNode 11 72 12 [1,6,10,9,2,0,4,0,3,5] [] [] t155221 = true := by
  dsimp only [t155221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186494_ok,t186495_ok,t186496_ok]
  decide +kernel
def t155220 : CertTree := (.conflictDup 4 6 7 9)
theorem t155220_ok : checkTreeNode 11 72 12 [1,6,9,0,2,11,4,10,3,5] [] [] t155220 = true := by
  decide +kernel
def t155219 : CertTree := (.conflictDup 3 5 7 9)
theorem t155219_ok : checkTreeNode 11 72 12 [1,6,9,11,2,0,4,10,3,5] [] [] t155219 = true := by
  decide +kernel
def t155218 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t155218_ok : checkTreeNode 11 72 12 [1,6,9,0,2,0,4,10,3,5] [11] [] t155218 = true := by
  decide +kernel
def t155217 : CertTree := (.conflictDup 2 4 7 10)
theorem t155217_ok : checkTreeNode 11 72 12 [1,6,9,10,2,0,4,11,3,5] [] [] t155217 = true := by
  decide +kernel
def t155216 : CertTree := (.conflictDup 1 3 5 7)
theorem t155216_ok : checkTreeNode 11 72 12 [1,6,9,10,2,11,4,0,3,5] [] [] t155216 = true := by
  decide +kernel
def t155215 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t155215_ok : checkTreeNode 11 72 12 [1,6,9,10,2,0,4,0,3,5] [11] [] t155215 = true := by
  decide +kernel
def t155214 : CertTree := (.branch false t186491 [(2,t186492),(5,t186493)])
theorem t155214_ok : checkTreeNode 11 72 12 [1,5,0,7,2,0,4,10,3,8] [] [] t155214 = true := by
  dsimp only [t155214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186491_ok,t186492_ok,t186493_ok]
  decide +kernel
def t155213 : CertTree := (.advance 4 6 t186490)
theorem t155213_ok : checkTreeNode 11 72 12 [1,5,0,7,2,10,4,0,3,8] [] [] t155213 = true := by
  dsimp only [t155213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186490_ok]
  decide +kernel
def t117734 : CertTree := (.conflictDup 4 7 7 9)
theorem t117734_ok : checkTreeNode 11 72 11 [1,0,6,0,2,7,4,10,3,5] [] [] t117734 = true := by
  decide +kernel
def t117733 : CertTree := (.dual 9998 [(714,p 0xa94838a418520a25041a2882),(3572,p 0x1084)] [])
theorem t117733_ok : checkTreeNode 11 72 11 [1,0,6,10,2,7,4,0,3,5] [] [] t117733 = true := by
  decide +kernel
def t117732 : CertTree := (.conflictDup 0 2 5 7)
theorem t117732_ok : checkTreeNode 11 72 11 [1,10,6,0,2,7,4,0,3,5] [] [] t117732 = true := by
  decide +kernel
def t117731 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t117731_ok : checkTreeNode 11 72 11 [1,0,6,0,2,7,4,0,3,5] [10] [] t117731 = true := by
  decide +kernel
def t117730 : CertTree := (.conflictDup 2 4 7 9)
theorem t117730_ok : checkTreeNode 11 72 11 [1,0,6,7,2,0,4,10,3,5] [] [] t117730 = true := by
  decide +kernel
def t117729 : CertTree := (.dual 8 [(1,p 0x2a520e2106162882)] [])
theorem t117729_ok : checkTreeNode 11 72 11 [1,0,6,7,2,10,4,0,3,5] [] [] t117729 = true := by
  decide +kernel
def t117728 : CertTree := (.dual 6 [(1,p 0x54a41c78e62863103186)] [])
theorem t117728_ok : checkTreeNode 11 72 11 [1,10,6,7,2,0,4,0,3,5] [] [] t117728 = true := by
  decide +kernel
def t117727 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t117727_ok : checkTreeNode 11 72 11 [1,0,6,7,2,0,4,0,3,5] [10] [] t117727 = true := by
  decide +kernel
def t117726 : CertTree := (.conflictDup 4 6 7 9)
theorem t117726_ok : checkTreeNode 11 72 11 [1,6,0,0,2,10,4,9,3,5] [] [] t117726 = true := by
  decide +kernel
def t117725 : CertTree := (.conflictDup 3 5 7 9)
theorem t117725_ok : checkTreeNode 11 72 11 [1,6,0,10,2,0,4,9,3,5] [] [] t117725 = true := by
  decide +kernel
def t117724 : CertTree := (.conflictDup 0 3 7 10)
theorem t117724_ok : checkTreeNode 11 72 11 [1,6,10,0,2,0,4,9,3,5] [] [] t117724 = true := by
  decide +kernel
def t117723 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t117723_ok : checkTreeNode 11 72 11 [1,6,0,0,2,0,4,9,3,5] [10] [] t117723 = true := by
  decide +kernel
def t117722 : CertTree := (.conflictDup 5 7 7 9)
theorem t117722_ok : checkTreeNode 11 72 11 [1,6,0,0,2,9,4,10,3,5] [] [] t117722 = true := by
  decide +kernel
def t117721 : CertTree := (.advance 4 6 t155225)
theorem t117721_ok : checkTreeNode 11 72 11 [1,6,0,10,2,9,4,0,3,5] [] [] t117721 = true := by
  dsimp only [t117721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155225_ok]
  decide +kernel
def t117720 : CertTree := (.advance 4 6 t155224)
theorem t117720_ok : checkTreeNode 11 72 11 [1,6,10,0,2,9,4,0,3,5] [] [] t117720 = true := by
  dsimp only [t117720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155224_ok]
  decide +kernel
def t117719 : CertTree := (.dual 10000 [(1667,p 0xa90838b1c318818c2),(1666,p 0x12840b1c318818c2)] [])
theorem t117719_ok : checkTreeNode 11 72 11 [1,6,0,0,2,9,4,0,3,5] [10] [] t117719 = true := by
  decide +kernel
def t117718 : CertTree := (.advance 3 5 t155223)
theorem t117718_ok : checkTreeNode 11 72 11 [1,6,0,9,2,0,4,10,3,5] [] [] t117718 = true := by
  dsimp only [t117718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155223_ok]
  decide +kernel
def t117717 : CertTree := (.advance 3 5 t155222)
theorem t117717_ok : checkTreeNode 11 72 11 [1,6,0,9,2,10,4,0,3,5] [] [] t117717 = true := by
  dsimp only [t117717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155222_ok]
  decide +kernel
def t117716 : CertTree := (.advance 3 5 t155221)
theorem t117716_ok : checkTreeNode 11 72 11 [1,6,10,9,2,0,4,0,3,5] [] [] t117716 = true := by
  dsimp only [t117716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155221_ok]
  decide +kernel
def t117715 : CertTree := (.dual 10000 [(526,p 0x2a520e44831439882c518828c2),(527,p 0x2a520e3c731431882c318818c2),(526,p 0x1525071e398a2c318818c2)] [])
theorem t117715_ok : checkTreeNode 11 72 11 [1,6,0,9,2,0,4,0,3,5] [10] [] t117715 = true := by
  decide +kernel
def t117714 : CertTree := (.branch false t155218 [(3,t155219),(5,t155220)])
theorem t117714_ok : checkTreeNode 11 72 11 [1,6,9,0,2,0,4,10,3,5] [] [] t117714 = true := by
  dsimp only [t117714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155218_ok,t155219_ok,t155220_ok]
  decide +kernel
def t117713 : CertTree := (.conflictDup 0 3 4 7)
theorem t117713_ok : checkTreeNode 11 72 11 [1,6,9,0,2,10,4,0,3,5] [] [] t117713 = true := by
  decide +kernel
def t117712 : CertTree := (.branch false t155215 [(5,t155216),(7,t155217)])
theorem t117712_ok : checkTreeNode 11 72 11 [1,6,9,10,2,0,4,0,3,5] [] [] t117712 = true := by
  dsimp only [t117712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155215_ok,t155216_ok,t155217_ok]
  decide +kernel
def t117711 : CertTree := (.dual 10000 [(526,p 0x2a520e44831478a41852082902),(527,p 0xa94838f1cc51a2906),(526,p 0xa92838f1cc5162906)] [])
theorem t117711_ok : checkTreeNode 11 72 11 [1,6,9,0,2,0,4,0,3,5] [10] [] t117711 = true := by
  decide +kernel
def t117710 : CertTree := (.conflictDup 3 6 7 10)
theorem t117710_ok : checkTreeNode 11 72 11 [1,0,0,5,2,10,4,8,3,6] [] [] t117710 = true := by
  decide +kernel
def t117709 : CertTree := (.conflictDup 2 5 7 10)
theorem t117709_ok : checkTreeNode 11 72 11 [1,0,10,5,2,0,4,8,3,6] [] [] t117709 = true := by
  decide +kernel
def t117708 : CertTree := (.conflictDup 0 2 7 9)
theorem t117708_ok : checkTreeNode 11 72 11 [1,10,0,5,2,0,4,8,3,6] [] [] t117708 = true := by
  decide +kernel
def t117707 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t117707_ok : checkTreeNode 11 72 11 [1,0,0,5,2,0,4,8,3,6] [10] [] t117707 = true := by
  decide +kernel
def t117706 : CertTree := (.conflictDup 0 3 7 9)
theorem t117706_ok : checkTreeNode 11 72 11 [1,7,5,0,2,0,4,10,3,6] [] [] t117706 = true := by
  decide +kernel
def t117705 : CertTree := (.conflictDup 1 3 4 6)
theorem t117705_ok : checkTreeNode 11 72 11 [1,7,5,0,2,10,4,0,3,6] [] [] t117705 = true := by
  decide +kernel
def t117704 : CertTree := (.conflictDup 1 3 3 5)
theorem t117704_ok : checkTreeNode 11 72 11 [1,7,5,10,2,0,4,0,3,6] [] [] t117704 = true := by
  decide +kernel
def t117703 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t117703_ok : checkTreeNode 11 72 11 [1,7,5,0,2,0,4,0,3,6] [10] [] t117703 = true := by
  decide +kernel
def t117702 : CertTree := (.advance 8 10 t155214)
theorem t117702_ok : checkTreeNode 11 72 11 [1,5,0,7,2,0,4,10,3,8] [] [] t117702 = true := by
  dsimp only [t117702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155214_ok]
  decide +kernel
def t117701 : CertTree := (.advance 8 10 t155213)
theorem t117701_ok : checkTreeNode 11 72 11 [1,5,0,7,2,10,4,0,3,8] [] [] t117701 = true := by
  dsimp only [t117701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155213_ok]
  decide +kernel
def t117700 : CertTree := (.dual 6 [(1,p 0x54a41c78e62863103186)] [])
theorem t117700_ok : checkTreeNode 11 72 11 [1,5,10,7,2,0,4,0,3,8] [] [] t117700 = true := by
  decide +kernel
def t117699 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t117699_ok : checkTreeNode 11 72 11 [1,5,0,7,2,0,4,0,3,8] [10] [] t117699 = true := by
  decide +kernel
def t79267 : CertTree := (.branch false t117731 [(1,t117732),(3,t117733),(7,t117734)])
theorem t79267_ok : checkTreeNode 11 72 10 [1,0,6,0,2,7,4,0,3,5] [] [] t79267 = true := by
  dsimp only [t79267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117731_ok,t117732_ok,t117733_ok,t117734_ok]
  decide +kernel
def t79266 : CertTree := (.branch false t117727 [(1,t117728),(5,t117729),(7,t117730)])
theorem t79266_ok : checkTreeNode 11 72 10 [1,0,6,7,2,0,4,0,3,5] [] [] t79266 = true := by
  dsimp only [t79266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117727_ok,t117728_ok,t117729_ok,t117730_ok]
  decide +kernel
def t79265 : CertTree := (.branch false t117723 [(2,t117724),(3,t117725),(5,t117726)])
theorem t79265_ok : checkTreeNode 11 72 10 [1,6,0,0,2,0,4,9,3,5] [] [] t79265 = true := by
  dsimp only [t79265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117723_ok,t117724_ok,t117725_ok,t117726_ok]
  decide +kernel
def t79264 : CertTree := (.branch false t117719 [(2,t117720),(3,t117721),(7,t117722)])
theorem t79264_ok : checkTreeNode 11 72 10 [1,6,0,0,2,9,4,0,3,5] [] [] t79264 = true := by
  dsimp only [t79264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117719_ok,t117720_ok,t117721_ok,t117722_ok]
  decide +kernel
def t79263 : CertTree := (.branch false t117715 [(2,t117716),(5,t117717),(7,t117718)])
theorem t79263_ok : checkTreeNode 11 72 10 [1,6,0,9,2,0,4,0,3,5] [] [] t79263 = true := by
  dsimp only [t79263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117715_ok,t117716_ok,t117717_ok,t117718_ok]
  decide +kernel
def t79262 : CertTree := (.branch false t117711 [(3,t117712),(5,t117713),(7,t117714)])
theorem t79262_ok : checkTreeNode 11 72 10 [1,6,9,0,2,0,4,0,3,5] [] [] t79262 = true := by
  dsimp only [t79262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117711_ok,t117712_ok,t117713_ok,t117714_ok]
  decide +kernel
def t79261 : CertTree := (.dual 49 [(3,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(1,p 0x54941c78e628b1c318818c2)] [])
theorem t79261_ok : checkTreeNode 11 72 10 [1,6,0,0,2,0,4,0,3,5] [9] [] t79261 = true := by
  decide +kernel
def t79260 : CertTree := (.branch false t117707 [(1,t117708),(2,t117709),(5,t117710)])
theorem t79260_ok : checkTreeNode 11 72 10 [1,0,0,5,2,0,4,8,3,6] [] [] t79260 = true := by
  dsimp only [t79260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117707_ok,t117708_ok,t117709_ok,t117710_ok]
  decide +kernel
def t79259 : CertTree := (.branch false t117703 [(3,t117704),(5,t117705),(7,t117706)])
theorem t79259_ok : checkTreeNode 11 72 10 [1,7,5,0,2,0,4,0,3,6] [] [] t79259 = true := by
  dsimp only [t79259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117703_ok,t117704_ok,t117705_ok,t117706_ok]
  decide +kernel
def t79258 : CertTree := (.conflictDup 4 6 7 9)
theorem t79258_ok : checkTreeNode 11 72 10 [1,5,0,0,2,9,4,8,3,7] [] [] t79258 = true := by
  decide +kernel
def t79257 : CertTree := (.conflictDup 3 5 7 9)
theorem t79257_ok : checkTreeNode 11 72 10 [1,5,0,9,2,0,4,8,3,7] [] [] t79257 = true := by
  decide +kernel
def t79256 : CertTree := (.conflictDup 0 3 6 9)
theorem t79256_ok : checkTreeNode 11 72 10 [1,5,9,0,2,0,4,8,3,7] [] [] t79256 = true := by
  decide +kernel
def t79255 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t79255_ok : checkTreeNode 11 72 10 [1,5,0,0,2,0,4,8,3,7] [9] [] t79255 = true := by
  decide +kernel
def t79254 : CertTree := (.conflictDup 1 3 6 8)
theorem t79254_ok : checkTreeNode 11 72 10 [1,5,8,0,2,0,4,9,3,7] [] [] t79254 = true := by
  decide +kernel
def t79253 : CertTree := (.conflictDup 1 3 5 7)
theorem t79253_ok : checkTreeNode 11 72 10 [1,5,8,0,2,9,4,0,3,7] [] [] t79253 = true := by
  decide +kernel
def t79252 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t79252_ok : checkTreeNode 11 72 10 [1,5,8,9,2,0,4,0,3,7] [] [] t79252 = true := by
  decide +kernel
def t79251 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t79251_ok : checkTreeNode 11 72 10 [1,5,8,0,2,0,4,0,3,7] [9] [] t79251 = true := by
  decide +kernel
def t79250 : CertTree := (.branch false t117699 [(2,t117700),(5,t117701),(7,t117702)])
theorem t79250_ok : checkTreeNode 11 72 10 [1,5,0,7,2,0,4,0,3,8] [] [] t79250 = true := by
  dsimp only [t79250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117699_ok,t117700_ok,t117701_ok,t117702_ok]
  decide +kernel
def t79249 : CertTree := (.conflictDup 1 3 7 9)
theorem t79249_ok : checkTreeNode 11 72 10 [1,5,7,0,2,0,4,9,3,8] [] [] t79249 = true := by
  decide +kernel
def t79248 : CertTree := (.conflictDup 4 6 8 10)
theorem t79248_ok : checkTreeNode 11 72 10 [1,5,7,0,2,9,4,0,3,8] [] [] t79248 = true := by
  decide +kernel
def t79247 : CertTree := (.conflictDup 3 5 8 10)
theorem t79247_ok : checkTreeNode 11 72 10 [1,5,7,9,2,0,4,0,3,8] [] [] t79247 = true := by
  decide +kernel
def t79246 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t79246_ok : checkTreeNode 11 72 10 [1,5,7,0,2,0,4,0,3,8] [9] [] t79246 = true := by
  decide +kernel
def t45871 : CertTree := (.advance 4 6 t79267)
theorem t45871_ok : checkTreeNode 11 72 9 [1,0,6,0,2,7,4,0,3,5] [] [] t45871 = true := by
  dsimp only [t45871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79267_ok]
  decide +kernel
def t45870 : CertTree := (.advance 3 5 t79266)
theorem t45870_ok : checkTreeNode 11 72 9 [1,0,6,7,2,0,4,0,3,5] [] [] t45870 = true := by
  dsimp only [t45870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79266_ok]
  decide +kernel
def t45869 : CertTree := (.branch false t79261 [(2,t79262),(3,t79263),(5,t79264),(7,t79265)])
theorem t45869_ok : checkTreeNode 11 72 9 [1,6,0,0,2,0,4,0,3,5] [] [] t45869 = true := by
  dsimp only [t45869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79261_ok,t79262_ok,t79263_ok,t79264_ok,t79265_ok]
  decide +kernel
def t45868 : CertTree := (.advance 8 10 t79260)
theorem t45868_ok : checkTreeNode 11 72 9 [1,0,0,5,2,0,4,8,3,6] [] [] t45868 = true := by
  dsimp only [t45868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79260_ok]
  decide +kernel
def t45867 : CertTree := (.dual 9998 [(769,p 0x2a520e290612828941079a3082),(1154,p 0xa1082)] [])
theorem t45867_ok : checkTreeNode 11 72 9 [1,0,0,5,2,8,4,0,3,6] [] [] t45867 = true := by
  decide +kernel
def t45866 : CertTree := (.dual 10000 [(357,p 0x2a520e4c931441881cc3162882),(893,p 0x1529071e398a1cc4162882),(714,p 0x4210)] [])
theorem t45866_ok : checkTreeNode 11 72 9 [1,0,8,5,2,0,4,0,3,6] [] [] t45866 = true := by
  decide +kernel
def t45865 : CertTree := (.conflictDup 0 2 8 10)
theorem t45865_ok : checkTreeNode 11 72 9 [1,8,0,5,2,0,4,0,3,6] [] [] t45865 = true := by
  decide +kernel
def t45864 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t45864_ok : checkTreeNode 11 72 9 [1,0,0,5,2,0,4,0,3,6] [8] [] t45864 = true := by
  decide +kernel
def t45863 : CertTree := (.advance 8 10 t79259)
theorem t45863_ok : checkTreeNode 11 72 9 [1,7,5,0,2,0,4,0,3,6] [] [] t45863 = true := by
  dsimp only [t45863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79259_ok]
  decide +kernel
def t45862 : CertTree := (.conflictDup 1 3 8 10)
theorem t45862_ok : checkTreeNode 11 72 9 [1,6,5,0,2,0,4,0,3,8] [] [] t45862 = true := by
  decide +kernel
def t45861 : CertTree := (.conflictDup 1 3 7 9)
theorem t45861_ok : checkTreeNode 11 72 9 [1,6,5,0,2,0,4,8,3,0] [] [] t45861 = true := by
  decide +kernel
def t45860 : CertTree := (.conflictDup 0 3 5 7)
theorem t45860_ok : checkTreeNode 11 72 9 [1,6,5,0,2,8,4,0,3,0] [] [] t45860 = true := by
  decide +kernel
def t45859 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t45859_ok : checkTreeNode 11 72 9 [1,6,5,8,2,0,4,0,3,0] [] [] t45859 = true := by
  decide +kernel
def t45858 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t45858_ok : checkTreeNode 11 72 9 [1,6,5,0,2,0,4,0,3,0] [8] [] t45858 = true := by
  decide +kernel
def t45857 : CertTree := (.branch false t79255 [(2,t79256),(3,t79257),(5,t79258)])
theorem t45857_ok : checkTreeNode 11 72 9 [1,5,0,0,2,0,4,8,3,7] [] [] t45857 = true := by
  dsimp only [t45857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79255_ok,t79256_ok,t79257_ok,t79258_ok]
  decide +kernel
def t45856 : CertTree := (.conflictDup 4 6 8 10)
theorem t45856_ok : checkTreeNode 11 72 9 [1,5,0,0,2,8,4,0,3,7] [] [] t45856 = true := by
  decide +kernel
def t45855 : CertTree := (.conflictDup 3 5 8 10)
theorem t45855_ok : checkTreeNode 11 72 9 [1,5,0,8,2,0,4,0,3,7] [] [] t45855 = true := by
  decide +kernel
def t45854 : CertTree := (.branch false t79251 [(3,t79252),(5,t79253),(7,t79254)])
theorem t45854_ok : checkTreeNode 11 72 9 [1,5,8,0,2,0,4,0,3,7] [] [] t45854 = true := by
  dsimp only [t45854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79251_ok,t79252_ok,t79253_ok,t79254_ok]
  decide +kernel
def t45853 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t45853_ok : checkTreeNode 11 72 9 [1,5,0,0,2,0,4,0,3,7] [8] [] t45853 = true := by
  decide +kernel
def t45852 : CertTree := (.conflictDup 6 8 8 10)
theorem t45852_ok : checkTreeNode 11 72 9 [1,5,0,0,2,0,4,7,3,8] [] [] t45852 = true := by
  decide +kernel
def t45851 : CertTree := (.conflictDup 4 6 7 9)
theorem t45851_ok : checkTreeNode 11 72 9 [1,5,0,0,2,8,4,7,3,0] [] [] t45851 = true := by
  decide +kernel
def t45850 : CertTree := (.conflictDup 3 5 7 9)
theorem t45850_ok : checkTreeNode 11 72 9 [1,5,0,8,2,0,4,7,3,0] [] [] t45850 = true := by
  decide +kernel
def t45849 : CertTree := (.conflictDup 0 3 6 9)
theorem t45849_ok : checkTreeNode 11 72 9 [1,5,8,0,2,0,4,7,3,0] [] [] t45849 = true := by
  decide +kernel
def t45848 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t45848_ok : checkTreeNode 11 72 9 [1,5,0,0,2,0,4,7,3,0] [8] [] t45848 = true := by
  decide +kernel
def t45847 : CertTree := (.conflictDup 5 7 8 10)
theorem t45847_ok : checkTreeNode 11 72 9 [1,5,0,0,2,7,4,0,3,8] [] [] t45847 = true := by
  decide +kernel
def t45846 : CertTree := (.conflictDup 5 7 7 9)
theorem t45846_ok : checkTreeNode 11 72 9 [1,5,0,0,2,7,4,8,3,0] [] [] t45846 = true := by
  decide +kernel
def t45845 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t45845_ok : checkTreeNode 11 72 9 [1,5,0,8,2,7,4,0,3,0] [] [] t45845 = true := by
  decide +kernel
def t45844 : CertTree := (.conflictDup 1 3 4 7)
theorem t45844_ok : checkTreeNode 11 72 9 [1,5,8,0,2,7,4,0,3,0] [] [] t45844 = true := by
  decide +kernel
def t45843 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t45843_ok : checkTreeNode 11 72 9 [1,5,0,0,2,7,4,0,3,0] [8] [] t45843 = true := by
  decide +kernel
def t45842 : CertTree := (.advance 3 5 t79250)
theorem t45842_ok : checkTreeNode 11 72 9 [1,5,0,7,2,0,4,0,3,8] [] [] t45842 = true := by
  dsimp only [t45842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79250_ok]
  decide +kernel
def t45841 : CertTree := (.dual 10000 [(1111,p 0xa94a48a520528e4c831439882c518828c2),(5556,p 0x5294)] [])
theorem t45841_ok : checkTreeNode 11 72 9 [1,5,0,7,2,0,4,8,3,0] [] [] t45841 = true := by
  decide +kernel
def t45840 : CertTree := (.dual 12 [(1,p 0xa94a4952907128309414420834618830c2)] [])
theorem t45840_ok : checkTreeNode 11 72 9 [1,5,0,7,2,8,4,0,3,0] [] [] t45840 = true := by
  decide +kernel
def t45839 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t45839_ok : checkTreeNode 11 72 9 [1,5,8,7,2,0,4,0,3,0] [] [] t45839 = true := by
  decide +kernel
def t45838 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t45838_ok : checkTreeNode 11 72 9 [1,5,0,7,2,0,4,0,3,0] [8] [] t45838 = true := by
  decide +kernel
def t45837 : CertTree := (.branch false t79246 [(3,t79247),(5,t79248),(7,t79249)])
theorem t45837_ok : checkTreeNode 11 72 9 [1,5,7,0,2,0,4,0,3,8] [] [] t45837 = true := by
  dsimp only [t45837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79246_ok,t79247_ok,t79248_ok,t79249_ok]
  decide +kernel
def t45836 : CertTree := (.conflictDup 1 3 6 8)
theorem t45836_ok : checkTreeNode 11 72 9 [1,5,7,0,2,0,4,8,3,0] [] [] t45836 = true := by
  decide +kernel
def t45835 : CertTree := (.conflictDup 1 3 5 7)
theorem t45835_ok : checkTreeNode 11 72 9 [1,5,7,0,2,8,4,0,3,0] [] [] t45835 = true := by
  decide +kernel
def t45834 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t45834_ok : checkTreeNode 11 72 9 [1,5,7,8,2,0,4,0,3,0] [] [] t45834 = true := by
  decide +kernel
def t45833 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t45833_ok : checkTreeNode 11 72 9 [1,5,7,0,2,0,4,0,3,0] [8] [] t45833 = true := by
  decide +kernel
def t22748 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t22748_ok : checkTreeNode 11 72 8 [1,0,6,0,2,0,4,7,3,5] [] [] t22748 = true := by
  decide +kernel
def t22747 : CertTree := (.advance 8 10 t45871)
theorem t22747_ok : checkTreeNode 11 72 8 [1,0,6,0,2,7,4,0,3,5] [] [] t22747 = true := by
  dsimp only [t22747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45871_ok]
  decide +kernel
def t22746 : CertTree := (.advance 8 10 t45870)
theorem t22746_ok : checkTreeNode 11 72 8 [1,0,6,7,2,0,4,0,3,5] [] [] t22746 = true := by
  dsimp only [t22746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45870_ok]
  decide +kernel
def t22745 : CertTree := (.conflictDup 0 2 8 10)
theorem t22745_ok : checkTreeNode 11 72 8 [1,7,6,0,2,0,4,0,3,5] [] [] t22745 = true := by
  decide +kernel
def t22744 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t22744_ok : checkTreeNode 11 72 8 [1,0,6,0,2,0,4,0,3,5] [7] [] t22744 = true := by
  decide +kernel
def t22743 : CertTree := (.advance 8 10 t45869)
theorem t22743_ok : checkTreeNode 11 72 8 [1,6,0,0,2,0,4,0,3,5] [] [] t22743 = true := by
  dsimp only [t22743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45869_ok]
  decide +kernel
def t22742 : CertTree := (.branch false t45864 [(1,t45865),(2,t45866),(5,t45867),(7,t45868)])
theorem t22742_ok : checkTreeNode 11 72 8 [1,0,0,5,2,0,4,0,3,6] [] [] t22742 = true := by
  dsimp only [t22742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45864_ok,t45865_ok,t45866_ok,t45867_ok,t45868_ok]
  decide +kernel
def t22741 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t22741_ok : checkTreeNode 11 72 8 [1,0,5,0,2,0,4,7,3,6] [] [] t22741 = true := by
  decide +kernel
def t22740 : CertTree := (.conflictDup 4 6 8 10)
theorem t22740_ok : checkTreeNode 11 72 8 [1,0,5,0,2,7,4,0,3,6] [] [] t22740 = true := by
  decide +kernel
def t22739 : CertTree := (.conflictDup 3 5 8 10)
theorem t22739_ok : checkTreeNode 11 72 8 [1,0,5,7,2,0,4,0,3,6] [] [] t22739 = true := by
  decide +kernel
def t22738 : CertTree := (.advance 0 2 t45863)
theorem t22738_ok : checkTreeNode 11 72 8 [1,7,5,0,2,0,4,0,3,6] [] [] t22738 = true := by
  dsimp only [t22738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45863_ok]
  decide +kernel
def t22737 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t22737_ok : checkTreeNode 11 72 8 [1,0,5,0,2,0,4,0,3,6] [7] [] t22737 = true := by
  decide +kernel
def t22736 : CertTree := (.branch false t45858 [(3,t45859),(5,t45860),(7,t45861),(9,t45862)])
theorem t22736_ok : checkTreeNode 11 72 8 [1,6,5,0,2,0,4,0,3,0] [] [] t22736 = true := by
  dsimp only [t22736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45858_ok,t45859_ok,t45860_ok,t45861_ok,t45862_ok]
  decide +kernel
def t22735 : CertTree := (.branch false t45853 [(2,t45854),(3,t45855),(5,t45856),(7,t45857)])
theorem t22735_ok : checkTreeNode 11 72 8 [1,5,0,0,2,0,4,0,3,7] [] [] t22735 = true := by
  dsimp only [t22735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45853_ok,t45854_ok,t45855_ok,t45856_ok,t45857_ok]
  decide +kernel
def t22734 : CertTree := (.branch false t45848 [(2,t45849),(3,t45850),(5,t45851),(9,t45852)])
theorem t22734_ok : checkTreeNode 11 72 8 [1,5,0,0,2,0,4,7,3,0] [] [] t22734 = true := by
  dsimp only [t22734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45848_ok,t45849_ok,t45850_ok,t45851_ok,t45852_ok]
  decide +kernel
def t22733 : CertTree := (.branch false t45843 [(2,t45844),(3,t45845),(7,t45846),(9,t45847)])
theorem t22733_ok : checkTreeNode 11 72 8 [1,5,0,0,2,7,4,0,3,0] [] [] t22733 = true := by
  dsimp only [t22733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45843_ok,t45844_ok,t45845_ok,t45846_ok,t45847_ok]
  decide +kernel
def t22732 : CertTree := (.branch false t45838 [(2,t45839),(5,t45840),(7,t45841),(9,t45842)])
theorem t22732_ok : checkTreeNode 11 72 8 [1,5,0,7,2,0,4,0,3,0] [] [] t22732 = true := by
  dsimp only [t22732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45838_ok,t45839_ok,t45840_ok,t45841_ok,t45842_ok]
  decide +kernel
def t22731 : CertTree := (.branch false t45833 [(3,t45834),(5,t45835),(7,t45836),(9,t45837)])
theorem t22731_ok : checkTreeNode 11 72 8 [1,5,7,0,2,0,4,0,3,0] [] [] t22731 = true := by
  dsimp only [t22731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45833_ok,t45834_ok,t45835_ok,t45836_ok,t45837_ok]
  decide +kernel
def t22730 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t22730_ok : checkTreeNode 11 72 8 [1,5,0,0,2,0,4,0,3,0] [7] [] t22730 = true := by
  decide +kernel
def t8739 : CertTree := (.dual 10002 [(1667,p 0x1120c51658e1882),(1666,p 0x1638a1082)] [])
theorem t8739_ok : checkTreeNode 11 72 7 [1,0,0,0,2,0,4,6,3,5] [] [] t8739 = true := by
  decide +kernel
def t8738 : CertTree := (.conflictDup 4 6 8 10)
theorem t8738_ok : checkTreeNode 11 72 7 [1,0,0,0,2,6,4,0,3,5] [] [] t8738 = true := by
  decide +kernel
def t8737 : CertTree := (.conflictDup 3 5 8 10)
theorem t8737_ok : checkTreeNode 11 72 7 [1,0,0,6,2,0,4,0,3,5] [] [] t8737 = true := by
  decide +kernel
def t8736 : CertTree := (.branch false t22744 [(1,t22745),(3,t22746),(5,t22747),(7,t22748)])
theorem t8736_ok : checkTreeNode 11 72 7 [1,0,6,0,2,0,4,0,3,5] [] [] t8736 = true := by
  dsimp only [t8736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22744_ok,t22745_ok,t22746_ok,t22747_ok,t22748_ok]
  decide +kernel
def t8735 : CertTree := (.advance 0 2 t22743)
theorem t8735_ok : checkTreeNode 11 72 7 [1,6,0,0,2,0,4,0,3,5] [] [] t8735 = true := by
  dsimp only [t8735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22743_ok]
  decide +kernel
def t8734 : CertTree := (.dual 30 [(1,p 0xa94839520c51e6962882),(2,p 0xa9483911cc51a5922082),(2,p 0x14840f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t8734_ok : checkTreeNode 11 72 7 [1,0,0,0,2,0,4,0,3,5] [6] [] t8734 = true := by
  decide +kernel
def t8733 : CertTree := (.advance 3 5 t22742)
theorem t8733_ok : checkTreeNode 11 72 7 [1,0,0,5,2,0,4,0,3,6] [] [] t8733 = true := by
  dsimp only [t8733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22742_ok]
  decide +kernel
def t8732 : CertTree := (.dual 10000 [(1111,p 0x15294914a40a51c99062873105962882),(5556,p 0x5294)] [])
theorem t8732_ok : checkTreeNode 11 72 7 [1,0,0,5,2,0,4,6,3,0] [] [] t8732 = true := by
  decide +kernel
def t8731 : CertTree := (.dual 30 [(1,p 0xa94a49529071483084146962882),(2,p 0x54a524a9483884185922082),(2,p 0xa94a48a42038e1882),(1,p 0x1529490a1082),(9,p 0x5294)] [])
theorem t8731_ok : checkTreeNode 11 72 7 [1,0,0,5,2,6,4,0,3,0] [] [] t8731 = true := by
  decide +kernel
def t8730 : CertTree := (.dual 10000 [(1111,p 0xa94a495290726418a1cc4162882),(5556,p 0x5294)] [])
theorem t8730_ok : checkTreeNode 11 72 7 [1,0,6,5,2,0,4,0,3,0] [] [] t8730 = true := by
  decide +kernel
def t8729 : CertTree := (.conflictDup 0 2 3 5)
theorem t8729_ok : checkTreeNode 11 72 7 [1,6,0,5,2,0,4,0,3,0] [] [] t8729 = true := by
  decide +kernel
def t8728 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873106962882),(2,p 0x2a529254a41c88e62863105922082),(2,p 0x54a52452103c631438e1882),(1,p 0x2a529218c60a1082),(9,p 0x5294)] [])
theorem t8728_ok : checkTreeNode 11 72 7 [1,0,0,5,2,0,4,0,3,0] [6] [] t8728 = true := by
  decide +kernel
def t8727 : CertTree := (.branch false t22737 [(1,t22738),(3,t22739),(5,t22740),(7,t22741)])
theorem t8727_ok : checkTreeNode 11 72 7 [1,0,5,0,2,0,4,0,3,6] [] [] t8727 = true := by
  dsimp only [t8727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22737_ok,t22738_ok,t22739_ok,t22740_ok,t22741_ok]
  decide +kernel
def t8726 : CertTree := (.dual 4 [(1,p 0x15294914a40a51c78e628b14830e1882)] [])
theorem t8726_ok : checkTreeNode 11 72 7 [1,0,5,0,2,0,4,6,3,0] [] [] t8726 = true := by
  decide +kernel
def t8725 : CertTree := (.dual 10000 [(833,p 0x1529492a520e290612828f1c83162882),(834,p 0x2a529221080e1882)] [])
theorem t8725_ok : checkTreeNode 11 72 7 [1,0,5,0,2,6,4,0,3,0] [] [] t8725 = true := by
  decide +kernel
def t8724 : CertTree := (.dual 5000 [(156,p 0x1529492a520e548314398818c3162882),(469,p 0x1529492a520e3c7314398818c3162882),(2344,p 0x5294)] [])
theorem t8724_ok : checkTreeNode 11 72 7 [1,0,5,6,2,0,4,0,3,0] [] [] t8724 = true := by
  decide +kernel
def t8723 : CertTree := (.advance 0 2 t22736)
theorem t8723_ok : checkTreeNode 11 72 7 [1,6,5,0,2,0,4,0,3,0] [] [] t8723 = true := by
  dsimp only [t8723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22736_ok]
  decide +kernel
def t8722 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t8722_ok : checkTreeNode 11 72 7 [1,0,5,0,2,0,4,0,3,0] [6] [] t8722 = true := by
  decide +kernel
def t8721 : CertTree := (.branch false t22730 [(2,t22731),(3,t22732),(5,t22733),(7,t22734),(9,t22735)])
theorem t8721_ok : checkTreeNode 11 72 7 [1,5,0,0,2,0,4,0,3,0] [] [] t8721 = true := by
  dsimp only [t8721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22730_ok,t22731_ok,t22732_ok,t22733_ok,t22734_ok,t22735_ok]
  decide +kernel
def t2626 : CertTree := (.branch false t8734 [(1,t8735),(2,t8736),(3,t8737),(5,t8738),(7,t8739)])
theorem t2626_ok : checkTreeNode 11 72 6 [1,0,0,0,2,0,4,0,3,5] [] [] t2626 = true := by
  dsimp only [t2626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8734_ok,t8735_ok,t8736_ok,t8737_ok,t8738_ok,t8739_ok]
  decide +kernel
def t2625 : CertTree := (.dual 10002 [(153,p 0x2a5292294814a39528c5225962882),(229,p 0x2a5292294814a39320c51a58e1882),(1297,p 0x2a5292294814a38f1cc51658e1882),(993,p 0x54a524529018c61638a1082)] [])
theorem t2625_ok : checkTreeNode 11 72 6 [1,0,0,0,2,0,4,5,3,0] [] [] t2625 = true := by
  decide +kernel
def t2624 : CertTree := (.dual 9998 [(714,p 0x2a529254a41c520c2905267962882),(2143,p 0x54a52438a1082)] [])
theorem t2624_ok : checkTreeNode 11 72 6 [1,0,0,0,2,5,4,0,3,0] [] [] t2624 = true := by
  decide +kernel
def t2623 : CertTree := (.branch false t8728 [(1,t8729),(2,t8730),(5,t8731),(7,t8732),(9,t8733)])
theorem t2623_ok : checkTreeNode 11 72 6 [1,0,0,5,2,0,4,0,3,0] [] [] t2623 = true := by
  dsimp only [t2623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8728_ok,t8729_ok,t8730_ok,t8731_ok,t8732_ok,t8733_ok]
  decide +kernel
def t2622 : CertTree := (.branch false t8722 [(1,t8723),(3,t8724),(5,t8725),(7,t8726),(9,t8727)])
theorem t2622_ok : checkTreeNode 11 72 6 [1,0,5,0,2,0,4,0,3,0] [] [] t2622 = true := by
  dsimp only [t2622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8722_ok,t8723_ok,t8724_ok,t8725_ok,t8726_ok,t8727_ok]
  decide +kernel
def t2621 : CertTree := (.advance 0 2 t8721)
theorem t2621_ok : checkTreeNode 11 72 6 [1,5,0,0,2,0,4,0,3,0] [] [] t2621 = true := by
  dsimp only [t2621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8721_ok]
  decide +kernel
def t2620 : CertTree := (.dual 30 [(1,p 0x54a524a94839520c51e6962882),(2,p 0x54a524a9483911cc51a5922082),(2,p 0x15294914840f18c51638e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t2620_ok : checkTreeNode 11 72 6 [1,0,0,0,2,0,4,0,3,0] [5] [] t2620 = true := by
  decide +kernel
def t551 : CertTree := (.branch false t2620 [(1,t2621),(2,t2622),(3,t2623),(5,t2624),(7,t2625),(9,t2626)])
theorem t551_ok : checkTreeNode 11 72 5 [1,0,0,0,2,0,4,0,3,0] [] [] t551 = true := by
  dsimp only [t551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2620_ok,t2621_ok,t2622_ok,t2623_ok,t2624_ok,t2625_ok,t2626_ok]
  decide +kernel
end Pure11L72
