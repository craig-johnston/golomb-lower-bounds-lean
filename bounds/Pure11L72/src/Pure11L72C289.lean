import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t218385 : CertTree := (.conflictDup 4 7 7 10)
theorem t218385_ok : checkTreeNode 11 72 14 [2,7,0,1,11,4,6,13,3,5] [] [] t218385 = true := by
  decide +kernel
def t218384 : CertTree := (.conflictDup 1 4 4 7)
theorem t218384_ok : checkTreeNode 11 72 14 [2,7,13,1,11,4,6,0,3,5] [] [] t218384 = true := by
  decide +kernel
def t218383 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t218383_ok : checkTreeNode 11 72 14 [2,7,0,1,11,4,6,0,3,5] [13] [] t218383 = true := by
  decide +kernel
def t218382 : CertTree := (.conflictDup 0 4 7 10)
theorem t218382_ok : checkTreeNode 11 72 14 [2,7,11,1,0,4,6,13,3,5] [] [] t218382 = true := by
  decide +kernel
def t218381 : CertTree := (.conflictDup 1 3 3 6)
theorem t218381_ok : checkTreeNode 11 72 14 [2,7,11,1,13,4,6,0,3,5] [] [] t218381 = true := by
  decide +kernel
def t218380 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218380_ok : checkTreeNode 11 72 14 [2,7,11,1,0,4,6,0,3,5] [13] [] t218380 = true := by
  decide +kernel
def t218379 : CertTree := (.conflictDup 4 7 7 10)
theorem t218379_ok : checkTreeNode 11 72 14 [2,5,0,1,10,4,8,13,3,6] [] [] t218379 = true := by
  decide +kernel
def t218378 : CertTree := (.conflictDup 2 4 4 6)
theorem t218378_ok : checkTreeNode 11 72 14 [2,5,13,1,10,4,8,0,3,6] [] [] t218378 = true := by
  decide +kernel
def t218377 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t218377_ok : checkTreeNode 11 72 14 [2,5,0,1,10,4,8,0,3,6] [13] [] t218377 = true := by
  decide +kernel
def t218376 : CertTree := (.conflictDup 1 4 7 9)
theorem t218376_ok : checkTreeNode 11 72 14 [2,5,10,1,0,4,8,13,3,6] [] [] t218376 = true := by
  decide +kernel
def t218375 : CertTree := (.conflictDup 0 3 4 6)
theorem t218375_ok : checkTreeNode 11 72 14 [2,5,10,1,13,4,8,0,3,6] [] [] t218375 = true := by
  decide +kernel
def t218374 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218374_ok : checkTreeNode 11 72 14 [2,5,10,1,0,4,8,0,3,6] [13] [] t218374 = true := by
  decide +kernel
def t218373 : CertTree := (.conflictDup 4 6 7 10)
theorem t218373_ok : checkTreeNode 11 72 14 [2,10,0,1,4,13,7,8,3,6] [] [] t218373 = true := by
  decide +kernel
def t218372 : CertTree := (.conflictDup 1 4 6 10)
theorem t218372_ok : checkTreeNode 11 72 14 [2,10,13,1,4,0,7,8,3,6] [] [] t218372 = true := by
  decide +kernel
def t218371 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t218371_ok : checkTreeNode 11 72 14 [2,10,0,1,4,0,7,8,3,6] [13] [] t218371 = true := by
  decide +kernel
def t218370 : CertTree := (.conflictDup 2 4 7 9)
theorem t218370_ok : checkTreeNode 11 72 14 [2,8,13,1,4,12,7,11,3,6] [] [] t218370 = true := by
  decide +kernel
def t218369 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t218369_ok : checkTreeNode 11 72 14 [2,8,0,1,4,12,7,11,3,6] [13] [] t218369 = true := by
  decide +kernel
def t204190 : CertTree := (.branch false t218383 [(2,t218384),(7,t218385)])
theorem t204190_ok : checkTreeNode 11 72 13 [2,7,0,1,11,4,6,0,3,5] [] [] t204190 = true := by
  dsimp only [t204190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218383_ok,t218384_ok,t218385_ok]
  decide +kernel
def t204189 : CertTree := (.branch false t218380 [(4,t218381),(7,t218382)])
theorem t204189_ok : checkTreeNode 11 72 13 [2,7,11,1,0,4,6,0,3,5] [] [] t204189 = true := by
  dsimp only [t204189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218380_ok,t218381_ok,t218382_ok]
  decide +kernel
def t204188 : CertTree := (.conflictDup 1 3 7 9)
theorem t204188_ok : checkTreeNode 11 72 13 [2,9,6,1,0,4,10,12,3,5] [] [] t204188 = true := by
  decide +kernel
def t204187 : CertTree := (.conflictDup 1 4 4 6)
theorem t204187_ok : checkTreeNode 11 72 13 [2,9,6,1,12,4,10,0,3,5] [] [] t204187 = true := by
  decide +kernel
def t204186 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t204186_ok : checkTreeNode 11 72 13 [2,9,6,1,0,4,10,0,3,5] [12] [] t204186 = true := by
  decide +kernel
def t204185 : CertTree := (.conflictDup 3 6 7 10)
theorem t204185_ok : checkTreeNode 11 72 13 [2,5,0,1,12,4,10,8,3,6] [] [] t204185 = true := by
  decide +kernel
def t204184 : CertTree := (.conflictDup 1 3 7 10)
theorem t204184_ok : checkTreeNode 11 72 13 [2,5,12,1,0,4,10,8,3,6] [] [] t204184 = true := by
  decide +kernel
def t204183 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t204183_ok : checkTreeNode 11 72 13 [2,5,0,1,0,4,10,8,3,6] [12] [] t204183 = true := by
  decide +kernel
def t204182 : CertTree := (.branch false t218377 [(2,t218378),(7,t218379)])
theorem t204182_ok : checkTreeNode 11 72 13 [2,5,0,1,10,4,8,0,3,6] [] [] t204182 = true := by
  dsimp only [t204182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218377_ok,t218378_ok,t218379_ok]
  decide +kernel
def t204181 : CertTree := (.branch false t218374 [(4,t218375),(7,t218376)])
theorem t204181_ok : checkTreeNode 11 72 13 [2,5,10,1,0,4,8,0,3,6] [] [] t204181 = true := by
  dsimp only [t204181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218374_ok,t218375_ok,t218376_ok]
  decide +kernel
def t204180 : CertTree := (.branch false t218371 [(2,t218372),(5,t218373)])
theorem t204180_ok : checkTreeNode 11 72 13 [2,10,0,1,4,0,7,8,3,6] [] [] t204180 = true := by
  dsimp only [t204180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218371_ok,t218372_ok,t218373_ok]
  decide +kernel
def t204179 : CertTree := (.branch false t218369 [(2,t218370)])
theorem t204179_ok : checkTreeNode 11 72 13 [2,8,0,1,4,12,7,11,3,6] [] [] t204179 = true := by
  dsimp only [t204179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218369_ok,t218370_ok]
  decide +kernel
def t204178 : CertTree := (.conflictDup 1 3 7 10)
theorem t204178_ok : checkTreeNode 11 72 13 [2,8,12,1,4,0,7,11,3,6] [] [] t204178 = true := by
  decide +kernel
def t204177 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t204177_ok : checkTreeNode 11 72 13 [2,8,0,1,4,0,7,11,3,6] [12] [] t204177 = true := by
  decide +kernel
def t204176 : CertTree := (.conflictDup 4 6 7 9)
theorem t204176_ok : checkTreeNode 11 72 13 [2,8,0,1,4,11,7,12,3,6] [] [] t204176 = true := by
  decide +kernel
def t204175 : CertTree := (.conflictDup 0 3 4 7)
theorem t204175_ok : checkTreeNode 11 72 13 [2,8,12,1,4,11,7,0,3,6] [] [] t204175 = true := by
  decide +kernel
def t204174 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204174_ok : checkTreeNode 11 72 13 [2,8,0,1,4,11,7,0,3,6] [12] [] t204174 = true := by
  decide +kernel
def t178582 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t178582_ok : checkTreeNode 11 72 12 [2,7,0,1,0,4,6,11,3,5] [] [] t178582 = true := by
  decide +kernel
def t178581 : CertTree := (.advance 3 5 t204190)
theorem t178581_ok : checkTreeNode 11 72 12 [2,7,0,1,11,4,6,0,3,5] [] [] t178581 = true := by
  dsimp only [t178581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204190_ok]
  decide +kernel
def t178580 : CertTree := (.advance 2 4 t204189)
theorem t178580_ok : checkTreeNode 11 72 12 [2,7,11,1,0,4,6,0,3,5] [] [] t178580 = true := by
  dsimp only [t178580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204189_ok]
  decide +kernel
def t178579 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394834418820c2)] [])
theorem t178579_ok : checkTreeNode 11 72 12 [2,7,0,1,0,4,6,0,3,5] [11] [] t178579 = true := by
  decide +kernel
def t178578 : CertTree := (.conflictDup 0 4 7 10)
theorem t178578_ok : checkTreeNode 11 72 12 [2,10,6,1,0,4,9,11,3,5] [] [] t178578 = true := by
  decide +kernel
def t178577 : CertTree := (.conflictDup 1 3 3 6)
theorem t178577_ok : checkTreeNode 11 72 12 [2,10,6,1,11,4,9,0,3,5] [] [] t178577 = true := by
  decide +kernel
def t178576 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t178576_ok : checkTreeNode 11 72 12 [2,10,6,1,0,4,9,0,3,5] [11] [] t178576 = true := by
  decide +kernel
def t178575 : CertTree := (.branch false t204186 [(4,t204187),(7,t204188)])
theorem t178575_ok : checkTreeNode 11 72 12 [2,9,6,1,0,4,10,0,3,5] [] [] t178575 = true := by
  dsimp only [t178575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204186_ok,t204187_ok,t204188_ok]
  decide +kernel
def t178574 : CertTree := (.branch false t204183 [(2,t204184),(4,t204185)])
theorem t178574_ok : checkTreeNode 11 72 12 [2,5,0,1,0,4,10,8,3,6] [] [] t178574 = true := by
  dsimp only [t178574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204183_ok,t204184_ok,t204185_ok]
  decide +kernel
def t178573 : CertTree := (.conflictDup 3 5 5 7)
theorem t178573_ok : checkTreeNode 11 72 12 [2,5,0,1,11,4,8,10,3,6] [] [] t178573 = true := by
  decide +kernel
def t178572 : CertTree := (.conflictDup 0 4 7 10)
theorem t178572_ok : checkTreeNode 11 72 12 [2,5,11,1,0,4,8,10,3,6] [] [] t178572 = true := by
  decide +kernel
def t178571 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t178571_ok : checkTreeNode 11 72 12 [2,5,0,1,0,4,8,10,3,6] [11] [] t178571 = true := by
  decide +kernel
def t178570 : CertTree := (.advance 5 7 t204182)
theorem t178570_ok : checkTreeNode 11 72 12 [2,5,0,1,10,4,8,0,3,6] [] [] t178570 = true := by
  dsimp only [t178570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204182_ok]
  decide +kernel
def t178569 : CertTree := (.advance 5 7 t204181)
theorem t178569_ok : checkTreeNode 11 72 12 [2,5,10,1,0,4,8,0,3,6] [] [] t178569 = true := by
  dsimp only [t178569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204181_ok]
  decide +kernel
def t178568 : CertTree := (.advance 0 2 t204180)
theorem t178568_ok : checkTreeNode 11 72 12 [2,10,0,1,4,0,7,8,3,6] [] [] t178568 = true := by
  dsimp only [t178568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204180_ok]
  decide +kernel
def t178567 : CertTree := (.branch false t204177 [(2,t204178),(5,t204179)])
theorem t178567_ok : checkTreeNode 11 72 12 [2,8,0,1,4,0,7,11,3,6] [] [] t178567 = true := by
  dsimp only [t178567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204177_ok,t204178_ok,t204179_ok]
  decide +kernel
def t178566 : CertTree := (.branch false t204174 [(2,t204175),(7,t204176)])
theorem t178566_ok : checkTreeNode 11 72 12 [2,8,0,1,4,11,7,0,3,6] [] [] t178566 = true := by
  dsimp only [t178566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204174_ok,t204175_ok,t204176_ok]
  decide +kernel
def t178565 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t178565_ok : checkTreeNode 11 72 12 [2,8,11,1,4,0,7,0,3,6] [] [] t178565 = true := by
  decide +kernel
def t178564 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t178564_ok : checkTreeNode 11 72 12 [2,8,0,1,4,0,7,0,3,6] [11] [] t178564 = true := by
  decide +kernel
def t144724 : CertTree := (.branch false t178579 [(2,t178580),(4,t178581),(7,t178582)])
theorem t144724_ok : checkTreeNode 11 72 11 [2,7,0,1,0,4,6,0,3,5] [] [] t144724 = true := by
  dsimp only [t144724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178579_ok,t178580_ok,t178581_ok,t178582_ok]
  decide +kernel
def t144723 : CertTree := (.conflictDup 5 7 7 9)
theorem t144723_ok : checkTreeNode 11 72 11 [2,0,6,1,0,4,9,10,3,5] [] [] t144723 = true := by
  decide +kernel
def t144722 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t144722_ok : checkTreeNode 11 72 11 [2,0,6,1,10,4,9,0,3,5] [] [] t144722 = true := by
  decide +kernel
def t144721 : CertTree := (.branch false t178576 [(4,t178577),(7,t178578)])
theorem t144721_ok : checkTreeNode 11 72 11 [2,10,6,1,0,4,9,0,3,5] [] [] t144721 = true := by
  dsimp only [t144721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178576_ok,t178577_ok,t178578_ok]
  decide +kernel
def t144720 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t144720_ok : checkTreeNode 11 72 11 [2,0,6,1,0,4,9,0,3,5] [10] [] t144720 = true := by
  decide +kernel
def t144719 : CertTree := (.conflictDup 0 4 7 10)
theorem t144719_ok : checkTreeNode 11 72 11 [2,9,6,1,0,4,0,10,3,5] [] [] t144719 = true := by
  decide +kernel
def t144718 : CertTree := (.advance 0 2 t178575)
theorem t144718_ok : checkTreeNode 11 72 11 [2,9,6,1,0,4,10,0,3,5] [] [] t144718 = true := by
  dsimp only [t144718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178575_ok]
  decide +kernel
def t144717 : CertTree := (.conflictDup 1 3 3 6)
theorem t144717_ok : checkTreeNode 11 72 11 [2,9,6,1,10,4,0,0,3,5] [] [] t144717 = true := by
  decide +kernel
def t144716 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t144716_ok : checkTreeNode 11 72 11 [2,9,6,1,0,4,0,0,3,5] [10] [] t144716 = true := by
  decide +kernel
def t144715 : CertTree := (.advance 7 9 t178574)
theorem t144715_ok : checkTreeNode 11 72 11 [2,5,0,1,0,4,10,8,3,6] [] [] t144715 = true := by
  dsimp only [t144715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178574_ok]
  decide +kernel
def t144714 : CertTree := (.conflictDup 3 5 7 9)
theorem t144714_ok : checkTreeNode 11 72 11 [2,5,0,1,10,4,0,8,3,6] [] [] t144714 = true := by
  decide +kernel
def t144713 : CertTree := (.conflictDup 0 3 7 10)
theorem t144713_ok : checkTreeNode 11 72 11 [2,5,10,1,0,4,0,8,3,6] [] [] t144713 = true := by
  decide +kernel
def t144712 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t144712_ok : checkTreeNode 11 72 11 [2,5,0,1,0,4,0,8,3,6] [10] [] t144712 = true := by
  decide +kernel
def t144711 : CertTree := (.branch false t178571 [(2,t178572),(4,t178573)])
theorem t144711_ok : checkTreeNode 11 72 11 [2,5,0,1,0,4,8,10,3,6] [] [] t144711 = true := by
  dsimp only [t144711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178571_ok,t178572_ok,t178573_ok]
  decide +kernel
def t144710 : CertTree := (.advance 3 5 t178570)
theorem t144710_ok : checkTreeNode 11 72 11 [2,5,0,1,10,4,8,0,3,6] [] [] t144710 = true := by
  dsimp only [t144710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178570_ok]
  decide +kernel
def t144709 : CertTree := (.advance 2 4 t178569)
theorem t144709_ok : checkTreeNode 11 72 11 [2,5,10,1,0,4,8,0,3,6] [] [] t144709 = true := by
  dsimp only [t144709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178569_ok]
  decide +kernel
def t144708 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t144708_ok : checkTreeNode 11 72 11 [2,5,0,1,0,4,8,0,3,6] [10] [] t144708 = true := by
  decide +kernel
def t144707 : CertTree := (.dual 10002 [(833,p 0x1e314824418820c2),(834,p 0x1a314824418820c2),(2500,p 0x294a)] [])
theorem t144707_ok : checkTreeNode 11 72 11 [2,5,0,1,0,4,10,6,3,8] [] [] t144707 = true := by
  decide +kernel
def t144706 : CertTree := (.conflictDup 3 5 8 10)
theorem t144706_ok : checkTreeNode 11 72 11 [2,5,0,1,10,4,0,6,3,8] [] [] t144706 = true := by
  decide +kernel
def t144705 : CertTree := (.conflictDup 2 4 8 10)
theorem t144705_ok : checkTreeNode 11 72 11 [2,5,10,1,0,4,0,6,3,8] [] [] t144705 = true := by
  decide +kernel
def t144704 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t144704_ok : checkTreeNode 11 72 11 [2,5,0,1,0,4,0,6,3,8] [10] [] t144704 = true := by
  decide +kernel
def t144703 : CertTree := (.conflictDup 5 7 7 10)
theorem t144703_ok : checkTreeNode 11 72 11 [2,0,0,1,4,10,7,8,3,6] [] [] t144703 = true := by
  decide +kernel
def t144702 : CertTree := (.conflictDup 2 4 7 9)
theorem t144702_ok : checkTreeNode 11 72 11 [2,0,10,1,4,0,7,8,3,6] [] [] t144702 = true := by
  decide +kernel
def t144701 : CertTree := (.advance 7 9 t178568)
theorem t144701_ok : checkTreeNode 11 72 11 [2,10,0,1,4,0,7,8,3,6] [] [] t144701 = true := by
  dsimp only [t144701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178568_ok]
  decide +kernel
def t144700 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t144700_ok : checkTreeNode 11 72 11 [2,0,0,1,4,0,7,8,3,6] [10] [] t144700 = true := by
  decide +kernel
def t144699 : CertTree := (.branch false t178564 [(2,t178565),(5,t178566),(7,t178567)])
theorem t144699_ok : checkTreeNode 11 72 11 [2,8,0,1,4,0,7,0,3,6] [] [] t144699 = true := by
  dsimp only [t144699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178564_ok,t178565_ok,t178566_ok,t178567_ok]
  decide +kernel
def t105513 : CertTree := (.advance 5 7 t144724)
theorem t105513_ok : checkTreeNode 11 72 10 [2,7,0,1,0,4,6,0,3,5] [] [] t105513 = true := by
  dsimp only [t105513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144724_ok]
  decide +kernel
def t105512 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314818a3122082)] [])
theorem t105512_ok : checkTreeNode 11 72 10 [2,0,6,1,0,4,0,9,3,5] [] [] t105512 = true := by
  decide +kernel
def t105511 : CertTree := (.branch false t144720 [(1,t144721),(4,t144722),(7,t144723)])
theorem t105511_ok : checkTreeNode 11 72 10 [2,0,6,1,0,4,9,0,3,5] [] [] t105511 = true := by
  dsimp only [t105511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144720_ok,t144721_ok,t144722_ok,t144723_ok]
  decide +kernel
def t105510 : CertTree := (.dual 10000 [(333,p 0x2aa94730839439c81ce31a3082),(667,p 0xaaa41cc1ce5122082),(667,p 0x54f1ce60e1882)] [])
theorem t105510_ok : checkTreeNode 11 72 10 [2,0,6,1,9,4,0,0,3,5] [] [] t105510 = true := by
  decide +kernel
def t105509 : CertTree := (.branch false t144716 [(4,t144717),(6,t144718),(7,t144719)])
theorem t105509_ok : checkTreeNode 11 72 10 [2,9,6,1,0,4,0,0,3,5] [] [] t105509 = true := by
  dsimp only [t105509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144716_ok,t144717_ok,t144718_ok,t144719_ok]
  decide +kernel
def t105508 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t105508_ok : checkTreeNode 11 72 10 [2,0,6,1,0,4,0,0,3,5] [9] [] t105508 = true := by
  decide +kernel
def t105507 : CertTree := (.branch false t144712 [(2,t144713),(4,t144714),(6,t144715)])
theorem t105507_ok : checkTreeNode 11 72 10 [2,5,0,1,0,4,0,8,3,6] [] [] t105507 = true := by
  dsimp only [t105507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144712_ok,t144713_ok,t144714_ok,t144715_ok]
  decide +kernel
def t105506 : CertTree := (.branch false t144708 [(2,t144709),(4,t144710),(7,t144711)])
theorem t105506_ok : checkTreeNode 11 72 10 [2,5,0,1,0,4,8,0,3,6] [] [] t105506 = true := by
  dsimp only [t105506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144708_ok,t144709_ok,t144710_ok,t144711_ok]
  decide +kernel
def t105505 : CertTree := (.branch false t144704 [(2,t144705),(4,t144706),(6,t144707)])
theorem t105505_ok : checkTreeNode 11 72 10 [2,5,0,1,0,4,0,6,3,8] [] [] t105505 = true := by
  dsimp only [t105505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144704_ok,t144705_ok,t144706_ok,t144707_ok]
  decide +kernel
def t105504 : CertTree := (.branch false t144700 [(1,t144701),(2,t144702),(5,t144703)])
theorem t105504_ok : checkTreeNode 11 72 10 [2,0,0,1,4,0,7,8,3,6] [] [] t105504 = true := by
  dsimp only [t105504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144700_ok,t144701_ok,t144702_ok,t144703_ok]
  decide +kernel
def t105503 : CertTree := (.advance 0 2 t144699)
theorem t105503_ok : checkTreeNode 11 72 10 [2,8,0,1,4,0,7,0,3,6] [] [] t105503 = true := by
  dsimp only [t105503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144699_ok]
  decide +kernel
def t105502 : CertTree := (.dual 10 [(1,p 0x15447314398834518828c2),(2,p 0x1e318c)] [])
theorem t105502_ok : checkTreeNode 11 72 10 [2,6,0,1,4,0,0,9,3,7] [] [] t105502 = true := by
  decide +kernel
def t105501 : CertTree := (.dual 9 [(1,p 0x2a520e44731439882c518828c2),(2,p 0x8420318c)] [])
theorem t105501_ok : checkTreeNode 11 72 10 [2,6,0,1,4,0,9,0,3,7] [] [] t105501 = true := by
  decide +kernel
def t105500 : CertTree := (.dual 20 [(2,p 0x2aa90730739439c834518828c2),(3,p 0x2639ce),(1,p 0x39ce)] [])
theorem t105500_ok : checkTreeNode 11 72 10 [2,6,0,1,4,9,0,0,3,7] [] [] t105500 = true := by
  decide +kernel
def t105499 : CertTree := (.conflictDup 2 4 8 10)
theorem t105499_ok : checkTreeNode 11 72 10 [2,6,9,1,4,0,0,0,3,7] [] [] t105499 = true := by
  decide +kernel
def t105498 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t105498_ok : checkTreeNode 11 72 10 [2,6,0,1,4,0,0,0,3,7] [9] [] t105498 = true := by
  decide +kernel
def t66454 : CertTree := (.advance 0 2 t105513)
theorem t66454_ok : checkTreeNode 11 72 9 [2,7,0,1,0,4,6,0,3,5] [] [] t66454 = true := by
  dsimp only [t66454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105513_ok]
  decide +kernel
def t66453 : CertTree := (.branch false t105508 [(1,t105509),(4,t105510),(6,t105511),(7,t105512)])
theorem t66453_ok : checkTreeNode 11 72 9 [2,0,6,1,0,4,0,0,3,5] [] [] t66453 = true := by
  dsimp only [t66453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105508_ok,t105509_ok,t105510_ok,t105511_ok,t105512_ok]
  decide +kernel
def t66452 : CertTree := (.advance 8 10 t105507)
theorem t66452_ok : checkTreeNode 11 72 9 [2,5,0,1,0,4,0,8,3,6] [] [] t66452 = true := by
  dsimp only [t66452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105507_ok]
  decide +kernel
def t66451 : CertTree := (.advance 8 10 t105506)
theorem t66451_ok : checkTreeNode 11 72 9 [2,5,0,1,0,4,8,0,3,6] [] [] t66451 = true := by
  dsimp only [t66451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105506_ok]
  decide +kernel
def t66450 : CertTree := (.conflictDup 3 5 8 10)
theorem t66450_ok : checkTreeNode 11 72 9 [2,5,0,1,8,4,0,0,3,6] [] [] t66450 = true := by
  decide +kernel
def t66449 : CertTree := (.conflictDup 2 4 8 10)
theorem t66449_ok : checkTreeNode 11 72 9 [2,5,8,1,0,4,0,0,3,6] [] [] t66449 = true := by
  decide +kernel
def t66448 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t66448_ok : checkTreeNode 11 72 9 [2,5,0,1,0,4,0,0,3,6] [8] [] t66448 = true := by
  decide +kernel
def t66447 : CertTree := (.advance 7 9 t105505)
theorem t66447_ok : checkTreeNode 11 72 9 [2,5,0,1,0,4,0,6,3,8] [] [] t66447 = true := by
  dsimp only [t66447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105505_ok]
  decide +kernel
def t66446 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t66446_ok : checkTreeNode 11 72 9 [2,5,0,1,0,4,8,6,3,0] [] [] t66446 = true := by
  decide +kernel
def t66445 : CertTree := (.conflictDup 3 5 7 9)
theorem t66445_ok : checkTreeNode 11 72 9 [2,5,0,1,8,4,0,6,3,0] [] [] t66445 = true := by
  decide +kernel
def t66444 : CertTree := (.conflictDup 2 4 7 9)
theorem t66444_ok : checkTreeNode 11 72 9 [2,5,8,1,0,4,0,6,3,0] [] [] t66444 = true := by
  decide +kernel
def t66443 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t66443_ok : checkTreeNode 11 72 9 [2,5,0,1,0,4,0,6,3,0] [8] [] t66443 = true := by
  decide +kernel
def t66442 : CertTree := (.dual 10000 [(3333,p 0x68c628631058a1082),(1667,p 0xa1082)] [])
theorem t66442_ok : checkTreeNode 11 72 9 [2,0,0,1,4,0,8,7,3,6] [] [] t66442 = true := by
  decide +kernel
def t66441 : CertTree := (.dual 10001 [(500,p 0x1528e612728939079a3082),(1167,p 0x739c58a1082),(1333,p 0x1ce70a1082)] [])
theorem t66441_ok : checkTreeNode 11 72 9 [2,0,0,1,4,8,0,7,3,6] [] [] t66441 = true := by
  decide +kernel
def t66440 : CertTree := (.conflictDup 2 4 8 10)
theorem t66440_ok : checkTreeNode 11 72 9 [2,0,8,1,4,0,0,7,3,6] [] [] t66440 = true := by
  decide +kernel
def t66439 : CertTree := (.conflictDup 0 2 7 9)
theorem t66439_ok : checkTreeNode 11 72 9 [2,8,0,1,4,0,0,7,3,6] [] [] t66439 = true := by
  decide +kernel
def t66438 : CertTree := (.dual 30 [(1,p 0x2aa9062873106962882),(2,p 0x2a88e62863105922082),(2,p 0xf3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t66438_ok : checkTreeNode 11 72 9 [2,0,0,1,4,0,0,7,3,6] [8] [] t66438 = true := by
  decide +kernel
def t66437 : CertTree := (.advance 8 10 t105504)
theorem t66437_ok : checkTreeNode 11 72 9 [2,0,0,1,4,0,7,8,3,6] [] [] t66437 = true := by
  dsimp only [t66437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105504_ok]
  decide +kernel
def t66436 : CertTree := (.dual 10005 [(667,p 0x2a520e290614828a41079e3882),(1000,p 0xa1082)] [])
theorem t66436_ok : checkTreeNode 11 72 9 [2,0,0,1,4,8,7,0,3,6] [] [] t66436 = true := by
  decide +kernel
def t66435 : CertTree := (.conflictDup 2 4 8 10)
theorem t66435_ok : checkTreeNode 11 72 9 [2,0,8,1,4,0,7,0,3,6] [] [] t66435 = true := by
  decide +kernel
def t66434 : CertTree := (.advance 8 10 t105503)
theorem t66434_ok : checkTreeNode 11 72 9 [2,8,0,1,4,0,7,0,3,6] [] [] t66434 = true := by
  dsimp only [t66434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105503_ok]
  decide +kernel
def t66433 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t66433_ok : checkTreeNode 11 72 9 [2,0,0,1,4,0,7,0,3,6] [8] [] t66433 = true := by
  decide +kernel
def t66432 : CertTree := (.branch false t105498 [(2,t105499),(5,t105500),(6,t105501),(7,t105502)])
theorem t66432_ok : checkTreeNode 11 72 9 [2,6,0,1,4,0,0,0,3,7] [] [] t66432 = true := by
  dsimp only [t66432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105498_ok,t105499_ok,t105500_ok,t105501_ok,t105502_ok]
  decide +kernel
def t35223 : CertTree := (.dual 10004 [(78,p 0x4c929069a2882),(310,p 0x3c62905922082),(930,p 0x3462905922082),(232,p 0x34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t35223_ok : checkTreeNode 11 72 8 [2,0,0,1,0,4,7,6,3,5] [] [] t35223 = true := by
  decide +kernel
def t35222 : CertTree := (.conflictDup 3 5 8 10)
theorem t35222_ok : checkTreeNode 11 72 8 [2,0,0,1,7,4,0,6,3,5] [] [] t35222 = true := by
  decide +kernel
def t35221 : CertTree := (.conflictDup 2 4 8 10)
theorem t35221_ok : checkTreeNode 11 72 8 [2,0,7,1,0,4,0,6,3,5] [] [] t35221 = true := by
  decide +kernel
def t35220 : CertTree := (.conflictDup 0 2 7 9)
theorem t35220_ok : checkTreeNode 11 72 8 [2,7,0,1,0,4,0,6,3,5] [] [] t35220 = true := by
  decide +kernel
def t35219 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t35219_ok : checkTreeNode 11 72 8 [2,0,0,1,0,4,0,6,3,5] [7] [] t35219 = true := by
  decide +kernel
def t35218 : CertTree := (.conflictDup 5 7 7 9)
theorem t35218_ok : checkTreeNode 11 72 8 [2,0,0,1,0,4,6,7,3,5] [] [] t35218 = true := by
  decide +kernel
def t35217 : CertTree := (.conflictDup 3 5 8 10)
theorem t35217_ok : checkTreeNode 11 72 8 [2,0,0,1,7,4,6,0,3,5] [] [] t35217 = true := by
  decide +kernel
def t35216 : CertTree := (.conflictDup 2 4 8 10)
theorem t35216_ok : checkTreeNode 11 72 8 [2,0,7,1,0,4,6,0,3,5] [] [] t35216 = true := by
  decide +kernel
def t35215 : CertTree := (.advance 8 10 t66454)
theorem t35215_ok : checkTreeNode 11 72 8 [2,7,0,1,0,4,6,0,3,5] [] [] t35215 = true := by
  dsimp only [t35215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66454_ok]
  decide +kernel
def t35214 : CertTree := (.dual 30 [(1,p 0x54a41c520c4472906962882),(2,p 0x54a41c420c3c62905922082),(2,p 0x521034529038e1882),(1,p 0x14a50a1082)] [])
theorem t35214_ok : checkTreeNode 11 72 8 [2,0,0,1,0,4,6,0,3,5] [7] [] t35214 = true := by
  decide +kernel
def t35213 : CertTree := (.advance 8 10 t66453)
theorem t35213_ok : checkTreeNode 11 72 8 [2,0,6,1,0,4,0,0,3,5] [] [] t35213 = true := by
  dsimp only [t35213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66453_ok]
  decide +kernel
def t35212 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t35212_ok : checkTreeNode 11 72 8 [2,0,0,1,0,4,7,5,3,6] [] [] t35212 = true := by
  decide +kernel
def t35211 : CertTree := (.conflictDup 3 5 7 9)
theorem t35211_ok : checkTreeNode 11 72 8 [2,0,0,1,7,4,0,5,3,6] [] [] t35211 = true := by
  decide +kernel
def t35210 : CertTree := (.conflictDup 2 4 7 9)
theorem t35210_ok : checkTreeNode 11 72 8 [2,0,7,1,0,4,0,5,3,6] [] [] t35210 = true := by
  decide +kernel
def t35209 : CertTree := (.conflictDup 0 2 8 10)
theorem t35209_ok : checkTreeNode 11 72 8 [2,7,0,1,0,4,0,5,3,6] [] [] t35209 = true := by
  decide +kernel
def t35208 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t35208_ok : checkTreeNode 11 72 8 [2,0,0,1,0,4,0,5,3,6] [7] [] t35208 = true := by
  decide +kernel
def t35207 : CertTree := (.branch false t66448 [(2,t66449),(4,t66450),(6,t66451),(7,t66452)])
theorem t35207_ok : checkTreeNode 11 72 8 [2,5,0,1,0,4,0,0,3,6] [] [] t35207 = true := by
  dsimp only [t35207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66448_ok,t66449_ok,t66450_ok,t66451_ok,t66452_ok]
  decide +kernel
def t35206 : CertTree := (.branch false t66443 [(2,t66444),(4,t66445),(6,t66446),(9,t66447)])
theorem t35206_ok : checkTreeNode 11 72 8 [2,5,0,1,0,4,0,6,3,0] [] [] t35206 = true := by
  dsimp only [t35206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66443_ok,t66444_ok,t66445_ok,t66446_ok,t66447_ok]
  decide +kernel
def t35205 : CertTree := (.branch false t66438 [(1,t66439),(2,t66440),(5,t66441),(6,t66442)])
theorem t35205_ok : checkTreeNode 11 72 8 [2,0,0,1,4,0,0,7,3,6] [] [] t35205 = true := by
  dsimp only [t35205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66438_ok,t66439_ok,t66440_ok,t66441_ok,t66442_ok]
  decide +kernel
def t35204 : CertTree := (.branch false t66433 [(1,t66434),(2,t66435),(5,t66436),(7,t66437)])
theorem t35204_ok : checkTreeNode 11 72 8 [2,0,0,1,4,0,7,0,3,6] [] [] t35204 = true := by
  dsimp only [t35204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66433_ok,t66434_ok,t66435_ok,t66436_ok,t66437_ok]
  decide +kernel
def t35203 : CertTree := (.dual 10002 [(323,p 0x55528e614728a39079a3082),(561,p 0x5531ce60e72873906962882),(64,p 0x54739c58a1082),(1078,p 0x131ce70a1082)] [])
theorem t35203_ok : checkTreeNode 11 72 8 [2,0,0,1,4,7,0,0,3,6] [] [] t35203 = true := by
  decide +kernel
def t35202 : CertTree := (.dual 6 [(1,p 0x5553c7314318818c3122082)] [])
theorem t35202_ok : checkTreeNode 11 72 8 [2,0,7,1,4,0,0,0,3,6] [] [] t35202 = true := by
  decide +kernel
def t35201 : CertTree := (.conflictDup 0 2 8 10)
theorem t35201_ok : checkTreeNode 11 72 8 [2,7,0,1,4,0,0,0,3,6] [] [] t35201 = true := by
  decide +kernel
def t35200 : CertTree := (.dual 30 [(1,p 0xaaaa9062873106962882),(2,p 0xaaa88e62863105922082),(2,p 0x54f3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t35200_ok : checkTreeNode 11 72 8 [2,0,0,1,4,0,0,0,3,6] [7] [] t35200 = true := by
  decide +kernel
def t35199 : CertTree := (.advance 0 2 t66432)
theorem t35199_ok : checkTreeNode 11 72 8 [2,6,0,1,4,0,0,0,3,7] [] [] t35199 = true := by
  dsimp only [t35199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66432_ok]
  decide +kernel
def t35198 : CertTree := (.dual 10000 [(435,p 0x15294914a4154c731439882c518828c2),(869,p 0x15294914a4133c631431882c418820c2),(2609,p 0x1529491e318c),(435,p 0xa528318c)] [])
theorem t35198_ok : checkTreeNode 11 72 8 [2,6,0,1,4,0,0,7,3,0] [] [] t35198 = true := by
  decide +kernel
def t35197 : CertTree := (.dual 9999 [(667,p 0x1529492a520e4c731439882c518820c2),(666,p 0x1529492a520e44731439882c418820c2),(4667,p 0x5294)] [])
theorem t35197_ok : checkTreeNode 11 72 8 [2,6,0,1,4,0,7,0,3,0] [] [] t35197 = true := by
  decide +kernel
def t35196 : CertTree := (.dual 10002 [(455,p 0x1529492aa94730939449c834618830c2),(454,p 0x1529492a992730739439c834518828c2),(909,p 0xa5284210),(5455,p 0x5294)] [])
theorem t35196_ok : checkTreeNode 11 72 8 [2,6,0,1,4,7,0,0,3,0] [] [] t35196 = true := by
  decide +kernel
def t35195 : CertTree := (.conflictDup 0 2 2 4)
theorem t35195_ok : checkTreeNode 11 72 8 [2,6,7,1,4,0,0,0,3,0] [] [] t35195 = true := by
  decide +kernel
def t35194 : CertTree := (.dual 30 [(1,p 0x2a5292555548314398834518828c2),(2,p 0x2a529255544731431882c418820c2),(2,p 0x1529492a79e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t35194_ok : checkTreeNode 11 72 8 [2,6,0,1,4,0,0,0,3,0] [7] [] t35194 = true := by
  decide +kernel
def t15783 : CertTree := (.branch false t35219 [(1,t35220),(2,t35221),(4,t35222),(6,t35223)])
theorem t15783_ok : checkTreeNode 11 72 7 [2,0,0,1,0,4,0,6,3,5] [] [] t15783 = true := by
  dsimp only [t15783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35219_ok,t35220_ok,t35221_ok,t35222_ok,t35223_ok]
  decide +kernel
def t15782 : CertTree := (.branch false t35214 [(1,t35215),(2,t35216),(4,t35217),(7,t35218)])
theorem t15782_ok : checkTreeNode 11 72 7 [2,0,0,1,0,4,6,0,3,5] [] [] t15782 = true := by
  dsimp only [t15782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35214_ok,t35215_ok,t35216_ok,t35217_ok,t35218_ok]
  decide +kernel
def t15781 : CertTree := (.dual 2 [(1,p 0x133c739848a1082)] [])
theorem t15781_ok : checkTreeNode 11 72 7 [2,0,0,1,6,4,0,0,3,5] [] [] t15781 = true := by
  decide +kernel
def t15780 : CertTree := (.advance 2 4 t35213)
theorem t15780_ok : checkTreeNode 11 72 7 [2,0,6,1,0,4,0,0,3,5] [] [] t15780 = true := by
  dsimp only [t15780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35213_ok]
  decide +kernel
def t15779 : CertTree := (.conflictDup 0 2 8 10)
theorem t15779_ok : checkTreeNode 11 72 7 [2,6,0,1,0,4,0,0,3,5] [] [] t15779 = true := by
  decide +kernel
def t15778 : CertTree := (.dual 30 [(1,p 0xaaa51cc4472906962882),(2,p 0xaaa41cc3c62905922082),(2,p 0xa9e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t15778_ok : checkTreeNode 11 72 7 [2,0,0,1,0,4,0,0,3,5] [6] [] t15778 = true := by
  decide +kernel
def t15777 : CertTree := (.branch false t35208 [(1,t35209),(2,t35210),(4,t35211),(6,t35212)])
theorem t15777_ok : checkTreeNode 11 72 7 [2,0,0,1,0,4,0,5,3,6] [] [] t15777 = true := by
  dsimp only [t15777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35208_ok,t35209_ok,t35210_ok,t35211_ok,t35212_ok]
  decide +kernel
def t15776 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c4472906962882),(2,p 0xa94a48a520528e3c62905922082),(2,p 0x54a524529034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t15776_ok : checkTreeNode 11 72 7 [2,0,0,1,0,4,6,5,3,0] [] [] t15776 = true := by
  decide +kernel
def t15775 : CertTree := (.dual 10004 [(455,p 0x15294914a41520e60e72873906962882),(1818,p 0x15294914a40939c58a1082),(909,p 0x2a52921ce70a1082),(454,p 0x1529490a1082)] [])
theorem t15775_ok : checkTreeNode 11 72 7 [2,0,0,1,6,4,0,5,3,0] [] [] t15775 = true := by
  decide +kernel
def t15774 : CertTree := (.dual 10002 [(833,p 0x15294914a41524e61a314818a3122082),(834,p 0x15294914a41320e61a314814a3122082)] [])
theorem t15774_ok : checkTreeNode 11 72 7 [2,0,6,1,0,4,0,5,3,0] [] [] t15774 = true := by
  decide +kernel
def t15773 : CertTree := (.conflictDup 0 2 7 9)
theorem t15773_ok : checkTreeNode 11 72 7 [2,6,0,1,0,4,0,5,3,0] [] [] t15773 = true := by
  decide +kernel
def t15772 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc4472906962882),(2,p 0x2a529229482a41cc3c62905922082),(2,p 0x2a529229481e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t15772_ok : checkTreeNode 11 72 7 [2,0,0,1,0,4,0,5,3,0] [6] [] t15772 = true := by
  decide +kernel
def t15771 : CertTree := (.conflictDup 5 7 8 10)
theorem t15771_ok : checkTreeNode 11 72 7 [2,0,0,1,0,4,5,0,3,6] [] [] t15771 = true := by
  decide +kernel
def t15770 : CertTree := (.conflictDup 5 7 7 9)
theorem t15770_ok : checkTreeNode 11 72 7 [2,0,0,1,0,4,5,6,3,0] [] [] t15770 = true := by
  decide +kernel
def t15769 : CertTree := (.dual 30 [(1,p 0xa94a49529071483084146962882),(2,p 0x54a524a9483884185922082),(2,p 0xa94a48a42038e1882),(1,p 0x1529490a1082),(9,p 0x5294)] [])
theorem t15769_ok : checkTreeNode 11 72 7 [2,0,0,1,6,4,5,0,3,0] [] [] t15769 = true := by
  decide +kernel
def t15768 : CertTree := (.dual 10000 [(385,p 0x1529492a520e25061e39481ca3162882),(1153,p 0x1529492a4a0e21061a314814a3122082),(5000,p 0x5294)] [])
theorem t15768_ok : checkTreeNode 11 72 7 [2,0,6,1,0,4,5,0,3,0] [] [] t15768 = true := by
  decide +kernel
def t15767 : CertTree := (.dual 9998 [(667,p 0x1529492a520e25061e394834418820c2),(666,p 0x1529492a4a0e25061e39482c418820c2)] [])
theorem t15767_ok : checkTreeNode 11 72 7 [2,6,0,1,0,4,5,0,3,0] [] [] t15767 = true := by
  decide +kernel
def t15766 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c4472906962882),(2,p 0x2a529254a41c420c3c62905922082),(2,p 0x54a524521034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t15766_ok : checkTreeNode 11 72 7 [2,0,0,1,0,4,5,0,3,0] [6] [] t15766 = true := by
  decide +kernel
def t15765 : CertTree := (.advance 0 2 t35207)
theorem t15765_ok : checkTreeNode 11 72 7 [2,5,0,1,0,4,0,0,3,6] [] [] t15765 = true := by
  dsimp only [t15765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35207_ok]
  decide +kernel
def t15764 : CertTree := (.advance 0 2 t35206)
theorem t15764_ok : checkTreeNode 11 72 7 [2,5,0,1,0,4,0,6,3,0] [] [] t15764 = true := by
  dsimp only [t15764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35206_ok]
  decide +kernel
def t15763 : CertTree := (.dual 10003 [(1429,p 0x1529492a4a0e25061e39482c418820c2),(5714,p 0x5294)] [])
theorem t15763_ok : checkTreeNode 11 72 7 [2,5,0,1,0,4,6,0,3,0] [] [] t15763 = true := by
  decide +kernel
def t15762 : CertTree := (.conflictDup 0 2 3 5)
theorem t15762_ok : checkTreeNode 11 72 7 [2,5,0,1,6,4,0,0,3,0] [] [] t15762 = true := by
  decide +kernel
def t15761 : CertTree := (.conflictDup 0 2 2 4)
theorem t15761_ok : checkTreeNode 11 72 7 [2,5,6,1,0,4,0,0,3,0] [] [] t15761 = true := by
  decide +kernel
def t15760 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t15760_ok : checkTreeNode 11 72 7 [2,5,0,1,0,4,0,0,3,0] [6] [] t15760 = true := by
  decide +kernel
def t15759 : CertTree := (.branch false t35200 [(1,t35201),(2,t35202),(5,t35203),(6,t35204),(7,t35205)])
theorem t15759_ok : checkTreeNode 11 72 7 [2,0,0,1,4,0,0,0,3,6] [] [] t15759 = true := by
  dsimp only [t15759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35200_ok,t35201_ok,t35202_ok,t35203_ok,t35204_ok,t35205_ok]
  decide +kernel
def t15758 : CertTree := (.dual 10004 [(455,p 0x2a529229482a88e62873106962882),(1818,p 0x2a529229482668c628631058a1082),(909,p 0xa94a48f18c60a1082),(454,p 0x1529490a1082)] [])
theorem t15758_ok : checkTreeNode 11 72 7 [2,0,0,1,4,0,0,6,3,0] [] [] t15758 = true := by
  decide +kernel
def t15757 : CertTree := (.dual 9998 [(357,p 0x2a529254a41ca9262893106962882),(714,p 0x2a529254a41c88e62873105962882),(358,p 0x2a529221080a1082),(714,p 0xa5281084)] [])
theorem t15757_ok : checkTreeNode 11 72 7 [2,0,0,1,4,0,6,0,3,0] [] [] t15757 = true := by
  decide +kernel
def t15756 : CertTree := (.dual 9998 [(833,p 0x2a529255528e61072873906962882),(834,p 0x2a52924c739c48a1082),(833,p 0x1529490a1082)] [])
theorem t15756_ok : checkTreeNode 11 72 7 [2,0,0,1,4,6,0,0,3,0] [] [] t15756 = true := by
  decide +kernel
def t15755 : CertTree := (.dual 10000 [(385,p 0x2a52925554c731439881cc3162882),(1153,p 0x1529492a9a2318a18c4122082),(385,p 0x294a1e318c),(4615,p 0x5294)] [])
theorem t15755_ok : checkTreeNode 11 72 7 [2,0,6,1,4,0,0,0,3,0] [] [] t15755 = true := by
  decide +kernel
def t15754 : CertTree := (.branch false t35194 [(2,t35195),(5,t35196),(6,t35197),(7,t35198),(9,t35199)])
theorem t15754_ok : checkTreeNode 11 72 7 [2,6,0,1,4,0,0,0,3,0] [] [] t15754 = true := by
  dsimp only [t15754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35194_ok,t35195_ok,t35196_ok,t35197_ok,t35198_ok,t35199_ok]
  decide +kernel
def t15753 : CertTree := (.dual 30 [(1,p 0x54a524aaaa9062873106962882),(2,p 0x54a524aaa88e62863105922082),(2,p 0x2a529254f3c631438e1882),(1,p 0xa94a48f18c60a1082),(9,p 0x5294)] [])
theorem t15753_ok : checkTreeNode 11 72 7 [2,0,0,1,4,0,0,0,3,0] [6] [] t15753 = true := by
  decide +kernel
def t5425 : CertTree := (.branch false t15778 [(1,t15779),(2,t15780),(4,t15781),(6,t15782),(7,t15783)])
theorem t5425_ok : checkTreeNode 11 72 6 [2,0,0,1,0,4,0,0,3,5] [] [] t5425 = true := by
  dsimp only [t5425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15778_ok,t15779_ok,t15780_ok,t15781_ok,t15782_ok,t15783_ok]
  decide +kernel
def t5424 : CertTree := (.branch false t15772 [(1,t15773),(2,t15774),(4,t15775),(6,t15776),(9,t15777)])
theorem t5424_ok : checkTreeNode 11 72 6 [2,0,0,1,0,4,0,5,3,0] [] [] t5424 = true := by
  dsimp only [t5424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15772_ok,t15773_ok,t15774_ok,t15775_ok,t15776_ok,t15777_ok]
  decide +kernel
def t5423 : CertTree := (.branch false t15766 [(1,t15767),(2,t15768),(4,t15769),(7,t15770),(9,t15771)])
theorem t5423_ok : checkTreeNode 11 72 6 [2,0,0,1,0,4,5,0,3,0] [] [] t5423 = true := by
  dsimp only [t5423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15766_ok,t15767_ok,t15768_ok,t15769_ok,t15770_ok,t15771_ok]
  decide +kernel
def t5422 : CertTree := (.dual 16 [(1,p 0x2a529255528e612728839079a3082),(1,p 0x2a52924c739c48a1082),(1,p 0x2a52924c739c38a1082),(1,p 0x1529490a1082)] [])
theorem t5422_ok : checkTreeNode 11 72 6 [2,0,0,1,5,4,0,0,3,0] [] [] t5422 = true := by
  decide +kernel
def t5421 : CertTree := (.dual 10000 [(1207,p 0x2a529255324e61e314818a3122082),(172,p 0x2a529255320e61a314818a3122082),(173,p 0x1529492678e730d14a4122082),(172,p 0x2a529244f1ce60e1882)] [])
theorem t5421_ok : checkTreeNode 11 72 6 [2,0,5,1,0,4,0,0,3,0] [] [] t5421 = true := by
  decide +kernel
def t5420 : CertTree := (.branch false t15760 [(2,t15761),(4,t15762),(6,t15763),(7,t15764),(9,t15765)])
theorem t5420_ok : checkTreeNode 11 72 6 [2,5,0,1,0,4,0,0,3,0] [] [] t5420 = true := by
  dsimp only [t5420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15760_ok,t15761_ok,t15762_ok,t15763_ok,t15764_ok,t15765_ok]
  decide +kernel
def t5419 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc4472906962882),(2,p 0x54a524aaa41cc3c62905922082),(2,p 0x54a524a9e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t5419_ok : checkTreeNode 11 72 6 [2,0,0,1,0,4,0,0,3,0] [5] [] t5419 = true := by
  decide +kernel
def t5418 : CertTree := (.branch false t15753 [(1,t15754),(2,t15755),(5,t15756),(6,t15757),(7,t15758),(9,t15759)])
theorem t5418_ok : checkTreeNode 11 72 6 [2,0,0,1,4,0,0,0,3,0] [] [] t5418 = true := by
  dsimp only [t5418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15753_ok,t15754_ok,t15755_ok,t15756_ok,t15757_ok,t15758_ok,t15759_ok]
  decide +kernel
def t1446 : CertTree := (.branch false t5419 [(1,t5420),(2,t5421),(4,t5422),(6,t5423),(7,t5424),(9,t5425)])
theorem t1446_ok : checkTreeNode 11 72 5 [2,0,0,1,0,4,0,0,3,0] [] [] t1446 = true := by
  dsimp only [t1446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5419_ok,t5420_ok,t5421_ok,t5422_ok,t5423_ok,t5424_ok,t5425_ok]
  decide +kernel
def t1445 : CertTree := (.advance 3 5 t5418)
theorem t1445_ok : checkTreeNode 11 72 5 [2,0,0,1,4,0,0,0,3,0] [] [] t1445 = true := by
  dsimp only [t1445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5418_ok]
  decide +kernel
end Pure11L72
