import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230329 : CertTree := (.conflictDup 2 4 4 8)
theorem t230329_ok : checkTreeNode 11 72 19 [1,2,18,10,6,9,5,8,4,7] [] [] t230329 = true := by
  decide +kernel
def t230328 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230328_ok : checkTreeNode 11 72 19 [1,2,0,10,6,9,5,8,4,7] [18] [] t230328 = true := by
  decide +kernel
def t229839 : CertTree := (.branch false t230328 [(2,t230329)])
theorem t229839_ok : checkTreeNode 11 72 18 [1,2,0,10,6,9,5,8,4,7] [] [] t229839 = true := by
  dsimp only [t229839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230328_ok,t230329_ok]
  decide +kernel
def t228475 : CertTree := (.advance 6 9 t229839)
theorem t228475_ok : checkTreeNode 11 72 17 [1,2,0,10,6,9,5,8,4,7] [] [] t228475 = true := by
  dsimp only [t228475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229839_ok]
  decide +kernel
def t228474 : CertTree := (.conflictDup 0 3 6 8)
theorem t228474_ok : checkTreeNode 11 72 17 [1,2,16,9,5,8,12,7,4,6] [15] [] t228474 = true := by
  decide +kernel
def t228473 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228473_ok : checkTreeNode 11 72 17 [1,2,0,9,5,8,12,7,4,6] [16,15] [] t228473 = true := by
  decide +kernel
def t228472 : CertTree := (.conflictDup 2 5 6 10)
theorem t228472_ok : checkTreeNode 11 72 17 [1,2,16,8,5,9,12,7,4,6] [15] [] t228472 = true := by
  decide +kernel
def t228471 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228471_ok : checkTreeNode 11 72 17 [1,2,0,8,5,9,12,7,4,6] [16,15] [] t228471 = true := by
  decide +kernel
def t225849 : CertTree := (.advance 3 5 t228475)
theorem t225849_ok : checkTreeNode 11 72 16 [1,2,0,10,6,9,5,8,4,7] [] [] t225849 = true := by
  dsimp only [t225849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228475_ok]
  decide +kernel
def t225848 : CertTree := (.conflictDup 1 3 7 10)
theorem t225848_ok : checkTreeNode 11 72 16 [1,2,15,9,5,8,12,7,4,6] [] [] t225848 = true := by
  decide +kernel
def t225847 : CertTree := (.branch false t228473 [(2,t228474)])
theorem t225847_ok : checkTreeNode 11 72 16 [1,2,0,9,5,8,12,7,4,6] [15] [] t225847 = true := by
  dsimp only [t225847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228473_ok,t228474_ok]
  decide +kernel
def t225846 : CertTree := (.conflictDup 1 3 7 10)
theorem t225846_ok : checkTreeNode 11 72 16 [1,2,15,8,5,9,12,7,4,6] [] [] t225846 = true := by
  decide +kernel
def t225845 : CertTree := (.branch false t228471 [(2,t228472)])
theorem t225845_ok : checkTreeNode 11 72 16 [1,2,0,8,5,9,12,7,4,6] [15] [] t225845 = true := by
  dsimp only [t225845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228471_ok,t228472_ok]
  decide +kernel
def t220400 : CertTree := (.advance 4 6 t225849)
theorem t220400_ok : checkTreeNode 11 72 15 [1,2,0,10,6,9,5,8,4,7] [] [] t220400 = true := by
  dsimp only [t220400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225849_ok]
  decide +kernel
def t220399 : CertTree := (.conflictDup 1 4 7 10)
theorem t220399_ok : checkTreeNode 11 72 15 [1,2,7,14,6,13,5,11,4,8] [] [] t220399 = true := by
  decide +kernel
def t220398 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t220398_ok : checkTreeNode 11 72 15 [1,2,7,0,6,13,5,11,4,8] [14] [] t220398 = true := by
  decide +kernel
def t220392 : CertTree := (.branch false t225847 [(2,t225848)])
theorem t220392_ok : checkTreeNode 11 72 15 [1,2,0,9,5,8,12,7,4,6] [] [] t220392 = true := by
  dsimp only [t220392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225847_ok,t225848_ok]
  decide +kernel
def t220391 : CertTree := (.branch false t225845 [(2,t225846)])
theorem t220391_ok : checkTreeNode 11 72 15 [1,2,0,8,5,9,12,7,4,6] [] [] t220391 = true := by
  dsimp only [t220391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225845_ok,t225846_ok]
  decide +kernel
def t220390 : CertTree := (.conflictDup 1 4 6 10)
theorem t220390_ok : checkTreeNode 11 72 15 [1,2,14,11,5,7,8,9,4,6] [] [] t220390 = true := by
  decide +kernel
def t220389 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220389_ok : checkTreeNode 11 72 15 [1,2,0,11,5,7,8,9,4,6] [14] [] t220389 = true := by
  decide +kernel
def t207839 : CertTree := (.advance 5 7 t220400)
theorem t207839_ok : checkTreeNode 11 72 14 [1,2,0,10,6,9,5,8,4,7] [] [] t207839 = true := by
  dsimp only [t207839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220400_ok]
  decide +kernel
def t207838 : CertTree := (.branch false t220398 [(3,t220399)])
theorem t207838_ok : checkTreeNode 11 72 14 [1,2,7,0,6,13,5,11,4,8] [] [] t207838 = true := by
  dsimp only [t207838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220398_ok,t220399_ok]
  decide +kernel
def t207837 : CertTree := (.conflictDup 0 4 7 10)
theorem t207837_ok : checkTreeNode 11 72 14 [1,2,7,13,6,0,5,11,4,8] [] [] t207837 = true := by
  decide +kernel
def t207836 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t207836_ok : checkTreeNode 11 72 14 [1,2,7,0,6,0,5,11,4,8] [13] [] t207836 = true := by
  decide +kernel
def t207835 : CertTree := (.conflictDup 4 6 7 9)
theorem t207835_ok : checkTreeNode 11 72 14 [1,2,7,0,6,11,5,13,4,8] [] [] t207835 = true := by
  decide +kernel
def t207834 : CertTree := (.conflictDup 1 4 4 7)
theorem t207834_ok : checkTreeNode 11 72 14 [1,2,7,13,6,11,5,0,4,8] [] [] t207834 = true := by
  decide +kernel
def t207833 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t207833_ok : checkTreeNode 11 72 14 [1,2,7,0,6,11,5,0,4,8] [13] [] t207833 = true := by
  decide +kernel
def t207830 : CertTree := (.advance 3 5 t220392)
theorem t207830_ok : checkTreeNode 11 72 14 [1,2,0,9,5,8,12,7,4,6] [] [] t207830 = true := by
  dsimp only [t207830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220392_ok]
  decide +kernel
def t207829 : CertTree := (.advance 4 6 t220391)
theorem t207829_ok : checkTreeNode 11 72 14 [1,2,0,8,5,9,12,7,4,6] [] [] t207829 = true := by
  dsimp only [t207829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220391_ok]
  decide +kernel
def t207828 : CertTree := (.branch false t220389 [(2,t220390)])
theorem t207828_ok : checkTreeNode 11 72 14 [1,2,0,11,5,7,8,9,4,6] [] [] t207828 = true := by
  dsimp only [t207828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220389_ok,t220390_ok]
  decide +kernel
def t183796 : CertTree := (.advance 6 8 t207839)
theorem t183796_ok : checkTreeNode 11 72 13 [1,2,0,10,6,9,5,8,4,7] [] [] t183796 = true := by
  dsimp only [t183796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207839_ok]
  decide +kernel
def t183795 : CertTree := (.branch false t207836 [(3,t207837),(5,t207838)])
theorem t183795_ok : checkTreeNode 11 72 13 [1,2,7,0,6,0,5,11,4,8] [] [] t183795 = true := by
  dsimp only [t183795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207836_ok,t207837_ok,t207838_ok]
  decide +kernel
def t183794 : CertTree := (.branch false t207833 [(3,t207834),(7,t207835)])
theorem t183794_ok : checkTreeNode 11 72 13 [1,2,7,0,6,11,5,0,4,8] [] [] t183794 = true := by
  dsimp only [t183794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207833_ok,t207834_ok,t207835_ok]
  decide +kernel
def t183776 : CertTree := (.conflictDup 4 6 7 10)
theorem t183776_ok : checkTreeNode 11 72 13 [1,2,0,9,5,12,8,7,4,6] [] [] t183776 = true := by
  decide +kernel
def t183775 : CertTree := (.conflictDup 0 3 6 8)
theorem t183775_ok : checkTreeNode 11 72 13 [1,2,12,9,5,0,8,7,4,6] [] [] t183775 = true := by
  decide +kernel
def t183774 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183774_ok : checkTreeNode 11 72 13 [1,2,0,9,5,0,8,7,4,6] [12] [] t183774 = true := by
  decide +kernel
def t183773 : CertTree := (.advance 4 6 t207830)
theorem t183773_ok : checkTreeNode 11 72 13 [1,2,0,9,5,8,12,7,4,6] [] [] t183773 = true := by
  dsimp only [t183773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207830_ok]
  decide +kernel
def t183772 : CertTree := (.conflictDup 1 3 3 5)
theorem t183772_ok : checkTreeNode 11 72 13 [1,2,12,9,5,8,0,7,4,6] [] [] t183772 = true := by
  decide +kernel
def t183771 : CertTree := (.dual 5 [(1,p 0x2239cc24418818c2),(2,p 0x39ce)] [])
theorem t183771_ok : checkTreeNode 11 72 13 [1,2,0,9,5,8,0,7,4,6] [12] [] t183771 = true := by
  decide +kernel
def t183770 : CertTree := (.conflictDup 4 6 7 10)
theorem t183770_ok : checkTreeNode 11 72 13 [1,2,0,8,5,12,9,7,4,6] [] [] t183770 = true := by
  decide +kernel
def t183769 : CertTree := (.conflictDup 2 4 6 9)
theorem t183769_ok : checkTreeNode 11 72 13 [1,2,12,8,5,0,9,7,4,6] [] [] t183769 = true := by
  decide +kernel
def t183768 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183768_ok : checkTreeNode 11 72 13 [1,2,0,8,5,0,9,7,4,6] [12] [] t183768 = true := by
  decide +kernel
def t183767 : CertTree := (.advance 3 5 t207829)
theorem t183767_ok : checkTreeNode 11 72 13 [1,2,0,8,5,9,12,7,4,6] [] [] t183767 = true := by
  dsimp only [t183767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207829_ok]
  decide +kernel
def t183766 : CertTree := (.conflictDup 1 3 4 6)
theorem t183766_ok : checkTreeNode 11 72 13 [1,2,12,8,5,9,0,7,4,6] [] [] t183766 = true := by
  decide +kernel
def t183765 : CertTree := (.dual 5 [(1,p 0x2239cc24418818c2),(2,p 0x39ce)] [])
theorem t183765_ok : checkTreeNode 11 72 13 [1,2,0,8,5,9,0,7,4,6] [12] [] t183765 = true := by
  decide +kernel
def t183764 : CertTree := (.advance 7 9 t207828)
theorem t183764_ok : checkTreeNode 11 72 13 [1,2,0,11,5,7,8,9,4,6] [] [] t183764 = true := by
  dsimp only [t183764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207828_ok]
  decide +kernel
def t151596 : CertTree := (.advance 7 9 t183796)
theorem t151596_ok : checkTreeNode 11 72 12 [1,2,0,10,6,9,5,8,4,7] [] [] t151596 = true := by
  dsimp only [t151596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183796_ok]
  decide +kernel
def t151595 : CertTree := (.advance 8 10 t183795)
theorem t151595_ok : checkTreeNode 11 72 12 [1,2,7,0,6,0,5,11,4,8] [] [] t151595 = true := by
  dsimp only [t151595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183795_ok]
  decide +kernel
def t151594 : CertTree := (.advance 8 10 t183794)
theorem t151594_ok : checkTreeNode 11 72 12 [1,2,7,0,6,11,5,0,4,8] [] [] t151594 = true := by
  dsimp only [t151594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183794_ok]
  decide +kernel
def t151593 : CertTree := (.dual 5 [(1,p 0x1525071e398a),(1,p 0x318c)] [])
theorem t151593_ok : checkTreeNode 11 72 12 [1,2,7,11,6,0,5,0,4,8] [] [] t151593 = true := by
  decide +kernel
def t151592 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t151592_ok : checkTreeNode 11 72 12 [1,2,7,0,6,0,5,0,4,8] [11] [] t151592 = true := by
  decide +kernel
def t151546 : CertTree := (.branch false t183774 [(2,t183775),(5,t183776)])
theorem t151546_ok : checkTreeNode 11 72 12 [1,2,0,9,5,0,8,7,4,6] [] [] t151546 = true := by
  dsimp only [t151546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183774_ok,t183775_ok,t183776_ok]
  decide +kernel
def t151545 : CertTree := (.branch false t183771 [(2,t183772),(6,t183773)])
theorem t151545_ok : checkTreeNode 11 72 12 [1,2,0,9,5,8,0,7,4,6] [] [] t151545 = true := by
  dsimp only [t151545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183771_ok,t183772_ok,t183773_ok]
  decide +kernel
def t151544 : CertTree := (.branch false t183768 [(2,t183769),(5,t183770)])
theorem t151544_ok : checkTreeNode 11 72 12 [1,2,0,8,5,0,9,7,4,6] [] [] t151544 = true := by
  dsimp only [t151544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183768_ok,t183769_ok,t183770_ok]
  decide +kernel
def t151543 : CertTree := (.branch false t183765 [(2,t183766),(6,t183767)])
theorem t151543_ok : checkTreeNode 11 72 12 [1,2,0,8,5,9,0,7,4,6] [] [] t151543 = true := by
  dsimp only [t151543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183765_ok,t183766_ok,t183767_ok]
  decide +kernel
def t151542 : CertTree := (.conflictDup 3 6 6 10)
theorem t151542_ok : checkTreeNode 11 72 12 [1,2,0,11,5,9,7,8,4,6] [] [] t151542 = true := by
  decide +kernel
def t151541 : CertTree := (.conflictDup 0 3 4 6)
theorem t151541_ok : checkTreeNode 11 72 12 [1,2,11,0,5,9,7,8,4,6] [] [] t151541 = true := by
  decide +kernel
def t151540 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t151540_ok : checkTreeNode 11 72 12 [1,2,0,0,5,9,7,8,4,6] [11] [] t151540 = true := by
  decide +kernel
def t151539 : CertTree := (.conflictDup 5 7 7 10)
theorem t151539_ok : checkTreeNode 11 72 12 [1,2,0,9,5,11,7,8,4,6] [] [] t151539 = true := by
  decide +kernel
def t151538 : CertTree := (.conflictDup 2 5 6 10)
theorem t151538_ok : checkTreeNode 11 72 12 [1,2,11,9,5,0,7,8,4,6] [] [] t151538 = true := by
  decide +kernel
def t151537 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t151537_ok : checkTreeNode 11 72 12 [1,2,0,9,5,0,7,8,4,6] [11] [] t151537 = true := by
  decide +kernel
def t151536 : CertTree := (.conflictDup 5 7 7 9)
theorem t151536_ok : checkTreeNode 11 72 12 [1,2,0,9,5,8,7,11,4,6] [] [] t151536 = true := by
  decide +kernel
def t151535 : CertTree := (.conflictDup 2 4 4 7)
theorem t151535_ok : checkTreeNode 11 72 12 [1,2,11,9,5,8,7,0,4,6] [] [] t151535 = true := by
  decide +kernel
def t151534 : CertTree := (.dual 9 [(1,p 0xa948389418420a2c518828c2)] [])
theorem t151534_ok : checkTreeNode 11 72 12 [1,2,0,9,5,8,7,0,4,6] [11] [] t151534 = true := by
  decide +kernel
def t151533 : CertTree := (.conflictDup 4 7 7 10)
theorem t151533_ok : checkTreeNode 11 72 12 [1,2,0,8,5,9,7,11,4,6] [] [] t151533 = true := by
  decide +kernel
def t151532 : CertTree := (.conflictDup 1 4 4 7)
theorem t151532_ok : checkTreeNode 11 72 12 [1,2,11,8,5,9,7,0,4,6] [] [] t151532 = true := by
  decide +kernel
def t151531 : CertTree := (.dual 9998 [(667,p 0x54a41c4a0c2c518820c2),(666,p 0x54a41c420c2c418820c2)] [])
theorem t151531_ok : checkTreeNode 11 72 12 [1,2,0,8,5,9,7,0,4,6] [11] [] t151531 = true := by
  decide +kernel
def t151530 : CertTree := (.advance 4 6 t183764)
theorem t151530_ok : checkTreeNode 11 72 12 [1,2,0,11,5,7,8,9,4,6] [] [] t151530 = true := by
  dsimp only [t151530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183764_ok]
  decide +kernel
def t151529 : CertTree := (.conflictDup 1 3 7 9)
theorem t151529_ok : checkTreeNode 11 72 12 [1,2,11,0,5,7,8,9,4,6] [] [] t151529 = true := by
  decide +kernel
def t151528 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t151528_ok : checkTreeNode 11 72 12 [1,2,0,0,5,7,8,9,4,6] [11] [] t151528 = true := by
  decide +kernel
def t151527 : CertTree := (.conflictDup 3 6 7 10)
theorem t151527_ok : checkTreeNode 11 72 12 [1,2,0,9,5,7,8,11,4,6] [] [] t151527 = true := by
  decide +kernel
def t151526 : CertTree := (.conflictDup 2 4 4 7)
theorem t151526_ok : checkTreeNode 11 72 12 [1,2,11,9,5,7,8,0,4,6] [] [] t151526 = true := by
  decide +kernel
def t151525 : CertTree := (.dual 9997 [(833,p 0xa94838a4184a0a34618830c2),(834,p 0x4210)] [])
theorem t151525_ok : checkTreeNode 11 72 12 [1,2,0,9,5,7,8,0,4,6] [11] [] t151525 = true := by
  decide +kernel
def t151524 : CertTree := (.conflictDup 4 7 7 10)
theorem t151524_ok : checkTreeNode 11 72 12 [1,2,0,8,5,7,9,11,4,6] [] [] t151524 = true := by
  decide +kernel
def t151523 : CertTree := (.conflictDup 1 4 4 7)
theorem t151523_ok : checkTreeNode 11 72 12 [1,2,11,8,5,7,9,0,4,6] [] [] t151523 = true := by
  decide +kernel
def t151522 : CertTree := (.dual 9997 [(833,p 0xa94838a4184a0a34618830c2),(834,p 0x4210)] [])
theorem t151522_ok : checkTreeNode 11 72 12 [1,2,0,8,5,7,9,0,4,6] [11] [] t151522 = true := by
  decide +kernel
def t151521 : CertTree := (.conflictDup 5 7 7 10)
theorem t151521_ok : checkTreeNode 11 72 12 [1,2,0,7,5,11,8,9,4,6] [] [] t151521 = true := by
  decide +kernel
def t151520 : CertTree := (.conflictDup 1 3 7 9)
theorem t151520_ok : checkTreeNode 11 72 12 [1,2,11,7,5,0,8,9,4,6] [] [] t151520 = true := by
  decide +kernel
def t151519 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t151519_ok : checkTreeNode 11 72 12 [1,2,0,7,5,0,8,9,4,6] [11] [] t151519 = true := by
  decide +kernel
def t151518 : CertTree := (.conflictDup 3 6 7 10)
theorem t151518_ok : checkTreeNode 11 72 12 [1,2,0,7,5,9,8,11,4,6] [] [] t151518 = true := by
  decide +kernel
def t151517 : CertTree := (.conflictDup 0 3 4 6)
theorem t151517_ok : checkTreeNode 11 72 12 [1,2,11,7,5,9,8,0,4,6] [] [] t151517 = true := by
  decide +kernel
def t151516 : CertTree := (.dual 9998 [(667,p 0x54a41c4a0c2c518820c2),(666,p 0x54a41c420c2c418820c2)] [])
theorem t151516_ok : checkTreeNode 11 72 12 [1,2,0,7,5,9,8,0,4,6] [11] [] t151516 = true := by
  decide +kernel
def t151515 : CertTree := (.conflictDup 3 6 6 8)
theorem t151515_ok : checkTreeNode 11 72 12 [1,2,0,7,5,8,9,11,4,6] [] [] t151515 = true := by
  decide +kernel
def t151514 : CertTree := (.conflictDup 1 3 4 6)
theorem t151514_ok : checkTreeNode 11 72 12 [1,2,11,7,5,8,9,0,4,6] [] [] t151514 = true := by
  decide +kernel
def t151513 : CertTree := (.dual 8 [(1,p 0x2a520e2c518820c2),(2,p 0x4210)] [])
theorem t151513_ok : checkTreeNode 11 72 12 [1,2,0,7,5,8,9,0,4,6] [11] [] t151513 = true := by
  decide +kernel
def t113318 : CertTree := (.conflictDup 3 6 7 10)
theorem t113318_ok : checkTreeNode 11 72 11 [1,2,0,9,7,6,5,10,4,8] [] [] t113318 = true := by
  decide +kernel
def t113317 : CertTree := (.conflictDup 1 3 8 10)
theorem t113317_ok : checkTreeNode 11 72 11 [1,2,10,9,7,6,5,0,4,8] [] [] t113317 = true := by
  decide +kernel
def t113316 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t113316_ok : checkTreeNode 11 72 11 [1,2,0,9,7,6,5,0,4,8] [10] [] t113316 = true := by
  decide +kernel
def t113315 : CertTree := (.conflictDup 3 6 7 10)
theorem t113315_ok : checkTreeNode 11 72 11 [1,2,0,7,9,6,5,10,4,8] [] [] t113315 = true := by
  decide +kernel
def t113314 : CertTree := (.conflictDup 1 3 8 10)
theorem t113314_ok : checkTreeNode 11 72 11 [1,2,10,7,9,6,5,0,4,8] [] [] t113314 = true := by
  decide +kernel
def t113313 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t113313_ok : checkTreeNode 11 72 11 [1,2,0,7,9,6,5,0,4,8] [10] [] t113313 = true := by
  decide +kernel
def t113312 : CertTree := (.conflictDup 4 6 7 9)
theorem t113312_ok : checkTreeNode 11 72 11 [1,2,0,7,8,6,5,10,4,9] [] [] t113312 = true := by
  decide +kernel
def t113311 : CertTree := (.conflictDup 0 3 8 10)
theorem t113311_ok : checkTreeNode 11 72 11 [1,2,10,7,8,6,5,0,4,9] [] [] t113311 = true := by
  decide +kernel
def t113310 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t113310_ok : checkTreeNode 11 72 11 [1,2,0,7,8,6,5,0,4,9] [10] [] t113310 = true := by
  decide +kernel
def t113309 : CertTree := (.advance 8 10 t151596)
theorem t113309_ok : checkTreeNode 11 72 11 [1,2,0,10,6,9,5,8,4,7] [] [] t113309 = true := by
  dsimp only [t113309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151596_ok]
  decide +kernel
def t113308 : CertTree := (.conflictDup 1 3 7 9)
theorem t113308_ok : checkTreeNode 11 72 11 [1,2,10,0,6,9,5,8,4,7] [] [] t113308 = true := by
  decide +kernel
def t113307 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t113307_ok : checkTreeNode 11 72 11 [1,2,0,0,6,9,5,8,4,7] [10] [] t113307 = true := by
  decide +kernel
def t113306 : CertTree := (.conflictDup 3 5 5 7)
theorem t113306_ok : checkTreeNode 11 72 11 [1,2,0,9,6,10,5,8,4,7] [] [] t113306 = true := by
  decide +kernel
def t113305 : CertTree := (.conflictDup 2 4 7 10)
theorem t113305_ok : checkTreeNode 11 72 11 [1,2,10,9,6,0,5,8,4,7] [] [] t113305 = true := by
  decide +kernel
def t113304 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t113304_ok : checkTreeNode 11 72 11 [1,2,0,9,6,0,5,8,4,7] [10] [] t113304 = true := by
  decide +kernel
def t113303 : CertTree := (.conflictDup 4 6 7 9)
theorem t113303_ok : checkTreeNode 11 72 11 [1,2,0,9,6,8,5,10,4,7] [] [] t113303 = true := by
  decide +kernel
def t113302 : CertTree := (.conflictDup 0 3 5 7)
theorem t113302_ok : checkTreeNode 11 72 11 [1,2,10,9,6,8,5,0,4,7] [] [] t113302 = true := by
  decide +kernel
def t113301 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t113301_ok : checkTreeNode 11 72 11 [1,2,0,9,6,8,5,0,4,7] [10] [] t113301 = true := by
  decide +kernel
def t113300 : CertTree := (.conflictDup 4 6 6 9)
theorem t113300_ok : checkTreeNode 11 72 11 [1,2,0,8,6,10,5,7,4,9] [] [] t113300 = true := by
  decide +kernel
def t113299 : CertTree := (.conflictDup 0 3 8 10)
theorem t113299_ok : checkTreeNode 11 72 11 [1,2,10,8,6,0,5,7,4,9] [] [] t113299 = true := by
  decide +kernel
def t113298 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t113298_ok : checkTreeNode 11 72 11 [1,2,0,8,6,0,5,7,4,9] [10] [] t113298 = true := by
  decide +kernel
def t113297 : CertTree := (.conflictDup 3 6 7 10)
theorem t113297_ok : checkTreeNode 11 72 11 [1,2,0,7,6,9,5,10,4,8] [] [] t113297 = true := by
  decide +kernel
def t113296 : CertTree := (.conflictDup 1 3 8 10)
theorem t113296_ok : checkTreeNode 11 72 11 [1,2,10,7,6,9,5,0,4,8] [] [] t113296 = true := by
  decide +kernel
def t113295 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t113295_ok : checkTreeNode 11 72 11 [1,2,0,7,6,9,5,0,4,8] [10] [] t113295 = true := by
  decide +kernel
def t113294 : CertTree := (.branch false t151592 [(3,t151593),(5,t151594),(7,t151595)])
theorem t113294_ok : checkTreeNode 11 72 11 [1,2,7,0,6,0,5,0,4,8] [] [] t113294 = true := by
  dsimp only [t113294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151592_ok,t151593_ok,t151594_ok,t151595_ok]
  decide +kernel
def t113293 : CertTree := (.conflictDup 4 6 7 10)
theorem t113293_ok : checkTreeNode 11 72 11 [1,2,0,6,10,9,5,8,4,7] [] [] t113293 = true := by
  decide +kernel
def t113292 : CertTree := (.conflictDup 0 4 7 10)
theorem t113292_ok : checkTreeNode 11 72 11 [1,2,10,6,0,9,5,8,4,7] [] [] t113292 = true := by
  decide +kernel
def t113291 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t113291_ok : checkTreeNode 11 72 11 [1,2,0,6,0,9,5,8,4,7] [10] [] t113291 = true := by
  decide +kernel
def t113290 : CertTree := (.conflictDup 4 6 7 10)
theorem t113290_ok : checkTreeNode 11 72 11 [1,2,0,6,9,10,5,8,4,7] [] [] t113290 = true := by
  decide +kernel
def t113289 : CertTree := (.conflictDup 0 4 7 10)
theorem t113289_ok : checkTreeNode 11 72 11 [1,2,10,6,9,0,5,8,4,7] [] [] t113289 = true := by
  decide +kernel
def t113288 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t113288_ok : checkTreeNode 11 72 11 [1,2,0,6,9,0,5,8,4,7] [10] [] t113288 = true := by
  decide +kernel
def t113287 : CertTree := (.conflictDup 3 5 6 8)
theorem t113287_ok : checkTreeNode 11 72 11 [1,2,0,6,9,8,5,10,4,7] [] [] t113287 = true := by
  decide +kernel
def t113286 : CertTree := (.conflictDup 0 3 5 7)
theorem t113286_ok : checkTreeNode 11 72 11 [1,2,10,6,9,8,5,0,4,7] [] [] t113286 = true := by
  decide +kernel
def t113285 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t113285_ok : checkTreeNode 11 72 11 [1,2,0,6,9,8,5,0,4,7] [10] [] t113285 = true := by
  decide +kernel
def t113284 : CertTree := (.dual 10002 [(1667,p 0x24418820c2)] [])
theorem t113284_ok : checkTreeNode 11 72 11 [1,2,0,6,8,10,5,7,4,9] [] [] t113284 = true := by
  decide +kernel
def t113283 : CertTree := (.conflictDup 0 3 8 10)
theorem t113283_ok : checkTreeNode 11 72 11 [1,2,10,6,8,0,5,7,4,9] [] [] t113283 = true := by
  decide +kernel
def t113282 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t113282_ok : checkTreeNode 11 72 11 [1,2,0,6,8,0,5,7,4,9] [10] [] t113282 = true := by
  decide +kernel
def t113281 : CertTree := (.conflictDup 3 5 7 9)
theorem t113281_ok : checkTreeNode 11 72 11 [1,2,0,6,8,7,5,10,4,9] [] [] t113281 = true := by
  decide +kernel
def t113280 : CertTree := (.conflictDup 0 3 8 10)
theorem t113280_ok : checkTreeNode 11 72 11 [1,2,10,6,8,7,5,0,4,9] [] [] t113280 = true := by
  decide +kernel
def t113279 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t113279_ok : checkTreeNode 11 72 11 [1,2,0,6,8,7,5,0,4,9] [10] [] t113279 = true := by
  decide +kernel
def t113278 : CertTree := (.conflictDup 3 6 7 10)
theorem t113278_ok : checkTreeNode 11 72 11 [1,2,0,6,7,9,5,10,4,8] [] [] t113278 = true := by
  decide +kernel
def t113277 : CertTree := (.conflictDup 1 3 8 10)
theorem t113277_ok : checkTreeNode 11 72 11 [1,2,10,6,7,9,5,0,4,8] [] [] t113277 = true := by
  decide +kernel
def t113276 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t113276_ok : checkTreeNode 11 72 11 [1,2,0,6,7,9,5,0,4,8] [10] [] t113276 = true := by
  decide +kernel
def t113226 : CertTree := (.advance 7 9 t151546)
theorem t113226_ok : checkTreeNode 11 72 11 [1,2,0,9,5,0,8,7,4,6] [] [] t113226 = true := by
  dsimp only [t113226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151546_ok]
  decide +kernel
def t113225 : CertTree := (.advance 7 9 t151545)
theorem t113225_ok : checkTreeNode 11 72 11 [1,2,0,9,5,8,0,7,4,6] [] [] t113225 = true := by
  dsimp only [t113225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151545_ok]
  decide +kernel
def t113224 : CertTree := (.advance 7 9 t151544)
theorem t113224_ok : checkTreeNode 11 72 11 [1,2,0,8,5,0,9,7,4,6] [] [] t113224 = true := by
  dsimp only [t113224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151544_ok]
  decide +kernel
def t113223 : CertTree := (.advance 7 9 t151543)
theorem t113223_ok : checkTreeNode 11 72 11 [1,2,0,8,5,9,0,7,4,6] [] [] t113223 = true := by
  dsimp only [t113223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151543_ok]
  decide +kernel
def t113222 : CertTree := (.branch false t151540 [(2,t151541),(3,t151542)])
theorem t113222_ok : checkTreeNode 11 72 11 [1,2,0,0,5,9,7,8,4,6] [] [] t113222 = true := by
  dsimp only [t113222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151540_ok,t151541_ok,t151542_ok]
  decide +kernel
def t113221 : CertTree := (.branch false t151537 [(2,t151538),(5,t151539)])
theorem t113221_ok : checkTreeNode 11 72 11 [1,2,0,9,5,0,7,8,4,6] [] [] t113221 = true := by
  dsimp only [t113221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151537_ok,t151538_ok,t151539_ok]
  decide +kernel
def t113220 : CertTree := (.branch false t151534 [(2,t151535),(7,t151536)])
theorem t113220_ok : checkTreeNode 11 72 11 [1,2,0,9,5,8,7,0,4,6] [] [] t113220 = true := by
  dsimp only [t113220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151534_ok,t151535_ok,t151536_ok]
  decide +kernel
def t113219 : CertTree := (.branch false t151531 [(2,t151532),(7,t151533)])
theorem t113219_ok : checkTreeNode 11 72 11 [1,2,0,8,5,9,7,0,4,6] [] [] t113219 = true := by
  dsimp only [t113219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151531_ok,t151532_ok,t151533_ok]
  decide +kernel
def t113218 : CertTree := (.branch false t151528 [(2,t151529),(3,t151530)])
theorem t113218_ok : checkTreeNode 11 72 11 [1,2,0,0,5,7,8,9,4,6] [] [] t113218 = true := by
  dsimp only [t113218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151528_ok,t151529_ok,t151530_ok]
  decide +kernel
def t113217 : CertTree := (.branch false t151525 [(2,t151526),(7,t151527)])
theorem t113217_ok : checkTreeNode 11 72 11 [1,2,0,9,5,7,8,0,4,6] [] [] t113217 = true := by
  dsimp only [t113217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151525_ok,t151526_ok,t151527_ok]
  decide +kernel
def t113216 : CertTree := (.branch false t151522 [(2,t151523),(7,t151524)])
theorem t113216_ok : checkTreeNode 11 72 11 [1,2,0,8,5,7,9,0,4,6] [] [] t113216 = true := by
  dsimp only [t113216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151522_ok,t151523_ok,t151524_ok]
  decide +kernel
def t113215 : CertTree := (.branch false t151519 [(2,t151520),(5,t151521)])
theorem t113215_ok : checkTreeNode 11 72 11 [1,2,0,7,5,0,8,9,4,6] [] [] t113215 = true := by
  dsimp only [t113215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151519_ok,t151520_ok,t151521_ok]
  decide +kernel
def t113214 : CertTree := (.branch false t151516 [(2,t151517),(7,t151518)])
theorem t113214_ok : checkTreeNode 11 72 11 [1,2,0,7,5,9,8,0,4,6] [] [] t113214 = true := by
  dsimp only [t113214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151516_ok,t151517_ok,t151518_ok]
  decide +kernel
def t113213 : CertTree := (.branch false t151513 [(2,t151514),(7,t151515)])
theorem t113213_ok : checkTreeNode 11 72 11 [1,2,0,7,5,8,9,0,4,6] [] [] t113213 = true := by
  dsimp only [t113213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151513_ok,t151514_ok,t151515_ok]
  decide +kernel
def t74476 : CertTree := (.conflictDup 4 6 7 9)
theorem t74476_ok : checkTreeNode 11 72 10 [1,2,0,0,7,6,5,9,4,8] [] [] t74476 = true := by
  decide +kernel
def t74475 : CertTree := (.branch false t113316 [(2,t113317),(7,t113318)])
theorem t74475_ok : checkTreeNode 11 72 10 [1,2,0,9,7,6,5,0,4,8] [] [] t74475 = true := by
  dsimp only [t74475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113316_ok,t113317_ok,t113318_ok]
  decide +kernel
def t74474 : CertTree := (.conflictDup 0 3 8 10)
theorem t74474_ok : checkTreeNode 11 72 10 [1,2,9,0,7,6,5,0,4,8] [] [] t74474 = true := by
  decide +kernel
def t74473 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t74473_ok : checkTreeNode 11 72 10 [1,2,0,0,7,6,5,0,4,8] [9] [] t74473 = true := by
  decide +kernel
def t74472 : CertTree := (.conflictDup 4 6 8 10)
theorem t74472_ok : checkTreeNode 11 72 10 [1,2,0,8,7,6,5,0,4,9] [] [] t74472 = true := by
  decide +kernel
def t74471 : CertTree := (.conflictDup 4 6 7 9)
theorem t74471_ok : checkTreeNode 11 72 10 [1,2,0,8,7,6,5,9,4,0] [] [] t74471 = true := by
  decide +kernel
def t74470 : CertTree := (.conflictDup 1 3 5 7)
theorem t74470_ok : checkTreeNode 11 72 10 [1,2,9,8,7,6,5,0,4,0] [] [] t74470 = true := by
  decide +kernel
def t74469 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t74469_ok : checkTreeNode 11 72 10 [1,2,0,8,7,6,5,0,4,0] [9] [] t74469 = true := by
  decide +kernel
def t74468 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t74468_ok : checkTreeNode 11 72 10 [1,2,0,7,0,6,5,9,4,8] [] [] t74468 = true := by
  decide +kernel
def t74467 : CertTree := (.branch false t113313 [(2,t113314),(7,t113315)])
theorem t74467_ok : checkTreeNode 11 72 10 [1,2,0,7,9,6,5,0,4,8] [] [] t74467 = true := by
  dsimp only [t74467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113313_ok,t113314_ok,t113315_ok]
  decide +kernel
def t74466 : CertTree := (.conflictDup 0 3 8 10)
theorem t74466_ok : checkTreeNode 11 72 10 [1,2,9,7,0,6,5,0,4,8] [] [] t74466 = true := by
  decide +kernel
def t74465 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t74465_ok : checkTreeNode 11 72 10 [1,2,0,7,0,6,5,0,4,8] [9] [] t74465 = true := by
  decide +kernel
def t74464 : CertTree := (.branch false t113310 [(2,t113311),(7,t113312)])
theorem t74464_ok : checkTreeNode 11 72 10 [1,2,0,7,8,6,5,0,4,9] [] [] t74464 = true := by
  dsimp only [t74464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113310_ok,t113311_ok,t113312_ok]
  decide +kernel
def t74463 : CertTree := (.conflictDup 4 6 6 8)
theorem t74463_ok : checkTreeNode 11 72 10 [1,2,0,7,8,6,5,9,4,0] [] [] t74463 = true := by
  decide +kernel
def t74462 : CertTree := (.conflictDup 1 3 5 7)
theorem t74462_ok : checkTreeNode 11 72 10 [1,2,9,7,8,6,5,0,4,0] [] [] t74462 = true := by
  decide +kernel
def t74461 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t74461_ok : checkTreeNode 11 72 10 [1,2,0,7,8,6,5,0,4,0] [9] [] t74461 = true := by
  decide +kernel
def t74460 : CertTree := (.branch false t113307 [(2,t113308),(3,t113309)])
theorem t74460_ok : checkTreeNode 11 72 10 [1,2,0,0,6,9,5,8,4,7] [] [] t74460 = true := by
  dsimp only [t74460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113307_ok,t113308_ok,t113309_ok]
  decide +kernel
def t74459 : CertTree := (.branch false t113304 [(2,t113305),(5,t113306)])
theorem t74459_ok : checkTreeNode 11 72 10 [1,2,0,9,6,0,5,8,4,7] [] [] t74459 = true := by
  dsimp only [t74459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113304_ok,t113305_ok,t113306_ok]
  decide +kernel
def t74458 : CertTree := (.conflictDup 1 3 8 10)
theorem t74458_ok : checkTreeNode 11 72 10 [1,2,9,0,6,0,5,8,4,7] [] [] t74458 = true := by
  decide +kernel
def t74457 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t74457_ok : checkTreeNode 11 72 10 [1,2,0,0,6,0,5,8,4,7] [9] [] t74457 = true := by
  decide +kernel
def t74456 : CertTree := (.conflictDup 5 7 7 9)
theorem t74456_ok : checkTreeNode 11 72 10 [1,2,0,0,6,8,5,9,4,7] [] [] t74456 = true := by
  decide +kernel
def t74455 : CertTree := (.branch false t113301 [(2,t113302),(7,t113303)])
theorem t74455_ok : checkTreeNode 11 72 10 [1,2,0,9,6,8,5,0,4,7] [] [] t74455 = true := by
  dsimp only [t74455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113301_ok,t113302_ok,t113303_ok]
  decide +kernel
def t74454 : CertTree := (.conflictDup 1 3 8 10)
theorem t74454_ok : checkTreeNode 11 72 10 [1,2,9,0,6,8,5,0,4,7] [] [] t74454 = true := by
  decide +kernel
def t74453 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t74453_ok : checkTreeNode 11 72 10 [1,2,0,0,6,8,5,0,4,7] [9] [] t74453 = true := by
  decide +kernel
def t74452 : CertTree := (.conflictDup 3 5 6 8)
theorem t74452_ok : checkTreeNode 11 72 10 [1,2,0,8,6,0,5,9,4,7] [] [] t74452 = true := by
  decide +kernel
def t74451 : CertTree := (.conflictDup 3 5 5 7)
theorem t74451_ok : checkTreeNode 11 72 10 [1,2,0,8,6,9,5,0,4,7] [] [] t74451 = true := by
  decide +kernel
def t74450 : CertTree := (.conflictDup 1 3 8 10)
theorem t74450_ok : checkTreeNode 11 72 10 [1,2,9,8,6,0,5,0,4,7] [] [] t74450 = true := by
  decide +kernel
def t74449 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t74449_ok : checkTreeNode 11 72 10 [1,2,0,8,6,0,5,0,4,7] [9] [] t74449 = true := by
  decide +kernel
def t74448 : CertTree := (.branch false t113298 [(2,t113299),(5,t113300)])
theorem t74448_ok : checkTreeNode 11 72 10 [1,2,0,8,6,0,5,7,4,9] [] [] t74448 = true := by
  dsimp only [t74448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113298_ok,t113299_ok,t113300_ok]
  decide +kernel
def t74447 : CertTree := (.conflictDup 3 5 5 7)
theorem t74447_ok : checkTreeNode 11 72 10 [1,2,0,8,6,9,5,7,4,0] [] [] t74447 = true := by
  decide +kernel
def t74446 : CertTree := (.conflictDup 1 3 7 9)
theorem t74446_ok : checkTreeNode 11 72 10 [1,2,9,8,6,0,5,7,4,0] [] [] t74446 = true := by
  decide +kernel
def t74445 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t74445_ok : checkTreeNode 11 72 10 [1,2,0,8,6,0,5,7,4,0] [9] [] t74445 = true := by
  decide +kernel
def t74444 : CertTree := (.conflictDup 4 6 8 10)
theorem t74444_ok : checkTreeNode 11 72 10 [1,2,0,8,6,7,5,0,4,9] [] [] t74444 = true := by
  decide +kernel
def t74443 : CertTree := (.conflictDup 4 6 7 9)
theorem t74443_ok : checkTreeNode 11 72 10 [1,2,0,8,6,7,5,9,4,0] [] [] t74443 = true := by
  decide +kernel
def t74442 : CertTree := (.conflictDup 0 3 5 7)
theorem t74442_ok : checkTreeNode 11 72 10 [1,2,9,8,6,7,5,0,4,0] [] [] t74442 = true := by
  decide +kernel
def t74441 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t74441_ok : checkTreeNode 11 72 10 [1,2,0,8,6,7,5,0,4,0] [9] [] t74441 = true := by
  decide +kernel
def t74440 : CertTree := (.conflictDup 3 5 7 9)
theorem t74440_ok : checkTreeNode 11 72 10 [1,2,0,7,6,0,5,9,4,8] [] [] t74440 = true := by
  decide +kernel
def t74439 : CertTree := (.branch false t113295 [(2,t113296),(7,t113297)])
theorem t74439_ok : checkTreeNode 11 72 10 [1,2,0,7,6,9,5,0,4,8] [] [] t74439 = true := by
  dsimp only [t74439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113295_ok,t113296_ok,t113297_ok]
  decide +kernel
def t74438 : CertTree := (.conflictDup 0 3 8 10)
theorem t74438_ok : checkTreeNode 11 72 10 [1,2,9,7,6,0,5,0,4,8] [] [] t74438 = true := by
  decide +kernel
def t74437 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t74437_ok : checkTreeNode 11 72 10 [1,2,0,7,6,0,5,0,4,8] [9] [] t74437 = true := by
  decide +kernel
def t74436 : CertTree := (.advance 0 3 t113294)
theorem t74436_ok : checkTreeNode 11 72 10 [1,2,7,0,6,0,5,0,4,8] [] [] t74436 = true := by
  dsimp only [t74436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113294_ok]
  decide +kernel
def t74435 : CertTree := (.branch false t113291 [(2,t113292),(4,t113293)])
theorem t74435_ok : checkTreeNode 11 72 10 [1,2,0,6,0,9,5,8,4,7] [] [] t74435 = true := by
  dsimp only [t74435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113291_ok,t113292_ok,t113293_ok]
  decide +kernel
def t74434 : CertTree := (.branch false t113288 [(2,t113289),(5,t113290)])
theorem t74434_ok : checkTreeNode 11 72 10 [1,2,0,6,9,0,5,8,4,7] [] [] t74434 = true := by
  dsimp only [t74434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113288_ok,t113289_ok,t113290_ok]
  decide +kernel
def t74433 : CertTree := (.conflictDup 1 3 8 10)
theorem t74433_ok : checkTreeNode 11 72 10 [1,2,9,6,0,0,5,8,4,7] [] [] t74433 = true := by
  decide +kernel
def t74432 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t74432_ok : checkTreeNode 11 72 10 [1,2,0,6,0,0,5,8,4,7] [9] [] t74432 = true := by
  decide +kernel
def t74431 : CertTree := (.conflictDup 5 7 7 9)
theorem t74431_ok : checkTreeNode 11 72 10 [1,2,0,6,0,8,5,9,4,7] [] [] t74431 = true := by
  decide +kernel
def t74430 : CertTree := (.branch false t113285 [(2,t113286),(7,t113287)])
theorem t74430_ok : checkTreeNode 11 72 10 [1,2,0,6,9,8,5,0,4,7] [] [] t74430 = true := by
  dsimp only [t74430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113285_ok,t113286_ok,t113287_ok]
  decide +kernel
def t74429 : CertTree := (.conflictDup 1 3 8 10)
theorem t74429_ok : checkTreeNode 11 72 10 [1,2,9,6,0,8,5,0,4,7] [] [] t74429 = true := by
  decide +kernel
def t74428 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t74428_ok : checkTreeNode 11 72 10 [1,2,0,6,0,8,5,0,4,7] [9] [] t74428 = true := by
  decide +kernel
def t74427 : CertTree := (.conflictDup 3 5 6 8)
theorem t74427_ok : checkTreeNode 11 72 10 [1,2,0,6,8,0,5,9,4,7] [] [] t74427 = true := by
  decide +kernel
def t74426 : CertTree := (.conflictDup 3 5 5 7)
theorem t74426_ok : checkTreeNode 11 72 10 [1,2,0,6,8,9,5,0,4,7] [] [] t74426 = true := by
  decide +kernel
def t74425 : CertTree := (.conflictDup 1 3 8 10)
theorem t74425_ok : checkTreeNode 11 72 10 [1,2,9,6,8,0,5,0,4,7] [] [] t74425 = true := by
  decide +kernel
def t74424 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t74424_ok : checkTreeNode 11 72 10 [1,2,0,6,8,0,5,0,4,7] [9] [] t74424 = true := by
  decide +kernel
def t74423 : CertTree := (.branch false t113282 [(2,t113283),(5,t113284)])
theorem t74423_ok : checkTreeNode 11 72 10 [1,2,0,6,8,0,5,7,4,9] [] [] t74423 = true := by
  dsimp only [t74423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113282_ok,t113283_ok,t113284_ok]
  decide +kernel
def t74422 : CertTree := (.conflictDup 3 5 5 7)
theorem t74422_ok : checkTreeNode 11 72 10 [1,2,0,6,8,9,5,7,4,0] [] [] t74422 = true := by
  decide +kernel
def t74421 : CertTree := (.conflictDup 1 3 7 9)
theorem t74421_ok : checkTreeNode 11 72 10 [1,2,9,6,8,0,5,7,4,0] [] [] t74421 = true := by
  decide +kernel
def t74420 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t74420_ok : checkTreeNode 11 72 10 [1,2,0,6,8,0,5,7,4,0] [9] [] t74420 = true := by
  decide +kernel
def t74419 : CertTree := (.branch false t113279 [(2,t113280),(7,t113281)])
theorem t74419_ok : checkTreeNode 11 72 10 [1,2,0,6,8,7,5,0,4,9] [] [] t74419 = true := by
  dsimp only [t74419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113279_ok,t113280_ok,t113281_ok]
  decide +kernel
def t74418 : CertTree := (.conflictDup 3 5 6 8)
theorem t74418_ok : checkTreeNode 11 72 10 [1,2,0,6,8,7,5,9,4,0] [] [] t74418 = true := by
  decide +kernel
def t74417 : CertTree := (.conflictDup 0 3 5 7)
theorem t74417_ok : checkTreeNode 11 72 10 [1,2,9,6,8,7,5,0,4,0] [] [] t74417 = true := by
  decide +kernel
def t74416 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t74416_ok : checkTreeNode 11 72 10 [1,2,0,6,8,7,5,0,4,0] [9] [] t74416 = true := by
  decide +kernel
def t74415 : CertTree := (.conflictDup 3 5 7 9)
theorem t74415_ok : checkTreeNode 11 72 10 [1,2,0,6,7,0,5,9,4,8] [] [] t74415 = true := by
  decide +kernel
def t74414 : CertTree := (.branch false t113276 [(2,t113277),(7,t113278)])
theorem t74414_ok : checkTreeNode 11 72 10 [1,2,0,6,7,9,5,0,4,8] [] [] t74414 = true := by
  dsimp only [t74414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113276_ok,t113277_ok,t113278_ok]
  decide +kernel
def t74413 : CertTree := (.conflictDup 0 3 8 10)
theorem t74413_ok : checkTreeNode 11 72 10 [1,2,9,6,7,0,5,0,4,8] [] [] t74413 = true := by
  decide +kernel
def t74412 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t74412_ok : checkTreeNode 11 72 10 [1,2,0,6,7,0,5,0,4,8] [9] [] t74412 = true := by
  decide +kernel
def t74299 : CertTree := (.conflictDup 5 7 7 10)
theorem t74299_ok : checkTreeNode 11 72 10 [1,2,0,0,5,9,8,7,4,6] [] [] t74299 = true := by
  decide +kernel
def t74298 : CertTree := (.advance 8 10 t113226)
theorem t74298_ok : checkTreeNode 11 72 10 [1,2,0,9,5,0,8,7,4,6] [] [] t74298 = true := by
  dsimp only [t74298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113226_ok]
  decide +kernel
def t74297 : CertTree := (.conflictDup 1 3 7 9)
theorem t74297_ok : checkTreeNode 11 72 10 [1,2,9,0,5,0,8,7,4,6] [] [] t74297 = true := by
  decide +kernel
def t74296 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t74296_ok : checkTreeNode 11 72 10 [1,2,0,0,5,0,8,7,4,6] [9] [] t74296 = true := by
  decide +kernel
def t74295 : CertTree := (.conflictDup 5 7 7 10)
theorem t74295_ok : checkTreeNode 11 72 10 [1,2,0,0,5,8,9,7,4,6] [] [] t74295 = true := by
  decide +kernel
def t74294 : CertTree := (.advance 8 10 t113225)
theorem t74294_ok : checkTreeNode 11 72 10 [1,2,0,9,5,8,0,7,4,6] [] [] t74294 = true := by
  dsimp only [t74294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113225_ok]
  decide +kernel
def t74293 : CertTree := (.conflictDup 1 3 7 9)
theorem t74293_ok : checkTreeNode 11 72 10 [1,2,9,0,5,8,0,7,4,6] [] [] t74293 = true := by
  decide +kernel
def t74292 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t74292_ok : checkTreeNode 11 72 10 [1,2,0,0,5,8,0,7,4,6] [9] [] t74292 = true := by
  decide +kernel
def t74291 : CertTree := (.advance 8 10 t113224)
theorem t74291_ok : checkTreeNode 11 72 10 [1,2,0,8,5,0,9,7,4,6] [] [] t74291 = true := by
  dsimp only [t74291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113224_ok]
  decide +kernel
def t74290 : CertTree := (.advance 8 10 t113223)
theorem t74290_ok : checkTreeNode 11 72 10 [1,2,0,8,5,9,0,7,4,6] [] [] t74290 = true := by
  dsimp only [t74290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113223_ok]
  decide +kernel
def t74289 : CertTree := (.conflictDup 2 4 7 10)
theorem t74289_ok : checkTreeNode 11 72 10 [1,2,9,8,5,0,0,7,4,6] [] [] t74289 = true := by
  decide +kernel
def t74288 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t74288_ok : checkTreeNode 11 72 10 [1,2,0,8,5,0,0,7,4,6] [9] [] t74288 = true := by
  decide +kernel
def t74287 : CertTree := (.advance 8 10 t113222)
theorem t74287_ok : checkTreeNode 11 72 10 [1,2,0,0,5,9,7,8,4,6] [] [] t74287 = true := by
  dsimp only [t74287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113222_ok]
  decide +kernel
def t74286 : CertTree := (.advance 8 10 t113221)
theorem t74286_ok : checkTreeNode 11 72 10 [1,2,0,9,5,0,7,8,4,6] [] [] t74286 = true := by
  dsimp only [t74286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113221_ok]
  decide +kernel
def t74285 : CertTree := (.conflictDup 0 3 7 9)
theorem t74285_ok : checkTreeNode 11 72 10 [1,2,9,0,5,0,7,8,4,6] [] [] t74285 = true := by
  decide +kernel
def t74284 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t74284_ok : checkTreeNode 11 72 10 [1,2,0,0,5,0,7,8,4,6] [9] [] t74284 = true := by
  decide +kernel
def t74283 : CertTree := (.conflictDup 4 6 7 9)
theorem t74283_ok : checkTreeNode 11 72 10 [1,2,0,0,5,8,7,9,4,6] [] [] t74283 = true := by
  decide +kernel
def t74282 : CertTree := (.advance 8 10 t113220)
theorem t74282_ok : checkTreeNode 11 72 10 [1,2,0,9,5,8,7,0,4,6] [] [] t74282 = true := by
  dsimp only [t74282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113220_ok]
  decide +kernel
def t74281 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t74281_ok : checkTreeNode 11 72 10 [1,2,9,0,5,8,7,0,4,6] [] [] t74281 = true := by
  decide +kernel
def t74280 : CertTree := (.dual 2 [(1,p 0x942058e18c4)] [])
theorem t74280_ok : checkTreeNode 11 72 10 [1,2,0,0,5,8,7,0,4,6] [9] [] t74280 = true := by
  decide +kernel
def t74279 : CertTree := (.conflictDup 3 5 7 9)
theorem t74279_ok : checkTreeNode 11 72 10 [1,2,0,8,5,0,7,9,4,6] [] [] t74279 = true := by
  decide +kernel
def t74278 : CertTree := (.advance 8 10 t113219)
theorem t74278_ok : checkTreeNode 11 72 10 [1,2,0,8,5,9,7,0,4,6] [] [] t74278 = true := by
  dsimp only [t74278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113219_ok]
  decide +kernel
def t74277 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c73143188)] [])
theorem t74277_ok : checkTreeNode 11 72 10 [1,2,9,8,5,0,7,0,4,6] [] [] t74277 = true := by
  decide +kernel
def t74276 : CertTree := (.dual 10000 [(833,p 0x2a520e44831439882c518828c2),(834,p 0x1521071e398a1c318818c2)] [])
theorem t74276_ok : checkTreeNode 11 72 10 [1,2,0,8,5,0,7,0,4,6] [9] [] t74276 = true := by
  decide +kernel
def t74275 : CertTree := (.advance 8 10 t113218)
theorem t74275_ok : checkTreeNode 11 72 10 [1,2,0,0,5,7,8,9,4,6] [] [] t74275 = true := by
  dsimp only [t74275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113218_ok]
  decide +kernel
def t74274 : CertTree := (.advance 8 10 t113217)
theorem t74274_ok : checkTreeNode 11 72 10 [1,2,0,9,5,7,8,0,4,6] [] [] t74274 = true := by
  dsimp only [t74274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113217_ok]
  decide +kernel
def t74273 : CertTree := (.conflictDup 0 3 4 6)
theorem t74273_ok : checkTreeNode 11 72 10 [1,2,9,0,5,7,8,0,4,6] [] [] t74273 = true := by
  decide +kernel
def t74272 : CertTree := (.dual 2 [(1,p 0x942058e18c4)] [])
theorem t74272_ok : checkTreeNode 11 72 10 [1,2,0,0,5,7,8,0,4,6] [9] [] t74272 = true := by
  decide +kernel
def t74271 : CertTree := (.conflictDup 3 5 7 9)
theorem t74271_ok : checkTreeNode 11 72 10 [1,2,0,8,5,7,0,9,4,6] [] [] t74271 = true := by
  decide +kernel
def t74270 : CertTree := (.advance 8 10 t113216)
theorem t74270_ok : checkTreeNode 11 72 10 [1,2,0,8,5,7,9,0,4,6] [] [] t74270 = true := by
  dsimp only [t74270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113216_ok]
  decide +kernel
def t74269 : CertTree := (.conflictDup 0 3 4 6)
theorem t74269_ok : checkTreeNode 11 72 10 [1,2,9,8,5,7,0,0,4,6] [] [] t74269 = true := by
  decide +kernel
def t74268 : CertTree := (.dual 10000 [(3333,p 0x99e39cc1c318818c2),(3334,p 0x2239ce)] [])
theorem t74268_ok : checkTreeNode 11 72 10 [1,2,0,8,5,7,0,0,4,6] [9] [] t74268 = true := by
  decide +kernel
def t74267 : CertTree := (.advance 8 10 t113215)
theorem t74267_ok : checkTreeNode 11 72 10 [1,2,0,7,5,0,8,9,4,6] [] [] t74267 = true := by
  dsimp only [t74267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113215_ok]
  decide +kernel
def t74266 : CertTree := (.advance 8 10 t113214)
theorem t74266_ok : checkTreeNode 11 72 10 [1,2,0,7,5,9,8,0,4,6] [] [] t74266 = true := by
  dsimp only [t74266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113214_ok]
  decide +kernel
def t74265 : CertTree := (.conflictDup 0 3 3 5)
theorem t74265_ok : checkTreeNode 11 72 10 [1,2,9,7,5,0,8,0,4,6] [] [] t74265 = true := by
  decide +kernel
def t74264 : CertTree := (.dual 10000 [(833,p 0x2a520e44831439882c518828c2),(834,p 0x1521071e398a1c318818c2)] [])
theorem t74264_ok : checkTreeNode 11 72 10 [1,2,0,7,5,0,8,0,4,6] [9] [] t74264 = true := by
  decide +kernel
def t74263 : CertTree := (.conflictDup 4 6 7 9)
theorem t74263_ok : checkTreeNode 11 72 10 [1,2,0,7,5,8,0,9,4,6] [] [] t74263 = true := by
  decide +kernel
def t74262 : CertTree := (.advance 8 10 t113213)
theorem t74262_ok : checkTreeNode 11 72 10 [1,2,0,7,5,8,9,0,4,6] [] [] t74262 = true := by
  dsimp only [t74262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113213_ok]
  decide +kernel
def t74261 : CertTree := (.conflictDup 0 3 3 5)
theorem t74261_ok : checkTreeNode 11 72 10 [1,2,9,7,5,8,0,0,4,6] [] [] t74261 = true := by
  decide +kernel
def t74260 : CertTree := (.dual 10000 [(3333,p 0x99e39cc1c318818c2),(3334,p 0x2239ce)] [])
theorem t74260_ok : checkTreeNode 11 72 10 [1,2,0,7,5,8,0,0,4,6] [9] [] t74260 = true := by
  decide +kernel
def t41793 : CertTree := (.branch false t74473 [(2,t74474),(3,t74475),(7,t74476)])
theorem t41793_ok : checkTreeNode 11 72 9 [1,2,0,0,7,6,5,0,4,8] [] [] t41793 = true := by
  dsimp only [t41793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74473_ok,t74474_ok,t74475_ok,t74476_ok]
  decide +kernel
def t41792 : CertTree := (.conflictDup 4 6 6 8)
theorem t41792_ok : checkTreeNode 11 72 9 [1,2,0,0,7,6,5,8,4,0] [] [] t41792 = true := by
  decide +kernel
def t41791 : CertTree := (.branch false t74469 [(2,t74470),(7,t74471),(9,t74472)])
theorem t41791_ok : checkTreeNode 11 72 9 [1,2,0,8,7,6,5,0,4,0] [] [] t41791 = true := by
  dsimp only [t41791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74469_ok,t74470_ok,t74471_ok,t74472_ok]
  decide +kernel
def t41790 : CertTree := (.conflictDup 0 3 5 7)
theorem t41790_ok : checkTreeNode 11 72 9 [1,2,8,0,7,6,5,0,4,0] [] [] t41790 = true := by
  decide +kernel
def t41789 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t41789_ok : checkTreeNode 11 72 9 [1,2,0,0,7,6,5,0,4,0] [8] [] t41789 = true := by
  decide +kernel
def t41788 : CertTree := (.branch false t74465 [(2,t74466),(4,t74467),(7,t74468)])
theorem t41788_ok : checkTreeNode 11 72 9 [1,2,0,7,0,6,5,0,4,8] [] [] t41788 = true := by
  dsimp only [t41788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74465_ok,t74466_ok,t74467_ok,t74468_ok]
  decide +kernel
def t41787 : CertTree := (.dual 10002 [(1667,p 0x54a524529029471e314824418820c2),(1666,p 0xa528294a)] [])
theorem t41787_ok : checkTreeNode 11 72 9 [1,2,0,7,0,6,5,8,4,0] [] [] t41787 = true := by
  decide +kernel
def t41786 : CertTree := (.branch false t74461 [(2,t74462),(7,t74463),(9,t74464)])
theorem t41786_ok : checkTreeNode 11 72 9 [1,2,0,7,8,6,5,0,4,0] [] [] t41786 = true := by
  dsimp only [t41786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74461_ok,t74462_ok,t74463_ok,t74464_ok]
  decide +kernel
def t41785 : CertTree := (.conflictDup 0 3 5 7)
theorem t41785_ok : checkTreeNode 11 72 9 [1,2,8,7,0,6,5,0,4,0] [] [] t41785 = true := by
  decide +kernel
def t41784 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t41784_ok : checkTreeNode 11 72 9 [1,2,0,7,0,6,5,0,4,0] [8] [] t41784 = true := by
  decide +kernel
def t41783 : CertTree := (.branch false t74457 [(2,t74458),(3,t74459),(5,t74460)])
theorem t41783_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,5,8,4,7] [] [] t41783 = true := by
  dsimp only [t41783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74457_ok,t74458_ok,t74459_ok,t74460_ok]
  decide +kernel
def t41782 : CertTree := (.branch false t74453 [(2,t74454),(3,t74455),(7,t74456)])
theorem t41782_ok : checkTreeNode 11 72 9 [1,2,0,0,6,8,5,0,4,7] [] [] t41782 = true := by
  dsimp only [t41782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74453_ok,t74454_ok,t74455_ok,t74456_ok]
  decide +kernel
def t41781 : CertTree := (.branch false t74449 [(2,t74450),(5,t74451),(7,t74452)])
theorem t41781_ok : checkTreeNode 11 72 9 [1,2,0,8,6,0,5,0,4,7] [] [] t41781 = true := by
  dsimp only [t41781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74449_ok,t74450_ok,t74451_ok,t74452_ok]
  decide +kernel
def t41780 : CertTree := (.conflictDup 0 3 8 10)
theorem t41780_ok : checkTreeNode 11 72 9 [1,2,8,0,6,0,5,0,4,7] [] [] t41780 = true := by
  decide +kernel
def t41779 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t41779_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,5,0,4,7] [8] [] t41779 = true := by
  decide +kernel
def t41778 : CertTree := (.conflictDup 6 8 8 10)
theorem t41778_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,5,7,4,8] [] [] t41778 = true := by
  decide +kernel
def t41777 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t41777_ok : checkTreeNode 11 72 9 [1,2,0,0,6,8,5,7,4,0] [] [] t41777 = true := by
  decide +kernel
def t41776 : CertTree := (.branch false t74445 [(2,t74446),(5,t74447),(9,t74448)])
theorem t41776_ok : checkTreeNode 11 72 9 [1,2,0,8,6,0,5,7,4,0] [] [] t41776 = true := by
  dsimp only [t41776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74445_ok,t74446_ok,t74447_ok,t74448_ok]
  decide +kernel
def t41775 : CertTree := (.conflictDup 0 3 7 9)
theorem t41775_ok : checkTreeNode 11 72 9 [1,2,8,0,6,0,5,7,4,0] [] [] t41775 = true := by
  decide +kernel
def t41774 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t41774_ok : checkTreeNode 11 72 9 [1,2,0,0,6,0,5,7,4,0] [8] [] t41774 = true := by
  decide +kernel
def t41773 : CertTree := (.conflictDup 5 7 8 10)
theorem t41773_ok : checkTreeNode 11 72 9 [1,2,0,0,6,7,5,0,4,8] [] [] t41773 = true := by
  decide +kernel
def t41772 : CertTree := (.conflictDup 5 7 7 9)
theorem t41772_ok : checkTreeNode 11 72 9 [1,2,0,0,6,7,5,8,4,0] [] [] t41772 = true := by
  decide +kernel
def t41771 : CertTree := (.branch false t74441 [(2,t74442),(7,t74443),(9,t74444)])
theorem t41771_ok : checkTreeNode 11 72 9 [1,2,0,8,6,7,5,0,4,0] [] [] t41771 = true := by
  dsimp only [t41771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74441_ok,t74442_ok,t74443_ok,t74444_ok]
  decide +kernel
def t41770 : CertTree := (.dual 4 [(1,p 0xa94a4932107162106),(1,p 0xa94a4884202108)] [])
theorem t41770_ok : checkTreeNode 11 72 9 [1,2,8,0,6,7,5,0,4,0] [] [] t41770 = true := by
  decide +kernel
def t41769 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t41769_ok : checkTreeNode 11 72 9 [1,2,0,0,6,7,5,0,4,0] [8] [] t41769 = true := by
  decide +kernel
def t41768 : CertTree := (.branch false t74437 [(2,t74438),(5,t74439),(7,t74440)])
theorem t41768_ok : checkTreeNode 11 72 9 [1,2,0,7,6,0,5,0,4,8] [] [] t41768 = true := by
  dsimp only [t41768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74437_ok,t74438_ok,t74439_ok,t74440_ok]
  decide +kernel
def t41767 : CertTree := (.conflictDup 3 5 6 8)
theorem t41767_ok : checkTreeNode 11 72 9 [1,2,0,7,6,0,5,8,4,0] [] [] t41767 = true := by
  decide +kernel
def t41766 : CertTree := (.conflictDup 3 5 5 7)
theorem t41766_ok : checkTreeNode 11 72 9 [1,2,0,7,6,8,5,0,4,0] [] [] t41766 = true := by
  decide +kernel
def t41765 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t41765_ok : checkTreeNode 11 72 9 [1,2,8,7,6,0,5,0,4,0] [] [] t41765 = true := by
  decide +kernel
def t41764 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t41764_ok : checkTreeNode 11 72 9 [1,2,0,7,6,0,5,0,4,0] [8] [] t41764 = true := by
  decide +kernel
def t41763 : CertTree := (.advance 1 3 t74436)
theorem t41763_ok : checkTreeNode 11 72 9 [1,2,7,0,6,0,5,0,4,8] [] [] t41763 = true := by
  dsimp only [t41763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74436_ok]
  decide +kernel
def t41762 : CertTree := (.dual 16 [(1,p 0xa94a48a520528e4c831468a41852082902),(1,p 0x2a52923c63142908),(5,p 0xa94a4863182108)] [])
theorem t41762_ok : checkTreeNode 11 72 9 [1,2,7,0,6,0,5,8,4,0] [] [] t41762 = true := by
  decide +kernel
def t41761 : CertTree := (.dual 4 [(1,p 0xa94a4932107162106),(1,p 0xa94a4884202108)] [])
theorem t41761_ok : checkTreeNode 11 72 9 [1,2,7,0,6,8,5,0,4,0] [] [] t41761 = true := by
  decide +kernel
def t41760 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t41760_ok : checkTreeNode 11 72 9 [1,2,7,8,6,0,5,0,4,0] [] [] t41760 = true := by
  decide +kernel
def t41759 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t41759_ok : checkTreeNode 11 72 9 [1,2,7,0,6,0,5,0,4,0] [8] [] t41759 = true := by
  decide +kernel
def t41758 : CertTree := (.branch false t74432 [(2,t74433),(4,t74434),(5,t74435)])
theorem t41758_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,5,8,4,7] [] [] t41758 = true := by
  dsimp only [t41758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74432_ok,t74433_ok,t74434_ok,t74435_ok]
  decide +kernel
def t41757 : CertTree := (.branch false t74428 [(2,t74429),(4,t74430),(7,t74431)])
theorem t41757_ok : checkTreeNode 11 72 9 [1,2,0,6,0,8,5,0,4,7] [] [] t41757 = true := by
  dsimp only [t41757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74428_ok,t74429_ok,t74430_ok,t74431_ok]
  decide +kernel
def t41756 : CertTree := (.branch false t74424 [(2,t74425),(5,t74426),(7,t74427)])
theorem t41756_ok : checkTreeNode 11 72 9 [1,2,0,6,8,0,5,0,4,7] [] [] t41756 = true := by
  dsimp only [t41756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74424_ok,t74425_ok,t74426_ok,t74427_ok]
  decide +kernel
def t41755 : CertTree := (.conflictDup 0 3 8 10)
theorem t41755_ok : checkTreeNode 11 72 9 [1,2,8,6,0,0,5,0,4,7] [] [] t41755 = true := by
  decide +kernel
def t41754 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t41754_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,5,0,4,7] [8] [] t41754 = true := by
  decide +kernel
def t41753 : CertTree := (.conflictDup 6 8 8 10)
theorem t41753_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,5,7,4,8] [] [] t41753 = true := by
  decide +kernel
def t41752 : CertTree := (.dual 10002 [(1667,p 0x54a524529029471e314824418820c2),(1666,p 0xa528294a)] [])
theorem t41752_ok : checkTreeNode 11 72 9 [1,2,0,6,0,8,5,7,4,0] [] [] t41752 = true := by
  decide +kernel
def t41751 : CertTree := (.branch false t74420 [(2,t74421),(5,t74422),(9,t74423)])
theorem t41751_ok : checkTreeNode 11 72 9 [1,2,0,6,8,0,5,7,4,0] [] [] t41751 = true := by
  dsimp only [t41751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74420_ok,t74421_ok,t74422_ok,t74423_ok]
  decide +kernel
def t41750 : CertTree := (.conflictDup 0 3 7 9)
theorem t41750_ok : checkTreeNode 11 72 9 [1,2,8,6,0,0,5,7,4,0] [] [] t41750 = true := by
  decide +kernel
def t41749 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t41749_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,5,7,4,0] [8] [] t41749 = true := by
  decide +kernel
def t41748 : CertTree := (.conflictDup 5 7 8 10)
theorem t41748_ok : checkTreeNode 11 72 9 [1,2,0,6,0,7,5,0,4,8] [] [] t41748 = true := by
  decide +kernel
def t41747 : CertTree := (.conflictDup 5 7 7 9)
theorem t41747_ok : checkTreeNode 11 72 9 [1,2,0,6,0,7,5,8,4,0] [] [] t41747 = true := by
  decide +kernel
def t41746 : CertTree := (.branch false t74416 [(2,t74417),(7,t74418),(9,t74419)])
theorem t41746_ok : checkTreeNode 11 72 9 [1,2,0,6,8,7,5,0,4,0] [] [] t41746 = true := by
  dsimp only [t41746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74416_ok,t74417_ok,t74418_ok,t74419_ok]
  decide +kernel
def t41745 : CertTree := (.dual 3 [(1,p 0xa94a49321071a2948)] [])
theorem t41745_ok : checkTreeNode 11 72 9 [1,2,8,6,0,7,5,0,4,0] [] [] t41745 = true := by
  decide +kernel
def t41744 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t41744_ok : checkTreeNode 11 72 9 [1,2,0,6,0,7,5,0,4,0] [8] [] t41744 = true := by
  decide +kernel
def t41743 : CertTree := (.branch false t74412 [(2,t74413),(5,t74414),(7,t74415)])
theorem t41743_ok : checkTreeNode 11 72 9 [1,2,0,6,7,0,5,0,4,8] [] [] t41743 = true := by
  dsimp only [t41743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74412_ok,t74413_ok,t74414_ok,t74415_ok]
  decide +kernel
def t41742 : CertTree := (.conflictDup 3 5 6 8)
theorem t41742_ok : checkTreeNode 11 72 9 [1,2,0,6,7,0,5,8,4,0] [] [] t41742 = true := by
  decide +kernel
def t41741 : CertTree := (.conflictDup 3 5 5 7)
theorem t41741_ok : checkTreeNode 11 72 9 [1,2,0,6,7,8,5,0,4,0] [] [] t41741 = true := by
  decide +kernel
def t41740 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t41740_ok : checkTreeNode 11 72 9 [1,2,8,6,7,0,5,0,4,0] [] [] t41740 = true := by
  decide +kernel
def t41739 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t41739_ok : checkTreeNode 11 72 9 [1,2,0,6,7,0,5,0,4,0] [8] [] t41739 = true := by
  decide +kernel
def t41663 : CertTree := (.branch false t74296 [(2,t74297),(3,t74298),(5,t74299)])
theorem t41663_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,8,7,4,6] [] [] t41663 = true := by
  dsimp only [t41663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74296_ok,t74297_ok,t74298_ok,t74299_ok]
  decide +kernel
def t41662 : CertTree := (.branch false t74292 [(2,t74293),(3,t74294),(6,t74295)])
theorem t41662_ok : checkTreeNode 11 72 9 [1,2,0,0,5,8,0,7,4,6] [] [] t41662 = true := by
  dsimp only [t41662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74292_ok,t74293_ok,t74294_ok,t74295_ok]
  decide +kernel
def t41661 : CertTree := (.branch false t74288 [(2,t74289),(5,t74290),(6,t74291)])
theorem t41661_ok : checkTreeNode 11 72 9 [1,2,0,8,5,0,0,7,4,6] [] [] t41661 = true := by
  dsimp only [t41661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74288_ok,t74289_ok,t74290_ok,t74291_ok]
  decide +kernel
def t41660 : CertTree := (.conflictDup 1 3 8 10)
theorem t41660_ok : checkTreeNode 11 72 9 [1,2,8,0,5,0,0,7,4,6] [] [] t41660 = true := by
  decide +kernel
def t41659 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t41659_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,0,7,4,6] [8] [] t41659 = true := by
  decide +kernel
def t41658 : CertTree := (.branch false t74284 [(2,t74285),(3,t74286),(5,t74287)])
theorem t41658_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,7,8,4,6] [] [] t41658 = true := by
  dsimp only [t41658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74284_ok,t74285_ok,t74286_ok,t74287_ok]
  decide +kernel
def t41657 : CertTree := (.branch false t74280 [(2,t74281),(3,t74282),(7,t74283)])
theorem t41657_ok : checkTreeNode 11 72 9 [1,2,0,0,5,8,7,0,4,6] [] [] t41657 = true := by
  dsimp only [t41657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74280_ok,t74281_ok,t74282_ok,t74283_ok]
  decide +kernel
def t41656 : CertTree := (.branch false t74276 [(2,t74277),(5,t74278),(7,t74279)])
theorem t41656_ok : checkTreeNode 11 72 9 [1,2,0,8,5,0,7,0,4,6] [] [] t41656 = true := by
  dsimp only [t41656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74276_ok,t74277_ok,t74278_ok,t74279_ok]
  decide +kernel
def t41655 : CertTree := (.conflictDup 1 3 8 10)
theorem t41655_ok : checkTreeNode 11 72 9 [1,2,8,0,5,0,7,0,4,6] [] [] t41655 = true := by
  decide +kernel
def t41654 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t41654_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,7,0,4,6] [8] [] t41654 = true := by
  decide +kernel
def t41653 : CertTree := (.conflictDup 4 6 7 9)
theorem t41653_ok : checkTreeNode 11 72 9 [1,2,0,0,5,7,0,8,4,6] [] [] t41653 = true := by
  decide +kernel
def t41652 : CertTree := (.branch false t74272 [(2,t74273),(3,t74274),(7,t74275)])
theorem t41652_ok : checkTreeNode 11 72 9 [1,2,0,0,5,7,8,0,4,6] [] [] t41652 = true := by
  dsimp only [t41652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74272_ok,t74273_ok,t74274_ok,t74275_ok]
  decide +kernel
def t41651 : CertTree := (.branch false t74268 [(2,t74269),(6,t74270),(7,t74271)])
theorem t41651_ok : checkTreeNode 11 72 9 [1,2,0,8,5,7,0,0,4,6] [] [] t41651 = true := by
  dsimp only [t41651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74268_ok,t74269_ok,t74270_ok,t74271_ok]
  decide +kernel
def t41650 : CertTree := (.conflictDup 1 3 8 10)
theorem t41650_ok : checkTreeNode 11 72 9 [1,2,8,0,5,7,0,0,4,6] [] [] t41650 = true := by
  decide +kernel
def t41649 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t41649_ok : checkTreeNode 11 72 9 [1,2,0,0,5,7,0,0,4,6] [8] [] t41649 = true := by
  decide +kernel
def t41648 : CertTree := (.conflictDup 3 5 7 9)
theorem t41648_ok : checkTreeNode 11 72 9 [1,2,0,7,5,0,0,8,4,6] [] [] t41648 = true := by
  decide +kernel
def t41647 : CertTree := (.branch false t74264 [(2,t74265),(5,t74266),(7,t74267)])
theorem t41647_ok : checkTreeNode 11 72 9 [1,2,0,7,5,0,8,0,4,6] [] [] t41647 = true := by
  dsimp only [t41647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74264_ok,t74265_ok,t74266_ok,t74267_ok]
  decide +kernel
def t41646 : CertTree := (.branch false t74260 [(2,t74261),(6,t74262),(7,t74263)])
theorem t41646_ok : checkTreeNode 11 72 9 [1,2,0,7,5,8,0,0,4,6] [] [] t41646 = true := by
  dsimp only [t41646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74260_ok,t74261_ok,t74262_ok,t74263_ok]
  decide +kernel
def t41645 : CertTree := (.conflictDup 1 3 8 10)
theorem t41645_ok : checkTreeNode 11 72 9 [1,2,8,7,5,0,0,0,4,6] [] [] t41645 = true := by
  decide +kernel
def t41644 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t41644_ok : checkTreeNode 11 72 9 [1,2,0,7,5,0,0,0,4,6] [8] [] t41644 = true := by
  decide +kernel
def t19973 : CertTree := (.conflictDup 5 7 8 10)
theorem t19973_ok : checkTreeNode 11 72 8 [1,2,0,0,0,6,5,0,4,7] [] [] t19973 = true := by
  decide +kernel
def t19972 : CertTree := (.conflictDup 5 7 7 9)
theorem t19972_ok : checkTreeNode 11 72 8 [1,2,0,0,0,6,5,7,4,0] [] [] t19972 = true := by
  decide +kernel
def t19971 : CertTree := (.branch false t41789 [(2,t41790),(3,t41791),(7,t41792),(9,t41793)])
theorem t19971_ok : checkTreeNode 11 72 8 [1,2,0,0,7,6,5,0,4,0] [] [] t19971 = true := by
  dsimp only [t19971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41789_ok,t41790_ok,t41791_ok,t41792_ok,t41793_ok]
  decide +kernel
def t19970 : CertTree := (.branch false t41784 [(2,t41785),(4,t41786),(7,t41787),(9,t41788)])
theorem t19970_ok : checkTreeNode 11 72 8 [1,2,0,7,0,6,5,0,4,0] [] [] t19970 = true := by
  dsimp only [t19970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41784_ok,t41785_ok,t41786_ok,t41787_ok,t41788_ok]
  decide +kernel
def t19969 : CertTree := (.dual 10005 [(233,p 0x1529492a520e29062678e41862083102),(581,p 0x152949264a0e21061e58841842082102),(349,p 0xa94a49321071a2108),(3488,p 0x2a52922108162108)] [])
theorem t19969_ok : checkTreeNode 11 72 8 [1,2,7,0,0,6,5,0,4,0] [] [] t19969 = true := by
  decide +kernel
def t19968 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f34518828c2),(2,p 0x2a529254a41c420c3cd2c418820c2),(2,p 0x54a524521034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t19968_ok : checkTreeNode 11 72 8 [1,2,0,0,0,6,5,0,4,0] [7] [] t19968 = true := by
  decide +kernel
def t19967 : CertTree := (.branch false t41779 [(2,t41780),(3,t41781),(5,t41782),(7,t41783)])
theorem t19967_ok : checkTreeNode 11 72 8 [1,2,0,0,6,0,5,0,4,7] [] [] t19967 = true := by
  dsimp only [t19967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41779_ok,t41780_ok,t41781_ok,t41782_ok,t41783_ok]
  decide +kernel
def t19966 : CertTree := (.branch false t41774 [(2,t41775),(3,t41776),(5,t41777),(9,t41778)])
theorem t19966_ok : checkTreeNode 11 72 8 [1,2,0,0,6,0,5,7,4,0] [] [] t19966 = true := by
  dsimp only [t19966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41774_ok,t41775_ok,t41776_ok,t41777_ok,t41778_ok]
  decide +kernel
def t19965 : CertTree := (.branch false t41769 [(2,t41770),(3,t41771),(7,t41772),(9,t41773)])
theorem t19965_ok : checkTreeNode 11 72 8 [1,2,0,0,6,7,5,0,4,0] [] [] t19965 = true := by
  dsimp only [t19965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41769_ok,t41770_ok,t41771_ok,t41772_ok,t41773_ok]
  decide +kernel
def t19964 : CertTree := (.branch false t41764 [(2,t41765),(5,t41766),(7,t41767),(9,t41768)])
theorem t19964_ok : checkTreeNode 11 72 8 [1,2,0,7,6,0,5,0,4,0] [] [] t19964 = true := by
  dsimp only [t19964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41764_ok,t41765_ok,t41766_ok,t41767_ok,t41768_ok]
  decide +kernel
def t19963 : CertTree := (.branch false t41759 [(3,t41760),(5,t41761),(7,t41762),(9,t41763)])
theorem t19963_ok : checkTreeNode 11 72 8 [1,2,7,0,6,0,5,0,4,0] [] [] t19963 = true := by
  dsimp only [t19963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41759_ok,t41760_ok,t41761_ok,t41762_ok,t41763_ok]
  decide +kernel
def t19962 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t19962_ok : checkTreeNode 11 72 8 [1,2,0,0,6,0,5,0,4,0] [7] [] t19962 = true := by
  decide +kernel
def t19961 : CertTree := (.branch false t41754 [(2,t41755),(4,t41756),(5,t41757),(7,t41758)])
theorem t19961_ok : checkTreeNode 11 72 8 [1,2,0,6,0,0,5,0,4,7] [] [] t19961 = true := by
  dsimp only [t19961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41754_ok,t41755_ok,t41756_ok,t41757_ok,t41758_ok]
  decide +kernel
def t19960 : CertTree := (.branch false t41749 [(2,t41750),(4,t41751),(5,t41752),(9,t41753)])
theorem t19960_ok : checkTreeNode 11 72 8 [1,2,0,6,0,0,5,7,4,0] [] [] t19960 = true := by
  dsimp only [t19960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41749_ok,t41750_ok,t41751_ok,t41752_ok,t41753_ok]
  decide +kernel
def t19959 : CertTree := (.branch false t41744 [(2,t41745),(4,t41746),(7,t41747),(9,t41748)])
theorem t19959_ok : checkTreeNode 11 72 8 [1,2,0,6,0,7,5,0,4,0] [] [] t19959 = true := by
  dsimp only [t19959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41744_ok,t41745_ok,t41746_ok,t41747_ok,t41748_ok]
  decide +kernel
def t19958 : CertTree := (.branch false t41739 [(2,t41740),(5,t41741),(7,t41742),(9,t41743)])
theorem t19958_ok : checkTreeNode 11 72 8 [1,2,0,6,7,0,5,0,4,0] [] [] t19958 = true := by
  dsimp only [t19958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41739_ok,t41740_ok,t41741_ok,t41742_ok,t41743_ok]
  decide +kernel
def t19957 : CertTree := (.dual 10000 [(294,p 0xa94a49529071e78a520528c2944),(1471,p 0x2a529254841c79e2948),(588,p 0x2a529229081e314a),(294,p 0x2a529225081a294a),(882,p 0x1529491a294a)] [])
theorem t19957_ok : checkTreeNode 11 72 8 [1,2,7,6,0,0,5,0,4,0] [] [] t19957 = true := by
  decide +kernel
def t19956 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t19956_ok : checkTreeNode 11 72 8 [1,2,0,6,0,0,5,0,4,0] [7] [] t19956 = true := by
  decide +kernel
def t19925 : CertTree := (.branch false t41659 [(2,t41660),(3,t41661),(5,t41662),(6,t41663)])
theorem t19925_ok : checkTreeNode 11 72 8 [1,2,0,0,5,0,0,7,4,6] [] [] t19925 = true := by
  dsimp only [t19925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41659_ok,t41660_ok,t41661_ok,t41662_ok,t41663_ok]
  decide +kernel
def t19924 : CertTree := (.branch false t41654 [(2,t41655),(3,t41656),(5,t41657),(7,t41658)])
theorem t19924_ok : checkTreeNode 11 72 8 [1,2,0,0,5,0,7,0,4,6] [] [] t19924 = true := by
  dsimp only [t19924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41654_ok,t41655_ok,t41656_ok,t41657_ok,t41658_ok]
  decide +kernel
def t19923 : CertTree := (.branch false t41649 [(2,t41650),(3,t41651),(6,t41652),(7,t41653)])
theorem t19923_ok : checkTreeNode 11 72 8 [1,2,0,0,5,7,0,0,4,6] [] [] t19923 = true := by
  dsimp only [t19923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41649_ok,t41650_ok,t41651_ok,t41652_ok,t41653_ok]
  decide +kernel
def t19922 : CertTree := (.branch false t41644 [(2,t41645),(5,t41646),(6,t41647),(7,t41648)])
theorem t19922_ok : checkTreeNode 11 72 8 [1,2,0,7,5,0,0,0,4,6] [] [] t19922 = true := by
  dsimp only [t19922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41644_ok,t41645_ok,t41646_ok,t41647_ok,t41648_ok]
  decide +kernel
def t19921 : CertTree := (.conflictDup 0 3 8 10)
theorem t19921_ok : checkTreeNode 11 72 8 [1,2,7,0,5,0,0,0,4,6] [] [] t19921 = true := by
  decide +kernel
def t19920 : CertTree := (.dual 30 [(1,p 0xaaaa90628f34518828c2),(2,p 0xaaa88e628d2c418820c2),(2,p 0xa9e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t19920_ok : checkTreeNode 11 72 8 [1,2,0,0,5,0,0,0,4,6] [7] [] t19920 = true := by
  decide +kernel
def t7154 : CertTree := (.branch false t19968 [(2,t19969),(3,t19970),(4,t19971),(7,t19972),(9,t19973)])
theorem t7154_ok : checkTreeNode 11 72 7 [1,2,0,0,0,6,5,0,4,0] [] [] t7154 = true := by
  dsimp only [t7154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19968_ok,t19969_ok,t19970_ok,t19971_ok,t19972_ok,t19973_ok]
  decide +kernel
def t7153 : CertTree := (.branch false t19962 [(2,t19963),(3,t19964),(5,t19965),(7,t19966),(9,t19967)])
theorem t7153_ok : checkTreeNode 11 72 7 [1,2,0,0,6,0,5,0,4,0] [] [] t7153 = true := by
  dsimp only [t7153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19962_ok,t19963_ok,t19964_ok,t19965_ok,t19966_ok,t19967_ok]
  decide +kernel
def t7152 : CertTree := (.branch false t19956 [(2,t19957),(4,t19958),(5,t19959),(7,t19960),(9,t19961)])
theorem t7152_ok : checkTreeNode 11 72 7 [1,2,0,6,0,0,5,0,4,0] [] [] t7152 = true := by
  dsimp only [t7152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19956_ok,t19957_ok,t19958_ok,t19959_ok,t19960_ok,t19961_ok]
  decide +kernel
def t7151 : CertTree := (.dual 10002 [(1429,p 0x2a52924c941c79e58841842082102),(714,p 0x2a52924c841c7962108),(357,p 0xa94a4884207962108),(1786,p 0xa94a4884206962108),(357,p 0x294a1a294a),(1071,p 0xa528294a)] [])
theorem t7151_ok : checkTreeNode 11 72 7 [1,2,6,0,0,0,5,0,4,0] [] [] t7151 = true := by
  decide +kernel
def t7150 : CertTree := (.dual 30 [(1,p 0x54a524a94839544f34518828c2),(2,p 0x54a524a9483913cd2c418820c2),(2,p 0x15294914840f34b1c318818c2),(1,p 0x54a5246962108),(9,p 0x5294)] [])
theorem t7150_ok : checkTreeNode 11 72 7 [1,2,0,0,0,0,5,0,4,0] [6] [] t7150 = true := by
  decide +kernel
def t7142 : CertTree := (.branch false t19920 [(2,t19921),(3,t19922),(5,t19923),(6,t19924),(7,t19925)])
theorem t7142_ok : checkTreeNode 11 72 7 [1,2,0,0,5,0,0,0,4,6] [] [] t7142 = true := by
  dsimp only [t7142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19920_ok,t19921_ok,t19922_ok,t19923_ok,t19924_ok,t19925_ok]
  decide +kernel
end Pure11L72
