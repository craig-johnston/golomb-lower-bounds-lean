import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226219 : CertTree := (.conflictDup 4 7 7 10)
theorem t226219_ok : checkTreeNode 11 72 16 [1,5,11,9,12,2,8,15,3,4] [13] [] t226219 = true := by
  decide +kernel
def t226218 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226218_ok : checkTreeNode 11 72 16 [1,5,11,9,12,2,8,0,3,4] [15,13] [] t226218 = true := by
  decide +kernel
def t226217 : CertTree := (.conflictDup 1 3 7 10)
theorem t226217_ok : checkTreeNode 11 72 16 [1,5,15,8,9,2,10,13,3,4] [14] [] t226217 = true := by
  decide +kernel
def t226216 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226216_ok : checkTreeNode 11 72 16 [1,5,0,8,9,2,10,13,3,4] [15,14] [] t226216 = true := by
  decide +kernel
def t221244 : CertTree := (.conflictDup 2 4 5 9)
theorem t221244_ok : checkTreeNode 11 72 15 [1,5,12,14,9,2,8,13,3,4] [] [] t221244 = true := by
  decide +kernel
def t221243 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t221243_ok : checkTreeNode 11 72 15 [1,5,12,0,9,2,8,13,3,4] [14] [] t221243 = true := by
  decide +kernel
def t221242 : CertTree := (.conflictDup 1 3 7 9)
theorem t221242_ok : checkTreeNode 11 72 15 [1,5,12,13,9,2,8,14,3,4] [] [] t221242 = true := by
  decide +kernel
def t221241 : CertTree := (.dual 1 [] [])
theorem t221241_ok : checkTreeNode 11 72 15 [1,5,12,13,9,2,8,0,3,4] [14] [] t221241 = true := by
  decide +kernel
def t221240 : CertTree := (.branch false t226218 [(7,t226219)])
theorem t221240_ok : checkTreeNode 11 72 15 [1,5,11,9,12,2,8,0,3,4] [13] [] t221240 = true := by
  dsimp only [t221240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226218_ok,t226219_ok]
  decide +kernel
def t221239 : CertTree := (.conflictDup 0 3 7 9)
theorem t221239_ok : checkTreeNode 11 72 15 [1,5,11,9,13,2,8,14,3,4] [12] [] t221239 = true := by
  decide +kernel
def t221238 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t221238_ok : checkTreeNode 11 72 15 [1,5,11,9,13,2,8,0,3,4] [14,12] [] t221238 = true := by
  decide +kernel
def t221237 : CertTree := (.conflictDup 2 4 6 9)
theorem t221237_ok : checkTreeNode 11 72 15 [1,5,14,11,8,2,13,9,3,4] [] [] t221237 = true := by
  decide +kernel
def t221236 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t221236_ok : checkTreeNode 11 72 15 [1,5,0,11,8,2,13,9,3,4] [14] [] t221236 = true := by
  decide +kernel
def t221235 : CertTree := (.conflictDup 3 5 6 8)
theorem t221235_ok : checkTreeNode 11 72 15 [1,5,12,14,8,2,9,13,3,4] [] [] t221235 = true := by
  decide +kernel
def t221234 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t221234_ok : checkTreeNode 11 72 15 [1,5,12,0,8,2,9,13,3,4] [14] [] t221234 = true := by
  decide +kernel
def t221233 : CertTree := (.conflictDup 3 5 7 10)
theorem t221233_ok : checkTreeNode 11 72 15 [1,5,12,13,8,2,9,14,3,4] [] [] t221233 = true := by
  decide +kernel
def t221232 : CertTree := (.dual 1 [] [])
theorem t221232_ok : checkTreeNode 11 72 15 [1,5,12,13,8,2,9,0,3,4] [14] [] t221232 = true := by
  decide +kernel
def t221231 : CertTree := (.conflictDup 4 7 7 10)
theorem t221231_ok : checkTreeNode 11 72 15 [1,5,0,8,10,2,9,14,3,4] [13] [] t221231 = true := by
  decide +kernel
def t221230 : CertTree := (.conflictDup 0 3 3 6)
theorem t221230_ok : checkTreeNode 11 72 15 [1,5,14,8,10,2,9,0,3,4] [13] [] t221230 = true := by
  decide +kernel
def t221229 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t221229_ok : checkTreeNode 11 72 15 [1,5,0,8,10,2,9,0,3,4] [14,13] [] t221229 = true := by
  decide +kernel
def t221228 : CertTree := (.conflictDup 0 3 7 10)
theorem t221228_ok : checkTreeNode 11 72 15 [1,5,14,8,9,2,10,13,3,4] [] [] t221228 = true := by
  decide +kernel
def t221227 : CertTree := (.branch false t226216 [(2,t226217)])
theorem t221227_ok : checkTreeNode 11 72 15 [1,5,0,8,9,2,10,13,3,4] [14] [] t221227 = true := by
  dsimp only [t221227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226216_ok,t226217_ok]
  decide +kernel
def t221226 : CertTree := (.conflictDup 4 7 7 10)
theorem t221226_ok : checkTreeNode 11 72 15 [1,5,0,8,9,2,10,14,3,4] [13] [] t221226 = true := by
  decide +kernel
def t221225 : CertTree := (.conflictDup 1 3 3 6)
theorem t221225_ok : checkTreeNode 11 72 15 [1,5,14,8,9,2,10,0,3,4] [13] [] t221225 = true := by
  decide +kernel
def t221224 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t221224_ok : checkTreeNode 11 72 15 [1,5,0,8,9,2,10,0,3,4] [14,13] [] t221224 = true := by
  decide +kernel
def t209788 : CertTree := (.conflictDup 4 6 7 10)
theorem t209788_ok : checkTreeNode 11 72 14 [1,5,0,9,13,2,10,8,3,4] [] [] t209788 = true := by
  decide +kernel
def t209787 : CertTree := (.conflictDup 1 3 6 8)
theorem t209787_ok : checkTreeNode 11 72 14 [1,5,13,9,0,2,10,8,3,4] [] [] t209787 = true := by
  decide +kernel
def t209786 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t209786_ok : checkTreeNode 11 72 14 [1,5,0,9,0,2,10,8,3,4] [13] [] t209786 = true := by
  decide +kernel
def t209785 : CertTree := (.conflictDup 5 7 7 10)
theorem t209785_ok : checkTreeNode 11 72 14 [1,5,0,9,10,2,13,8,3,4] [] [] t209785 = true := by
  decide +kernel
def t209784 : CertTree := (.conflictDup 0 3 3 5)
theorem t209784_ok : checkTreeNode 11 72 14 [1,5,13,9,10,2,0,8,3,4] [] [] t209784 = true := by
  decide +kernel
def t209783 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t209783_ok : checkTreeNode 11 72 14 [1,5,0,9,10,2,0,8,3,4] [13] [] t209783 = true := by
  decide +kernel
def t209782 : CertTree := (.conflictDup 3 5 6 10)
theorem t209782_ok : checkTreeNode 11 72 14 [1,5,0,11,13,2,8,9,3,4] [] [] t209782 = true := by
  decide +kernel
def t209781 : CertTree := (.conflictDup 2 4 6 10)
theorem t209781_ok : checkTreeNode 11 72 14 [1,5,13,11,0,2,8,9,3,4] [] [] t209781 = true := by
  decide +kernel
def t209780 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t209780_ok : checkTreeNode 11 72 14 [1,5,0,11,0,2,8,9,3,4] [13] [] t209780 = true := by
  decide +kernel
def t209779 : CertTree := (.conflictDup 3 5 6 8)
theorem t209779_ok : checkTreeNode 11 72 14 [1,5,0,12,9,2,8,13,3,4] [] [] t209779 = true := by
  decide +kernel
def t209778 : CertTree := (.conflictDup 0 3 4 7)
theorem t209778_ok : checkTreeNode 11 72 14 [1,5,13,12,9,2,8,0,3,4] [] [] t209778 = true := by
  decide +kernel
def t209777 : CertTree := (.dual 1 [] [])
theorem t209777_ok : checkTreeNode 11 72 14 [1,5,0,12,9,2,8,0,3,4] [13] [] t209777 = true := by
  decide +kernel
def t209776 : CertTree := (.branch false t221243 [(3,t221244)])
theorem t209776_ok : checkTreeNode 11 72 14 [1,5,12,0,9,2,8,13,3,4] [] [] t209776 = true := by
  dsimp only [t209776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221243_ok,t221244_ok]
  decide +kernel
def t209775 : CertTree := (.branch false t221241 [(7,t221242)])
theorem t209775_ok : checkTreeNode 11 72 14 [1,5,12,13,9,2,8,0,3,4] [] [] t209775 = true := by
  dsimp only [t209775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221241_ok,t221242_ok]
  decide +kernel
def t209774 : CertTree := (.dual 1 [] [])
theorem t209774_ok : checkTreeNode 11 72 14 [1,5,12,0,9,2,8,0,3,4] [13] [] t209774 = true := by
  decide +kernel
def t209773 : CertTree := (.conflictDup 2 4 7 10)
theorem t209773_ok : checkTreeNode 11 72 14 [1,5,11,9,12,2,8,13,3,4] [] [] t209773 = true := by
  decide +kernel
def t209772 : CertTree := (.advance 4 6 t221240)
theorem t209772_ok : checkTreeNode 11 72 14 [1,5,11,9,12,2,8,0,3,4] [13] [] t209772 = true := by
  dsimp only [t209772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221240_ok]
  decide +kernel
def t209771 : CertTree := (.conflictDup 2 4 7 10)
theorem t209771_ok : checkTreeNode 11 72 14 [1,5,11,9,0,2,8,13,3,4] [12] [] t209771 = true := by
  decide +kernel
def t209770 : CertTree := (.branch false t221238 [(7,t221239)])
theorem t209770_ok : checkTreeNode 11 72 14 [1,5,11,9,13,2,8,0,3,4] [12] [] t209770 = true := by
  dsimp only [t209770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221238_ok,t221239_ok]
  decide +kernel
def t209769 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t209769_ok : checkTreeNode 11 72 14 [1,5,11,9,0,2,8,0,3,4] [13,12] [] t209769 = true := by
  decide +kernel
def t209768 : CertTree := (.branch false t221236 [(2,t221237)])
theorem t209768_ok : checkTreeNode 11 72 14 [1,5,0,11,8,2,13,9,3,4] [] [] t209768 = true := by
  dsimp only [t209768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221236_ok,t221237_ok]
  decide +kernel
def t209767 : CertTree := (.conflictDup 0 3 3 5)
theorem t209767_ok : checkTreeNode 11 72 14 [1,5,13,11,8,2,0,9,3,4] [] [] t209767 = true := by
  decide +kernel
def t209766 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t209766_ok : checkTreeNode 11 72 14 [1,5,0,11,8,2,0,9,3,4] [13] [] t209766 = true := by
  decide +kernel
def t209765 : CertTree := (.conflictDup 3 5 7 10)
theorem t209765_ok : checkTreeNode 11 72 14 [1,5,0,12,8,2,9,13,3,4] [] [] t209765 = true := by
  decide +kernel
def t209764 : CertTree := (.conflictDup 0 3 4 7)
theorem t209764_ok : checkTreeNode 11 72 14 [1,5,13,12,8,2,9,0,3,4] [] [] t209764 = true := by
  decide +kernel
def t209763 : CertTree := (.dual 1 [] [])
theorem t209763_ok : checkTreeNode 11 72 14 [1,5,0,12,8,2,9,0,3,4] [13] [] t209763 = true := by
  decide +kernel
def t209762 : CertTree := (.branch false t221234 [(3,t221235)])
theorem t209762_ok : checkTreeNode 11 72 14 [1,5,12,0,8,2,9,13,3,4] [] [] t209762 = true := by
  dsimp only [t209762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221234_ok,t221235_ok]
  decide +kernel
def t209761 : CertTree := (.branch false t221232 [(7,t221233)])
theorem t209761_ok : checkTreeNode 11 72 14 [1,5,12,13,8,2,9,0,3,4] [] [] t209761 = true := by
  dsimp only [t209761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221232_ok,t221233_ok]
  decide +kernel
def t209760 : CertTree := (.dual 1 [] [])
theorem t209760_ok : checkTreeNode 11 72 14 [1,5,12,0,8,2,9,0,3,4] [13] [] t209760 = true := by
  decide +kernel
def t209759 : CertTree := (.conflictDup 3 6 7 10)
theorem t209759_ok : checkTreeNode 11 72 14 [1,5,0,8,10,2,9,13,3,4] [] [] t209759 = true := by
  decide +kernel
def t209758 : CertTree := (.conflictDup 2 4 4 7)
theorem t209758_ok : checkTreeNode 11 72 14 [1,5,13,8,10,2,9,0,3,4] [] [] t209758 = true := by
  decide +kernel
def t209757 : CertTree := (.branch false t221229 [(2,t221230),(7,t221231)])
theorem t209757_ok : checkTreeNode 11 72 14 [1,5,0,8,10,2,9,0,3,4] [13] [] t209757 = true := by
  dsimp only [t209757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221229_ok,t221230_ok,t221231_ok]
  decide +kernel
def t209756 : CertTree := (.conflictDup 0 3 7 9)
theorem t209756_ok : checkTreeNode 11 72 14 [1,5,10,8,0,2,9,13,3,4] [12] [] t209756 = true := by
  decide +kernel
def t209755 : CertTree := (.conflictDup 0 4 4 7)
theorem t209755_ok : checkTreeNode 11 72 14 [1,5,10,8,13,2,9,0,3,4] [12] [] t209755 = true := by
  decide +kernel
def t209754 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t209754_ok : checkTreeNode 11 72 14 [1,5,10,8,0,2,9,0,3,4] [13,12] [] t209754 = true := by
  decide +kernel
def t209753 : CertTree := (.branch false t221227 [(2,t221228)])
theorem t209753_ok : checkTreeNode 11 72 14 [1,5,0,8,9,2,10,13,3,4] [] [] t209753 = true := by
  dsimp only [t209753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221227_ok,t221228_ok]
  decide +kernel
def t209752 : CertTree := (.conflictDup 2 4 4 7)
theorem t209752_ok : checkTreeNode 11 72 14 [1,5,13,8,9,2,10,0,3,4] [] [] t209752 = true := by
  decide +kernel
def t209751 : CertTree := (.branch false t221224 [(2,t221225),(7,t221226)])
theorem t209751_ok : checkTreeNode 11 72 14 [1,5,0,8,9,2,10,0,3,4] [13] [] t209751 = true := by
  dsimp only [t209751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221224_ok,t221225_ok,t221226_ok]
  decide +kernel
def t187553 : CertTree := (.branch false t209786 [(2,t209787),(4,t209788)])
theorem t187553_ok : checkTreeNode 11 72 13 [1,5,0,9,0,2,10,8,3,4] [] [] t187553 = true := by
  dsimp only [t187553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209786_ok,t209787_ok,t209788_ok]
  decide +kernel
def t187552 : CertTree := (.branch false t209783 [(2,t209784),(6,t209785)])
theorem t187552_ok : checkTreeNode 11 72 13 [1,5,0,9,10,2,0,8,3,4] [] [] t187552 = true := by
  dsimp only [t187552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209783_ok,t209784_ok,t209785_ok]
  decide +kernel
def t187551 : CertTree := (.branch false t209780 [(2,t209781),(4,t209782)])
theorem t187551_ok : checkTreeNode 11 72 13 [1,5,0,11,0,2,8,9,3,4] [] [] t187551 = true := by
  dsimp only [t187551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209780_ok,t209781_ok,t209782_ok]
  decide +kernel
def t187550 : CertTree := (.conflictDup 4 7 7 10)
theorem t187550_ok : checkTreeNode 11 72 13 [1,5,0,0,9,2,8,12,3,4] [] [] t187550 = true := by
  decide +kernel
def t187549 : CertTree := (.branch false t209777 [(2,t209778),(7,t209779)])
theorem t187549_ok : checkTreeNode 11 72 13 [1,5,0,12,9,2,8,0,3,4] [] [] t187549 = true := by
  dsimp only [t187549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209777_ok,t209778_ok,t209779_ok]
  decide +kernel
def t187548 : CertTree := (.branch false t209774 [(3,t209775),(7,t209776)])
theorem t187548_ok : checkTreeNode 11 72 13 [1,5,12,0,9,2,8,0,3,4] [] [] t187548 = true := by
  dsimp only [t187548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209774_ok,t209775_ok,t209776_ok]
  decide +kernel
def t187547 : CertTree := (.dual 1 [(1,p 0x21081218c6)] [])
theorem t187547_ok : checkTreeNode 11 72 13 [1,5,0,0,9,2,8,0,3,4] [12] [] t187547 = true := by
  decide +kernel
def t187546 : CertTree := (.conflictDup 4 6 7 9)
theorem t187546_ok : checkTreeNode 11 72 13 [1,5,0,9,12,2,8,11,3,4] [] [] t187546 = true := by
  decide +kernel
def t187545 : CertTree := (.conflictDup 0 3 7 10)
theorem t187545_ok : checkTreeNode 11 72 13 [1,5,12,9,0,2,8,11,3,4] [] [] t187545 = true := by
  decide +kernel
def t187544 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t187544_ok : checkTreeNode 11 72 13 [1,5,0,9,0,2,8,11,3,4] [12] [] t187544 = true := by
  decide +kernel
def t187543 : CertTree := (.conflictDup 3 5 6 8)
theorem t187543_ok : checkTreeNode 11 72 13 [1,5,0,9,11,2,8,12,3,4] [] [] t187543 = true := by
  decide +kernel
def t187542 : CertTree := (.conflictDup 2 4 4 7)
theorem t187542_ok : checkTreeNode 11 72 13 [1,5,12,9,11,2,8,0,3,4] [] [] t187542 = true := by
  decide +kernel
def t187541 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t187541_ok : checkTreeNode 11 72 13 [1,5,0,9,11,2,8,0,3,4] [12] [] t187541 = true := by
  decide +kernel
def t187540 : CertTree := (.conflictDup 2 4 6 8)
theorem t187540_ok : checkTreeNode 11 72 13 [1,5,11,9,0,2,8,12,3,4] [] [] t187540 = true := by
  decide +kernel
def t187539 : CertTree := (.branch false t209772 [(7,t209773)])
theorem t187539_ok : checkTreeNode 11 72 13 [1,5,11,9,12,2,8,0,3,4] [] [] t187539 = true := by
  dsimp only [t187539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209772_ok,t209773_ok]
  decide +kernel
def t187538 : CertTree := (.branch false t209769 [(4,t209770),(7,t209771)])
theorem t187538_ok : checkTreeNode 11 72 13 [1,5,11,9,0,2,8,0,3,4] [12] [] t187538 = true := by
  dsimp only [t187538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209769_ok,t209770_ok,t209771_ok]
  decide +kernel
def t187537 : CertTree := (.conflictDup 0 3 7 9)
theorem t187537_ok : checkTreeNode 11 72 13 [1,5,9,0,11,2,8,12,3,4] [] [] t187537 = true := by
  decide +kernel
def t187536 : CertTree := (.conflictDup 2 4 4 7)
theorem t187536_ok : checkTreeNode 11 72 13 [1,5,9,12,11,2,8,0,3,4] [] [] t187536 = true := by
  decide +kernel
def t187535 : CertTree := (.dual 9 [(1,p 0x54a41c420c2c420c2104),(2,p 0x84202108)] [])
theorem t187535_ok : checkTreeNode 11 72 13 [1,5,9,0,11,2,8,0,3,4] [12] [] t187535 = true := by
  decide +kernel
def t187534 : CertTree := (.conflictDup 0 3 7 9)
theorem t187534_ok : checkTreeNode 11 72 13 [1,5,9,11,0,2,8,12,3,4] [] [] t187534 = true := by
  decide +kernel
def t187533 : CertTree := (.conflictDup 1 3 4 6)
theorem t187533_ok : checkTreeNode 11 72 13 [1,5,9,11,12,2,8,0,3,4] [] [] t187533 = true := by
  decide +kernel
def t187532 : CertTree := (.dual 10 [(1,p 0x2a520e25061e3948),(2,p 0x8420314a)] [])
theorem t187532_ok : checkTreeNode 11 72 13 [1,5,9,11,0,2,8,0,3,4] [12] [] t187532 = true := by
  decide +kernel
def t187531 : CertTree := (.branch false t209766 [(2,t209767),(6,t209768)])
theorem t187531_ok : checkTreeNode 11 72 13 [1,5,0,11,8,2,0,9,3,4] [] [] t187531 = true := by
  dsimp only [t187531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209766_ok,t209767_ok,t209768_ok]
  decide +kernel
def t187530 : CertTree := (.conflictDup 4 7 7 10)
theorem t187530_ok : checkTreeNode 11 72 13 [1,5,0,0,8,2,9,12,3,4] [] [] t187530 = true := by
  decide +kernel
def t187529 : CertTree := (.branch false t209763 [(2,t209764),(7,t209765)])
theorem t187529_ok : checkTreeNode 11 72 13 [1,5,0,12,8,2,9,0,3,4] [] [] t187529 = true := by
  dsimp only [t187529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209763_ok,t209764_ok,t209765_ok]
  decide +kernel
def t187528 : CertTree := (.branch false t209760 [(3,t209761),(7,t209762)])
theorem t187528_ok : checkTreeNode 11 72 13 [1,5,12,0,8,2,9,0,3,4] [] [] t187528 = true := by
  dsimp only [t187528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209760_ok,t209761_ok,t209762_ok]
  decide +kernel
def t187527 : CertTree := (.dual 10000 [(3333,p 0x14840b1c318818c2),(3334,p 0x2108)] [])
theorem t187527_ok : checkTreeNode 11 72 13 [1,5,0,0,8,2,9,0,3,4] [12] [] t187527 = true := by
  decide +kernel
def t187526 : CertTree := (.conflictDup 5 7 7 9)
theorem t187526_ok : checkTreeNode 11 72 13 [1,5,0,9,8,2,12,11,3,4] [] [] t187526 = true := by
  decide +kernel
def t187525 : CertTree := (.conflictDup 0 3 7 10)
theorem t187525_ok : checkTreeNode 11 72 13 [1,5,12,9,8,2,0,11,3,4] [] [] t187525 = true := by
  decide +kernel
def t187524 : CertTree := (.dual 2 [(1,p 0xf1ce60e18c4)] [])
theorem t187524_ok : checkTreeNode 11 72 13 [1,5,0,9,8,2,0,11,3,4] [12] [] t187524 = true := by
  decide +kernel
def t187523 : CertTree := (.conflictDup 3 6 7 10)
theorem t187523_ok : checkTreeNode 11 72 13 [1,5,0,9,8,2,11,12,3,4] [] [] t187523 = true := by
  decide +kernel
def t187522 : CertTree := (.conflictDup 2 4 4 7)
theorem t187522_ok : checkTreeNode 11 72 13 [1,5,12,9,8,2,11,0,3,4] [] [] t187522 = true := by
  decide +kernel
def t187521 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t187521_ok : checkTreeNode 11 72 13 [1,5,0,9,8,2,11,0,3,4] [12] [] t187521 = true := by
  decide +kernel
def t187520 : CertTree := (.conflictDup 0 3 7 9)
theorem t187520_ok : checkTreeNode 11 72 13 [1,5,9,0,8,2,11,12,3,4] [] [] t187520 = true := by
  decide +kernel
def t187519 : CertTree := (.conflictDup 2 4 4 7)
theorem t187519_ok : checkTreeNode 11 72 13 [1,5,9,12,8,2,11,0,3,4] [] [] t187519 = true := by
  decide +kernel
def t187518 : CertTree := (.dual 2 [(2,p 0x4210)] [])
theorem t187518_ok : checkTreeNode 11 72 13 [1,5,9,0,8,2,11,0,3,4] [12] [] t187518 = true := by
  decide +kernel
def t187517 : CertTree := (.conflictDup 3 5 7 10)
theorem t187517_ok : checkTreeNode 11 72 13 [1,5,9,11,8,2,0,12,3,4] [] [] t187517 = true := by
  decide +kernel
def t187516 : CertTree := (.conflictDup 1 3 5 7)
theorem t187516_ok : checkTreeNode 11 72 13 [1,5,9,11,8,2,12,0,3,4] [] [] t187516 = true := by
  decide +kernel
def t187515 : CertTree := (.dual 9999 [(3333,p 0xa9e39cc)] [])
theorem t187515_ok : checkTreeNode 11 72 13 [1,5,9,11,8,2,0,0,3,4] [12] [] t187515 = true := by
  decide +kernel
def t187514 : CertTree := (.conflictDup 3 6 6 9)
theorem t187514_ok : checkTreeNode 11 72 13 [1,5,0,8,12,2,9,10,3,4] [] [] t187514 = true := by
  decide +kernel
def t187513 : CertTree := (.conflictDup 1 3 7 10)
theorem t187513_ok : checkTreeNode 11 72 13 [1,5,12,8,0,2,9,10,3,4] [] [] t187513 = true := by
  decide +kernel
def t187512 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t187512_ok : checkTreeNode 11 72 13 [1,5,0,8,0,2,9,10,3,4] [12] [] t187512 = true := by
  decide +kernel
def t187511 : CertTree := (.branch false t209757 [(2,t209758),(7,t209759)])
theorem t187511_ok : checkTreeNode 11 72 13 [1,5,0,8,10,2,9,0,3,4] [] [] t187511 = true := by
  dsimp only [t187511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209757_ok,t209758_ok,t209759_ok]
  decide +kernel
def t187510 : CertTree := (.conflictDup 1 3 7 9)
theorem t187510_ok : checkTreeNode 11 72 13 [1,5,10,8,0,2,9,12,3,4] [] [] t187510 = true := by
  decide +kernel
def t187509 : CertTree := (.conflictDup 1 4 4 7)
theorem t187509_ok : checkTreeNode 11 72 13 [1,5,10,8,12,2,9,0,3,4] [] [] t187509 = true := by
  decide +kernel
def t187508 : CertTree := (.branch false t209754 [(4,t209755),(7,t209756)])
theorem t187508_ok : checkTreeNode 11 72 13 [1,5,10,8,0,2,9,0,3,4] [12] [] t187508 = true := by
  dsimp only [t187508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209754_ok,t209755_ok,t209756_ok]
  decide +kernel
def t187507 : CertTree := (.branch false t209751 [(2,t209752),(7,t209753)])
theorem t187507_ok : checkTreeNode 11 72 13 [1,5,0,8,9,2,10,0,3,4] [] [] t187507 = true := by
  dsimp only [t187507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209751_ok,t209752_ok,t209753_ok]
  decide +kernel
def t187506 : CertTree := (.conflictDup 3 6 7 10)
theorem t187506_ok : checkTreeNode 11 72 13 [1,5,10,8,9,2,0,12,3,4] [] [] t187506 = true := by
  decide +kernel
def t187505 : CertTree := (.conflictDup 1 4 4 7)
theorem t187505_ok : checkTreeNode 11 72 13 [1,5,10,8,9,2,12,0,3,4] [] [] t187505 = true := by
  decide +kernel
def t187504 : CertTree := (.dual 9999 [(3333,p 0xa9e39cc)] [])
theorem t187504_ok : checkTreeNode 11 72 13 [1,5,10,8,9,2,0,0,3,4] [12] [] t187504 = true := by
  decide +kernel
def t187503 : CertTree := (.conflictDup 0 4 6 9)
theorem t187503_ok : checkTreeNode 11 72 13 [1,5,8,10,0,2,9,12,3,4] [] [] t187503 = true := by
  decide +kernel
def t187502 : CertTree := (.conflictDup 1 4 4 7)
theorem t187502_ok : checkTreeNode 11 72 13 [1,5,8,10,12,2,9,0,3,4] [] [] t187502 = true := by
  decide +kernel
def t187501 : CertTree := (.dual 10000 [(3333,p 0xa420314a),(3334,p 0x294a)] [])
theorem t187501_ok : checkTreeNode 11 72 13 [1,5,8,10,0,2,9,0,3,4] [12] [] t187501 = true := by
  decide +kernel
def t187500 : CertTree := (.conflictDup 3 5 7 10)
theorem t187500_ok : checkTreeNode 11 72 13 [1,5,8,10,9,2,0,12,3,4] [] [] t187500 = true := by
  decide +kernel
def t187499 : CertTree := (.conflictDup 0 3 5 7)
theorem t187499_ok : checkTreeNode 11 72 13 [1,5,8,10,9,2,12,0,3,4] [] [] t187499 = true := by
  decide +kernel
def t187498 : CertTree := (.dual 9999 [(3333,p 0xa9e39cc)] [])
theorem t187498_ok : checkTreeNode 11 72 13 [1,5,8,10,9,2,0,0,3,4] [12] [] t187498 = true := by
  decide +kernel
def t156638 : CertTree := (.advance 5 7 t187553)
theorem t156638_ok : checkTreeNode 11 72 12 [1,5,0,9,0,2,10,8,3,4] [] [] t156638 = true := by
  dsimp only [t156638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187553_ok]
  decide +kernel
def t156637 : CertTree := (.advance 4 6 t187552)
theorem t156637_ok : checkTreeNode 11 72 12 [1,5,0,9,10,2,0,8,3,4] [] [] t156637 = true := by
  dsimp only [t156637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187552_ok]
  decide +kernel
def t156636 : CertTree := (.dual 1 [(1,p 0x1218c6)] [])
theorem t156636_ok : checkTreeNode 11 72 12 [1,5,0,0,11,2,8,9,3,4] [] [] t156636 = true := by
  decide +kernel
def t156635 : CertTree := (.advance 7 9 t187551)
theorem t156635_ok : checkTreeNode 11 72 12 [1,5,0,11,0,2,8,9,3,4] [] [] t156635 = true := by
  dsimp only [t156635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187551_ok]
  decide +kernel
def t156634 : CertTree := (.conflictDup 1 3 7 10)
theorem t156634_ok : checkTreeNode 11 72 12 [1,5,11,0,0,2,8,9,3,4] [] [] t156634 = true := by
  decide +kernel
def t156633 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t156633_ok : checkTreeNode 11 72 12 [1,5,0,0,0,2,8,9,3,4] [11] [] t156633 = true := by
  decide +kernel
def t156632 : CertTree := (.branch false t187547 [(2,t187548),(3,t187549),(7,t187550)])
theorem t156632_ok : checkTreeNode 11 72 12 [1,5,0,0,9,2,8,0,3,4] [] [] t156632 = true := by
  dsimp only [t156632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187547_ok,t187548_ok,t187549_ok,t187550_ok]
  decide +kernel
def t156631 : CertTree := (.branch false t187544 [(2,t187545),(4,t187546)])
theorem t156631_ok : checkTreeNode 11 72 12 [1,5,0,9,0,2,8,11,3,4] [] [] t156631 = true := by
  dsimp only [t156631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187544_ok,t187545_ok,t187546_ok]
  decide +kernel
def t156630 : CertTree := (.branch false t187541 [(2,t187542),(7,t187543)])
theorem t156630_ok : checkTreeNode 11 72 12 [1,5,0,9,11,2,8,0,3,4] [] [] t156630 = true := by
  dsimp only [t156630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187541_ok,t187542_ok,t187543_ok]
  decide +kernel
def t156629 : CertTree := (.branch false t187538 [(4,t187539),(7,t187540)])
theorem t156629_ok : checkTreeNode 11 72 12 [1,5,11,9,0,2,8,0,3,4] [] [] t156629 = true := by
  dsimp only [t156629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187538_ok,t187539_ok,t187540_ok]
  decide +kernel
def t156628 : CertTree := (.dual 9998 [(833,p 0x2a520e29061e394824418820c2),(2500,p 0x10840629418c6)] [])
theorem t156628_ok : checkTreeNode 11 72 12 [1,5,0,9,0,2,8,0,3,4] [11] [] t156628 = true := by
  decide +kernel
def t156627 : CertTree := (.conflictDup 1 3 7 9)
theorem t156627_ok : checkTreeNode 11 72 12 [1,5,9,0,0,2,8,11,3,4] [] [] t156627 = true := by
  decide +kernel
def t156626 : CertTree := (.branch false t187535 [(3,t187536),(7,t187537)])
theorem t156626_ok : checkTreeNode 11 72 12 [1,5,9,0,11,2,8,0,3,4] [] [] t156626 = true := by
  dsimp only [t156626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187535_ok,t187536_ok,t187537_ok]
  decide +kernel
def t156625 : CertTree := (.branch false t187532 [(4,t187533),(7,t187534)])
theorem t156625_ok : checkTreeNode 11 72 12 [1,5,9,11,0,2,8,0,3,4] [] [] t156625 = true := by
  dsimp only [t156625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187532_ok,t187533_ok,t187534_ok]
  decide +kernel
def t156624 : CertTree := (.dual 2 [(1,p 0x25081a2108)] [])
theorem t156624_ok : checkTreeNode 11 72 12 [1,5,9,0,0,2,8,0,3,4] [11] [] t156624 = true := by
  decide +kernel
def t156623 : CertTree := (.dual 1 [(1,p 0x1218c6)] [])
theorem t156623_ok : checkTreeNode 11 72 12 [1,5,0,0,8,2,11,9,3,4] [] [] t156623 = true := by
  decide +kernel
def t156622 : CertTree := (.advance 7 9 t187531)
theorem t156622_ok : checkTreeNode 11 72 12 [1,5,0,11,8,2,0,9,3,4] [] [] t156622 = true := by
  dsimp only [t156622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187531_ok]
  decide +kernel
def t156621 : CertTree := (.conflictDup 1 3 7 10)
theorem t156621_ok : checkTreeNode 11 72 12 [1,5,11,0,8,2,0,9,3,4] [] [] t156621 = true := by
  decide +kernel
def t156620 : CertTree := (.dual 10000 [(3333,p 0x78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t156620_ok : checkTreeNode 11 72 12 [1,5,0,0,8,2,0,9,3,4] [11] [] t156620 = true := by
  decide +kernel
def t156619 : CertTree := (.branch false t187527 [(2,t187528),(3,t187529),(7,t187530)])
theorem t156619_ok : checkTreeNode 11 72 12 [1,5,0,0,8,2,9,0,3,4] [] [] t156619 = true := by
  dsimp only [t156619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187527_ok,t187528_ok,t187529_ok,t187530_ok]
  decide +kernel
def t156618 : CertTree := (.branch false t187524 [(2,t187525),(6,t187526)])
theorem t156618_ok : checkTreeNode 11 72 12 [1,5,0,9,8,2,0,11,3,4] [] [] t156618 = true := by
  dsimp only [t156618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187524_ok,t187525_ok,t187526_ok]
  decide +kernel
def t156617 : CertTree := (.branch false t187521 [(2,t187522),(7,t187523)])
theorem t156617_ok : checkTreeNode 11 72 12 [1,5,0,9,8,2,11,0,3,4] [] [] t156617 = true := by
  dsimp only [t156617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187521_ok,t187522_ok,t187523_ok]
  decide +kernel
def t156616 : CertTree := (.conflictDup 0 3 3 5)
theorem t156616_ok : checkTreeNode 11 72 12 [1,5,11,9,8,2,0,0,3,4] [] [] t156616 = true := by
  decide +kernel
def t156615 : CertTree := (.dual 3 [(1,p 0xa9e39cc1c318818c2)] [])
theorem t156615_ok : checkTreeNode 11 72 12 [1,5,0,9,8,2,0,0,3,4] [11] [] t156615 = true := by
  decide +kernel
def t156614 : CertTree := (.conflictDup 1 3 7 9)
theorem t156614_ok : checkTreeNode 11 72 12 [1,5,9,0,8,2,0,11,3,4] [] [] t156614 = true := by
  decide +kernel
def t156613 : CertTree := (.branch false t187518 [(3,t187519),(7,t187520)])
theorem t156613_ok : checkTreeNode 11 72 12 [1,5,9,0,8,2,11,0,3,4] [] [] t156613 = true := by
  dsimp only [t156613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187518_ok,t187519_ok,t187520_ok]
  decide +kernel
def t156612 : CertTree := (.branch false t187515 [(6,t187516),(7,t187517)])
theorem t156612_ok : checkTreeNode 11 72 12 [1,5,9,11,8,2,0,0,3,4] [] [] t156612 = true := by
  dsimp only [t156612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187515_ok,t187516_ok,t187517_ok]
  decide +kernel
def t156611 : CertTree := (.dual 9 [(1,p 0xa9e39cc1ce51a2906),(2,p 0x153c73982908)] [])
theorem t156611_ok : checkTreeNode 11 72 12 [1,5,9,0,8,2,0,0,3,4] [11] [] t156611 = true := by
  decide +kernel
def t156610 : CertTree := (.branch false t187512 [(2,t187513),(4,t187514)])
theorem t156610_ok : checkTreeNode 11 72 12 [1,5,0,8,0,2,9,10,3,4] [] [] t156610 = true := by
  dsimp only [t156610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187512_ok,t187513_ok,t187514_ok]
  decide +kernel
def t156609 : CertTree := (.advance 4 6 t187511)
theorem t156609_ok : checkTreeNode 11 72 12 [1,5,0,8,10,2,9,0,3,4] [] [] t156609 = true := by
  dsimp only [t156609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187511_ok]
  decide +kernel
def t156608 : CertTree := (.branch false t187508 [(4,t187509),(7,t187510)])
theorem t156608_ok : checkTreeNode 11 72 12 [1,5,10,8,0,2,9,0,3,4] [] [] t156608 = true := by
  dsimp only [t156608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187508_ok,t187509_ok,t187510_ok]
  decide +kernel
def t156607 : CertTree := (.advance 5 7 t187507)
theorem t156607_ok : checkTreeNode 11 72 12 [1,5,0,8,9,2,10,0,3,4] [] [] t156607 = true := by
  dsimp only [t156607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187507_ok]
  decide +kernel
def t156606 : CertTree := (.branch false t187504 [(6,t187505),(7,t187506)])
theorem t156606_ok : checkTreeNode 11 72 12 [1,5,10,8,9,2,0,0,3,4] [] [] t156606 = true := by
  dsimp only [t156606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187504_ok,t187505_ok,t187506_ok]
  decide +kernel
def t156605 : CertTree := (.conflictDup 1 3 7 9)
theorem t156605_ok : checkTreeNode 11 72 12 [1,5,9,8,0,2,10,11,3,4] [] [] t156605 = true := by
  decide +kernel
def t156604 : CertTree := (.conflictDup 0 4 4 7)
theorem t156604_ok : checkTreeNode 11 72 12 [1,5,9,8,11,2,10,0,3,4] [] [] t156604 = true := by
  decide +kernel
def t156603 : CertTree := (.dual 2 [(1,p 0x9420314a)] [])
theorem t156603_ok : checkTreeNode 11 72 12 [1,5,9,8,0,2,10,0,3,4] [11] [] t156603 = true := by
  decide +kernel
def t156602 : CertTree := (.conflictDup 3 5 7 10)
theorem t156602_ok : checkTreeNode 11 72 12 [1,5,9,8,10,2,0,11,3,4] [] [] t156602 = true := by
  decide +kernel
def t156601 : CertTree := (.conflictDup 0 4 4 7)
theorem t156601_ok : checkTreeNode 11 72 12 [1,5,9,8,10,2,11,0,3,4] [] [] t156601 = true := by
  decide +kernel
def t156600 : CertTree := (.dual 9 [(1,p 0x153c739839ca),(2,p 0xa9e39cc)] [])
theorem t156600_ok : checkTreeNode 11 72 12 [1,5,9,8,10,2,0,0,3,4] [11] [] t156600 = true := by
  decide +kernel
def t156599 : CertTree := (.conflictDup 1 4 6 9)
theorem t156599_ok : checkTreeNode 11 72 12 [1,5,8,10,0,2,11,9,3,4] [] [] t156599 = true := by
  decide +kernel
def t156598 : CertTree := (.conflictDup 1 3 4 6)
theorem t156598_ok : checkTreeNode 11 72 12 [1,5,8,10,11,2,0,9,3,4] [] [] t156598 = true := by
  decide +kernel
def t156597 : CertTree := (.dual 10003 [(667,p 0x1528e61e3148),(2000,p 0xf1ce61a2948)] [])
theorem t156597_ok : checkTreeNode 11 72 12 [1,5,8,10,0,2,0,9,3,4] [11] [] t156597 = true := by
  decide +kernel
def t156596 : CertTree := (.branch false t187501 [(4,t187502),(7,t187503)])
theorem t156596_ok : checkTreeNode 11 72 12 [1,5,8,10,0,2,9,0,3,4] [] [] t156596 = true := by
  dsimp only [t156596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187501_ok,t187502_ok,t187503_ok]
  decide +kernel
def t156595 : CertTree := (.branch false t187498 [(6,t187499),(7,t187500)])
theorem t156595_ok : checkTreeNode 11 72 12 [1,5,8,10,9,2,0,0,3,4] [] [] t156595 = true := by
  dsimp only [t156595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187498_ok,t187499_ok,t187500_ok]
  decide +kernel
def t156594 : CertTree := (.conflictDup 0 3 7 9)
theorem t156594_ok : checkTreeNode 11 72 12 [1,5,8,9,0,2,10,11,3,4] [] [] t156594 = true := by
  decide +kernel
def t156593 : CertTree := (.conflictDup 0 4 4 7)
theorem t156593_ok : checkTreeNode 11 72 12 [1,5,8,9,11,2,10,0,3,4] [] [] t156593 = true := by
  decide +kernel
def t156592 : CertTree := (.dual 3 [(1,p 0x29081a2948)] [])
theorem t156592_ok : checkTreeNode 11 72 12 [1,5,8,9,0,2,10,0,3,4] [11] [] t156592 = true := by
  decide +kernel
def t156591 : CertTree := (.conflictDup 0 3 7 9)
theorem t156591_ok : checkTreeNode 11 72 12 [1,5,8,9,10,2,0,11,3,4] [] [] t156591 = true := by
  decide +kernel
def t156590 : CertTree := (.conflictDup 1 3 5 7)
theorem t156590_ok : checkTreeNode 11 72 12 [1,5,8,9,10,2,11,0,3,4] [] [] t156590 = true := by
  decide +kernel
def t156589 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t156589_ok : checkTreeNode 11 72 12 [1,5,8,9,10,2,0,0,3,4] [11] [] t156589 = true := by
  decide +kernel
def t119523 : CertTree := (.advance 7 9 t156638)
theorem t119523_ok : checkTreeNode 11 72 11 [1,5,0,9,0,2,10,8,3,4] [] [] t119523 = true := by
  dsimp only [t119523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156638_ok]
  decide +kernel
def t119522 : CertTree := (.advance 7 9 t156637)
theorem t119522_ok : checkTreeNode 11 72 11 [1,5,0,9,10,2,0,8,3,4] [] [] t119522 = true := by
  dsimp only [t119522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156637_ok]
  decide +kernel
def t119521 : CertTree := (.conflictDup 1 3 7 10)
theorem t119521_ok : checkTreeNode 11 72 11 [1,5,10,9,0,2,0,8,3,4] [] [] t119521 = true := by
  decide +kernel
def t119520 : CertTree := (.dual 2 [(1,p 0x1e39cc18a50e18c4)] [])
theorem t119520_ok : checkTreeNode 11 72 11 [1,5,0,9,0,2,0,8,3,4] [10] [] t119520 = true := by
  decide +kernel
def t119519 : CertTree := (.branch false t156633 [(2,t156634),(3,t156635),(4,t156636)])
theorem t119519_ok : checkTreeNode 11 72 11 [1,5,0,0,0,2,8,9,3,4] [] [] t119519 = true := by
  dsimp only [t119519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156633_ok,t156634_ok,t156635_ok,t156636_ok]
  decide +kernel
def t119518 : CertTree := (.advance 4 6 t156632)
theorem t119518_ok : checkTreeNode 11 72 11 [1,5,0,0,9,2,8,0,3,4] [] [] t119518 = true := by
  dsimp only [t119518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156632_ok]
  decide +kernel
def t119517 : CertTree := (.branch false t156628 [(2,t156629),(4,t156630),(7,t156631)])
theorem t119517_ok : checkTreeNode 11 72 11 [1,5,0,9,0,2,8,0,3,4] [] [] t119517 = true := by
  dsimp only [t119517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156628_ok,t156629_ok,t156630_ok,t156631_ok]
  decide +kernel
def t119516 : CertTree := (.branch false t156624 [(3,t156625),(4,t156626),(7,t156627)])
theorem t119516_ok : checkTreeNode 11 72 11 [1,5,9,0,0,2,8,0,3,4] [] [] t119516 = true := by
  dsimp only [t119516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156624_ok,t156625_ok,t156626_ok,t156627_ok]
  decide +kernel
def t119515 : CertTree := (.branch false t156620 [(2,t156621),(3,t156622),(6,t156623)])
theorem t119515_ok : checkTreeNode 11 72 11 [1,5,0,0,8,2,0,9,3,4] [] [] t119515 = true := by
  dsimp only [t119515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156620_ok,t156621_ok,t156622_ok,t156623_ok]
  decide +kernel
def t119514 : CertTree := (.advance 5 7 t156619)
theorem t119514_ok : checkTreeNode 11 72 11 [1,5,0,0,8,2,9,0,3,4] [] [] t119514 = true := by
  dsimp only [t119514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156619_ok]
  decide +kernel
def t119513 : CertTree := (.branch false t156615 [(2,t156616),(6,t156617),(7,t156618)])
theorem t119513_ok : checkTreeNode 11 72 11 [1,5,0,9,8,2,0,0,3,4] [] [] t119513 = true := by
  dsimp only [t119513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156615_ok,t156616_ok,t156617_ok,t156618_ok]
  decide +kernel
def t119512 : CertTree := (.branch false t156611 [(3,t156612),(6,t156613),(7,t156614)])
theorem t119512_ok : checkTreeNode 11 72 11 [1,5,9,0,8,2,0,0,3,4] [] [] t119512 = true := by
  dsimp only [t119512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156611_ok,t156612_ok,t156613_ok,t156614_ok]
  decide +kernel
def t119511 : CertTree := (.conflictDup 5 7 7 9)
theorem t119511_ok : checkTreeNode 11 72 11 [1,5,0,8,0,2,10,9,3,4] [] [] t119511 = true := by
  decide +kernel
def t119510 : CertTree := (.conflictDup 4 6 7 9)
theorem t119510_ok : checkTreeNode 11 72 11 [1,5,0,8,10,2,0,9,3,4] [] [] t119510 = true := by
  decide +kernel
def t119509 : CertTree := (.conflictDup 0 3 7 10)
theorem t119509_ok : checkTreeNode 11 72 11 [1,5,10,8,0,2,0,9,3,4] [] [] t119509 = true := by
  decide +kernel
def t119508 : CertTree := (.dual 2 [(1,p 0x1e39cc18a50e18c4)] [])
theorem t119508_ok : checkTreeNode 11 72 11 [1,5,0,8,0,2,0,9,3,4] [10] [] t119508 = true := by
  decide +kernel
def t119507 : CertTree := (.advance 5 7 t156610)
theorem t119507_ok : checkTreeNode 11 72 11 [1,5,0,8,0,2,9,10,3,4] [] [] t119507 = true := by
  dsimp only [t119507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156610_ok]
  decide +kernel
def t119506 : CertTree := (.advance 5 7 t156609)
theorem t119506_ok : checkTreeNode 11 72 11 [1,5,0,8,10,2,9,0,3,4] [] [] t119506 = true := by
  dsimp only [t119506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156609_ok]
  decide +kernel
def t119505 : CertTree := (.advance 5 7 t156608)
theorem t119505_ok : checkTreeNode 11 72 11 [1,5,10,8,0,2,9,0,3,4] [] [] t119505 = true := by
  dsimp only [t119505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156608_ok]
  decide +kernel
def t119504 : CertTree := (.dual 9 [(1,p 0x2a520e25061e314824418820c2),(1,p 0x10840629418c6),(2,p 0x529418c6)] [])
theorem t119504_ok : checkTreeNode 11 72 11 [1,5,0,8,0,2,9,0,3,4] [10] [] t119504 = true := by
  decide +kernel
def t119503 : CertTree := (.conflictDup 3 5 7 10)
theorem t119503_ok : checkTreeNode 11 72 11 [1,5,0,8,9,2,0,10,3,4] [] [] t119503 = true := by
  decide +kernel
def t119502 : CertTree := (.advance 4 6 t156607)
theorem t119502_ok : checkTreeNode 11 72 11 [1,5,0,8,9,2,10,0,3,4] [] [] t119502 = true := by
  dsimp only [t119502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156607_ok]
  decide +kernel
def t119501 : CertTree := (.advance 4 6 t156606)
theorem t119501_ok : checkTreeNode 11 72 11 [1,5,10,8,9,2,0,0,3,4] [] [] t119501 = true := by
  dsimp only [t119501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156606_ok]
  decide +kernel
def t119500 : CertTree := (.dual 4 [(1,p 0xa9e39cc1c318818c2),(1,p 0x113c739818c6)] [])
theorem t119500_ok : checkTreeNode 11 72 11 [1,5,0,8,9,2,0,0,3,4] [10] [] t119500 = true := by
  decide +kernel
def t119499 : CertTree := (.conflictDup 2 4 7 10)
theorem t119499_ok : checkTreeNode 11 72 11 [1,5,9,8,0,2,0,10,3,4] [] [] t119499 = true := by
  decide +kernel
def t119498 : CertTree := (.branch false t156603 [(4,t156604),(7,t156605)])
theorem t119498_ok : checkTreeNode 11 72 11 [1,5,9,8,0,2,10,0,3,4] [] [] t119498 = true := by
  dsimp only [t119498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156603_ok,t156604_ok,t156605_ok]
  decide +kernel
def t119497 : CertTree := (.branch false t156600 [(6,t156601),(7,t156602)])
theorem t119497_ok : checkTreeNode 11 72 11 [1,5,9,8,10,2,0,0,3,4] [] [] t119497 = true := by
  dsimp only [t119497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156600_ok,t156601_ok,t156602_ok]
  decide +kernel
def t119496 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t119496_ok : checkTreeNode 11 72 11 [1,5,9,8,0,2,0,0,3,4] [10] [] t119496 = true := by
  decide +kernel
def t119495 : CertTree := (.dual 2 [(1,p 0x1e39cc18a50e18c4)] [])
theorem t119495_ok : checkTreeNode 11 72 11 [1,5,0,8,0,2,0,10,3,4] [9] [] t119495 = true := by
  decide +kernel
def t119494 : CertTree := (.dual 10002 [(1429,p 0x2a4a0e21061e314824418820c2),(1428,p 0x10840629418c6)] [])
theorem t119494_ok : checkTreeNode 11 72 11 [1,5,0,8,0,2,10,0,3,4] [9] [] t119494 = true := by
  decide +kernel
def t119493 : CertTree := (.dual 4 [(1,p 0xa9e39cc1c318818c2),(1,p 0x113c739818c6)] [])
theorem t119493_ok : checkTreeNode 11 72 11 [1,5,0,8,10,2,0,0,3,4] [9] [] t119493 = true := by
  decide +kernel
def t119492 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t119492_ok : checkTreeNode 11 72 11 [1,5,10,8,0,2,0,0,3,4] [9] [] t119492 = true := by
  decide +kernel
def t119491 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t119491_ok : checkTreeNode 11 72 11 [1,5,0,8,0,2,0,0,3,4] [10,9] [] t119491 = true := by
  decide +kernel
def t119490 : CertTree := (.conflictDup 5 7 7 9)
theorem t119490_ok : checkTreeNode 11 72 11 [1,5,8,0,0,2,10,9,3,4] [] [] t119490 = true := by
  decide +kernel
def t119489 : CertTree := (.conflictDup 4 6 7 9)
theorem t119489_ok : checkTreeNode 11 72 11 [1,5,8,0,10,2,0,9,3,4] [] [] t119489 = true := by
  decide +kernel
def t119488 : CertTree := (.branch false t156597 [(4,t156598),(6,t156599)])
theorem t119488_ok : checkTreeNode 11 72 11 [1,5,8,10,0,2,0,9,3,4] [] [] t119488 = true := by
  dsimp only [t119488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156597_ok,t156598_ok,t156599_ok]
  decide +kernel
def t119487 : CertTree := (.dual 2 [(1,p 0x839c6922106)] [])
theorem t119487_ok : checkTreeNode 11 72 11 [1,5,8,0,0,2,0,9,3,4] [10] [] t119487 = true := by
  decide +kernel
def t119486 : CertTree := (.conflictDup 1 3 7 9)
theorem t119486_ok : checkTreeNode 11 72 11 [1,5,8,0,0,2,9,10,3,4] [] [] t119486 = true := by
  decide +kernel
def t119485 : CertTree := (.dual 2 [(1,p 0x94202108),(1,p 0x2108)] [])
theorem t119485_ok : checkTreeNode 11 72 11 [1,5,8,0,10,2,9,0,3,4] [] [] t119485 = true := by
  decide +kernel
def t119484 : CertTree := (.advance 5 7 t156596)
theorem t119484_ok : checkTreeNode 11 72 11 [1,5,8,10,0,2,9,0,3,4] [] [] t119484 = true := by
  dsimp only [t119484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156596_ok]
  decide +kernel
def t119483 : CertTree := (.dual 8 [(1,p 0x2a520e21061e68a41842082102),(1,p 0x21081a2108)] [])
theorem t119483_ok : checkTreeNode 11 72 11 [1,5,8,0,0,2,9,0,3,4] [10] [] t119483 = true := by
  decide +kernel
def t119482 : CertTree := (.conflictDup 1 3 7 9)
theorem t119482_ok : checkTreeNode 11 72 11 [1,5,8,0,9,2,0,10,3,4] [] [] t119482 = true := by
  decide +kernel
def t119481 : CertTree := (.dual 2 [(1,p 0x94202108),(1,p 0x2108)] [])
theorem t119481_ok : checkTreeNode 11 72 11 [1,5,8,0,9,2,10,0,3,4] [] [] t119481 = true := by
  decide +kernel
def t119480 : CertTree := (.advance 4 6 t156595)
theorem t119480_ok : checkTreeNode 11 72 11 [1,5,8,10,9,2,0,0,3,4] [] [] t119480 = true := by
  dsimp only [t119480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156595_ok]
  decide +kernel
def t119479 : CertTree := (.dual 10000 [(3333,p 0x153c73982908),(3334,p 0x739c2108)] [])
theorem t119479_ok : checkTreeNode 11 72 11 [1,5,8,0,9,2,0,0,3,4] [10] [] t119479 = true := by
  decide +kernel
def t119478 : CertTree := (.conflictDup 2 4 7 10)
theorem t119478_ok : checkTreeNode 11 72 11 [1,5,8,9,0,2,0,10,3,4] [] [] t119478 = true := by
  decide +kernel
def t119477 : CertTree := (.branch false t156592 [(4,t156593),(7,t156594)])
theorem t119477_ok : checkTreeNode 11 72 11 [1,5,8,9,0,2,10,0,3,4] [] [] t119477 = true := by
  dsimp only [t119477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156592_ok,t156593_ok,t156594_ok]
  decide +kernel
def t119476 : CertTree := (.branch false t156589 [(6,t156590),(7,t156591)])
theorem t119476_ok : checkTreeNode 11 72 11 [1,5,8,9,10,2,0,0,3,4] [] [] t119476 = true := by
  dsimp only [t119476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156589_ok,t156590_ok,t156591_ok]
  decide +kernel
def t119475 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t119475_ok : checkTreeNode 11 72 11 [1,5,8,9,0,2,0,0,3,4] [10] [] t119475 = true := by
  decide +kernel
def t81061 : CertTree := (.conflictDup 5 7 7 9)
theorem t81061_ok : checkTreeNode 11 72 10 [1,5,0,0,0,2,9,8,3,4] [] [] t81061 = true := by
  decide +kernel
def t81060 : CertTree := (.conflictDup 4 6 7 9)
theorem t81060_ok : checkTreeNode 11 72 10 [1,5,0,0,9,2,0,8,3,4] [] [] t81060 = true := by
  decide +kernel
def t81059 : CertTree := (.branch false t119520 [(2,t119521),(4,t119522),(6,t119523)])
theorem t81059_ok : checkTreeNode 11 72 10 [1,5,0,9,0,2,0,8,3,4] [] [] t81059 = true := by
  dsimp only [t81059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119520_ok,t119521_ok,t119522_ok,t119523_ok]
  decide +kernel
def t81058 : CertTree := (.conflictDup 0 3 7 10)
theorem t81058_ok : checkTreeNode 11 72 10 [1,5,9,0,0,2,0,8,3,4] [] [] t81058 = true := by
  decide +kernel
def t81057 : CertTree := (.dual 4 [(1,p 0x1e39cc34b1c318818c2),(1,p 0x3c739859218c6)] [])
theorem t81057_ok : checkTreeNode 11 72 10 [1,5,0,0,0,2,0,8,3,4] [9] [] t81057 = true := by
  decide +kernel
def t81056 : CertTree := (.advance 5 7 t119519)
theorem t81056_ok : checkTreeNode 11 72 10 [1,5,0,0,0,2,8,9,3,4] [] [] t81056 = true := by
  dsimp only [t81056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119519_ok]
  decide +kernel
def t81055 : CertTree := (.advance 5 7 t119518)
theorem t81055_ok : checkTreeNode 11 72 10 [1,5,0,0,9,2,8,0,3,4] [] [] t81055 = true := by
  dsimp only [t81055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119518_ok]
  decide +kernel
def t81054 : CertTree := (.advance 5 7 t119517)
theorem t81054_ok : checkTreeNode 11 72 10 [1,5,0,9,0,2,8,0,3,4] [] [] t81054 = true := by
  dsimp only [t81054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119517_ok]
  decide +kernel
def t81053 : CertTree := (.advance 5 7 t119516)
theorem t81053_ok : checkTreeNode 11 72 10 [1,5,9,0,0,2,8,0,3,4] [] [] t81053 = true := by
  dsimp only [t81053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119516_ok]
  decide +kernel
def t81052 : CertTree := (.dual 10 [(1,p 0x54a41c4a0c3cd24418820c2),(1,p 0x4a103491c318818c2),(1,p 0x59218c6),(2,p 0x162108)] [])
theorem t81052_ok : checkTreeNode 11 72 10 [1,5,0,0,0,2,8,0,3,4] [9] [] t81052 = true := by
  decide +kernel
def t81051 : CertTree := (.advance 4 6 t119515)
theorem t81051_ok : checkTreeNode 11 72 10 [1,5,0,0,8,2,0,9,3,4] [] [] t81051 = true := by
  dsimp only [t81051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119515_ok]
  decide +kernel
def t81050 : CertTree := (.advance 4 6 t119514)
theorem t81050_ok : checkTreeNode 11 72 10 [1,5,0,0,8,2,9,0,3,4] [] [] t81050 = true := by
  dsimp only [t81050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119514_ok]
  decide +kernel
def t81049 : CertTree := (.advance 4 6 t119513)
theorem t81049_ok : checkTreeNode 11 72 10 [1,5,0,9,8,2,0,0,3,4] [] [] t81049 = true := by
  dsimp only [t81049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119513_ok]
  decide +kernel
def t81048 : CertTree := (.advance 4 6 t119512)
theorem t81048_ok : checkTreeNode 11 72 10 [1,5,9,0,8,2,0,0,3,4] [] [] t81048 = true := by
  dsimp only [t81048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119512_ok]
  decide +kernel
def t81047 : CertTree := (.dual 10000 [(3333,p 0x2a78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t81047_ok : checkTreeNode 11 72 10 [1,5,0,0,8,2,0,0,3,4] [9] [] t81047 = true := by
  decide +kernel
def t81046 : CertTree := (.branch false t119508 [(2,t119509),(4,t119510),(6,t119511)])
theorem t81046_ok : checkTreeNode 11 72 10 [1,5,0,8,0,2,0,9,3,4] [] [] t81046 = true := by
  dsimp only [t81046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119508_ok,t119509_ok,t119510_ok,t119511_ok]
  decide +kernel
def t81045 : CertTree := (.branch false t119504 [(2,t119505),(4,t119506),(7,t119507)])
theorem t81045_ok : checkTreeNode 11 72 10 [1,5,0,8,0,2,9,0,3,4] [] [] t81045 = true := by
  dsimp only [t81045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119504_ok,t119505_ok,t119506_ok,t119507_ok]
  decide +kernel
def t81044 : CertTree := (.branch false t119500 [(2,t119501),(6,t119502),(7,t119503)])
theorem t81044_ok : checkTreeNode 11 72 10 [1,5,0,8,9,2,0,0,3,4] [] [] t81044 = true := by
  dsimp only [t81044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119500_ok,t119501_ok,t119502_ok,t119503_ok]
  decide +kernel
def t81043 : CertTree := (.branch false t119496 [(4,t119497),(6,t119498),(7,t119499)])
theorem t81043_ok : checkTreeNode 11 72 10 [1,5,9,8,0,2,0,0,3,4] [] [] t81043 = true := by
  dsimp only [t81043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119496_ok,t119497_ok,t119498_ok,t119499_ok]
  decide +kernel
def t81042 : CertTree := (.branch false t119491 [(2,t119492),(4,t119493),(6,t119494),(7,t119495)])
theorem t81042_ok : checkTreeNode 11 72 10 [1,5,0,8,0,2,0,0,3,4] [9] [] t81042 = true := by
  dsimp only [t81042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119491_ok,t119492_ok,t119493_ok,t119494_ok,t119495_ok]
  decide +kernel
def t81041 : CertTree := (.branch false t119487 [(3,t119488),(4,t119489),(6,t119490)])
theorem t81041_ok : checkTreeNode 11 72 10 [1,5,8,0,0,2,0,9,3,4] [] [] t81041 = true := by
  dsimp only [t81041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119487_ok,t119488_ok,t119489_ok,t119490_ok]
  decide +kernel
def t81040 : CertTree := (.branch false t119483 [(3,t119484),(4,t119485),(7,t119486)])
theorem t81040_ok : checkTreeNode 11 72 10 [1,5,8,0,0,2,9,0,3,4] [] [] t81040 = true := by
  dsimp only [t81040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119483_ok,t119484_ok,t119485_ok,t119486_ok]
  decide +kernel
def t81039 : CertTree := (.branch false t119479 [(3,t119480),(6,t119481),(7,t119482)])
theorem t81039_ok : checkTreeNode 11 72 10 [1,5,8,0,9,2,0,0,3,4] [] [] t81039 = true := by
  dsimp only [t81039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119479_ok,t119480_ok,t119481_ok,t119482_ok]
  decide +kernel
def t81038 : CertTree := (.branch false t119475 [(4,t119476),(6,t119477),(7,t119478)])
theorem t81038_ok : checkTreeNode 11 72 10 [1,5,8,9,0,2,0,0,3,4] [] [] t81038 = true := by
  dsimp only [t81038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119475_ok,t119476_ok,t119477_ok,t119478_ok]
  decide +kernel
def t81037 : CertTree := (.dual 2 [(1,p 0x133c73986922106)] [])
theorem t81037_ok : checkTreeNode 11 72 10 [1,5,8,0,0,2,0,0,3,4] [9] [] t81037 = true := by
  decide +kernel
def t47335 : CertTree := (.branch false t81057 [(2,t81058),(3,t81059),(4,t81060),(6,t81061)])
theorem t47335_ok : checkTreeNode 11 72 9 [1,5,0,0,0,2,0,8,3,4] [] [] t47335 = true := by
  dsimp only [t47335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81057_ok,t81058_ok,t81059_ok,t81060_ok,t81061_ok]
  decide +kernel
def t47334 : CertTree := (.branch false t81052 [(2,t81053),(3,t81054),(4,t81055),(7,t81056)])
theorem t47334_ok : checkTreeNode 11 72 9 [1,5,0,0,0,2,8,0,3,4] [] [] t47334 = true := by
  dsimp only [t47334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81052_ok,t81053_ok,t81054_ok,t81055_ok,t81056_ok]
  decide +kernel
def t47333 : CertTree := (.branch false t81047 [(2,t81048),(3,t81049),(6,t81050),(7,t81051)])
theorem t47333_ok : checkTreeNode 11 72 9 [1,5,0,0,8,2,0,0,3,4] [] [] t47333 = true := by
  dsimp only [t47333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81047_ok,t81048_ok,t81049_ok,t81050_ok,t81051_ok]
  decide +kernel
def t47332 : CertTree := (.branch false t81042 [(2,t81043),(4,t81044),(6,t81045),(7,t81046)])
theorem t47332_ok : checkTreeNode 11 72 9 [1,5,0,8,0,2,0,0,3,4] [] [] t47332 = true := by
  dsimp only [t47332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81042_ok,t81043_ok,t81044_ok,t81045_ok,t81046_ok]
  decide +kernel
def t47331 : CertTree := (.branch false t81037 [(3,t81038),(4,t81039),(6,t81040),(7,t81041)])
theorem t47331_ok : checkTreeNode 11 72 9 [1,5,8,0,0,2,0,0,3,4] [] [] t47331 = true := by
  dsimp only [t47331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81037_ok,t81038_ok,t81039_ok,t81040_ok,t81041_ok]
  decide +kernel
def t47330 : CertTree := (.dual 10002 [(286,p 0xaaa51cc3cd24418820c2),(1143,p 0xa9e39cc34b1c318818c2),(1142,p 0x99e39cc3491c318818c2),(286,p 0x133c739869218c6),(1143,p 0x113c739869218c6)] [])
theorem t47330_ok : checkTreeNode 11 72 9 [1,5,0,0,0,2,0,0,3,4] [8] [] t47330 = true := by
  decide +kernel
def t23752 : CertTree := (.branch false t47330 [(2,t47331),(3,t47332),(4,t47333),(6,t47334),(7,t47335)])
theorem t23752_ok : checkTreeNode 11 72 8 [1,5,0,0,0,2,0,0,3,4] [] [] t23752 = true := by
  dsimp only [t23752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47330_ok,t47331_ok,t47332_ok,t47333_ok,t47334_ok,t47335_ok]
  decide +kernel
def t9330 : CertTree := (.advance 8 10 t23752)
theorem t9330_ok : checkTreeNode 11 72 7 [1,5,0,0,0,2,0,0,3,4] [] [] t9330 = true := by
  dsimp only [t9330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23752_ok]
  decide +kernel
def t2850 : CertTree := (.advance 0 2 t9330)
theorem t2850_ok : checkTreeNode 11 72 6 [1,5,0,0,0,2,0,0,3,4] [] [] t2850 = true := by
  dsimp only [t2850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9330_ok]
  decide +kernel
end Pure11L72
