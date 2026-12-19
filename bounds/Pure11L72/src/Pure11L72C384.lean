import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228461 : CertTree := (.conflictDup 1 3 7 10)
theorem t228461_ok : checkTreeNode 11 72 17 [1,2,16,10,4,9,8,7,5,6] [] [] t228461 = true := by
  decide +kernel
def t228460 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228460_ok : checkTreeNode 11 72 17 [1,2,0,10,4,9,8,7,5,6] [16] [] t228460 = true := by
  decide +kernel
def t228459 : CertTree := (.conflictDup 0 4 6 10)
theorem t228459_ok : checkTreeNode 11 72 17 [1,2,8,16,4,13,6,9,5,7] [] [] t228459 = true := by
  decide +kernel
def t228458 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t228458_ok : checkTreeNode 11 72 17 [1,2,8,0,4,13,6,9,5,7] [16] [] t228458 = true := by
  decide +kernel
def t225813 : CertTree := (.branch false t228460 [(2,t228461)])
theorem t225813_ok : checkTreeNode 11 72 16 [1,2,0,10,4,9,8,7,5,6] [] [] t225813 = true := by
  dsimp only [t225813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228460_ok,t228461_ok]
  decide +kernel
def t225812 : CertTree := (.branch false t228458 [(3,t228459)])
theorem t225812_ok : checkTreeNode 11 72 16 [1,2,8,0,4,13,6,9,5,7] [] [] t225812 = true := by
  dsimp only [t225812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228458_ok,t228459_ok]
  decide +kernel
def t225811 : CertTree := (.conflictDup 1 6 6 10)
theorem t225811_ok : checkTreeNode 11 72 16 [1,2,15,6,4,7,12,9,5,8] [] [] t225811 = true := by
  decide +kernel
def t225810 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225810_ok : checkTreeNode 11 72 16 [1,2,0,6,4,7,12,9,5,8] [15] [] t225810 = true := by
  decide +kernel
def t225809 : CertTree := (.conflictDup 1 6 6 10)
theorem t225809_ok : checkTreeNode 11 72 16 [1,2,15,6,4,7,12,8,5,9] [] [] t225809 = true := by
  decide +kernel
def t225808 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225808_ok : checkTreeNode 11 72 16 [1,2,0,6,4,7,12,8,5,9] [15] [] t225808 = true := by
  decide +kernel
def t220314 : CertTree := (.advance 6 8 t225813)
theorem t220314_ok : checkTreeNode 11 72 15 [1,2,0,10,4,9,8,7,5,6] [] [] t220314 = true := by
  dsimp only [t220314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225813_ok]
  decide +kernel
def t220313 : CertTree := (.advance 6 8 t225812)
theorem t220313_ok : checkTreeNode 11 72 15 [1,2,8,0,4,13,6,9,5,7] [] [] t220313 = true := by
  dsimp only [t220313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225812_ok]
  decide +kernel
def t220312 : CertTree := (.branch false t225810 [(2,t225811)])
theorem t220312_ok : checkTreeNode 11 72 15 [1,2,0,6,4,7,12,9,5,8] [] [] t220312 = true := by
  dsimp only [t220312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225810_ok,t225811_ok]
  decide +kernel
def t220311 : CertTree := (.branch false t225808 [(2,t225809)])
theorem t220311_ok : checkTreeNode 11 72 15 [1,2,0,6,4,7,12,8,5,9] [] [] t220311 = true := by
  dsimp only [t220311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225808_ok,t225809_ok]
  decide +kernel
def t207643 : CertTree := (.advance 3 5 t220314)
theorem t207643_ok : checkTreeNode 11 72 14 [1,2,0,10,4,9,8,7,5,6] [] [] t207643 = true := by
  dsimp only [t207643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220314_ok]
  decide +kernel
def t207642 : CertTree := (.advance 7 9 t220313)
theorem t207642_ok : checkTreeNode 11 72 14 [1,2,8,0,4,13,6,9,5,7] [] [] t207642 = true := by
  dsimp only [t207642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220313_ok]
  decide +kernel
def t207641 : CertTree := (.conflictDup 2 4 7 10)
theorem t207641_ok : checkTreeNode 11 72 14 [1,2,8,13,4,0,6,9,5,7] [] [] t207641 = true := by
  decide +kernel
def t207640 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t207640_ok : checkTreeNode 11 72 14 [1,2,8,0,4,0,6,9,5,7] [13] [] t207640 = true := by
  decide +kernel
def t207639 : CertTree := (.advance 7 9 t220312)
theorem t207639_ok : checkTreeNode 11 72 14 [1,2,0,6,4,7,12,9,5,8] [] [] t207639 = true := by
  dsimp only [t207639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220312_ok]
  decide +kernel
def t207638 : CertTree := (.advance 8 10 t220311)
theorem t207638_ok : checkTreeNode 11 72 14 [1,2,0,6,4,7,12,8,5,9] [] [] t207638 = true := by
  dsimp only [t207638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220311_ok]
  decide +kernel
def t183332 : CertTree := (.advance 4 6 t207643)
theorem t183332_ok : checkTreeNode 11 72 13 [1,2,0,10,4,9,8,7,5,6] [] [] t183332 = true := by
  dsimp only [t183332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207643_ok]
  decide +kernel
def t183331 : CertTree := (.branch false t207640 [(3,t207641),(5,t207642)])
theorem t183331_ok : checkTreeNode 11 72 13 [1,2,8,0,4,0,6,9,5,7] [] [] t183331 = true := by
  dsimp only [t183331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207640_ok,t207641_ok,t207642_ok]
  decide +kernel
def t183330 : CertTree := (.conflictDup 4 6 7 9)
theorem t183330_ok : checkTreeNode 11 72 13 [1,2,7,0,4,12,6,11,5,8] [] [] t183330 = true := by
  decide +kernel
def t183329 : CertTree := (.conflictDup 3 5 7 9)
theorem t183329_ok : checkTreeNode 11 72 13 [1,2,7,12,4,0,6,11,5,8] [] [] t183329 = true := by
  decide +kernel
def t183328 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t183328_ok : checkTreeNode 11 72 13 [1,2,7,0,4,0,6,11,5,8] [12] [] t183328 = true := by
  decide +kernel
def t183327 : CertTree := (.conflictDup 5 7 7 9)
theorem t183327_ok : checkTreeNode 11 72 13 [1,2,7,0,4,11,6,12,5,8] [] [] t183327 = true := by
  decide +kernel
def t183326 : CertTree := (.conflictDup 1 4 4 7)
theorem t183326_ok : checkTreeNode 11 72 13 [1,2,7,12,4,11,6,0,5,8] [] [] t183326 = true := by
  decide +kernel
def t183325 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t183325_ok : checkTreeNode 11 72 13 [1,2,7,0,4,11,6,0,5,8] [12] [] t183325 = true := by
  decide +kernel
def t183324 : CertTree := (.conflictDup 4 7 7 10)
theorem t183324_ok : checkTreeNode 11 72 13 [1,2,0,7,4,6,12,9,5,8] [] [] t183324 = true := by
  decide +kernel
def t183323 : CertTree := (.conflictDup 0 4 7 10)
theorem t183323_ok : checkTreeNode 11 72 13 [1,2,12,7,4,6,0,9,5,8] [] [] t183323 = true := by
  decide +kernel
def t183322 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t183322_ok : checkTreeNode 11 72 13 [1,2,0,7,4,6,0,9,5,8] [12] [] t183322 = true := by
  decide +kernel
def t183321 : CertTree := (.conflictDup 3 6 7 9)
theorem t183321_ok : checkTreeNode 11 72 13 [1,2,0,7,4,6,9,12,5,8] [] [] t183321 = true := by
  decide +kernel
def t183320 : CertTree := (.conflictDup 0 3 5 7)
theorem t183320_ok : checkTreeNode 11 72 13 [1,2,12,7,4,6,9,0,5,8] [] [] t183320 = true := by
  decide +kernel
def t183319 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t183319_ok : checkTreeNode 11 72 13 [1,2,0,7,4,6,9,0,5,8] [12] [] t183319 = true := by
  decide +kernel
def t183318 : CertTree := (.conflictDup 4 7 7 10)
theorem t183318_ok : checkTreeNode 11 72 13 [1,2,0,7,4,6,12,8,5,9] [] [] t183318 = true := by
  decide +kernel
def t183317 : CertTree := (.conflictDup 1 3 8 10)
theorem t183317_ok : checkTreeNode 11 72 13 [1,2,12,7,4,6,0,8,5,9] [] [] t183317 = true := by
  decide +kernel
def t183316 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t183316_ok : checkTreeNode 11 72 13 [1,2,0,7,4,6,0,8,5,9] [12] [] t183316 = true := by
  decide +kernel
def t183315 : CertTree := (.advance 8 10 t207639)
theorem t183315_ok : checkTreeNode 11 72 13 [1,2,0,6,4,7,12,9,5,8] [] [] t183315 = true := by
  dsimp only [t183315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207639_ok]
  decide +kernel
def t183314 : CertTree := (.conflictDup 2 5 7 10)
theorem t183314_ok : checkTreeNode 11 72 13 [1,2,12,6,4,7,0,9,5,8] [] [] t183314 = true := by
  decide +kernel
def t183313 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t183313_ok : checkTreeNode 11 72 13 [1,2,0,6,4,7,0,9,5,8] [12] [] t183313 = true := by
  decide +kernel
def t183312 : CertTree := (.conflictDup 3 6 7 9)
theorem t183312_ok : checkTreeNode 11 72 13 [1,2,0,6,4,7,9,12,5,8] [] [] t183312 = true := by
  decide +kernel
def t183311 : CertTree := (.conflictDup 1 4 4 7)
theorem t183311_ok : checkTreeNode 11 72 13 [1,2,12,6,4,7,9,0,5,8] [] [] t183311 = true := by
  decide +kernel
def t183310 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t183310_ok : checkTreeNode 11 72 13 [1,2,0,6,4,7,9,0,5,8] [12] [] t183310 = true := by
  decide +kernel
def t183309 : CertTree := (.advance 7 9 t207638)
theorem t183309_ok : checkTreeNode 11 72 13 [1,2,0,6,4,7,12,8,5,9] [] [] t183309 = true := by
  dsimp only [t183309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207638_ok]
  decide +kernel
def t183308 : CertTree := (.conflictDup 1 3 8 10)
theorem t183308_ok : checkTreeNode 11 72 13 [1,2,12,6,4,7,0,8,5,9] [] [] t183308 = true := by
  decide +kernel
def t183307 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t183307_ok : checkTreeNode 11 72 13 [1,2,0,6,4,7,0,8,5,9] [12] [] t183307 = true := by
  decide +kernel
def t150699 : CertTree := (.advance 7 9 t183332)
theorem t150699_ok : checkTreeNode 11 72 12 [1,2,0,10,4,9,8,7,5,6] [] [] t150699 = true := by
  dsimp only [t150699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183332_ok]
  decide +kernel
def t150698 : CertTree := (.advance 8 10 t183331)
theorem t150698_ok : checkTreeNode 11 72 12 [1,2,8,0,4,0,6,9,5,7] [] [] t150698 = true := by
  dsimp only [t150698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183331_ok]
  decide +kernel
def t150697 : CertTree := (.branch false t183328 [(3,t183329),(5,t183330)])
theorem t150697_ok : checkTreeNode 11 72 12 [1,2,7,0,4,0,6,11,5,8] [] [] t150697 = true := by
  dsimp only [t150697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183328_ok,t183329_ok,t183330_ok]
  decide +kernel
def t150696 : CertTree := (.branch false t183325 [(3,t183326),(7,t183327)])
theorem t150696_ok : checkTreeNode 11 72 12 [1,2,7,0,4,11,6,0,5,8] [] [] t150696 = true := by
  dsimp only [t150696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183325_ok,t183326_ok,t183327_ok]
  decide +kernel
def t150695 : CertTree := (.dual 10003 [(556,p 0x2a520e4483143988),(1111,p 0x1525071e398a)] [])
theorem t150695_ok : checkTreeNode 11 72 12 [1,2,7,11,4,0,6,0,5,8] [] [] t150695 = true := by
  decide +kernel
def t150694 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t150694_ok : checkTreeNode 11 72 12 [1,2,7,0,4,0,6,0,5,8] [11] [] t150694 = true := by
  decide +kernel
def t150693 : CertTree := (.conflictDup 3 5 5 7)
theorem t150693_ok : checkTreeNode 11 72 12 [1,2,0,11,4,6,9,8,5,7] [] [] t150693 = true := by
  decide +kernel
def t150692 : CertTree := (.conflictDup 1 3 7 9)
theorem t150692_ok : checkTreeNode 11 72 12 [1,2,11,0,4,6,9,8,5,7] [] [] t150692 = true := by
  decide +kernel
def t150691 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t150691_ok : checkTreeNode 11 72 12 [1,2,0,0,4,6,9,8,5,7] [11] [] t150691 = true := by
  decide +kernel
def t150690 : CertTree := (.conflictDup 3 6 6 8)
theorem t150690_ok : checkTreeNode 11 72 12 [1,2,0,9,4,6,8,11,5,7] [] [] t150690 = true := by
  decide +kernel
def t150689 : CertTree := (.conflictDup 0 3 5 7)
theorem t150689_ok : checkTreeNode 11 72 12 [1,2,11,9,4,6,8,0,5,7] [] [] t150689 = true := by
  decide +kernel
def t150688 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t150688_ok : checkTreeNode 11 72 12 [1,2,0,9,4,6,8,0,5,7] [11] [] t150688 = true := by
  decide +kernel
def t150687 : CertTree := (.branch false t183322 [(2,t183323),(6,t183324)])
theorem t150687_ok : checkTreeNode 11 72 12 [1,2,0,7,4,6,0,9,5,8] [] [] t150687 = true := by
  dsimp only [t150687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183322_ok,t183323_ok,t183324_ok]
  decide +kernel
def t150686 : CertTree := (.branch false t183319 [(2,t183320),(7,t183321)])
theorem t150686_ok : checkTreeNode 11 72 12 [1,2,0,7,4,6,9,0,5,8] [] [] t150686 = true := by
  dsimp only [t150686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183319_ok,t183320_ok,t183321_ok]
  decide +kernel
def t150685 : CertTree := (.branch false t183316 [(2,t183317),(6,t183318)])
theorem t150685_ok : checkTreeNode 11 72 12 [1,2,0,7,4,6,0,8,5,9] [] [] t150685 = true := by
  dsimp only [t150685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183316_ok,t183317_ok,t183318_ok]
  decide +kernel
def t150684 : CertTree := (.conflictDup 5 7 7 10)
theorem t150684_ok : checkTreeNode 11 72 12 [1,2,0,6,4,11,9,8,5,7] [] [] t150684 = true := by
  decide +kernel
def t150683 : CertTree := (.conflictDup 0 4 7 10)
theorem t150683_ok : checkTreeNode 11 72 12 [1,2,11,6,4,0,9,8,5,7] [] [] t150683 = true := by
  decide +kernel
def t150682 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150682_ok : checkTreeNode 11 72 12 [1,2,0,6,4,0,9,8,5,7] [11] [] t150682 = true := by
  decide +kernel
def t150681 : CertTree := (.conflictDup 3 6 7 10)
theorem t150681_ok : checkTreeNode 11 72 12 [1,2,0,6,4,11,8,9,5,7] [] [] t150681 = true := by
  decide +kernel
def t150680 : CertTree := (.conflictDup 2 5 7 10)
theorem t150680_ok : checkTreeNode 11 72 12 [1,2,11,6,4,0,8,9,5,7] [] [] t150680 = true := by
  decide +kernel
def t150679 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150679_ok : checkTreeNode 11 72 12 [1,2,0,6,4,0,8,9,5,7] [11] [] t150679 = true := by
  decide +kernel
def t150678 : CertTree := (.conflictDup 3 6 6 8)
theorem t150678_ok : checkTreeNode 11 72 12 [1,2,0,6,4,9,8,11,5,7] [] [] t150678 = true := by
  decide +kernel
def t150677 : CertTree := (.conflictDup 2 4 5 7)
theorem t150677_ok : checkTreeNode 11 72 12 [1,2,11,6,4,9,8,0,5,7] [] [] t150677 = true := by
  decide +kernel
def t150676 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t150676_ok : checkTreeNode 11 72 12 [1,2,0,6,4,9,8,0,5,7] [11] [] t150676 = true := by
  decide +kernel
def t150675 : CertTree := (.conflictDup 5 7 7 10)
theorem t150675_ok : checkTreeNode 11 72 12 [1,2,0,6,4,11,9,7,5,8] [] [] t150675 = true := by
  decide +kernel
def t150674 : CertTree := (.conflictDup 1 3 8 10)
theorem t150674_ok : checkTreeNode 11 72 12 [1,2,11,6,4,0,9,7,5,8] [] [] t150674 = true := by
  decide +kernel
def t150673 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150673_ok : checkTreeNode 11 72 12 [1,2,0,6,4,0,9,7,5,8] [11] [] t150673 = true := by
  decide +kernel
def t150672 : CertTree := (.conflictDup 3 6 7 10)
theorem t150672_ok : checkTreeNode 11 72 12 [1,2,0,6,4,11,8,7,5,9] [] [] t150672 = true := by
  decide +kernel
def t150671 : CertTree := (.conflictDup 0 3 8 10)
theorem t150671_ok : checkTreeNode 11 72 12 [1,2,11,6,4,0,8,7,5,9] [] [] t150671 = true := by
  decide +kernel
def t150670 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150670_ok : checkTreeNode 11 72 12 [1,2,0,6,4,0,8,7,5,9] [11] [] t150670 = true := by
  decide +kernel
def t150669 : CertTree := (.conflictDup 4 7 7 10)
theorem t150669_ok : checkTreeNode 11 72 12 [1,2,0,6,4,11,7,9,5,8] [] [] t150669 = true := by
  decide +kernel
def t150668 : CertTree := (.conflictDup 1 3 8 10)
theorem t150668_ok : checkTreeNode 11 72 12 [1,2,11,6,4,0,7,9,5,8] [] [] t150668 = true := by
  decide +kernel
def t150667 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150667_ok : checkTreeNode 11 72 12 [1,2,0,6,4,0,7,9,5,8] [11] [] t150667 = true := by
  decide +kernel
def t150666 : CertTree := (.conflictDup 4 7 7 10)
theorem t150666_ok : checkTreeNode 11 72 12 [1,2,0,6,4,11,7,8,5,9] [] [] t150666 = true := by
  decide +kernel
def t150665 : CertTree := (.conflictDup 0 3 8 10)
theorem t150665_ok : checkTreeNode 11 72 12 [1,2,11,6,4,0,7,8,5,9] [] [] t150665 = true := by
  decide +kernel
def t150664 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150664_ok : checkTreeNode 11 72 12 [1,2,0,6,4,0,7,8,5,9] [11] [] t150664 = true := by
  decide +kernel
def t150663 : CertTree := (.branch false t183313 [(2,t183314),(6,t183315)])
theorem t150663_ok : checkTreeNode 11 72 12 [1,2,0,6,4,7,0,9,5,8] [] [] t150663 = true := by
  dsimp only [t150663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183313_ok,t183314_ok,t183315_ok]
  decide +kernel
def t150662 : CertTree := (.branch false t183310 [(2,t183311),(7,t183312)])
theorem t150662_ok : checkTreeNode 11 72 12 [1,2,0,6,4,7,9,0,5,8] [] [] t150662 = true := by
  dsimp only [t150662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183310_ok,t183311_ok,t183312_ok]
  decide +kernel
def t150661 : CertTree := (.branch false t183307 [(2,t183308),(6,t183309)])
theorem t150661_ok : checkTreeNode 11 72 12 [1,2,0,6,4,7,0,8,5,9] [] [] t150661 = true := by
  dsimp only [t150661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183307_ok,t183308_ok,t183309_ok]
  decide +kernel
def t111869 : CertTree := (.advance 8 10 t150699)
theorem t111869_ok : checkTreeNode 11 72 11 [1,2,0,10,4,9,8,7,5,6] [] [] t111869 = true := by
  dsimp only [t111869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150699_ok]
  decide +kernel
def t111868 : CertTree := (.conflictDup 1 3 7 9)
theorem t111868_ok : checkTreeNode 11 72 11 [1,2,10,0,4,9,8,7,5,6] [] [] t111868 = true := by
  decide +kernel
def t111867 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t111867_ok : checkTreeNode 11 72 11 [1,2,0,0,4,9,8,7,5,6] [10] [] t111867 = true := by
  decide +kernel
def t111866 : CertTree := (.conflictDup 5 7 7 10)
theorem t111866_ok : checkTreeNode 11 72 11 [1,2,0,9,4,10,8,7,5,6] [] [] t111866 = true := by
  decide +kernel
def t111865 : CertTree := (.conflictDup 1 3 7 9)
theorem t111865_ok : checkTreeNode 11 72 11 [1,2,10,9,4,0,8,7,5,6] [] [] t111865 = true := by
  decide +kernel
def t111864 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t111864_ok : checkTreeNode 11 72 11 [1,2,0,9,4,0,8,7,5,6] [10] [] t111864 = true := by
  decide +kernel
def t111863 : CertTree := (.conflictDup 3 5 7 9)
theorem t111863_ok : checkTreeNode 11 72 11 [1,2,0,10,4,8,7,9,5,6] [] [] t111863 = true := by
  decide +kernel
def t111862 : CertTree := (.conflictDup 1 3 4 6)
theorem t111862_ok : checkTreeNode 11 72 11 [1,2,10,0,4,8,7,9,5,6] [] [] t111862 = true := by
  decide +kernel
def t111861 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t111861_ok : checkTreeNode 11 72 11 [1,2,0,0,4,8,7,9,5,6] [10] [] t111861 = true := by
  decide +kernel
def t111860 : CertTree := (.conflictDup 3 6 7 10)
theorem t111860_ok : checkTreeNode 11 72 11 [1,2,0,9,4,8,7,10,5,6] [] [] t111860 = true := by
  decide +kernel
def t111859 : CertTree := (.conflictDup 2 4 4 7)
theorem t111859_ok : checkTreeNode 11 72 11 [1,2,10,9,4,8,7,0,5,6] [] [] t111859 = true := by
  decide +kernel
def t111858 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t111858_ok : checkTreeNode 11 72 11 [1,2,0,9,4,8,7,0,5,6] [10] [] t111858 = true := by
  decide +kernel
def t111857 : CertTree := (.conflictDup 4 6 7 9)
theorem t111857_ok : checkTreeNode 11 72 11 [1,2,0,8,4,10,7,9,5,6] [] [] t111857 = true := by
  decide +kernel
def t111856 : CertTree := (.conflictDup 1 4 7 10)
theorem t111856_ok : checkTreeNode 11 72 11 [1,2,10,8,4,0,7,9,5,6] [] [] t111856 = true := by
  decide +kernel
def t111855 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t111855_ok : checkTreeNode 11 72 11 [1,2,0,8,4,0,7,9,5,6] [10] [] t111855 = true := by
  decide +kernel
def t111854 : CertTree := (.conflictDup 3 6 7 10)
theorem t111854_ok : checkTreeNode 11 72 11 [1,2,0,8,4,9,7,10,5,6] [] [] t111854 = true := by
  decide +kernel
def t111853 : CertTree := (.conflictDup 1 4 4 7)
theorem t111853_ok : checkTreeNode 11 72 11 [1,2,10,8,4,9,7,0,5,6] [] [] t111853 = true := by
  decide +kernel
def t111852 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t111852_ok : checkTreeNode 11 72 11 [1,2,0,8,4,9,7,0,5,6] [10] [] t111852 = true := by
  decide +kernel
def t111851 : CertTree := (.conflictDup 3 5 6 8)
theorem t111851_ok : checkTreeNode 11 72 11 [1,2,0,10,4,9,8,6,5,7] [] [] t111851 = true := by
  decide +kernel
def t111850 : CertTree := (.conflictDup 1 3 8 10)
theorem t111850_ok : checkTreeNode 11 72 11 [1,2,10,0,4,9,8,6,5,7] [] [] t111850 = true := by
  decide +kernel
def t111849 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t111849_ok : checkTreeNode 11 72 11 [1,2,0,0,4,9,8,6,5,7] [10] [] t111849 = true := by
  decide +kernel
def t111848 : CertTree := (.conflictDup 5 7 7 10)
theorem t111848_ok : checkTreeNode 11 72 11 [1,2,0,9,4,10,8,6,5,7] [] [] t111848 = true := by
  decide +kernel
def t111847 : CertTree := (.conflictDup 1 3 8 10)
theorem t111847_ok : checkTreeNode 11 72 11 [1,2,10,9,4,0,8,6,5,7] [] [] t111847 = true := by
  decide +kernel
def t111846 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t111846_ok : checkTreeNode 11 72 11 [1,2,0,9,4,0,8,6,5,7] [10] [] t111846 = true := by
  decide +kernel
def t111845 : CertTree := (.conflictDup 4 6 8 10)
theorem t111845_ok : checkTreeNode 11 72 11 [1,2,0,8,4,10,7,6,5,9] [] [] t111845 = true := by
  decide +kernel
def t111844 : CertTree := (.conflictDup 1 4 7 10)
theorem t111844_ok : checkTreeNode 11 72 11 [1,2,10,8,4,0,7,6,5,9] [] [] t111844 = true := by
  decide +kernel
def t111843 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t111843_ok : checkTreeNode 11 72 11 [1,2,0,8,4,0,7,6,5,9] [10] [] t111843 = true := by
  decide +kernel
def t111842 : CertTree := (.advance 0 3 t150698)
theorem t111842_ok : checkTreeNode 11 72 11 [1,2,8,0,4,0,6,9,5,7] [] [] t111842 = true := by
  dsimp only [t111842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150698_ok]
  decide +kernel
def t111841 : CertTree := (.conflictDup 4 6 7 9)
theorem t111841_ok : checkTreeNode 11 72 11 [1,2,0,7,4,10,6,9,5,8] [] [] t111841 = true := by
  decide +kernel
def t111840 : CertTree := (.conflictDup 0 3 8 10)
theorem t111840_ok : checkTreeNode 11 72 11 [1,2,10,7,4,0,6,9,5,8] [] [] t111840 = true := by
  decide +kernel
def t111839 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t111839_ok : checkTreeNode 11 72 11 [1,2,0,7,4,0,6,9,5,8] [10] [] t111839 = true := by
  decide +kernel
def t111838 : CertTree := (.branch false t150694 [(3,t150695),(5,t150696),(7,t150697)])
theorem t111838_ok : checkTreeNode 11 72 11 [1,2,7,0,4,0,6,0,5,8] [] [] t111838 = true := by
  dsimp only [t111838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150694_ok,t150695_ok,t150696_ok,t150697_ok]
  decide +kernel
def t111837 : CertTree := (.branch false t150691 [(2,t150692),(3,t150693)])
theorem t111837_ok : checkTreeNode 11 72 11 [1,2,0,0,4,6,9,8,5,7] [] [] t111837 = true := by
  dsimp only [t111837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150691_ok,t150692_ok,t150693_ok]
  decide +kernel
def t111836 : CertTree := (.branch false t150688 [(2,t150689),(7,t150690)])
theorem t111836_ok : checkTreeNode 11 72 11 [1,2,0,9,4,6,8,0,5,7] [] [] t111836 = true := by
  dsimp only [t111836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150688_ok,t150689_ok,t150690_ok]
  decide +kernel
def t111835 : CertTree := (.advance 3 5 t150687)
theorem t111835_ok : checkTreeNode 11 72 11 [1,2,0,7,4,6,0,9,5,8] [] [] t111835 = true := by
  dsimp only [t111835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150687_ok]
  decide +kernel
def t111834 : CertTree := (.advance 3 5 t150686)
theorem t111834_ok : checkTreeNode 11 72 11 [1,2,0,7,4,6,9,0,5,8] [] [] t111834 = true := by
  dsimp only [t111834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150686_ok]
  decide +kernel
def t111833 : CertTree := (.advance 3 5 t150685)
theorem t111833_ok : checkTreeNode 11 72 11 [1,2,0,7,4,6,0,8,5,9] [] [] t111833 = true := by
  dsimp only [t111833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150685_ok]
  decide +kernel
def t111832 : CertTree := (.branch false t150682 [(2,t150683),(5,t150684)])
theorem t111832_ok : checkTreeNode 11 72 11 [1,2,0,6,4,0,9,8,5,7] [] [] t111832 = true := by
  dsimp only [t111832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150682_ok,t150683_ok,t150684_ok]
  decide +kernel
def t111831 : CertTree := (.branch false t150679 [(2,t150680),(5,t150681)])
theorem t111831_ok : checkTreeNode 11 72 11 [1,2,0,6,4,0,8,9,5,7] [] [] t111831 = true := by
  dsimp only [t111831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150679_ok,t150680_ok,t150681_ok]
  decide +kernel
def t111830 : CertTree := (.branch false t150676 [(2,t150677),(7,t150678)])
theorem t111830_ok : checkTreeNode 11 72 11 [1,2,0,6,4,9,8,0,5,7] [] [] t111830 = true := by
  dsimp only [t111830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150676_ok,t150677_ok,t150678_ok]
  decide +kernel
def t111829 : CertTree := (.branch false t150673 [(2,t150674),(5,t150675)])
theorem t111829_ok : checkTreeNode 11 72 11 [1,2,0,6,4,0,9,7,5,8] [] [] t111829 = true := by
  dsimp only [t111829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150673_ok,t150674_ok,t150675_ok]
  decide +kernel
def t111828 : CertTree := (.branch false t150670 [(2,t150671),(5,t150672)])
theorem t111828_ok : checkTreeNode 11 72 11 [1,2,0,6,4,0,8,7,5,9] [] [] t111828 = true := by
  dsimp only [t111828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150670_ok,t150671_ok,t150672_ok]
  decide +kernel
def t111827 : CertTree := (.branch false t150667 [(2,t150668),(5,t150669)])
theorem t111827_ok : checkTreeNode 11 72 11 [1,2,0,6,4,0,7,9,5,8] [] [] t111827 = true := by
  dsimp only [t111827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150667_ok,t150668_ok,t150669_ok]
  decide +kernel
def t111826 : CertTree := (.branch false t150664 [(2,t150665),(5,t150666)])
theorem t111826_ok : checkTreeNode 11 72 11 [1,2,0,6,4,0,7,8,5,9] [] [] t111826 = true := by
  dsimp only [t111826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150664_ok,t150665_ok,t150666_ok]
  decide +kernel
def t111825 : CertTree := (.advance 4 6 t150663)
theorem t111825_ok : checkTreeNode 11 72 11 [1,2,0,6,4,7,0,9,5,8] [] [] t111825 = true := by
  dsimp only [t111825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150663_ok]
  decide +kernel
def t111824 : CertTree := (.advance 4 6 t150662)
theorem t111824_ok : checkTreeNode 11 72 11 [1,2,0,6,4,7,9,0,5,8] [] [] t111824 = true := by
  dsimp only [t111824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150662_ok]
  decide +kernel
def t111823 : CertTree := (.advance 4 6 t150661)
theorem t111823_ok : checkTreeNode 11 72 11 [1,2,0,6,4,7,0,8,5,9] [] [] t111823 = true := by
  dsimp only [t111823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150661_ok]
  decide +kernel
def t72329 : CertTree := (.branch false t111867 [(2,t111868),(3,t111869)])
theorem t72329_ok : checkTreeNode 11 72 10 [1,2,0,0,4,9,8,7,5,6] [] [] t72329 = true := by
  dsimp only [t72329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111867_ok,t111868_ok,t111869_ok]
  decide +kernel
def t72328 : CertTree := (.branch false t111864 [(2,t111865),(5,t111866)])
theorem t72328_ok : checkTreeNode 11 72 10 [1,2,0,9,4,0,8,7,5,6] [] [] t72328 = true := by
  dsimp only [t72328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111864_ok,t111865_ok,t111866_ok]
  decide +kernel
def t72327 : CertTree := (.conflictDup 1 3 8 10)
theorem t72327_ok : checkTreeNode 11 72 10 [1,2,9,0,4,0,8,7,5,6] [] [] t72327 = true := by
  decide +kernel
def t72326 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t72326_ok : checkTreeNode 11 72 10 [1,2,0,0,4,0,8,7,5,6] [9] [] t72326 = true := by
  decide +kernel
def t72325 : CertTree := (.conflictDup 4 6 7 9)
theorem t72325_ok : checkTreeNode 11 72 10 [1,2,0,0,4,9,7,8,5,6] [] [] t72325 = true := by
  decide +kernel
def t72324 : CertTree := (.conflictDup 3 5 7 9)
theorem t72324_ok : checkTreeNode 11 72 10 [1,2,0,9,4,0,7,8,5,6] [] [] t72324 = true := by
  decide +kernel
def t72323 : CertTree := (.conflictDup 1 3 8 10)
theorem t72323_ok : checkTreeNode 11 72 10 [1,2,9,0,4,0,7,8,5,6] [] [] t72323 = true := by
  decide +kernel
def t72322 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t72322_ok : checkTreeNode 11 72 10 [1,2,0,0,4,0,7,8,5,6] [9] [] t72322 = true := by
  decide +kernel
def t72321 : CertTree := (.branch false t111861 [(2,t111862),(3,t111863)])
theorem t72321_ok : checkTreeNode 11 72 10 [1,2,0,0,4,8,7,9,5,6] [] [] t72321 = true := by
  dsimp only [t72321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111861_ok,t111862_ok,t111863_ok]
  decide +kernel
def t72320 : CertTree := (.branch false t111858 [(2,t111859),(7,t111860)])
theorem t72320_ok : checkTreeNode 11 72 10 [1,2,0,9,4,8,7,0,5,6] [] [] t72320 = true := by
  dsimp only [t72320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111858_ok,t111859_ok,t111860_ok]
  decide +kernel
def t72319 : CertTree := (.conflictDup 1 3 8 10)
theorem t72319_ok : checkTreeNode 11 72 10 [1,2,9,0,4,8,7,0,5,6] [] [] t72319 = true := by
  decide +kernel
def t72318 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t72318_ok : checkTreeNode 11 72 10 [1,2,0,0,4,8,7,0,5,6] [9] [] t72318 = true := by
  decide +kernel
def t72317 : CertTree := (.branch false t111855 [(2,t111856),(5,t111857)])
theorem t72317_ok : checkTreeNode 11 72 10 [1,2,0,8,4,0,7,9,5,6] [] [] t72317 = true := by
  dsimp only [t72317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111855_ok,t111856_ok,t111857_ok]
  decide +kernel
def t72316 : CertTree := (.branch false t111852 [(2,t111853),(7,t111854)])
theorem t72316_ok : checkTreeNode 11 72 10 [1,2,0,8,4,9,7,0,5,6] [] [] t72316 = true := by
  dsimp only [t72316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111852_ok,t111853_ok,t111854_ok]
  decide +kernel
def t72315 : CertTree := (.conflictDup 1 3 8 10)
theorem t72315_ok : checkTreeNode 11 72 10 [1,2,9,8,4,0,7,0,5,6] [] [] t72315 = true := by
  decide +kernel
def t72314 : CertTree := (.dual 10000 [(833,p 0x2a520e44831439882c518828c2),(834,p 0x1521071e398a1c318818c2)] [])
theorem t72314_ok : checkTreeNode 11 72 10 [1,2,0,8,4,0,7,0,5,6] [9] [] t72314 = true := by
  decide +kernel
def t72313 : CertTree := (.branch false t111849 [(2,t111850),(3,t111851)])
theorem t72313_ok : checkTreeNode 11 72 10 [1,2,0,0,4,9,8,6,5,7] [] [] t72313 = true := by
  dsimp only [t72313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111849_ok,t111850_ok,t111851_ok]
  decide +kernel
def t72312 : CertTree := (.branch false t111846 [(2,t111847),(5,t111848)])
theorem t72312_ok : checkTreeNode 11 72 10 [1,2,0,9,4,0,8,6,5,7] [] [] t72312 = true := by
  dsimp only [t72312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111846_ok,t111847_ok,t111848_ok]
  decide +kernel
def t72311 : CertTree := (.conflictDup 0 3 8 10)
theorem t72311_ok : checkTreeNode 11 72 10 [1,2,9,0,4,0,8,6,5,7] [] [] t72311 = true := by
  decide +kernel
def t72310 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t72310_ok : checkTreeNode 11 72 10 [1,2,0,0,4,0,8,6,5,7] [9] [] t72310 = true := by
  decide +kernel
def t72309 : CertTree := (.branch false t111843 [(2,t111844),(5,t111845)])
theorem t72309_ok : checkTreeNode 11 72 10 [1,2,0,8,4,0,7,6,5,9] [] [] t72309 = true := by
  dsimp only [t72309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111843_ok,t111844_ok,t111845_ok]
  decide +kernel
def t72308 : CertTree := (.conflictDup 4 6 6 8)
theorem t72308_ok : checkTreeNode 11 72 10 [1,2,0,8,4,9,7,6,5,0] [] [] t72308 = true := by
  decide +kernel
def t72307 : CertTree := (.conflictDup 1 3 7 9)
theorem t72307_ok : checkTreeNode 11 72 10 [1,2,9,8,4,0,7,6,5,0] [] [] t72307 = true := by
  decide +kernel
def t72306 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t72306_ok : checkTreeNode 11 72 10 [1,2,0,8,4,0,7,6,5,0] [9] [] t72306 = true := by
  decide +kernel
def t72305 : CertTree := (.conflictDup 4 6 7 9)
theorem t72305_ok : checkTreeNode 11 72 10 [1,2,0,0,4,9,6,8,5,7] [] [] t72305 = true := by
  decide +kernel
def t72304 : CertTree := (.conflictDup 3 5 7 9)
theorem t72304_ok : checkTreeNode 11 72 10 [1,2,0,9,4,0,6,8,5,7] [] [] t72304 = true := by
  decide +kernel
def t72303 : CertTree := (.conflictDup 0 3 8 10)
theorem t72303_ok : checkTreeNode 11 72 10 [1,2,9,0,4,0,6,8,5,7] [] [] t72303 = true := by
  decide +kernel
def t72302 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t72302_ok : checkTreeNode 11 72 10 [1,2,0,0,4,0,6,8,5,7] [9] [] t72302 = true := by
  decide +kernel
def t72301 : CertTree := (.advance 1 3 t111842)
theorem t72301_ok : checkTreeNode 11 72 10 [1,2,8,0,4,0,6,9,5,7] [] [] t72301 = true := by
  dsimp only [t72301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111842_ok]
  decide +kernel
def t72300 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t72300_ok : checkTreeNode 11 72 10 [1,2,8,0,4,9,6,0,5,7] [] [] t72300 = true := by
  decide +kernel
def t72299 : CertTree := (.dual 10002 [(833,p 0x54a41c78e62873103186),(834,p 0x2a520e3c73143188)] [])
theorem t72299_ok : checkTreeNode 11 72 10 [1,2,8,9,4,0,6,0,5,7] [] [] t72299 = true := by
  decide +kernel
def t72298 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t72298_ok : checkTreeNode 11 72 10 [1,2,8,0,4,0,6,0,5,7] [9] [] t72298 = true := by
  decide +kernel
def t72297 : CertTree := (.branch false t111839 [(2,t111840),(5,t111841)])
theorem t72297_ok : checkTreeNode 11 72 10 [1,2,0,7,4,0,6,9,5,8] [] [] t72297 = true := by
  dsimp only [t72297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111839_ok,t111840_ok,t111841_ok]
  decide +kernel
def t72296 : CertTree := (.conflictDup 4 6 8 10)
theorem t72296_ok : checkTreeNode 11 72 10 [1,2,0,7,4,9,6,0,5,8] [] [] t72296 = true := by
  decide +kernel
def t72295 : CertTree := (.conflictDup 1 3 3 5)
theorem t72295_ok : checkTreeNode 11 72 10 [1,2,9,7,4,0,6,0,5,8] [] [] t72295 = true := by
  decide +kernel
def t72294 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t72294_ok : checkTreeNode 11 72 10 [1,2,0,7,4,0,6,0,5,8] [9] [] t72294 = true := by
  decide +kernel
def t72293 : CertTree := (.conflictDup 6 8 8 10)
theorem t72293_ok : checkTreeNode 11 72 10 [1,2,0,7,4,0,6,8,5,9] [] [] t72293 = true := by
  decide +kernel
def t72292 : CertTree := (.conflictDup 4 6 7 9)
theorem t72292_ok : checkTreeNode 11 72 10 [1,2,0,7,4,9,6,8,5,0] [] [] t72292 = true := by
  decide +kernel
def t72291 : CertTree := (.conflictDup 0 4 6 9)
theorem t72291_ok : checkTreeNode 11 72 10 [1,2,9,7,4,0,6,8,5,0] [] [] t72291 = true := by
  decide +kernel
def t72290 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t72290_ok : checkTreeNode 11 72 10 [1,2,0,7,4,0,6,8,5,0] [9] [] t72290 = true := by
  decide +kernel
def t72289 : CertTree := (.conflictDup 5 7 8 10)
theorem t72289_ok : checkTreeNode 11 72 10 [1,2,0,7,4,8,6,0,5,9] [] [] t72289 = true := by
  decide +kernel
def t72288 : CertTree := (.conflictDup 5 7 7 9)
theorem t72288_ok : checkTreeNode 11 72 10 [1,2,0,7,4,8,6,9,5,0] [] [] t72288 = true := by
  decide +kernel
def t72287 : CertTree := (.conflictDup 1 4 4 7)
theorem t72287_ok : checkTreeNode 11 72 10 [1,2,9,7,4,8,6,0,5,0] [] [] t72287 = true := by
  decide +kernel
def t72286 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a34518828c2),(2,p 0x2a529254a41c420c2c418820c2),(2,p 0x54a52452101c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t72286_ok : checkTreeNode 11 72 10 [1,2,0,7,4,8,6,0,5,0] [9] [] t72286 = true := by
  decide +kernel
def t72285 : CertTree := (.advance 0 3 t111838)
theorem t72285_ok : checkTreeNode 11 72 10 [1,2,7,0,4,0,6,0,5,8] [] [] t72285 = true := by
  dsimp only [t72285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111838_ok]
  decide +kernel
def t72284 : CertTree := (.advance 4 6 t111837)
theorem t72284_ok : checkTreeNode 11 72 10 [1,2,0,0,4,6,9,8,5,7] [] [] t72284 = true := by
  dsimp only [t72284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111837_ok]
  decide +kernel
def t72283 : CertTree := (.conflictDup 3 5 7 9)
theorem t72283_ok : checkTreeNode 11 72 10 [1,2,0,9,4,6,0,8,5,7] [] [] t72283 = true := by
  decide +kernel
def t72282 : CertTree := (.conflictDup 0 3 8 10)
theorem t72282_ok : checkTreeNode 11 72 10 [1,2,9,0,4,6,0,8,5,7] [] [] t72282 = true := by
  decide +kernel
def t72281 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t72281_ok : checkTreeNode 11 72 10 [1,2,0,0,4,6,0,8,5,7] [9] [] t72281 = true := by
  decide +kernel
def t72280 : CertTree := (.conflictDup 5 7 7 9)
theorem t72280_ok : checkTreeNode 11 72 10 [1,2,0,0,4,6,8,9,5,7] [] [] t72280 = true := by
  decide +kernel
def t72279 : CertTree := (.advance 4 6 t111836)
theorem t72279_ok : checkTreeNode 11 72 10 [1,2,0,9,4,6,8,0,5,7] [] [] t72279 = true := by
  dsimp only [t72279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111836_ok]
  decide +kernel
def t72278 : CertTree := (.conflictDup 0 3 8 10)
theorem t72278_ok : checkTreeNode 11 72 10 [1,2,9,0,4,6,8,0,5,7] [] [] t72278 = true := by
  decide +kernel
def t72277 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t72277_ok : checkTreeNode 11 72 10 [1,2,0,0,4,6,8,0,5,7] [9] [] t72277 = true := by
  decide +kernel
def t72276 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t72276_ok : checkTreeNode 11 72 10 [1,2,0,0,4,6,9,7,5,8] [] [] t72276 = true := by
  decide +kernel
def t72275 : CertTree := (.conflictDup 3 5 8 10)
theorem t72275_ok : checkTreeNode 11 72 10 [1,2,0,9,4,6,0,7,5,8] [] [] t72275 = true := by
  decide +kernel
def t72274 : CertTree := (.conflictDup 0 3 7 9)
theorem t72274_ok : checkTreeNode 11 72 10 [1,2,9,0,4,6,0,7,5,8] [] [] t72274 = true := by
  decide +kernel
def t72273 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t72273_ok : checkTreeNode 11 72 10 [1,2,0,0,4,6,0,7,5,8] [9] [] t72273 = true := by
  decide +kernel
def t72272 : CertTree := (.advance 4 6 t111835)
theorem t72272_ok : checkTreeNode 11 72 10 [1,2,0,7,4,6,0,9,5,8] [] [] t72272 = true := by
  dsimp only [t72272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111835_ok]
  decide +kernel
def t72271 : CertTree := (.advance 4 6 t111834)
theorem t72271_ok : checkTreeNode 11 72 10 [1,2,0,7,4,6,9,0,5,8] [] [] t72271 = true := by
  dsimp only [t72271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111834_ok]
  decide +kernel
def t72270 : CertTree := (.conflictDup 1 3 3 5)
theorem t72270_ok : checkTreeNode 11 72 10 [1,2,9,7,4,6,0,0,5,8] [] [] t72270 = true := by
  decide +kernel
def t72269 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t72269_ok : checkTreeNode 11 72 10 [1,2,0,7,4,6,0,0,5,8] [9] [] t72269 = true := by
  decide +kernel
def t72268 : CertTree := (.advance 4 6 t111833)
theorem t72268_ok : checkTreeNode 11 72 10 [1,2,0,7,4,6,0,8,5,9] [] [] t72268 = true := by
  dsimp only [t72268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111833_ok]
  decide +kernel
def t72267 : CertTree := (.conflictDup 3 6 6 8)
theorem t72267_ok : checkTreeNode 11 72 10 [1,2,0,7,4,6,9,8,5,0] [] [] t72267 = true := by
  decide +kernel
def t72266 : CertTree := (.conflictDup 1 3 3 5)
theorem t72266_ok : checkTreeNode 11 72 10 [1,2,9,7,4,6,0,8,5,0] [] [] t72266 = true := by
  decide +kernel
def t72265 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t72265_ok : checkTreeNode 11 72 10 [1,2,0,7,4,6,0,8,5,0] [9] [] t72265 = true := by
  decide +kernel
def t72264 : CertTree := (.advance 3 5 t111832)
theorem t72264_ok : checkTreeNode 11 72 10 [1,2,0,6,4,0,9,8,5,7] [] [] t72264 = true := by
  dsimp only [t72264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111832_ok]
  decide +kernel
def t72263 : CertTree := (.conflictDup 4 6 7 9)
theorem t72263_ok : checkTreeNode 11 72 10 [1,2,0,6,4,9,0,8,5,7] [] [] t72263 = true := by
  decide +kernel
def t72262 : CertTree := (.conflictDup 0 3 8 10)
theorem t72262_ok : checkTreeNode 11 72 10 [1,2,9,6,4,0,0,8,5,7] [] [] t72262 = true := by
  decide +kernel
def t72261 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t72261_ok : checkTreeNode 11 72 10 [1,2,0,6,4,0,0,8,5,7] [9] [] t72261 = true := by
  decide +kernel
def t72260 : CertTree := (.advance 3 5 t111831)
theorem t72260_ok : checkTreeNode 11 72 10 [1,2,0,6,4,0,8,9,5,7] [] [] t72260 = true := by
  dsimp only [t72260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111831_ok]
  decide +kernel
def t72259 : CertTree := (.advance 3 5 t111830)
theorem t72259_ok : checkTreeNode 11 72 10 [1,2,0,6,4,9,8,0,5,7] [] [] t72259 = true := by
  dsimp only [t72259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111830_ok]
  decide +kernel
def t72258 : CertTree := (.conflictDup 0 3 8 10)
theorem t72258_ok : checkTreeNode 11 72 10 [1,2,9,6,4,0,8,0,5,7] [] [] t72258 = true := by
  decide +kernel
def t72257 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t72257_ok : checkTreeNode 11 72 10 [1,2,0,6,4,0,8,0,5,7] [9] [] t72257 = true := by
  decide +kernel
def t72256 : CertTree := (.advance 3 5 t111829)
theorem t72256_ok : checkTreeNode 11 72 10 [1,2,0,6,4,0,9,7,5,8] [] [] t72256 = true := by
  dsimp only [t72256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111829_ok]
  decide +kernel
def t72255 : CertTree := (.conflictDup 4 6 8 10)
theorem t72255_ok : checkTreeNode 11 72 10 [1,2,0,6,4,9,0,7,5,8] [] [] t72255 = true := by
  decide +kernel
def t72254 : CertTree := (.conflictDup 0 3 7 9)
theorem t72254_ok : checkTreeNode 11 72 10 [1,2,9,6,4,0,0,7,5,8] [] [] t72254 = true := by
  decide +kernel
def t72253 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t72253_ok : checkTreeNode 11 72 10 [1,2,0,6,4,0,0,7,5,8] [9] [] t72253 = true := by
  decide +kernel
def t72252 : CertTree := (.advance 3 5 t111828)
theorem t72252_ok : checkTreeNode 11 72 10 [1,2,0,6,4,0,8,7,5,9] [] [] t72252 = true := by
  dsimp only [t72252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111828_ok]
  decide +kernel
def t72251 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t72251_ok : checkTreeNode 11 72 10 [1,2,0,6,4,9,8,7,5,0] [] [] t72251 = true := by
  decide +kernel
def t72250 : CertTree := (.conflictDup 0 3 7 9)
theorem t72250_ok : checkTreeNode 11 72 10 [1,2,9,6,4,0,8,7,5,0] [] [] t72250 = true := by
  decide +kernel
def t72249 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t72249_ok : checkTreeNode 11 72 10 [1,2,0,6,4,0,8,7,5,0] [9] [] t72249 = true := by
  decide +kernel
def t72248 : CertTree := (.advance 3 5 t111827)
theorem t72248_ok : checkTreeNode 11 72 10 [1,2,0,6,4,0,7,9,5,8] [] [] t72248 = true := by
  dsimp only [t72248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111827_ok]
  decide +kernel
def t72247 : CertTree := (.conflictDup 4 6 8 10)
theorem t72247_ok : checkTreeNode 11 72 10 [1,2,0,6,4,9,7,0,5,8] [] [] t72247 = true := by
  decide +kernel
def t72246 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t72246_ok : checkTreeNode 11 72 10 [1,2,9,6,4,0,7,0,5,8] [] [] t72246 = true := by
  decide +kernel
def t72245 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t72245_ok : checkTreeNode 11 72 10 [1,2,0,6,4,0,7,0,5,8] [9] [] t72245 = true := by
  decide +kernel
def t72244 : CertTree := (.advance 3 5 t111826)
theorem t72244_ok : checkTreeNode 11 72 10 [1,2,0,6,4,0,7,8,5,9] [] [] t72244 = true := by
  dsimp only [t72244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111826_ok]
  decide +kernel
def t72243 : CertTree := (.conflictDup 4 6 7 9)
theorem t72243_ok : checkTreeNode 11 72 10 [1,2,0,6,4,9,7,8,5,0] [] [] t72243 = true := by
  decide +kernel
def t72242 : CertTree := (.conflictDup 2 4 6 8)
theorem t72242_ok : checkTreeNode 11 72 10 [1,2,9,6,4,0,7,8,5,0] [] [] t72242 = true := by
  decide +kernel
def t72241 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t72241_ok : checkTreeNode 11 72 10 [1,2,0,6,4,0,7,8,5,0] [9] [] t72241 = true := by
  decide +kernel
def t72240 : CertTree := (.advance 3 5 t111825)
theorem t72240_ok : checkTreeNode 11 72 10 [1,2,0,6,4,7,0,9,5,8] [] [] t72240 = true := by
  dsimp only [t72240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111825_ok]
  decide +kernel
def t72239 : CertTree := (.advance 3 5 t111824)
theorem t72239_ok : checkTreeNode 11 72 10 [1,2,0,6,4,7,9,0,5,8] [] [] t72239 = true := by
  dsimp only [t72239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111824_ok]
  decide +kernel
def t72238 : CertTree := (.conflictDup 1 3 4 6)
theorem t72238_ok : checkTreeNode 11 72 10 [1,2,9,6,4,7,0,0,5,8] [] [] t72238 = true := by
  decide +kernel
def t72237 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t72237_ok : checkTreeNode 11 72 10 [1,2,0,6,4,7,0,0,5,8] [9] [] t72237 = true := by
  decide +kernel
def t72236 : CertTree := (.advance 3 5 t111823)
theorem t72236_ok : checkTreeNode 11 72 10 [1,2,0,6,4,7,0,8,5,9] [] [] t72236 = true := by
  dsimp only [t72236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111823_ok]
  decide +kernel
def t72235 : CertTree := (.conflictDup 3 6 6 8)
theorem t72235_ok : checkTreeNode 11 72 10 [1,2,0,6,4,7,9,8,5,0] [] [] t72235 = true := by
  decide +kernel
def t72234 : CertTree := (.conflictDup 1 3 4 6)
theorem t72234_ok : checkTreeNode 11 72 10 [1,2,9,6,4,7,0,8,5,0] [] [] t72234 = true := by
  decide +kernel
def t72233 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t72233_ok : checkTreeNode 11 72 10 [1,2,0,6,4,7,0,8,5,0] [9] [] t72233 = true := by
  decide +kernel
def t40128 : CertTree := (.branch false t72326 [(2,t72327),(3,t72328),(5,t72329)])
theorem t40128_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,8,7,5,6] [] [] t40128 = true := by
  dsimp only [t40128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72326_ok,t72327_ok,t72328_ok,t72329_ok]
  decide +kernel
def t40127 : CertTree := (.conflictDup 4 6 7 9)
theorem t40127_ok : checkTreeNode 11 72 9 [1,2,0,0,4,8,0,7,5,6] [] [] t40127 = true := by
  decide +kernel
def t40126 : CertTree := (.conflictDup 3 5 7 9)
theorem t40126_ok : checkTreeNode 11 72 9 [1,2,0,8,4,0,0,7,5,6] [] [] t40126 = true := by
  decide +kernel
def t40125 : CertTree := (.conflictDup 0 3 8 10)
theorem t40125_ok : checkTreeNode 11 72 9 [1,2,8,0,4,0,0,7,5,6] [] [] t40125 = true := by
  decide +kernel
def t40124 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t40124_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,0,7,5,6] [8] [] t40124 = true := by
  decide +kernel
def t40123 : CertTree := (.branch false t72322 [(2,t72323),(3,t72324),(5,t72325)])
theorem t40123_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,7,8,5,6] [] [] t40123 = true := by
  dsimp only [t40123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72322_ok,t72323_ok,t72324_ok,t72325_ok]
  decide +kernel
def t40122 : CertTree := (.branch false t72318 [(2,t72319),(3,t72320),(7,t72321)])
theorem t40122_ok : checkTreeNode 11 72 9 [1,2,0,0,4,8,7,0,5,6] [] [] t40122 = true := by
  dsimp only [t40122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72318_ok,t72319_ok,t72320_ok,t72321_ok]
  decide +kernel
def t40121 : CertTree := (.branch false t72314 [(2,t72315),(5,t72316),(7,t72317)])
theorem t40121_ok : checkTreeNode 11 72 9 [1,2,0,8,4,0,7,0,5,6] [] [] t40121 = true := by
  dsimp only [t40121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72314_ok,t72315_ok,t72316_ok,t72317_ok]
  decide +kernel
def t40120 : CertTree := (.conflictDup 0 3 8 10)
theorem t40120_ok : checkTreeNode 11 72 9 [1,2,8,0,4,0,7,0,5,6] [] [] t40120 = true := by
  decide +kernel
def t40119 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t40119_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,7,0,5,6] [8] [] t40119 = true := by
  decide +kernel
def t40118 : CertTree := (.branch false t72310 [(2,t72311),(3,t72312),(5,t72313)])
theorem t40118_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,8,6,5,7] [] [] t40118 = true := by
  dsimp only [t40118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72310_ok,t72311_ok,t72312_ok,t72313_ok]
  decide +kernel
def t40117 : CertTree := (.conflictDup 4 6 8 10)
theorem t40117_ok : checkTreeNode 11 72 9 [1,2,0,0,4,8,0,6,5,7] [] [] t40117 = true := by
  decide +kernel
def t40116 : CertTree := (.conflictDup 3 5 8 10)
theorem t40116_ok : checkTreeNode 11 72 9 [1,2,0,8,4,0,0,6,5,7] [] [] t40116 = true := by
  decide +kernel
def t40115 : CertTree := (.conflictDup 0 3 7 9)
theorem t40115_ok : checkTreeNode 11 72 9 [1,2,8,0,4,0,0,6,5,7] [] [] t40115 = true := by
  decide +kernel
def t40114 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t40114_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,0,6,5,7] [8] [] t40114 = true := by
  decide +kernel
def t40113 : CertTree := (.conflictDup 6 8 8 10)
theorem t40113_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,7,6,5,8] [] [] t40113 = true := by
  decide +kernel
def t40112 : CertTree := (.dual 3 [(1,p 0x15294914a40d1c318818c2)] [])
theorem t40112_ok : checkTreeNode 11 72 9 [1,2,0,0,4,8,7,6,5,0] [] [] t40112 = true := by
  decide +kernel
def t40111 : CertTree := (.branch false t72306 [(2,t72307),(5,t72308),(9,t72309)])
theorem t40111_ok : checkTreeNode 11 72 9 [1,2,0,8,4,0,7,6,5,0] [] [] t40111 = true := by
  dsimp only [t40111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72306_ok,t72307_ok,t72308_ok,t72309_ok]
  decide +kernel
def t40110 : CertTree := (.conflictDup 0 3 7 9)
theorem t40110_ok : checkTreeNode 11 72 9 [1,2,8,0,4,0,7,6,5,0] [] [] t40110 = true := by
  decide +kernel
def t40109 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t40109_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,7,6,5,0] [8] [] t40109 = true := by
  decide +kernel
def t40108 : CertTree := (.branch false t72302 [(2,t72303),(3,t72304),(5,t72305)])
theorem t40108_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,6,8,5,7] [] [] t40108 = true := by
  dsimp only [t40108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72302_ok,t72303_ok,t72304_ok,t72305_ok]
  decide +kernel
def t40107 : CertTree := (.conflictDup 4 6 8 10)
theorem t40107_ok : checkTreeNode 11 72 9 [1,2,0,0,4,8,6,0,5,7] [] [] t40107 = true := by
  decide +kernel
def t40106 : CertTree := (.conflictDup 3 5 8 10)
theorem t40106_ok : checkTreeNode 11 72 9 [1,2,0,8,4,0,6,0,5,7] [] [] t40106 = true := by
  decide +kernel
def t40105 : CertTree := (.branch false t72298 [(3,t72299),(5,t72300),(7,t72301)])
theorem t40105_ok : checkTreeNode 11 72 9 [1,2,8,0,4,0,6,0,5,7] [] [] t40105 = true := by
  dsimp only [t40105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72298_ok,t72299_ok,t72300_ok,t72301_ok]
  decide +kernel
def t40104 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t40104_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,6,0,5,7] [8] [] t40104 = true := by
  decide +kernel
def t40103 : CertTree := (.conflictDup 6 8 8 10)
theorem t40103_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,6,7,5,8] [] [] t40103 = true := by
  decide +kernel
def t40102 : CertTree := (.conflictDup 4 6 7 9)
theorem t40102_ok : checkTreeNode 11 72 9 [1,2,0,0,4,8,6,7,5,0] [] [] t40102 = true := by
  decide +kernel
def t40101 : CertTree := (.conflictDup 3 5 7 9)
theorem t40101_ok : checkTreeNode 11 72 9 [1,2,0,8,4,0,6,7,5,0] [] [] t40101 = true := by
  decide +kernel
def t40100 : CertTree := (.dual 16 [(1,p 0xa94a48a520528e4c831468a41852082902),(1,p 0x2a52923c63142908),(5,p 0xa94a4863182108)] [])
theorem t40100_ok : checkTreeNode 11 72 9 [1,2,8,0,4,0,6,7,5,0] [] [] t40100 = true := by
  decide +kernel
def t40099 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t40099_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,6,7,5,0] [8] [] t40099 = true := by
  decide +kernel
def t40098 : CertTree := (.conflictDup 5 7 8 10)
theorem t40098_ok : checkTreeNode 11 72 9 [1,2,0,0,4,7,6,0,5,8] [] [] t40098 = true := by
  decide +kernel
def t40097 : CertTree := (.conflictDup 5 7 7 9)
theorem t40097_ok : checkTreeNode 11 72 9 [1,2,0,0,4,7,6,8,5,0] [] [] t40097 = true := by
  decide +kernel
def t40096 : CertTree := (.dual 12 [(1,p 0xa94a4952907148309414420834618830c2)] [])
theorem t40096_ok : checkTreeNode 11 72 9 [1,2,0,8,4,7,6,0,5,0] [] [] t40096 = true := by
  decide +kernel
def t40095 : CertTree := (.conflictDup 0 3 4 6)
theorem t40095_ok : checkTreeNode 11 72 9 [1,2,8,0,4,7,6,0,5,0] [] [] t40095 = true := by
  decide +kernel
def t40094 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t40094_ok : checkTreeNode 11 72 9 [1,2,0,0,4,7,6,0,5,0] [8] [] t40094 = true := by
  decide +kernel
def t40093 : CertTree := (.branch false t72294 [(2,t72295),(5,t72296),(7,t72297)])
theorem t40093_ok : checkTreeNode 11 72 9 [1,2,0,7,4,0,6,0,5,8] [] [] t40093 = true := by
  dsimp only [t40093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72294_ok,t72295_ok,t72296_ok,t72297_ok]
  decide +kernel
def t40092 : CertTree := (.branch false t72290 [(2,t72291),(5,t72292),(9,t72293)])
theorem t40092_ok : checkTreeNode 11 72 9 [1,2,0,7,4,0,6,8,5,0] [] [] t40092 = true := by
  dsimp only [t40092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72290_ok,t72291_ok,t72292_ok,t72293_ok]
  decide +kernel
def t40091 : CertTree := (.branch false t72286 [(2,t72287),(7,t72288),(9,t72289)])
theorem t40091_ok : checkTreeNode 11 72 9 [1,2,0,7,4,8,6,0,5,0] [] [] t40091 = true := by
  dsimp only [t40091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72286_ok,t72287_ok,t72288_ok,t72289_ok]
  decide +kernel
def t40090 : CertTree := (.conflictDup 0 3 3 5)
theorem t40090_ok : checkTreeNode 11 72 9 [1,2,8,7,4,0,6,0,5,0] [] [] t40090 = true := by
  decide +kernel
def t40089 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t40089_ok : checkTreeNode 11 72 9 [1,2,0,7,4,0,6,0,5,0] [8] [] t40089 = true := by
  decide +kernel
def t40088 : CertTree := (.advance 1 3 t72285)
theorem t40088_ok : checkTreeNode 11 72 9 [1,2,7,0,4,0,6,0,5,8] [] [] t40088 = true := by
  dsimp only [t40088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72285_ok]
  decide +kernel
def t40087 : CertTree := (.dual 16 [(1,p 0xa94a48a520528e4c831468a41852082902),(1,p 0x2a52923c63142908),(5,p 0xa94a4863182108)] [])
theorem t40087_ok : checkTreeNode 11 72 9 [1,2,7,0,4,0,6,8,5,0] [] [] t40087 = true := by
  decide +kernel
def t40086 : CertTree := (.dual 9999 [(769,p 0xa94a495290712830941478c41862083102),(2308,p 0xa5284210),(4615,p 0x5294)] [])
theorem t40086_ok : checkTreeNode 11 72 9 [1,2,7,0,4,8,6,0,5,0] [] [] t40086 = true := by
  decide +kernel
def t40085 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t40085_ok : checkTreeNode 11 72 9 [1,2,7,8,4,0,6,0,5,0] [] [] t40085 = true := by
  decide +kernel
def t40084 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t40084_ok : checkTreeNode 11 72 9 [1,2,7,0,4,0,6,0,5,0] [8] [] t40084 = true := by
  decide +kernel
def t40083 : CertTree := (.branch false t72281 [(2,t72282),(3,t72283),(6,t72284)])
theorem t40083_ok : checkTreeNode 11 72 9 [1,2,0,0,4,6,0,8,5,7] [] [] t40083 = true := by
  dsimp only [t40083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72281_ok,t72282_ok,t72283_ok,t72284_ok]
  decide +kernel
def t40082 : CertTree := (.branch false t72277 [(2,t72278),(3,t72279),(7,t72280)])
theorem t40082_ok : checkTreeNode 11 72 9 [1,2,0,0,4,6,8,0,5,7] [] [] t40082 = true := by
  dsimp only [t40082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72277_ok,t72278_ok,t72279_ok,t72280_ok]
  decide +kernel
def t40081 : CertTree := (.conflictDup 3 5 8 10)
theorem t40081_ok : checkTreeNode 11 72 9 [1,2,0,8,4,6,0,0,5,7] [] [] t40081 = true := by
  decide +kernel
def t40080 : CertTree := (.conflictDup 1 3 4 6)
theorem t40080_ok : checkTreeNode 11 72 9 [1,2,8,0,4,6,0,0,5,7] [] [] t40080 = true := by
  decide +kernel
def t40079 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t40079_ok : checkTreeNode 11 72 9 [1,2,0,0,4,6,0,0,5,7] [8] [] t40079 = true := by
  decide +kernel
def t40078 : CertTree := (.branch false t72273 [(2,t72274),(3,t72275),(6,t72276)])
theorem t40078_ok : checkTreeNode 11 72 9 [1,2,0,0,4,6,0,7,5,8] [] [] t40078 = true := by
  dsimp only [t40078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72273_ok,t72274_ok,t72275_ok,t72276_ok]
  decide +kernel
def t40077 : CertTree := (.dual 3 [(1,p 0x15294914a40d1c318818c2)] [])
theorem t40077_ok : checkTreeNode 11 72 9 [1,2,0,0,4,6,8,7,5,0] [] [] t40077 = true := by
  decide +kernel
def t40076 : CertTree := (.conflictDup 3 5 7 9)
theorem t40076_ok : checkTreeNode 11 72 9 [1,2,0,8,4,6,0,7,5,0] [] [] t40076 = true := by
  decide +kernel
def t40075 : CertTree := (.conflictDup 1 3 4 6)
theorem t40075_ok : checkTreeNode 11 72 9 [1,2,8,0,4,6,0,7,5,0] [] [] t40075 = true := by
  decide +kernel
def t40074 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t40074_ok : checkTreeNode 11 72 9 [1,2,0,0,4,6,0,7,5,0] [8] [] t40074 = true := by
  decide +kernel
def t40073 : CertTree := (.conflictDup 5 7 8 10)
theorem t40073_ok : checkTreeNode 11 72 9 [1,2,0,0,4,6,7,0,5,8] [] [] t40073 = true := by
  decide +kernel
def t40072 : CertTree := (.conflictDup 5 7 7 9)
theorem t40072_ok : checkTreeNode 11 72 9 [1,2,0,0,4,6,7,8,5,0] [] [] t40072 = true := by
  decide +kernel
def t40071 : CertTree := (.dual 9997 [(417,p 0xa94a49529071483094144a0834618830c2),(416,p 0xa94a4952907128309414420834618830c2)] [])
theorem t40071_ok : checkTreeNode 11 72 9 [1,2,0,8,4,6,7,0,5,0] [] [] t40071 = true := by
  decide +kernel
def t40070 : CertTree := (.conflictDup 1 3 4 6)
theorem t40070_ok : checkTreeNode 11 72 9 [1,2,8,0,4,6,7,0,5,0] [] [] t40070 = true := by
  decide +kernel
def t40069 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t40069_ok : checkTreeNode 11 72 9 [1,2,0,0,4,6,7,0,5,0] [8] [] t40069 = true := by
  decide +kernel
def t40068 : CertTree := (.branch false t72269 [(2,t72270),(6,t72271),(7,t72272)])
theorem t40068_ok : checkTreeNode 11 72 9 [1,2,0,7,4,6,0,0,5,8] [] [] t40068 = true := by
  dsimp only [t40068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72269_ok,t72270_ok,t72271_ok,t72272_ok]
  decide +kernel
def t40067 : CertTree := (.branch false t72265 [(2,t72266),(6,t72267),(9,t72268)])
theorem t40067_ok : checkTreeNode 11 72 9 [1,2,0,7,4,6,0,8,5,0] [] [] t40067 = true := by
  dsimp only [t40067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72265_ok,t72266_ok,t72267_ok,t72268_ok]
  decide +kernel
def t40066 : CertTree := (.dual 9997 [(417,p 0xa94a49529071483094144a0834618830c2),(416,p 0xa94a4952907128309414420834618830c2)] [])
theorem t40066_ok : checkTreeNode 11 72 9 [1,2,0,7,4,6,8,0,5,0] [] [] t40066 = true := by
  decide +kernel
def t40065 : CertTree := (.conflictDup 1 3 4 6)
theorem t40065_ok : checkTreeNode 11 72 9 [1,2,8,7,4,6,0,0,5,0] [] [] t40065 = true := by
  decide +kernel
def t40064 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t40064_ok : checkTreeNode 11 72 9 [1,2,0,7,4,6,0,0,5,0] [8] [] t40064 = true := by
  decide +kernel
def t40063 : CertTree := (.branch false t72261 [(2,t72262),(5,t72263),(6,t72264)])
theorem t40063_ok : checkTreeNode 11 72 9 [1,2,0,6,4,0,0,8,5,7] [] [] t40063 = true := by
  dsimp only [t40063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72261_ok,t72262_ok,t72263_ok,t72264_ok]
  decide +kernel
def t40062 : CertTree := (.branch false t72257 [(2,t72258),(5,t72259),(7,t72260)])
theorem t40062_ok : checkTreeNode 11 72 9 [1,2,0,6,4,0,8,0,5,7] [] [] t40062 = true := by
  dsimp only [t40062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72257_ok,t72258_ok,t72259_ok,t72260_ok]
  decide +kernel
def t40061 : CertTree := (.conflictDup 4 6 8 10)
theorem t40061_ok : checkTreeNode 11 72 9 [1,2,0,6,4,8,0,0,5,7] [] [] t40061 = true := by
  decide +kernel
def t40060 : CertTree := (.conflictDup 1 3 3 5)
theorem t40060_ok : checkTreeNode 11 72 9 [1,2,8,6,4,0,0,0,5,7] [] [] t40060 = true := by
  decide +kernel
def t40059 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t40059_ok : checkTreeNode 11 72 9 [1,2,0,6,4,0,0,0,5,7] [8] [] t40059 = true := by
  decide +kernel
def t40058 : CertTree := (.branch false t72253 [(2,t72254),(5,t72255),(6,t72256)])
theorem t40058_ok : checkTreeNode 11 72 9 [1,2,0,6,4,0,0,7,5,8] [] [] t40058 = true := by
  dsimp only [t40058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72253_ok,t72254_ok,t72255_ok,t72256_ok]
  decide +kernel
def t40057 : CertTree := (.branch false t72249 [(2,t72250),(5,t72251),(9,t72252)])
theorem t40057_ok : checkTreeNode 11 72 9 [1,2,0,6,4,0,8,7,5,0] [] [] t40057 = true := by
  dsimp only [t40057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72249_ok,t72250_ok,t72251_ok,t72252_ok]
  decide +kernel
def t40056 : CertTree := (.conflictDup 4 6 7 9)
theorem t40056_ok : checkTreeNode 11 72 9 [1,2,0,6,4,8,0,7,5,0] [] [] t40056 = true := by
  decide +kernel
def t40055 : CertTree := (.conflictDup 1 3 3 5)
theorem t40055_ok : checkTreeNode 11 72 9 [1,2,8,6,4,0,0,7,5,0] [] [] t40055 = true := by
  decide +kernel
def t40054 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t40054_ok : checkTreeNode 11 72 9 [1,2,0,6,4,0,0,7,5,0] [8] [] t40054 = true := by
  decide +kernel
def t40053 : CertTree := (.branch false t72245 [(2,t72246),(5,t72247),(7,t72248)])
theorem t40053_ok : checkTreeNode 11 72 9 [1,2,0,6,4,0,7,0,5,8] [] [] t40053 = true := by
  dsimp only [t40053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72245_ok,t72246_ok,t72247_ok,t72248_ok]
  decide +kernel
def t40052 : CertTree := (.branch false t72241 [(2,t72242),(5,t72243),(9,t72244)])
theorem t40052_ok : checkTreeNode 11 72 9 [1,2,0,6,4,0,7,8,5,0] [] [] t40052 = true := by
  dsimp only [t40052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72241_ok,t72242_ok,t72243_ok,t72244_ok]
  decide +kernel
def t40051 : CertTree := (.dual 9997 [(417,p 0xa94a49529071483094144a0834618830c2),(416,p 0xa94a4952907128309414420834618830c2)] [])
theorem t40051_ok : checkTreeNode 11 72 9 [1,2,0,6,4,8,7,0,5,0] [] [] t40051 = true := by
  decide +kernel
def t40050 : CertTree := (.conflictDup 1 3 3 5)
theorem t40050_ok : checkTreeNode 11 72 9 [1,2,8,6,4,0,7,0,5,0] [] [] t40050 = true := by
  decide +kernel
def t40049 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t40049_ok : checkTreeNode 11 72 9 [1,2,0,6,4,0,7,0,5,0] [8] [] t40049 = true := by
  decide +kernel
def t40048 : CertTree := (.branch false t72237 [(2,t72238),(6,t72239),(7,t72240)])
theorem t40048_ok : checkTreeNode 11 72 9 [1,2,0,6,4,7,0,0,5,8] [] [] t40048 = true := by
  dsimp only [t40048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72237_ok,t72238_ok,t72239_ok,t72240_ok]
  decide +kernel
def t40047 : CertTree := (.branch false t72233 [(2,t72234),(6,t72235),(9,t72236)])
theorem t40047_ok : checkTreeNode 11 72 9 [1,2,0,6,4,7,0,8,5,0] [] [] t40047 = true := by
  dsimp only [t40047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72233_ok,t72234_ok,t72235_ok,t72236_ok]
  decide +kernel
def t40046 : CertTree := (.dual 9997 [(417,p 0xa94a49529071483094144a0834618830c2),(416,p 0xa94a4952907128309414420834618830c2)] [])
theorem t40046_ok : checkTreeNode 11 72 9 [1,2,0,6,4,7,8,0,5,0] [] [] t40046 = true := by
  decide +kernel
def t40045 : CertTree := (.conflictDup 0 3 4 6)
theorem t40045_ok : checkTreeNode 11 72 9 [1,2,8,6,4,7,0,0,5,0] [] [] t40045 = true := by
  decide +kernel
def t40044 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t40044_ok : checkTreeNode 11 72 9 [1,2,0,6,4,7,0,0,5,0] [8] [] t40044 = true := by
  decide +kernel
def t19301 : CertTree := (.branch false t40124 [(2,t40125),(3,t40126),(5,t40127),(6,t40128)])
theorem t19301_ok : checkTreeNode 11 72 8 [1,2,0,0,4,0,0,7,5,6] [] [] t19301 = true := by
  dsimp only [t19301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40124_ok,t40125_ok,t40126_ok,t40127_ok,t40128_ok]
  decide +kernel
def t19300 : CertTree := (.branch false t40119 [(2,t40120),(3,t40121),(5,t40122),(7,t40123)])
theorem t19300_ok : checkTreeNode 11 72 8 [1,2,0,0,4,0,7,0,5,6] [] [] t19300 = true := by
  dsimp only [t19300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40119_ok,t40120_ok,t40121_ok,t40122_ok,t40123_ok]
  decide +kernel
def t19299 : CertTree := (.conflictDup 4 6 8 10)
theorem t19299_ok : checkTreeNode 11 72 8 [1,2,0,0,4,7,0,0,5,6] [] [] t19299 = true := by
  decide +kernel
def t19298 : CertTree := (.conflictDup 3 5 8 10)
theorem t19298_ok : checkTreeNode 11 72 8 [1,2,0,7,4,0,0,0,5,6] [] [] t19298 = true := by
  decide +kernel
def t19297 : CertTree := (.dual 1 [(1,p 0x113c63182108)] [])
theorem t19297_ok : checkTreeNode 11 72 8 [1,2,7,0,4,0,0,0,5,6] [] [] t19297 = true := by
  decide +kernel
def t19296 : CertTree := (.dual 30 [(1,p 0xaaaa90628f34518828c2),(2,p 0xaaa88e628d2c418820c2),(2,p 0xa9e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t19296_ok : checkTreeNode 11 72 8 [1,2,0,0,4,0,0,0,5,6] [7] [] t19296 = true := by
  decide +kernel
def t19295 : CertTree := (.branch false t40114 [(2,t40115),(3,t40116),(5,t40117),(6,t40118)])
theorem t19295_ok : checkTreeNode 11 72 8 [1,2,0,0,4,0,0,6,5,7] [] [] t19295 = true := by
  dsimp only [t19295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40114_ok,t40115_ok,t40116_ok,t40117_ok,t40118_ok]
  decide +kernel
def t19294 : CertTree := (.branch false t40109 [(2,t40110),(3,t40111),(5,t40112),(9,t40113)])
theorem t19294_ok : checkTreeNode 11 72 8 [1,2,0,0,4,0,7,6,5,0] [] [] t19294 = true := by
  dsimp only [t19294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40109_ok,t40110_ok,t40111_ok,t40112_ok,t40113_ok]
  decide +kernel
def t19293 : CertTree := (.conflictDup 4 6 7 9)
theorem t19293_ok : checkTreeNode 11 72 8 [1,2,0,0,4,7,0,6,5,0] [] [] t19293 = true := by
  decide +kernel
def t19292 : CertTree := (.conflictDup 3 5 7 9)
theorem t19292_ok : checkTreeNode 11 72 8 [1,2,0,7,4,0,0,6,5,0] [] [] t19292 = true := by
  decide +kernel
def t19291 : CertTree := (.dual 2 [(1,p 0xa94a4913463142908)] [])
theorem t19291_ok : checkTreeNode 11 72 8 [1,2,7,0,4,0,0,6,5,0] [] [] t19291 = true := by
  decide +kernel
def t19290 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f34518828c2),(2,p 0x2a529229482a88e628d2c418820c2),(2,p 0x2a529229481e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t19290_ok : checkTreeNode 11 72 8 [1,2,0,0,4,0,0,6,5,0] [7] [] t19290 = true := by
  decide +kernel
def t19289 : CertTree := (.branch false t40104 [(2,t40105),(3,t40106),(5,t40107),(7,t40108)])
theorem t19289_ok : checkTreeNode 11 72 8 [1,2,0,0,4,0,6,0,5,7] [] [] t19289 = true := by
  dsimp only [t19289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40104_ok,t40105_ok,t40106_ok,t40107_ok,t40108_ok]
  decide +kernel
def t19288 : CertTree := (.branch false t40099 [(2,t40100),(3,t40101),(5,t40102),(9,t40103)])
theorem t19288_ok : checkTreeNode 11 72 8 [1,2,0,0,4,0,6,7,5,0] [] [] t19288 = true := by
  dsimp only [t19288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40099_ok,t40100_ok,t40101_ok,t40102_ok,t40103_ok]
  decide +kernel
def t19287 : CertTree := (.branch false t40094 [(2,t40095),(3,t40096),(7,t40097),(9,t40098)])
theorem t19287_ok : checkTreeNode 11 72 8 [1,2,0,0,4,7,6,0,5,0] [] [] t19287 = true := by
  dsimp only [t19287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40094_ok,t40095_ok,t40096_ok,t40097_ok,t40098_ok]
  decide +kernel
def t19286 : CertTree := (.branch false t40089 [(2,t40090),(5,t40091),(7,t40092),(9,t40093)])
theorem t19286_ok : checkTreeNode 11 72 8 [1,2,0,7,4,0,6,0,5,0] [] [] t19286 = true := by
  dsimp only [t19286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40089_ok,t40090_ok,t40091_ok,t40092_ok,t40093_ok]
  decide +kernel
def t19285 : CertTree := (.branch false t40084 [(3,t40085),(5,t40086),(7,t40087),(9,t40088)])
theorem t19285_ok : checkTreeNode 11 72 8 [1,2,7,0,4,0,6,0,5,0] [] [] t19285 = true := by
  dsimp only [t19285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40084_ok,t40085_ok,t40086_ok,t40087_ok,t40088_ok]
  decide +kernel
def t19284 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t19284_ok : checkTreeNode 11 72 8 [1,2,0,0,4,0,6,0,5,0] [7] [] t19284 = true := by
  decide +kernel
def t19283 : CertTree := (.branch false t40079 [(2,t40080),(3,t40081),(6,t40082),(7,t40083)])
theorem t19283_ok : checkTreeNode 11 72 8 [1,2,0,0,4,6,0,0,5,7] [] [] t19283 = true := by
  dsimp only [t19283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40079_ok,t40080_ok,t40081_ok,t40082_ok,t40083_ok]
  decide +kernel
def t19282 : CertTree := (.branch false t40074 [(2,t40075),(3,t40076),(6,t40077),(9,t40078)])
theorem t19282_ok : checkTreeNode 11 72 8 [1,2,0,0,4,6,0,7,5,0] [] [] t19282 = true := by
  dsimp only [t19282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40074_ok,t40075_ok,t40076_ok,t40077_ok,t40078_ok]
  decide +kernel
def t19281 : CertTree := (.branch false t40069 [(2,t40070),(3,t40071),(7,t40072),(9,t40073)])
theorem t19281_ok : checkTreeNode 11 72 8 [1,2,0,0,4,6,7,0,5,0] [] [] t19281 = true := by
  dsimp only [t19281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40069_ok,t40070_ok,t40071_ok,t40072_ok,t40073_ok]
  decide +kernel
def t19280 : CertTree := (.branch false t40064 [(2,t40065),(6,t40066),(7,t40067),(9,t40068)])
theorem t19280_ok : checkTreeNode 11 72 8 [1,2,0,7,4,6,0,0,5,0] [] [] t19280 = true := by
  dsimp only [t19280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40064_ok,t40065_ok,t40066_ok,t40067_ok,t40068_ok]
  decide +kernel
def t19279 : CertTree := (.conflictDup 0 3 4 6)
theorem t19279_ok : checkTreeNode 11 72 8 [1,2,7,0,4,6,0,0,5,0] [] [] t19279 = true := by
  decide +kernel
def t19278 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f34518828c2),(2,p 0x2a529255520e60e728d2c418820c2),(2,p 0x1529492a78e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t19278_ok : checkTreeNode 11 72 8 [1,2,0,0,4,6,0,0,5,0] [7] [] t19278 = true := by
  decide +kernel
def t19277 : CertTree := (.branch false t40059 [(2,t40060),(5,t40061),(6,t40062),(7,t40063)])
theorem t19277_ok : checkTreeNode 11 72 8 [1,2,0,6,4,0,0,0,5,7] [] [] t19277 = true := by
  dsimp only [t19277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40059_ok,t40060_ok,t40061_ok,t40062_ok,t40063_ok]
  decide +kernel
def t19276 : CertTree := (.branch false t40054 [(2,t40055),(5,t40056),(6,t40057),(9,t40058)])
theorem t19276_ok : checkTreeNode 11 72 8 [1,2,0,6,4,0,0,7,5,0] [] [] t19276 = true := by
  dsimp only [t19276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40054_ok,t40055_ok,t40056_ok,t40057_ok,t40058_ok]
  decide +kernel
def t19275 : CertTree := (.branch false t40049 [(2,t40050),(5,t40051),(7,t40052),(9,t40053)])
theorem t19275_ok : checkTreeNode 11 72 8 [1,2,0,6,4,0,7,0,5,0] [] [] t19275 = true := by
  dsimp only [t19275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40049_ok,t40050_ok,t40051_ok,t40052_ok,t40053_ok]
  decide +kernel
def t19274 : CertTree := (.branch false t40044 [(2,t40045),(6,t40046),(7,t40047),(9,t40048)])
theorem t19274_ok : checkTreeNode 11 72 8 [1,2,0,6,4,7,0,0,5,0] [] [] t19274 = true := by
  dsimp only [t19274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40044_ok,t40045_ok,t40046_ok,t40047_ok,t40048_ok]
  decide +kernel
def t19273 : CertTree := (.conflictDup 0 3 3 5)
theorem t19273_ok : checkTreeNode 11 72 8 [1,2,7,6,4,0,0,0,5,0] [] [] t19273 = true := by
  decide +kernel
def t19272 : CertTree := (.dual 30 [(1,p 0x2a5292555548314398834518828c2),(2,p 0x2a529255544731431882c418820c2),(2,p 0x1529492a79e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t19272_ok : checkTreeNode 11 72 8 [1,2,0,6,4,0,0,0,5,0] [7] [] t19272 = true := by
  decide +kernel
def t6995 : CertTree := (.branch false t19296 [(2,t19297),(3,t19298),(5,t19299),(6,t19300),(7,t19301)])
theorem t6995_ok : checkTreeNode 11 72 7 [1,2,0,0,4,0,0,0,5,6] [] [] t6995 = true := by
  dsimp only [t6995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19296_ok,t19297_ok,t19298_ok,t19299_ok,t19300_ok,t19301_ok]
  decide +kernel
def t6994 : CertTree := (.branch false t19290 [(2,t19291),(3,t19292),(5,t19293),(6,t19294),(9,t19295)])
theorem t6994_ok : checkTreeNode 11 72 7 [1,2,0,0,4,0,0,6,5,0] [] [] t6994 = true := by
  dsimp only [t6994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19290_ok,t19291_ok,t19292_ok,t19293_ok,t19294_ok,t19295_ok]
  decide +kernel
def t6993 : CertTree := (.branch false t19284 [(2,t19285),(3,t19286),(5,t19287),(7,t19288),(9,t19289)])
theorem t6993_ok : checkTreeNode 11 72 7 [1,2,0,0,4,0,6,0,5,0] [] [] t6993 = true := by
  dsimp only [t6993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19284_ok,t19285_ok,t19286_ok,t19287_ok,t19288_ok,t19289_ok]
  decide +kernel
def t6992 : CertTree := (.branch false t19278 [(2,t19279),(3,t19280),(6,t19281),(7,t19282),(9,t19283)])
theorem t6992_ok : checkTreeNode 11 72 7 [1,2,0,0,4,6,0,0,5,0] [] [] t6992 = true := by
  dsimp only [t6992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19278_ok,t19279_ok,t19280_ok,t19281_ok,t19282_ok,t19283_ok]
  decide +kernel
def t6991 : CertTree := (.branch false t19272 [(2,t19273),(5,t19274),(6,t19275),(7,t19276),(9,t19277)])
theorem t6991_ok : checkTreeNode 11 72 7 [1,2,0,6,4,0,0,0,5,0] [] [] t6991 = true := by
  dsimp only [t6991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19272_ok,t19273_ok,t19274_ok,t19275_ok,t19276_ok,t19277_ok]
  decide +kernel
def t6990 : CertTree := (.dual 10000 [(1111,p 0x2a52925533c731468a41852082902),(2222,p 0x54a52489e318c),(2223,p 0xa52889e318c)] [])
theorem t6990_ok : checkTreeNode 11 72 7 [1,2,6,0,4,0,0,0,5,0] [] [] t6990 = true := by
  decide +kernel
def t6989 : CertTree := (.dual 30 [(1,p 0x54a524aaaa90628f34518828c2),(2,p 0x54a524aaa88e628d2c418820c2),(2,p 0x54a524a9e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t6989_ok : checkTreeNode 11 72 7 [1,2,0,0,4,0,0,0,5,0] [6] [] t6989 = true := by
  decide +kernel
def t1989 : CertTree := (.branch false t6989 [(2,t6990),(3,t6991),(5,t6992),(6,t6993),(7,t6994),(9,t6995)])
theorem t1989_ok : checkTreeNode 11 72 6 [1,2,0,0,4,0,0,0,5,0] [] [] t1989 = true := by
  dsimp only [t1989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6989_ok,t6990_ok,t6991_ok,t6992_ok,t6993_ok,t6994_ok,t6995_ok]
  decide +kernel
end Pure11L72
