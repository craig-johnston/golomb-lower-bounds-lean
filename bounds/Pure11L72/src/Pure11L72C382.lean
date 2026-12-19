import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230323 : CertTree := (.conflictDup 2 4 6 10)
theorem t230323_ok : checkTreeNode 11 72 19 [1,2,18,10,4,7,5,8,9,6] [] [] t230323 = true := by
  decide +kernel
def t230322 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230322_ok : checkTreeNode 11 72 19 [1,2,0,10,4,7,5,8,9,6] [18] [] t230322 = true := by
  decide +kernel
def t229830 : CertTree := (.conflictDup 0 4 6 10)
theorem t229830_ok : checkTreeNode 11 72 18 [1,2,17,9,4,7,5,10,8,6] [] [] t229830 = true := by
  decide +kernel
def t229829 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229829_ok : checkTreeNode 11 72 18 [1,2,0,9,4,7,5,10,8,6] [17] [] t229829 = true := by
  decide +kernel
def t229828 : CertTree := (.branch false t230322 [(2,t230323)])
theorem t229828_ok : checkTreeNode 11 72 18 [1,2,0,10,4,7,5,8,9,6] [] [] t229828 = true := by
  dsimp only [t229828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230322_ok,t230323_ok]
  decide +kernel
def t228457 : CertTree := (.branch false t229829 [(2,t229830)])
theorem t228457_ok : checkTreeNode 11 72 17 [1,2,0,9,4,7,5,10,8,6] [] [] t228457 = true := by
  dsimp only [t228457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229829_ok,t229830_ok]
  decide +kernel
def t228456 : CertTree := (.advance 7 9 t229828)
theorem t228456_ok : checkTreeNode 11 72 17 [1,2,0,10,4,7,5,8,9,6] [] [] t228456 = true := by
  dsimp only [t228456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229828_ok]
  decide +kernel
def t225807 : CertTree := (.advance 4 7 t228457)
theorem t225807_ok : checkTreeNode 11 72 16 [1,2,0,9,4,7,5,10,8,6] [] [] t225807 = true := by
  dsimp only [t225807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228457_ok]
  decide +kernel
def t225806 : CertTree := (.advance 4 7 t228456)
theorem t225806_ok : checkTreeNode 11 72 16 [1,2,0,10,4,7,5,8,9,6] [] [] t225806 = true := by
  dsimp only [t225806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228456_ok]
  decide +kernel
def t220303 : CertTree := (.advance 6 8 t225807)
theorem t220303_ok : checkTreeNode 11 72 15 [1,2,0,9,4,7,5,10,8,6] [] [] t220303 = true := by
  dsimp only [t220303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225807_ok]
  decide +kernel
def t220302 : CertTree := (.advance 8 10 t225806)
theorem t220302_ok : checkTreeNode 11 72 15 [1,2,0,10,4,7,5,8,9,6] [] [] t220302 = true := by
  dsimp only [t220302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225806_ok]
  decide +kernel
def t207626 : CertTree := (.conflictDup 4 7 7 10)
theorem t207626_ok : checkTreeNode 11 72 14 [1,2,8,0,4,13,5,7,9,6] [] [] t207626 = true := by
  decide +kernel
def t207625 : CertTree := (.conflictDup 1 5 6 10)
theorem t207625_ok : checkTreeNode 11 72 14 [1,2,8,13,4,0,5,7,9,6] [] [] t207625 = true := by
  decide +kernel
def t207624 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t207624_ok : checkTreeNode 11 72 14 [1,2,8,0,4,0,5,7,9,6] [13] [] t207624 = true := by
  decide +kernel
def t207623 : CertTree := (.advance 8 10 t220303)
theorem t207623_ok : checkTreeNode 11 72 14 [1,2,0,9,4,7,5,10,8,6] [] [] t207623 = true := by
  dsimp only [t207623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220303_ok]
  decide +kernel
def t207622 : CertTree := (.advance 3 5 t220302)
theorem t207622_ok : checkTreeNode 11 72 14 [1,2,0,10,4,7,5,8,9,6] [] [] t207622 = true := by
  dsimp only [t207622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220302_ok]
  decide +kernel
def t207621 : CertTree := (.conflictDup 1 5 7 10)
theorem t207621_ok : checkTreeNode 11 72 14 [1,2,7,13,4,11,5,12,6,8] [] [] t207621 = true := by
  decide +kernel
def t207620 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t207620_ok : checkTreeNode 11 72 14 [1,2,7,0,4,11,5,12,6,8] [13] [] t207620 = true := by
  decide +kernel
def t183292 : CertTree := (.conflictDup 4 6 7 9)
theorem t183292_ok : checkTreeNode 11 72 13 [1,2,8,0,4,12,5,9,7,6] [] [] t183292 = true := by
  decide +kernel
def t183291 : CertTree := (.conflictDup 1 4 7 10)
theorem t183291_ok : checkTreeNode 11 72 13 [1,2,8,12,4,0,5,9,7,6] [] [] t183291 = true := by
  decide +kernel
def t183290 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t183290_ok : checkTreeNode 11 72 13 [1,2,8,0,4,0,5,9,7,6] [12] [] t183290 = true := by
  decide +kernel
def t183289 : CertTree := (.branch false t207624 [(3,t207625),(5,t207626)])
theorem t183289_ok : checkTreeNode 11 72 13 [1,2,8,0,4,0,5,7,9,6] [] [] t183289 = true := by
  dsimp only [t183289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207624_ok,t207625_ok,t207626_ok]
  decide +kernel
def t183288 : CertTree := (.advance 3 5 t207623)
theorem t183288_ok : checkTreeNode 11 72 13 [1,2,0,9,4,7,5,10,8,6] [] [] t183288 = true := by
  dsimp only [t183288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207623_ok]
  decide +kernel
def t183287 : CertTree := (.advance 6 8 t207622)
theorem t183287_ok : checkTreeNode 11 72 13 [1,2,0,10,4,7,5,8,9,6] [] [] t183287 = true := by
  dsimp only [t183287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207622_ok]
  decide +kernel
def t183286 : CertTree := (.conflictDup 4 6 6 8)
theorem t183286_ok : checkTreeNode 11 72 13 [1,2,7,0,4,12,5,11,8,6] [] [] t183286 = true := by
  decide +kernel
def t183285 : CertTree := (.conflictDup 1 5 7 10)
theorem t183285_ok : checkTreeNode 11 72 13 [1,2,7,12,4,0,5,11,8,6] [] [] t183285 = true := by
  decide +kernel
def t183284 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t183284_ok : checkTreeNode 11 72 13 [1,2,7,0,4,0,5,11,8,6] [12] [] t183284 = true := by
  decide +kernel
def t183283 : CertTree := (.conflictDup 4 7 7 9)
theorem t183283_ok : checkTreeNode 11 72 13 [1,2,7,0,4,11,5,12,8,6] [] [] t183283 = true := by
  decide +kernel
def t183282 : CertTree := (.conflictDup 3 5 5 7)
theorem t183282_ok : checkTreeNode 11 72 13 [1,2,7,12,4,11,5,0,8,6] [] [] t183282 = true := by
  decide +kernel
def t183281 : CertTree := (.dual 4 [(1,p 0x112107162906),(2,p 0x4210)] [])
theorem t183281_ok : checkTreeNode 11 72 13 [1,2,7,0,4,11,5,0,8,6] [12] [] t183281 = true := by
  decide +kernel
def t183280 : CertTree := (.conflictDup 5 7 8 10)
theorem t183280_ok : checkTreeNode 11 72 13 [1,2,7,0,4,12,5,8,11,6] [] [] t183280 = true := by
  decide +kernel
def t183279 : CertTree := (.conflictDup 1 5 7 10)
theorem t183279_ok : checkTreeNode 11 72 13 [1,2,7,12,4,0,5,8,11,6] [] [] t183279 = true := by
  decide +kernel
def t183278 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t183278_ok : checkTreeNode 11 72 13 [1,2,7,0,4,0,5,8,11,6] [12] [] t183278 = true := by
  decide +kernel
def t183277 : CertTree := (.conflictDup 4 7 7 9)
theorem t183277_ok : checkTreeNode 11 72 13 [1,2,7,0,4,11,5,8,12,6] [] [] t183277 = true := by
  decide +kernel
def t183276 : CertTree := (.conflictDup 3 5 5 7)
theorem t183276_ok : checkTreeNode 11 72 13 [1,2,7,12,4,11,5,8,0,6] [] [] t183276 = true := by
  decide +kernel
def t183275 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t183275_ok : checkTreeNode 11 72 13 [1,2,7,0,4,11,5,8,0,6] [12] [] t183275 = true := by
  decide +kernel
def t183274 : CertTree := (.dual 10000 [(3333,p 0x2908),(3334,p 0x2108)] [])
theorem t183274_ok : checkTreeNode 11 72 13 [1,2,8,0,4,12,5,9,6,7] [] [] t183274 = true := by
  decide +kernel
def t183273 : CertTree := (.conflictDup 1 4 7 10)
theorem t183273_ok : checkTreeNode 11 72 13 [1,2,8,12,4,0,5,9,6,7] [] [] t183273 = true := by
  decide +kernel
def t183272 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t183272_ok : checkTreeNode 11 72 13 [1,2,8,0,4,0,5,9,6,7] [12] [] t183272 = true := by
  decide +kernel
def t183271 : CertTree := (.conflictDup 5 7 7 9)
theorem t183271_ok : checkTreeNode 11 72 13 [1,2,7,0,4,12,5,11,6,8] [] [] t183271 = true := by
  decide +kernel
def t183270 : CertTree := (.conflictDup 1 5 7 10)
theorem t183270_ok : checkTreeNode 11 72 13 [1,2,7,12,4,0,5,11,6,8] [] [] t183270 = true := by
  decide +kernel
def t183269 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t183269_ok : checkTreeNode 11 72 13 [1,2,7,0,4,0,5,11,6,8] [12] [] t183269 = true := by
  decide +kernel
def t183268 : CertTree := (.branch false t207620 [(3,t207621)])
theorem t183268_ok : checkTreeNode 11 72 13 [1,2,7,0,4,11,5,12,6,8] [] [] t183268 = true := by
  dsimp only [t183268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207620_ok,t207621_ok]
  decide +kernel
def t183267 : CertTree := (.conflictDup 3 5 5 7)
theorem t183267_ok : checkTreeNode 11 72 13 [1,2,7,12,4,11,5,0,6,8] [] [] t183267 = true := by
  decide +kernel
def t183266 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t183266_ok : checkTreeNode 11 72 13 [1,2,7,0,4,11,5,0,6,8] [12] [] t183266 = true := by
  decide +kernel
def t150625 : CertTree := (.branch false t183290 [(3,t183291),(5,t183292)])
theorem t150625_ok : checkTreeNode 11 72 12 [1,2,8,0,4,0,5,9,7,6] [] [] t150625 = true := by
  dsimp only [t150625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183290_ok,t183291_ok,t183292_ok]
  decide +kernel
def t150624 : CertTree := (.advance 6 8 t183289)
theorem t150624_ok : checkTreeNode 11 72 12 [1,2,8,0,4,0,5,7,9,6] [] [] t150624 = true := by
  dsimp only [t150624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183289_ok]
  decide +kernel
def t150623 : CertTree := (.advance 5 7 t183288)
theorem t150623_ok : checkTreeNode 11 72 12 [1,2,0,9,4,7,5,10,8,6] [] [] t150623 = true := by
  dsimp only [t150623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183288_ok]
  decide +kernel
def t150622 : CertTree := (.advance 5 7 t183287)
theorem t150622_ok : checkTreeNode 11 72 12 [1,2,0,10,4,7,5,8,9,6] [] [] t150622 = true := by
  dsimp only [t150622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183287_ok]
  decide +kernel
def t150621 : CertTree := (.branch false t183284 [(3,t183285),(5,t183286)])
theorem t150621_ok : checkTreeNode 11 72 12 [1,2,7,0,4,0,5,11,8,6] [] [] t150621 = true := by
  dsimp only [t150621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183284_ok,t183285_ok,t183286_ok]
  decide +kernel
def t150620 : CertTree := (.branch false t183281 [(3,t183282),(7,t183283)])
theorem t150620_ok : checkTreeNode 11 72 12 [1,2,7,0,4,11,5,0,8,6] [] [] t150620 = true := by
  dsimp only [t150620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183281_ok,t183282_ok,t183283_ok]
  decide +kernel
def t150619 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c73143188)] [])
theorem t150619_ok : checkTreeNode 11 72 12 [1,2,7,11,4,0,5,0,8,6] [] [] t150619 = true := by
  decide +kernel
def t150618 : CertTree := (.dual 10000 [(833,p 0x2a520e44831478a41852082902),(834,p 0x2a420e3c73142908)] [])
theorem t150618_ok : checkTreeNode 11 72 12 [1,2,7,0,4,0,5,0,8,6] [11] [] t150618 = true := by
  decide +kernel
def t150617 : CertTree := (.branch false t183278 [(3,t183279),(5,t183280)])
theorem t150617_ok : checkTreeNode 11 72 12 [1,2,7,0,4,0,5,8,11,6] [] [] t150617 = true := by
  dsimp only [t150617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183278_ok,t183279_ok,t183280_ok]
  decide +kernel
def t150616 : CertTree := (.branch false t183275 [(3,t183276),(8,t183277)])
theorem t150616_ok : checkTreeNode 11 72 12 [1,2,7,0,4,11,5,8,0,6] [] [] t150616 = true := by
  dsimp only [t150616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183275_ok,t183276_ok,t183277_ok]
  decide +kernel
def t150615 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a)] [])
theorem t150615_ok : checkTreeNode 11 72 12 [1,2,7,11,4,0,5,8,0,6] [] [] t150615 = true := by
  decide +kernel
def t150614 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t150614_ok : checkTreeNode 11 72 12 [1,2,7,0,4,0,5,8,0,6] [11] [] t150614 = true := by
  decide +kernel
def t150613 : CertTree := (.branch false t183272 [(3,t183273),(5,t183274)])
theorem t150613_ok : checkTreeNode 11 72 12 [1,2,8,0,4,0,5,9,6,7] [] [] t150613 = true := by
  dsimp only [t150613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183272_ok,t183273_ok,t183274_ok]
  decide +kernel
def t150612 : CertTree := (.branch false t183269 [(3,t183270),(5,t183271)])
theorem t150612_ok : checkTreeNode 11 72 12 [1,2,7,0,4,0,5,11,6,8] [] [] t150612 = true := by
  dsimp only [t150612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183269_ok,t183270_ok,t183271_ok]
  decide +kernel
def t150611 : CertTree := (.branch false t183266 [(3,t183267),(7,t183268)])
theorem t150611_ok : checkTreeNode 11 72 12 [1,2,7,0,4,11,5,0,6,8] [] [] t150611 = true := by
  dsimp only [t150611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183266_ok,t183267_ok,t183268_ok]
  decide +kernel
def t150610 : CertTree := (.dual 10000 [(833,p 0x2a520e4483143988),(834,p 0x1521071e398a)] [])
theorem t150610_ok : checkTreeNode 11 72 12 [1,2,7,11,4,0,5,0,6,8] [] [] t150610 = true := by
  decide +kernel
def t150609 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t150609_ok : checkTreeNode 11 72 12 [1,2,7,0,4,0,5,0,6,8] [11] [] t150609 = true := by
  decide +kernel
def t150608 : CertTree := (.conflictDup 4 6 8 10)
theorem t150608_ok : checkTreeNode 11 72 12 [1,2,0,6,4,11,5,9,8,7] [] [] t150608 = true := by
  decide +kernel
def t150607 : CertTree := (.conflictDup 0 5 7 10)
theorem t150607_ok : checkTreeNode 11 72 12 [1,2,11,6,4,0,5,9,8,7] [] [] t150607 = true := by
  decide +kernel
def t150606 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150606_ok : checkTreeNode 11 72 12 [1,2,0,6,4,0,5,9,8,7] [11] [] t150606 = true := by
  decide +kernel
def t150605 : CertTree := (.conflictDup 3 6 7 9)
theorem t150605_ok : checkTreeNode 11 72 12 [1,2,0,6,4,9,5,11,8,7] [] [] t150605 = true := by
  decide +kernel
def t150604 : CertTree := (.conflictDup 0 3 5 7)
theorem t150604_ok : checkTreeNode 11 72 12 [1,2,11,6,4,9,5,0,8,7] [] [] t150604 = true := by
  decide +kernel
def t150603 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t150603_ok : checkTreeNode 11 72 12 [1,2,0,6,4,9,5,0,8,7] [11] [] t150603 = true := by
  decide +kernel
def t150602 : CertTree := (.conflictDup 5 7 8 10)
theorem t150602_ok : checkTreeNode 11 72 12 [1,2,0,6,4,11,5,8,9,7] [] [] t150602 = true := by
  decide +kernel
def t150601 : CertTree := (.conflictDup 0 5 7 10)
theorem t150601_ok : checkTreeNode 11 72 12 [1,2,11,6,4,0,5,8,9,7] [] [] t150601 = true := by
  decide +kernel
def t150600 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t150600_ok : checkTreeNode 11 72 12 [1,2,0,6,4,0,5,8,9,7] [11] [] t150600 = true := by
  decide +kernel
def t111780 : CertTree := (.conflictDup 3 6 7 10)
theorem t111780_ok : checkTreeNode 11 72 11 [1,2,0,8,4,10,5,9,7,6] [] [] t111780 = true := by
  decide +kernel
def t111779 : CertTree := (.conflictDup 0 3 8 10)
theorem t111779_ok : checkTreeNode 11 72 11 [1,2,10,8,4,0,5,9,7,6] [] [] t111779 = true := by
  decide +kernel
def t111778 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t111778_ok : checkTreeNode 11 72 11 [1,2,0,8,4,0,5,9,7,6] [10] [] t111778 = true := by
  decide +kernel
def t111777 : CertTree := (.advance 0 3 t150625)
theorem t111777_ok : checkTreeNode 11 72 11 [1,2,8,0,4,0,5,9,7,6] [] [] t111777 = true := by
  dsimp only [t111777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150625_ok]
  decide +kernel
def t111776 : CertTree := (.conflictDup 4 6 8 10)
theorem t111776_ok : checkTreeNode 11 72 11 [1,2,0,9,4,10,5,7,8,6] [] [] t111776 = true := by
  decide +kernel
def t111775 : CertTree := (.conflictDup 1 4 7 10)
theorem t111775_ok : checkTreeNode 11 72 11 [1,2,10,9,4,0,5,7,8,6] [] [] t111775 = true := by
  decide +kernel
def t111774 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t111774_ok : checkTreeNode 11 72 11 [1,2,0,9,4,0,5,7,8,6] [10] [] t111774 = true := by
  decide +kernel
def t111773 : CertTree := (.advance 0 3 t150624)
theorem t111773_ok : checkTreeNode 11 72 11 [1,2,8,0,4,0,5,7,9,6] [] [] t111773 = true := by
  dsimp only [t111773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150624_ok]
  decide +kernel
def t111772 : CertTree := (.advance 4 6 t150623)
theorem t111772_ok : checkTreeNode 11 72 11 [1,2,0,9,4,7,5,10,8,6] [] [] t111772 = true := by
  dsimp only [t111772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150623_ok]
  decide +kernel
def t111771 : CertTree := (.conflictDup 1 3 5 7)
theorem t111771_ok : checkTreeNode 11 72 11 [1,2,10,9,4,7,5,0,8,6] [] [] t111771 = true := by
  decide +kernel
def t111770 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t111770_ok : checkTreeNode 11 72 11 [1,2,0,9,4,7,5,0,8,6] [10] [] t111770 = true := by
  decide +kernel
def t111769 : CertTree := (.advance 4 6 t150622)
theorem t111769_ok : checkTreeNode 11 72 11 [1,2,0,10,4,7,5,8,9,6] [] [] t111769 = true := by
  dsimp only [t111769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150622_ok]
  decide +kernel
def t111768 : CertTree := (.conflictDup 0 3 6 8)
theorem t111768_ok : checkTreeNode 11 72 11 [1,2,10,0,4,7,5,8,9,6] [] [] t111768 = true := by
  decide +kernel
def t111767 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t111767_ok : checkTreeNode 11 72 11 [1,2,0,0,4,7,5,8,9,6] [10] [] t111767 = true := by
  decide +kernel
def t111766 : CertTree := (.conflictDup 5 7 8 10)
theorem t111766_ok : checkTreeNode 11 72 11 [1,2,0,7,4,10,5,8,9,6] [] [] t111766 = true := by
  decide +kernel
def t111765 : CertTree := (.conflictDup 1 5 7 10)
theorem t111765_ok : checkTreeNode 11 72 11 [1,2,10,7,4,0,5,8,9,6] [] [] t111765 = true := by
  decide +kernel
def t111764 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t111764_ok : checkTreeNode 11 72 11 [1,2,0,7,4,0,5,8,9,6] [10] [] t111764 = true := by
  decide +kernel
def t111763 : CertTree := (.conflictDup 6 8 8 10)
theorem t111763_ok : checkTreeNode 11 72 11 [1,2,0,7,4,8,5,10,9,6] [] [] t111763 = true := by
  decide +kernel
def t111762 : CertTree := (.conflictDup 0 3 5 7)
theorem t111762_ok : checkTreeNode 11 72 11 [1,2,10,7,4,8,5,0,9,6] [] [] t111762 = true := by
  decide +kernel
def t111761 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t111761_ok : checkTreeNode 11 72 11 [1,2,0,7,4,8,5,0,9,6] [10] [] t111761 = true := by
  decide +kernel
def t111760 : CertTree := (.conflictDup 3 6 7 9)
theorem t111760_ok : checkTreeNode 11 72 11 [1,2,0,7,4,8,5,9,10,6] [] [] t111760 = true := by
  decide +kernel
def t111759 : CertTree := (.conflictDup 0 3 5 7)
theorem t111759_ok : checkTreeNode 11 72 11 [1,2,10,7,4,8,5,9,0,6] [] [] t111759 = true := by
  decide +kernel
def t111758 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t111758_ok : checkTreeNode 11 72 11 [1,2,0,7,4,8,5,9,0,6] [10] [] t111758 = true := by
  decide +kernel
def t111757 : CertTree := (.branch false t150618 [(3,t150619),(5,t150620),(7,t150621)])
theorem t111757_ok : checkTreeNode 11 72 11 [1,2,7,0,4,0,5,0,8,6] [] [] t111757 = true := by
  dsimp only [t111757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150618_ok,t150619_ok,t150620_ok,t150621_ok]
  decide +kernel
def t111756 : CertTree := (.branch false t150614 [(3,t150615),(5,t150616),(8,t150617)])
theorem t111756_ok : checkTreeNode 11 72 11 [1,2,7,0,4,0,5,8,0,6] [] [] t111756 = true := by
  dsimp only [t111756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150614_ok,t150615_ok,t150616_ok,t150617_ok]
  decide +kernel
def t111755 : CertTree := (.conflictDup 3 6 7 10)
theorem t111755_ok : checkTreeNode 11 72 11 [1,2,0,8,4,10,5,9,6,7] [] [] t111755 = true := by
  decide +kernel
def t111754 : CertTree := (.conflictDup 0 3 8 10)
theorem t111754_ok : checkTreeNode 11 72 11 [1,2,10,8,4,0,5,9,6,7] [] [] t111754 = true := by
  decide +kernel
def t111753 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t111753_ok : checkTreeNode 11 72 11 [1,2,0,8,4,0,5,9,6,7] [10] [] t111753 = true := by
  decide +kernel
def t111752 : CertTree := (.advance 0 3 t150613)
theorem t111752_ok : checkTreeNode 11 72 11 [1,2,8,0,4,0,5,9,6,7] [] [] t111752 = true := by
  dsimp only [t111752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150613_ok]
  decide +kernel
def t111751 : CertTree := (.conflictDup 4 7 7 9)
theorem t111751_ok : checkTreeNode 11 72 11 [1,2,0,9,4,7,5,10,6,8] [] [] t111751 = true := by
  decide +kernel
def t111750 : CertTree := (.conflictDup 1 3 5 7)
theorem t111750_ok : checkTreeNode 11 72 11 [1,2,10,9,4,7,5,0,6,8] [] [] t111750 = true := by
  decide +kernel
def t111749 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t111749_ok : checkTreeNode 11 72 11 [1,2,0,9,4,7,5,0,6,8] [10] [] t111749 = true := by
  decide +kernel
def t111748 : CertTree := (.branch false t150609 [(3,t150610),(5,t150611),(7,t150612)])
theorem t111748_ok : checkTreeNode 11 72 11 [1,2,7,0,4,0,5,0,6,8] [] [] t111748 = true := by
  dsimp only [t111748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150609_ok,t150610_ok,t150611_ok,t150612_ok]
  decide +kernel
def t111747 : CertTree := (.conflictDup 5 7 8 10)
theorem t111747_ok : checkTreeNode 11 72 11 [1,2,0,9,4,10,5,6,8,7] [] [] t111747 = true := by
  decide +kernel
def t111746 : CertTree := (.conflictDup 1 4 7 10)
theorem t111746_ok : checkTreeNode 11 72 11 [1,2,10,9,4,0,5,6,8,7] [] [] t111746 = true := by
  decide +kernel
def t111745 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t111745_ok : checkTreeNode 11 72 11 [1,2,0,9,4,0,5,6,8,7] [10] [] t111745 = true := by
  decide +kernel
def t111744 : CertTree := (.conflictDup 3 6 7 10)
theorem t111744_ok : checkTreeNode 11 72 11 [1,2,0,8,4,10,5,6,9,7] [] [] t111744 = true := by
  decide +kernel
def t111743 : CertTree := (.conflictDup 2 5 7 10)
theorem t111743_ok : checkTreeNode 11 72 11 [1,2,10,8,4,0,5,6,9,7] [] [] t111743 = true := by
  decide +kernel
def t111742 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t111742_ok : checkTreeNode 11 72 11 [1,2,0,8,4,0,5,6,9,7] [10] [] t111742 = true := by
  decide +kernel
def t111741 : CertTree := (.branch false t150606 [(2,t150607),(5,t150608)])
theorem t111741_ok : checkTreeNode 11 72 11 [1,2,0,6,4,0,5,9,8,7] [] [] t111741 = true := by
  dsimp only [t111741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150606_ok,t150607_ok,t150608_ok]
  decide +kernel
def t111740 : CertTree := (.branch false t150603 [(2,t150604),(7,t150605)])
theorem t111740_ok : checkTreeNode 11 72 11 [1,2,0,6,4,9,5,0,8,7] [] [] t111740 = true := by
  dsimp only [t111740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150603_ok,t150604_ok,t150605_ok]
  decide +kernel
def t111739 : CertTree := (.branch false t150600 [(2,t150601),(5,t150602)])
theorem t111739_ok : checkTreeNode 11 72 11 [1,2,0,6,4,0,5,8,9,7] [] [] t111739 = true := by
  dsimp only [t111739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150600_ok,t150601_ok,t150602_ok]
  decide +kernel
def t72137 : CertTree := (.branch false t111778 [(2,t111779),(5,t111780)])
theorem t72137_ok : checkTreeNode 11 72 10 [1,2,0,8,4,0,5,9,7,6] [] [] t72137 = true := by
  dsimp only [t72137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111778_ok,t111779_ok,t111780_ok]
  decide +kernel
def t72136 : CertTree := (.conflictDup 4 6 8 10)
theorem t72136_ok : checkTreeNode 11 72 10 [1,2,0,8,4,9,5,0,7,6] [] [] t72136 = true := by
  decide +kernel
def t72135 : CertTree := (.conflictDup 0 3 3 5)
theorem t72135_ok : checkTreeNode 11 72 10 [1,2,9,8,4,0,5,0,7,6] [] [] t72135 = true := by
  decide +kernel
def t72134 : CertTree := (.dual 10003 [(714,p 0x2a520e44831439882c518818c2),(715,p 0x2a520e3c731439882c518818c2)] [])
theorem t72134_ok : checkTreeNode 11 72 10 [1,2,0,8,4,0,5,0,7,6] [9] [] t72134 = true := by
  decide +kernel
def t72133 : CertTree := (.advance 1 3 t111777)
theorem t72133_ok : checkTreeNode 11 72 10 [1,2,8,0,4,0,5,9,7,6] [] [] t72133 = true := by
  dsimp only [t72133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111777_ok]
  decide +kernel
def t72132 : CertTree := (.conflictDup 4 6 8 10)
theorem t72132_ok : checkTreeNode 11 72 10 [1,2,8,0,4,9,5,0,7,6] [] [] t72132 = true := by
  decide +kernel
def t72131 : CertTree := (.conflictDup 3 5 8 10)
theorem t72131_ok : checkTreeNode 11 72 10 [1,2,8,9,4,0,5,0,7,6] [] [] t72131 = true := by
  decide +kernel
def t72130 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t72130_ok : checkTreeNode 11 72 10 [1,2,8,0,4,0,5,0,7,6] [9] [] t72130 = true := by
  decide +kernel
def t72129 : CertTree := (.conflictDup 5 7 8 10)
theorem t72129_ok : checkTreeNode 11 72 10 [1,2,0,0,4,9,5,7,8,6] [] [] t72129 = true := by
  decide +kernel
def t72128 : CertTree := (.branch false t111774 [(2,t111775),(5,t111776)])
theorem t72128_ok : checkTreeNode 11 72 10 [1,2,0,9,4,0,5,7,8,6] [] [] t72128 = true := by
  dsimp only [t72128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111774_ok,t111775_ok,t111776_ok]
  decide +kernel
def t72127 : CertTree := (.conflictDup 0 3 6 8)
theorem t72127_ok : checkTreeNode 11 72 10 [1,2,9,0,4,0,5,7,8,6] [] [] t72127 = true := by
  decide +kernel
def t72126 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t72126_ok : checkTreeNode 11 72 10 [1,2,0,0,4,0,5,7,8,6] [9] [] t72126 = true := by
  decide +kernel
def t72125 : CertTree := (.advance 1 3 t111773)
theorem t72125_ok : checkTreeNode 11 72 10 [1,2,8,0,4,0,5,7,9,6] [] [] t72125 = true := by
  dsimp only [t72125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111773_ok]
  decide +kernel
def t72124 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t72124_ok : checkTreeNode 11 72 10 [1,2,8,0,4,9,5,7,0,6] [] [] t72124 = true := by
  decide +kernel
def t72123 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t72123_ok : checkTreeNode 11 72 10 [1,2,8,9,4,0,5,7,0,6] [] [] t72123 = true := by
  decide +kernel
def t72122 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t72122_ok : checkTreeNode 11 72 10 [1,2,8,0,4,0,5,7,0,6] [9] [] t72122 = true := by
  decide +kernel
def t72121 : CertTree := (.conflictDup 6 8 8 10)
theorem t72121_ok : checkTreeNode 11 72 10 [1,2,0,0,4,7,5,9,8,6] [] [] t72121 = true := by
  decide +kernel
def t72120 : CertTree := (.branch false t111770 [(2,t111771),(7,t111772)])
theorem t72120_ok : checkTreeNode 11 72 10 [1,2,0,9,4,7,5,0,8,6] [] [] t72120 = true := by
  dsimp only [t72120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111770_ok,t111771_ok,t111772_ok]
  decide +kernel
def t72119 : CertTree := (.conflictDup 0 3 5 7)
theorem t72119_ok : checkTreeNode 11 72 10 [1,2,9,0,4,7,5,0,8,6] [] [] t72119 = true := by
  decide +kernel
def t72118 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t72118_ok : checkTreeNode 11 72 10 [1,2,0,0,4,7,5,0,8,6] [9] [] t72118 = true := by
  decide +kernel
def t72117 : CertTree := (.branch false t111767 [(2,t111768),(3,t111769)])
theorem t72117_ok : checkTreeNode 11 72 10 [1,2,0,0,4,7,5,8,9,6] [] [] t72117 = true := by
  dsimp only [t72117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111767_ok,t111768_ok,t111769_ok]
  decide +kernel
def t72116 : CertTree := (.conflictDup 3 5 6 8)
theorem t72116_ok : checkTreeNode 11 72 10 [1,2,0,9,4,7,5,8,0,6] [] [] t72116 = true := by
  decide +kernel
def t72115 : CertTree := (.conflictDup 0 3 5 7)
theorem t72115_ok : checkTreeNode 11 72 10 [1,2,9,0,4,7,5,8,0,6] [] [] t72115 = true := by
  decide +kernel
def t72114 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t72114_ok : checkTreeNode 11 72 10 [1,2,0,0,4,7,5,8,0,6] [9] [] t72114 = true := by
  decide +kernel
def t72113 : CertTree := (.conflictDup 6 8 8 10)
theorem t72113_ok : checkTreeNode 11 72 10 [1,2,0,7,4,0,5,9,8,6] [] [] t72113 = true := by
  decide +kernel
def t72112 : CertTree := (.conflictDup 5 7 8 10)
theorem t72112_ok : checkTreeNode 11 72 10 [1,2,0,7,4,9,5,0,8,6] [] [] t72112 = true := by
  decide +kernel
def t72111 : CertTree := (.conflictDup 1 3 3 5)
theorem t72111_ok : checkTreeNode 11 72 10 [1,2,9,7,4,0,5,0,8,6] [] [] t72111 = true := by
  decide +kernel
def t72110 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t72110_ok : checkTreeNode 11 72 10 [1,2,0,7,4,0,5,0,8,6] [9] [] t72110 = true := by
  decide +kernel
def t72109 : CertTree := (.branch false t111764 [(2,t111765),(5,t111766)])
theorem t72109_ok : checkTreeNode 11 72 10 [1,2,0,7,4,0,5,8,9,6] [] [] t72109 = true := by
  dsimp only [t72109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111764_ok,t111765_ok,t111766_ok]
  decide +kernel
def t72108 : CertTree := (.conflictDup 4 6 6 8)
theorem t72108_ok : checkTreeNode 11 72 10 [1,2,0,7,4,9,5,8,0,6] [] [] t72108 = true := by
  decide +kernel
def t72107 : CertTree := (.conflictDup 1 3 3 5)
theorem t72107_ok : checkTreeNode 11 72 10 [1,2,9,7,4,0,5,8,0,6] [] [] t72107 = true := by
  decide +kernel
def t72106 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t72106_ok : checkTreeNode 11 72 10 [1,2,0,7,4,0,5,8,0,6] [9] [] t72106 = true := by
  decide +kernel
def t72105 : CertTree := (.branch false t111761 [(2,t111762),(7,t111763)])
theorem t72105_ok : checkTreeNode 11 72 10 [1,2,0,7,4,8,5,0,9,6] [] [] t72105 = true := by
  dsimp only [t72105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111761_ok,t111762_ok,t111763_ok]
  decide +kernel
def t72104 : CertTree := (.branch false t111758 [(2,t111759),(8,t111760)])
theorem t72104_ok : checkTreeNode 11 72 10 [1,2,0,7,4,8,5,9,0,6] [] [] t72104 = true := by
  dsimp only [t72104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111758_ok,t111759_ok,t111760_ok]
  decide +kernel
def t72103 : CertTree := (.conflictDup 0 3 4 6)
theorem t72103_ok : checkTreeNode 11 72 10 [1,2,9,7,4,8,5,0,0,6] [] [] t72103 = true := by
  decide +kernel
def t72102 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t72102_ok : checkTreeNode 11 72 10 [1,2,0,7,4,8,5,0,0,6] [9] [] t72102 = true := by
  decide +kernel
def t72101 : CertTree := (.advance 0 3 t111757)
theorem t72101_ok : checkTreeNode 11 72 10 [1,2,7,0,4,0,5,0,8,6] [] [] t72101 = true := by
  dsimp only [t72101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111757_ok]
  decide +kernel
def t72100 : CertTree := (.advance 0 3 t111756)
theorem t72100_ok : checkTreeNode 11 72 10 [1,2,7,0,4,0,5,8,0,6] [] [] t72100 = true := by
  dsimp only [t72100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111756_ok]
  decide +kernel
def t72099 : CertTree := (.branch false t111753 [(2,t111754),(5,t111755)])
theorem t72099_ok : checkTreeNode 11 72 10 [1,2,0,8,4,0,5,9,6,7] [] [] t72099 = true := by
  dsimp only [t72099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111753_ok,t111754_ok,t111755_ok]
  decide +kernel
def t72098 : CertTree := (.conflictDup 4 6 8 10)
theorem t72098_ok : checkTreeNode 11 72 10 [1,2,0,8,4,9,5,0,6,7] [] [] t72098 = true := by
  decide +kernel
def t72097 : CertTree := (.conflictDup 0 3 3 5)
theorem t72097_ok : checkTreeNode 11 72 10 [1,2,9,8,4,0,5,0,6,7] [] [] t72097 = true := by
  decide +kernel
def t72096 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t72096_ok : checkTreeNode 11 72 10 [1,2,0,8,4,0,5,0,6,7] [9] [] t72096 = true := by
  decide +kernel
def t72095 : CertTree := (.advance 1 3 t111752)
theorem t72095_ok : checkTreeNode 11 72 10 [1,2,8,0,4,0,5,9,6,7] [] [] t72095 = true := by
  dsimp only [t72095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111752_ok]
  decide +kernel
def t72094 : CertTree := (.conflictDup 4 6 8 10)
theorem t72094_ok : checkTreeNode 11 72 10 [1,2,8,0,4,9,5,0,6,7] [] [] t72094 = true := by
  decide +kernel
def t72093 : CertTree := (.conflictDup 3 5 8 10)
theorem t72093_ok : checkTreeNode 11 72 10 [1,2,8,9,4,0,5,0,6,7] [] [] t72093 = true := by
  decide +kernel
def t72092 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t72092_ok : checkTreeNode 11 72 10 [1,2,8,0,4,0,5,0,6,7] [9] [] t72092 = true := by
  decide +kernel
def t72091 : CertTree := (.conflictDup 5 7 8 10)
theorem t72091_ok : checkTreeNode 11 72 10 [1,2,0,0,4,9,5,7,6,8] [] [] t72091 = true := by
  decide +kernel
def t72090 : CertTree := (.conflictDup 3 5 7 9)
theorem t72090_ok : checkTreeNode 11 72 10 [1,2,0,9,4,0,5,7,6,8] [] [] t72090 = true := by
  decide +kernel
def t72089 : CertTree := (.conflictDup 0 3 6 8)
theorem t72089_ok : checkTreeNode 11 72 10 [1,2,9,0,4,0,5,7,6,8] [] [] t72089 = true := by
  decide +kernel
def t72088 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t72088_ok : checkTreeNode 11 72 10 [1,2,0,0,4,0,5,7,6,8] [9] [] t72088 = true := by
  decide +kernel
def t72087 : CertTree := (.conflictDup 6 8 8 10)
theorem t72087_ok : checkTreeNode 11 72 10 [1,2,0,0,4,7,5,9,6,8] [] [] t72087 = true := by
  decide +kernel
def t72086 : CertTree := (.branch false t111749 [(2,t111750),(7,t111751)])
theorem t72086_ok : checkTreeNode 11 72 10 [1,2,0,9,4,7,5,0,6,8] [] [] t72086 = true := by
  dsimp only [t72086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111749_ok,t111750_ok,t111751_ok]
  decide +kernel
def t72085 : CertTree := (.conflictDup 0 3 5 7)
theorem t72085_ok : checkTreeNode 11 72 10 [1,2,9,0,4,7,5,0,6,8] [] [] t72085 = true := by
  decide +kernel
def t72084 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t72084_ok : checkTreeNode 11 72 10 [1,2,0,0,4,7,5,0,6,8] [9] [] t72084 = true := by
  decide +kernel
def t72083 : CertTree := (.conflictDup 6 8 8 10)
theorem t72083_ok : checkTreeNode 11 72 10 [1,2,0,7,4,0,5,9,6,8] [] [] t72083 = true := by
  decide +kernel
def t72082 : CertTree := (.conflictDup 5 7 8 10)
theorem t72082_ok : checkTreeNode 11 72 10 [1,2,0,7,4,9,5,0,6,8] [] [] t72082 = true := by
  decide +kernel
def t72081 : CertTree := (.conflictDup 1 3 3 5)
theorem t72081_ok : checkTreeNode 11 72 10 [1,2,9,7,4,0,5,0,6,8] [] [] t72081 = true := by
  decide +kernel
def t72080 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t72080_ok : checkTreeNode 11 72 10 [1,2,0,7,4,0,5,0,6,8] [9] [] t72080 = true := by
  decide +kernel
def t72079 : CertTree := (.advance 0 3 t111748)
theorem t72079_ok : checkTreeNode 11 72 10 [1,2,7,0,4,0,5,0,6,8] [] [] t72079 = true := by
  dsimp only [t72079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111748_ok]
  decide +kernel
def t72078 : CertTree := (.conflictDup 5 7 7 9)
theorem t72078_ok : checkTreeNode 11 72 10 [1,2,0,0,4,9,5,6,8,7] [] [] t72078 = true := by
  decide +kernel
def t72077 : CertTree := (.branch false t111745 [(2,t111746),(5,t111747)])
theorem t72077_ok : checkTreeNode 11 72 10 [1,2,0,9,4,0,5,6,8,7] [] [] t72077 = true := by
  dsimp only [t72077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111745_ok,t111746_ok,t111747_ok]
  decide +kernel
def t72076 : CertTree := (.conflictDup 1 3 6 8)
theorem t72076_ok : checkTreeNode 11 72 10 [1,2,9,0,4,0,5,6,8,7] [] [] t72076 = true := by
  decide +kernel
def t72075 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t72075_ok : checkTreeNode 11 72 10 [1,2,0,0,4,0,5,6,8,7] [9] [] t72075 = true := by
  decide +kernel
def t72074 : CertTree := (.dual 9999 [(588,p 0x1134618828c2),(1177,p 0xb1c318818c2)] [])
theorem t72074_ok : checkTreeNode 11 72 10 [1,2,0,0,4,8,5,6,9,7] [] [] t72074 = true := by
  decide +kernel
def t72073 : CertTree := (.conflictDup 3 5 5 7)
theorem t72073_ok : checkTreeNode 11 72 10 [1,2,0,9,4,8,5,6,0,7] [] [] t72073 = true := by
  decide +kernel
def t72072 : CertTree := (.conflictDup 1 3 6 8)
theorem t72072_ok : checkTreeNode 11 72 10 [1,2,9,0,4,8,5,6,0,7] [] [] t72072 = true := by
  decide +kernel
def t72071 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t72071_ok : checkTreeNode 11 72 10 [1,2,0,0,4,8,5,6,0,7] [9] [] t72071 = true := by
  decide +kernel
def t72070 : CertTree := (.branch false t111742 [(2,t111743),(5,t111744)])
theorem t72070_ok : checkTreeNode 11 72 10 [1,2,0,8,4,0,5,6,9,7] [] [] t72070 = true := by
  dsimp only [t72070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111742_ok,t111743_ok,t111744_ok]
  decide +kernel
def t72069 : CertTree := (.dual 9 [(1,p 0xa94940a49c4a4c2c518828c2)] [])
theorem t72069_ok : checkTreeNode 11 72 10 [1,2,0,8,4,9,5,6,0,7] [] [] t72069 = true := by
  decide +kernel
def t72068 : CertTree := (.conflictDup 1 3 6 8)
theorem t72068_ok : checkTreeNode 11 72 10 [1,2,9,8,4,0,5,6,0,7] [] [] t72068 = true := by
  decide +kernel
def t72067 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t72067_ok : checkTreeNode 11 72 10 [1,2,0,8,4,0,5,6,0,7] [9] [] t72067 = true := by
  decide +kernel
def t72066 : CertTree := (.conflictDup 4 6 7 9)
theorem t72066_ok : checkTreeNode 11 72 10 [1,2,0,0,4,9,5,6,7,8] [] [] t72066 = true := by
  decide +kernel
def t72065 : CertTree := (.conflictDup 3 5 7 9)
theorem t72065_ok : checkTreeNode 11 72 10 [1,2,0,9,4,0,5,6,7,8] [] [] t72065 = true := by
  decide +kernel
def t72064 : CertTree := (.conflictDup 1 3 6 8)
theorem t72064_ok : checkTreeNode 11 72 10 [1,2,9,0,4,0,5,6,7,8] [] [] t72064 = true := by
  decide +kernel
def t72063 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t72063_ok : checkTreeNode 11 72 10 [1,2,0,0,4,0,5,6,7,8] [9] [] t72063 = true := by
  decide +kernel
def t72062 : CertTree := (.advance 3 5 t111741)
theorem t72062_ok : checkTreeNode 11 72 10 [1,2,0,6,4,0,5,9,8,7] [] [] t72062 = true := by
  dsimp only [t72062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111741_ok]
  decide +kernel
def t72061 : CertTree := (.advance 3 5 t111740)
theorem t72061_ok : checkTreeNode 11 72 10 [1,2,0,6,4,9,5,0,8,7] [] [] t72061 = true := by
  dsimp only [t72061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111740_ok]
  decide +kernel
def t72060 : CertTree := (.conflictDup 2 4 8 10)
theorem t72060_ok : checkTreeNode 11 72 10 [1,2,9,6,4,0,5,0,8,7] [] [] t72060 = true := by
  decide +kernel
def t72059 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t72059_ok : checkTreeNode 11 72 10 [1,2,0,6,4,0,5,0,8,7] [9] [] t72059 = true := by
  decide +kernel
def t72058 : CertTree := (.advance 3 5 t111739)
theorem t72058_ok : checkTreeNode 11 72 10 [1,2,0,6,4,0,5,8,9,7] [] [] t72058 = true := by
  dsimp only [t72058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111739_ok]
  decide +kernel
def t72057 : CertTree := (.conflictDup 4 6 6 8)
theorem t72057_ok : checkTreeNode 11 72 10 [1,2,0,6,4,9,5,8,0,7] [] [] t72057 = true := by
  decide +kernel
def t72056 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t72056_ok : checkTreeNode 11 72 10 [1,2,9,6,4,0,5,8,0,7] [] [] t72056 = true := by
  decide +kernel
def t72055 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t72055_ok : checkTreeNode 11 72 10 [1,2,0,6,4,0,5,8,0,7] [9] [] t72055 = true := by
  decide +kernel
def t39978 : CertTree := (.conflictDup 6 8 8 10)
theorem t39978_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,5,8,7,6] [] [] t39978 = true := by
  decide +kernel
def t39977 : CertTree := (.conflictDup 5 7 8 10)
theorem t39977_ok : checkTreeNode 11 72 9 [1,2,0,0,4,8,5,0,7,6] [] [] t39977 = true := by
  decide +kernel
def t39976 : CertTree := (.branch false t72134 [(2,t72135),(5,t72136),(7,t72137)])
theorem t39976_ok : checkTreeNode 11 72 9 [1,2,0,8,4,0,5,0,7,6] [] [] t39976 = true := by
  dsimp only [t39976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72134_ok,t72135_ok,t72136_ok,t72137_ok]
  decide +kernel
def t39975 : CertTree := (.branch false t72130 [(3,t72131),(5,t72132),(7,t72133)])
theorem t39975_ok : checkTreeNode 11 72 9 [1,2,8,0,4,0,5,0,7,6] [] [] t39975 = true := by
  dsimp only [t39975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72130_ok,t72131_ok,t72132_ok,t72133_ok]
  decide +kernel
def t39974 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t39974_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,5,0,7,6] [8] [] t39974 = true := by
  decide +kernel
def t39973 : CertTree := (.branch false t72126 [(2,t72127),(3,t72128),(5,t72129)])
theorem t39973_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,5,7,8,6] [] [] t39973 = true := by
  dsimp only [t39973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72126_ok,t72127_ok,t72128_ok,t72129_ok]
  decide +kernel
def t39972 : CertTree := (.conflictDup 4 6 6 8)
theorem t39972_ok : checkTreeNode 11 72 9 [1,2,0,0,4,8,5,7,0,6] [] [] t39972 = true := by
  decide +kernel
def t39971 : CertTree := (.conflictDup 3 5 6 8)
theorem t39971_ok : checkTreeNode 11 72 9 [1,2,0,8,4,0,5,7,0,6] [] [] t39971 = true := by
  decide +kernel
def t39970 : CertTree := (.branch false t72122 [(3,t72123),(5,t72124),(8,t72125)])
theorem t39970_ok : checkTreeNode 11 72 9 [1,2,8,0,4,0,5,7,0,6] [] [] t39970 = true := by
  dsimp only [t39970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72122_ok,t72123_ok,t72124_ok,t72125_ok]
  decide +kernel
def t39969 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t39969_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,5,7,0,6] [8] [] t39969 = true := by
  decide +kernel
def t39968 : CertTree := (.branch false t72118 [(2,t72119),(3,t72120),(7,t72121)])
theorem t39968_ok : checkTreeNode 11 72 9 [1,2,0,0,4,7,5,0,8,6] [] [] t39968 = true := by
  dsimp only [t39968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72118_ok,t72119_ok,t72120_ok,t72121_ok]
  decide +kernel
def t39967 : CertTree := (.branch false t72114 [(2,t72115),(3,t72116),(8,t72117)])
theorem t39967_ok : checkTreeNode 11 72 9 [1,2,0,0,4,7,5,8,0,6] [] [] t39967 = true := by
  dsimp only [t39967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72114_ok,t72115_ok,t72116_ok,t72117_ok]
  decide +kernel
def t39966 : CertTree := (.conflictDup 3 5 5 7)
theorem t39966_ok : checkTreeNode 11 72 9 [1,2,0,8,4,7,5,0,0,6] [] [] t39966 = true := by
  decide +kernel
def t39965 : CertTree := (.conflictDup 0 3 4 6)
theorem t39965_ok : checkTreeNode 11 72 9 [1,2,8,0,4,7,5,0,0,6] [] [] t39965 = true := by
  decide +kernel
def t39964 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t39964_ok : checkTreeNode 11 72 9 [1,2,0,0,4,7,5,0,0,6] [8] [] t39964 = true := by
  decide +kernel
def t39963 : CertTree := (.branch false t72110 [(2,t72111),(5,t72112),(7,t72113)])
theorem t39963_ok : checkTreeNode 11 72 9 [1,2,0,7,4,0,5,0,8,6] [] [] t39963 = true := by
  dsimp only [t39963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72110_ok,t72111_ok,t72112_ok,t72113_ok]
  decide +kernel
def t39962 : CertTree := (.branch false t72106 [(2,t72107),(5,t72108),(8,t72109)])
theorem t39962_ok : checkTreeNode 11 72 9 [1,2,0,7,4,0,5,8,0,6] [] [] t39962 = true := by
  dsimp only [t39962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72106_ok,t72107_ok,t72108_ok,t72109_ok]
  decide +kernel
def t39961 : CertTree := (.branch false t72102 [(2,t72103),(7,t72104),(8,t72105)])
theorem t39961_ok : checkTreeNode 11 72 9 [1,2,0,7,4,8,5,0,0,6] [] [] t39961 = true := by
  dsimp only [t39961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72102_ok,t72103_ok,t72104_ok,t72105_ok]
  decide +kernel
def t39960 : CertTree := (.conflictDup 0 3 3 5)
theorem t39960_ok : checkTreeNode 11 72 9 [1,2,8,7,4,0,5,0,0,6] [] [] t39960 = true := by
  decide +kernel
def t39959 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t39959_ok : checkTreeNode 11 72 9 [1,2,0,7,4,0,5,0,0,6] [8] [] t39959 = true := by
  decide +kernel
def t39958 : CertTree := (.advance 1 3 t72101)
theorem t39958_ok : checkTreeNode 11 72 9 [1,2,7,0,4,0,5,0,8,6] [] [] t39958 = true := by
  dsimp only [t39958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72101_ok]
  decide +kernel
def t39957 : CertTree := (.advance 1 3 t72100)
theorem t39957_ok : checkTreeNode 11 72 9 [1,2,7,0,4,0,5,8,0,6] [] [] t39957 = true := by
  dsimp only [t39957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72100_ok]
  decide +kernel
def t39956 : CertTree := (.dual 1 [(1,p 0x4c84202108)] [])
theorem t39956_ok : checkTreeNode 11 72 9 [1,2,7,0,4,8,5,0,0,6] [] [] t39956 = true := by
  decide +kernel
def t39955 : CertTree := (.dual 10000 [(1111,p 0xaaa520e4483143988),(556,p 0x1521081a318a),(555,p 0x2a4210)] [])
theorem t39955_ok : checkTreeNode 11 72 9 [1,2,7,8,4,0,5,0,0,6] [] [] t39955 = true := by
  decide +kernel
def t39954 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t39954_ok : checkTreeNode 11 72 9 [1,2,7,0,4,0,5,0,0,6] [8] [] t39954 = true := by
  decide +kernel
def t39953 : CertTree := (.conflictDup 6 8 8 10)
theorem t39953_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,5,8,6,7] [] [] t39953 = true := by
  decide +kernel
def t39952 : CertTree := (.conflictDup 5 7 8 10)
theorem t39952_ok : checkTreeNode 11 72 9 [1,2,0,0,4,8,5,0,6,7] [] [] t39952 = true := by
  decide +kernel
def t39951 : CertTree := (.branch false t72096 [(2,t72097),(5,t72098),(7,t72099)])
theorem t39951_ok : checkTreeNode 11 72 9 [1,2,0,8,4,0,5,0,6,7] [] [] t39951 = true := by
  dsimp only [t39951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72096_ok,t72097_ok,t72098_ok,t72099_ok]
  decide +kernel
def t39950 : CertTree := (.branch false t72092 [(3,t72093),(5,t72094),(7,t72095)])
theorem t39950_ok : checkTreeNode 11 72 9 [1,2,8,0,4,0,5,0,6,7] [] [] t39950 = true := by
  dsimp only [t39950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72092_ok,t72093_ok,t72094_ok,t72095_ok]
  decide +kernel
def t39949 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t39949_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,5,0,6,7] [8] [] t39949 = true := by
  decide +kernel
def t39948 : CertTree := (.branch false t72088 [(2,t72089),(3,t72090),(5,t72091)])
theorem t39948_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,5,7,6,8] [] [] t39948 = true := by
  dsimp only [t39948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72088_ok,t72089_ok,t72090_ok,t72091_ok]
  decide +kernel
def t39947 : CertTree := (.conflictDup 5 7 7 9)
theorem t39947_ok : checkTreeNode 11 72 9 [1,2,0,0,4,8,5,7,6,0] [] [] t39947 = true := by
  decide +kernel
def t39946 : CertTree := (.conflictDup 3 5 6 8)
theorem t39946_ok : checkTreeNode 11 72 9 [1,2,0,8,4,0,5,7,6,0] [] [] t39946 = true := by
  decide +kernel
def t39945 : CertTree := (.dual 16 [(1,p 0xa94a48a520528e4c831468a41852082902),(1,p 0x2a52923c63142908),(5,p 0xa94a4863182108)] [])
theorem t39945_ok : checkTreeNode 11 72 9 [1,2,8,0,4,0,5,7,6,0] [] [] t39945 = true := by
  decide +kernel
def t39944 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t39944_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,5,7,6,0] [8] [] t39944 = true := by
  decide +kernel
def t39943 : CertTree := (.branch false t72084 [(2,t72085),(3,t72086),(7,t72087)])
theorem t39943_ok : checkTreeNode 11 72 9 [1,2,0,0,4,7,5,0,6,8] [] [] t39943 = true := by
  dsimp only [t39943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72084_ok,t72085_ok,t72086_ok,t72087_ok]
  decide +kernel
def t39942 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t39942_ok : checkTreeNode 11 72 9 [1,2,0,0,4,7,5,8,6,0] [] [] t39942 = true := by
  decide +kernel
def t39941 : CertTree := (.conflictDup 3 5 5 7)
theorem t39941_ok : checkTreeNode 11 72 9 [1,2,0,8,4,7,5,0,6,0] [] [] t39941 = true := by
  decide +kernel
def t39940 : CertTree := (.conflictDup 0 3 4 6)
theorem t39940_ok : checkTreeNode 11 72 9 [1,2,8,0,4,7,5,0,6,0] [] [] t39940 = true := by
  decide +kernel
def t39939 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t39939_ok : checkTreeNode 11 72 9 [1,2,0,0,4,7,5,0,6,0] [8] [] t39939 = true := by
  decide +kernel
def t39938 : CertTree := (.branch false t72080 [(2,t72081),(5,t72082),(7,t72083)])
theorem t39938_ok : checkTreeNode 11 72 9 [1,2,0,7,4,0,5,0,6,8] [] [] t39938 = true := by
  dsimp only [t39938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72080_ok,t72081_ok,t72082_ok,t72083_ok]
  decide +kernel
def t39937 : CertTree := (.dual 9 [(1,p 0xa94a48a520528e4c831439882c518828c2)] [])
theorem t39937_ok : checkTreeNode 11 72 9 [1,2,0,7,4,0,5,8,6,0] [] [] t39937 = true := by
  decide +kernel
def t39936 : CertTree := (.dual 9997 [(417,p 0xa94a49529071483094144a0834618830c2),(416,p 0xa94a4952907128309414420834618830c2)] [])
theorem t39936_ok : checkTreeNode 11 72 9 [1,2,0,7,4,8,5,0,6,0] [] [] t39936 = true := by
  decide +kernel
def t39935 : CertTree := (.conflictDup 0 3 3 5)
theorem t39935_ok : checkTreeNode 11 72 9 [1,2,8,7,4,0,5,0,6,0] [] [] t39935 = true := by
  decide +kernel
def t39934 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t39934_ok : checkTreeNode 11 72 9 [1,2,0,7,4,0,5,0,6,0] [8] [] t39934 = true := by
  decide +kernel
def t39933 : CertTree := (.advance 1 3 t72079)
theorem t39933_ok : checkTreeNode 11 72 9 [1,2,7,0,4,0,5,0,6,8] [] [] t39933 = true := by
  dsimp only [t39933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72079_ok]
  decide +kernel
def t39932 : CertTree := (.dual 20 [(2,p 0xa94a48a520528e4c831468a41852082902),(1,p 0x2a52923c73142908),(10,p 0x5294)] [])
theorem t39932_ok : checkTreeNode 11 72 9 [1,2,7,0,4,0,5,8,6,0] [] [] t39932 = true := by
  decide +kernel
def t39931 : CertTree := (.dual 9999 [(769,p 0xa94a495290712830941478c41862083102),(2308,p 0xa5284210),(4615,p 0x5294)] [])
theorem t39931_ok : checkTreeNode 11 72 9 [1,2,7,0,4,8,5,0,6,0] [] [] t39931 = true := by
  decide +kernel
def t39930 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t39930_ok : checkTreeNode 11 72 9 [1,2,7,8,4,0,5,0,6,0] [] [] t39930 = true := by
  decide +kernel
def t39929 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t39929_ok : checkTreeNode 11 72 9 [1,2,7,0,4,0,5,0,6,0] [8] [] t39929 = true := by
  decide +kernel
def t39928 : CertTree := (.branch false t72075 [(2,t72076),(3,t72077),(5,t72078)])
theorem t39928_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,5,6,8,7] [] [] t39928 = true := by
  dsimp only [t39928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72075_ok,t72076_ok,t72077_ok,t72078_ok]
  decide +kernel
def t39927 : CertTree := (.branch false t72071 [(2,t72072),(3,t72073),(8,t72074)])
theorem t39927_ok : checkTreeNode 11 72 9 [1,2,0,0,4,8,5,6,0,7] [] [] t39927 = true := by
  dsimp only [t39927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72071_ok,t72072_ok,t72073_ok,t72074_ok]
  decide +kernel
def t39926 : CertTree := (.branch false t72067 [(2,t72068),(5,t72069),(8,t72070)])
theorem t39926_ok : checkTreeNode 11 72 9 [1,2,0,8,4,0,5,6,0,7] [] [] t39926 = true := by
  dsimp only [t39926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72067_ok,t72068_ok,t72069_ok,t72070_ok]
  decide +kernel
def t39925 : CertTree := (.conflictDup 0 3 6 8)
theorem t39925_ok : checkTreeNode 11 72 9 [1,2,8,0,4,0,5,6,0,7] [] [] t39925 = true := by
  decide +kernel
def t39924 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t39924_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,5,6,0,7] [8] [] t39924 = true := by
  decide +kernel
def t39923 : CertTree := (.branch false t72063 [(2,t72064),(3,t72065),(5,t72066)])
theorem t39923_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,5,6,7,8] [] [] t39923 = true := by
  dsimp only [t39923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72063_ok,t72064_ok,t72065_ok,t72066_ok]
  decide +kernel
def t39922 : CertTree := (.conflictDup 5 7 7 9)
theorem t39922_ok : checkTreeNode 11 72 9 [1,2,0,0,4,8,5,6,7,0] [] [] t39922 = true := by
  decide +kernel
def t39921 : CertTree := (.dual 9 [(1,p 0xa94a48a520528e4c831439882c518828c2)] [])
theorem t39921_ok : checkTreeNode 11 72 9 [1,2,0,8,4,0,5,6,7,0] [] [] t39921 = true := by
  decide +kernel
def t39920 : CertTree := (.conflictDup 0 3 6 8)
theorem t39920_ok : checkTreeNode 11 72 9 [1,2,8,0,4,0,5,6,7,0] [] [] t39920 = true := by
  decide +kernel
def t39919 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t39919_ok : checkTreeNode 11 72 9 [1,2,0,0,4,0,5,6,7,0] [8] [] t39919 = true := by
  decide +kernel
def t39918 : CertTree := (.conflictDup 4 7 8 10)
theorem t39918_ok : checkTreeNode 11 72 9 [1,2,0,0,4,6,5,0,8,7] [] [] t39918 = true := by
  decide +kernel
def t39917 : CertTree := (.dual 10003 [(667,p 0x54a4a0524e29261292912c518828c2),(1333,p 0xa92940b1c318818c2)] [])
theorem t39917_ok : checkTreeNode 11 72 9 [1,2,0,0,4,6,5,8,0,7] [] [] t39917 = true := by
  decide +kernel
def t39916 : CertTree := (.dual 12 [(1,p 0x5552907148309414420834618830c2)] [])
theorem t39916_ok : checkTreeNode 11 72 9 [1,2,0,8,4,6,5,0,0,7] [] [] t39916 = true := by
  decide +kernel
def t39915 : CertTree := (.conflictDup 0 3 5 7)
theorem t39915_ok : checkTreeNode 11 72 9 [1,2,8,0,4,6,5,0,0,7] [] [] t39915 = true := by
  decide +kernel
def t39914 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t39914_ok : checkTreeNode 11 72 9 [1,2,0,0,4,6,5,0,0,7] [8] [] t39914 = true := by
  decide +kernel
def t39913 : CertTree := (.conflictDup 4 7 8 10)
theorem t39913_ok : checkTreeNode 11 72 9 [1,2,0,0,4,6,5,0,7,8] [] [] t39913 = true := by
  decide +kernel
def t39912 : CertTree := (.conflictDup 4 7 7 9)
theorem t39912_ok : checkTreeNode 11 72 9 [1,2,0,0,4,6,5,8,7,0] [] [] t39912 = true := by
  decide +kernel
def t39911 : CertTree := (.dual 9997 [(417,p 0xa94a49529071483094144a0834618830c2),(416,p 0xa94a4952907128309414420834618830c2)] [])
theorem t39911_ok : checkTreeNode 11 72 9 [1,2,0,8,4,6,5,0,7,0] [] [] t39911 = true := by
  decide +kernel
def t39910 : CertTree := (.conflictDup 0 3 5 7)
theorem t39910_ok : checkTreeNode 11 72 9 [1,2,8,0,4,6,5,0,7,0] [] [] t39910 = true := by
  decide +kernel
def t39909 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t39909_ok : checkTreeNode 11 72 9 [1,2,0,0,4,6,5,0,7,0] [8] [] t39909 = true := by
  decide +kernel
def t39908 : CertTree := (.branch false t72059 [(2,t72060),(5,t72061),(7,t72062)])
theorem t39908_ok : checkTreeNode 11 72 9 [1,2,0,6,4,0,5,0,8,7] [] [] t39908 = true := by
  dsimp only [t39908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72059_ok,t72060_ok,t72061_ok,t72062_ok]
  decide +kernel
def t39907 : CertTree := (.branch false t72055 [(2,t72056),(5,t72057),(8,t72058)])
theorem t39907_ok : checkTreeNode 11 72 9 [1,2,0,6,4,0,5,8,0,7] [] [] t39907 = true := by
  dsimp only [t39907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72055_ok,t72056_ok,t72057_ok,t72058_ok]
  decide +kernel
def t39906 : CertTree := (.dual 10 [(1,p 0x5552907128308414420834518828c2)] [])
theorem t39906_ok : checkTreeNode 11 72 9 [1,2,0,6,4,8,5,0,0,7] [] [] t39906 = true := by
  decide +kernel
def t39905 : CertTree := (.conflictDup 1 3 3 5)
theorem t39905_ok : checkTreeNode 11 72 9 [1,2,8,6,4,0,5,0,0,7] [] [] t39905 = true := by
  decide +kernel
def t39904 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t39904_ok : checkTreeNode 11 72 9 [1,2,0,6,4,0,5,0,0,7] [8] [] t39904 = true := by
  decide +kernel
def t19241 : CertTree := (.branch false t39974 [(2,t39975),(3,t39976),(5,t39977),(7,t39978)])
theorem t19241_ok : checkTreeNode 11 72 8 [1,2,0,0,4,0,5,0,7,6] [] [] t19241 = true := by
  dsimp only [t19241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39974_ok,t39975_ok,t39976_ok,t39977_ok,t39978_ok]
  decide +kernel
def t19240 : CertTree := (.branch false t39969 [(2,t39970),(3,t39971),(5,t39972),(8,t39973)])
theorem t19240_ok : checkTreeNode 11 72 8 [1,2,0,0,4,0,5,7,0,6] [] [] t19240 = true := by
  dsimp only [t19240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39969_ok,t39970_ok,t39971_ok,t39972_ok,t39973_ok]
  decide +kernel
def t19239 : CertTree := (.branch false t39964 [(2,t39965),(3,t39966),(7,t39967),(8,t39968)])
theorem t19239_ok : checkTreeNode 11 72 8 [1,2,0,0,4,7,5,0,0,6] [] [] t19239 = true := by
  dsimp only [t19239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39964_ok,t39965_ok,t39966_ok,t39967_ok,t39968_ok]
  decide +kernel
def t19238 : CertTree := (.branch false t39959 [(2,t39960),(5,t39961),(7,t39962),(8,t39963)])
theorem t19238_ok : checkTreeNode 11 72 8 [1,2,0,7,4,0,5,0,0,6] [] [] t19238 = true := by
  dsimp only [t19238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39959_ok,t39960_ok,t39961_ok,t39962_ok,t39963_ok]
  decide +kernel
def t19237 : CertTree := (.branch false t39954 [(3,t39955),(5,t39956),(7,t39957),(8,t39958)])
theorem t19237_ok : checkTreeNode 11 72 8 [1,2,7,0,4,0,5,0,0,6] [] [] t19237 = true := by
  dsimp only [t19237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39954_ok,t39955_ok,t39956_ok,t39957_ok,t39958_ok]
  decide +kernel
def t19236 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t19236_ok : checkTreeNode 11 72 8 [1,2,0,0,4,0,5,0,0,6] [7] [] t19236 = true := by
  decide +kernel
def t19235 : CertTree := (.branch false t39949 [(2,t39950),(3,t39951),(5,t39952),(7,t39953)])
theorem t19235_ok : checkTreeNode 11 72 8 [1,2,0,0,4,0,5,0,6,7] [] [] t19235 = true := by
  dsimp only [t19235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39949_ok,t39950_ok,t39951_ok,t39952_ok,t39953_ok]
  decide +kernel
def t19234 : CertTree := (.branch false t39944 [(2,t39945),(3,t39946),(5,t39947),(9,t39948)])
theorem t19234_ok : checkTreeNode 11 72 8 [1,2,0,0,4,0,5,7,6,0] [] [] t19234 = true := by
  dsimp only [t19234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39944_ok,t39945_ok,t39946_ok,t39947_ok,t39948_ok]
  decide +kernel
def t19233 : CertTree := (.branch false t39939 [(2,t39940),(3,t39941),(7,t39942),(9,t39943)])
theorem t19233_ok : checkTreeNode 11 72 8 [1,2,0,0,4,7,5,0,6,0] [] [] t19233 = true := by
  dsimp only [t19233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39939_ok,t39940_ok,t39941_ok,t39942_ok,t39943_ok]
  decide +kernel
def t19232 : CertTree := (.branch false t39934 [(2,t39935),(5,t39936),(7,t39937),(9,t39938)])
theorem t19232_ok : checkTreeNode 11 72 8 [1,2,0,7,4,0,5,0,6,0] [] [] t19232 = true := by
  dsimp only [t19232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39934_ok,t39935_ok,t39936_ok,t39937_ok,t39938_ok]
  decide +kernel
def t19231 : CertTree := (.branch false t39929 [(3,t39930),(5,t39931),(7,t39932),(9,t39933)])
theorem t19231_ok : checkTreeNode 11 72 8 [1,2,7,0,4,0,5,0,6,0] [] [] t19231 = true := by
  dsimp only [t19231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39929_ok,t39930_ok,t39931_ok,t39932_ok,t39933_ok]
  decide +kernel
def t19230 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t19230_ok : checkTreeNode 11 72 8 [1,2,0,0,4,0,5,0,6,0] [7] [] t19230 = true := by
  decide +kernel
def t19229 : CertTree := (.branch false t39924 [(2,t39925),(3,t39926),(5,t39927),(8,t39928)])
theorem t19229_ok : checkTreeNode 11 72 8 [1,2,0,0,4,0,5,6,0,7] [] [] t19229 = true := by
  dsimp only [t19229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39924_ok,t39925_ok,t39926_ok,t39927_ok,t39928_ok]
  decide +kernel
def t19228 : CertTree := (.branch false t39919 [(2,t39920),(3,t39921),(5,t39922),(9,t39923)])
theorem t19228_ok : checkTreeNode 11 72 8 [1,2,0,0,4,0,5,6,7,0] [] [] t19228 = true := by
  dsimp only [t19228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39919_ok,t39920_ok,t39921_ok,t39922_ok,t39923_ok]
  decide +kernel
def t19227 : CertTree := (.conflictDup 4 6 6 8)
theorem t19227_ok : checkTreeNode 11 72 8 [1,2,0,0,4,7,5,6,0,0] [] [] t19227 = true := by
  decide +kernel
def t19226 : CertTree := (.conflictDup 3 5 6 8)
theorem t19226_ok : checkTreeNode 11 72 8 [1,2,0,7,4,0,5,6,0,0] [] [] t19226 = true := by
  decide +kernel
def t19225 : CertTree := (.dual 11 [(1,p 0x1554a4a0524e44831468a41852082902),(1,p 0xaaa4a503c73142908),(2,p 0x2a4a52)] [])
theorem t19225_ok : checkTreeNode 11 72 8 [1,2,7,0,4,0,5,6,0,0] [] [] t19225 = true := by
  decide +kernel
def t19224 : CertTree := (.dual 30 [(1,p 0x2aa94940a49ca90628f34518828c2),(2,p 0x2aa94940a49c88e628d2c418820c2),(2,p 0x1554a4a078c628b1c318818c2),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t19224_ok : checkTreeNode 11 72 8 [1,2,0,0,4,0,5,6,0,0] [7] [] t19224 = true := by
  decide +kernel
def t19223 : CertTree := (.branch false t39914 [(2,t39915),(3,t39916),(7,t39917),(8,t39918)])
theorem t19223_ok : checkTreeNode 11 72 8 [1,2,0,0,4,6,5,0,0,7] [] [] t19223 = true := by
  dsimp only [t19223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39914_ok,t39915_ok,t39916_ok,t39917_ok,t39918_ok]
  decide +kernel
def t19222 : CertTree := (.branch false t39909 [(2,t39910),(3,t39911),(7,t39912),(9,t39913)])
theorem t19222_ok : checkTreeNode 11 72 8 [1,2,0,0,4,6,5,0,7,0] [] [] t19222 = true := by
  dsimp only [t19222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39909_ok,t39910_ok,t39911_ok,t39912_ok,t39913_ok]
  decide +kernel
def t19221 : CertTree := (.dual 10005 [(556,p 0x1554a4a0524e292614928f34618830c2),(555,p 0x2aa94940d1c318818c2),(556,p 0x2aa94940b1c318818c2),(3333,p 0x5294)] [])
theorem t19221_ok : checkTreeNode 11 72 8 [1,2,0,0,4,6,5,7,0,0] [] [] t19221 = true := by
  decide +kernel
def t19220 : CertTree := (.conflictDup 3 5 5 7)
theorem t19220_ok : checkTreeNode 11 72 8 [1,2,0,7,4,6,5,0,0,0] [] [] t19220 = true := by
  decide +kernel
def t19219 : CertTree := (.conflictDup 0 3 4 6)
theorem t19219_ok : checkTreeNode 11 72 8 [1,2,7,0,4,6,5,0,0,0] [] [] t19219 = true := by
  decide +kernel
def t19218 : CertTree := (.dual 30 [(1,p 0x2aaaa520e290610828f34518828c2),(2,p 0x15555290710830d2c418820c2),(2,p 0x2aa94840b1c318818c2),(1,p 0x54a4a42108),(9,p 0x5294)] [])
theorem t19218_ok : checkTreeNode 11 72 8 [1,2,0,0,4,6,5,0,0,0] [7] [] t19218 = true := by
  decide +kernel
def t19217 : CertTree := (.branch false t39904 [(2,t39905),(5,t39906),(7,t39907),(8,t39908)])
theorem t19217_ok : checkTreeNode 11 72 8 [1,2,0,6,4,0,5,0,0,7] [] [] t19217 = true := by
  dsimp only [t19217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39904_ok,t39905_ok,t39906_ok,t39907_ok,t39908_ok]
  decide +kernel
def t19216 : CertTree := (.dual 9 [(1,p 0x1529492a520e4c831439882c518828c2)] [])
theorem t19216_ok : checkTreeNode 11 72 8 [1,2,0,6,4,0,5,0,7,0] [] [] t19216 = true := by
  decide +kernel
def t19215 : CertTree := (.dual 9 [(1,p 0x1554a4a0524e4c831439882c518828c2),(2,p 0x2a4a52)] [])
theorem t19215_ok : checkTreeNode 11 72 8 [1,2,0,6,4,0,5,7,0,0] [] [] t19215 = true := by
  decide +kernel
def t19214 : CertTree := (.dual 10 [(1,p 0xaaaa94838a418420a34518828c2),(2,p 0x2a4a52)] [])
theorem t19214_ok : checkTreeNode 11 72 8 [1,2,0,6,4,7,5,0,0,0] [] [] t19214 = true := by
  decide +kernel
def t19213 : CertTree := (.conflictDup 0 3 3 5)
theorem t19213_ok : checkTreeNode 11 72 8 [1,2,7,6,4,0,5,0,0,0] [] [] t19213 = true := by
  decide +kernel
def t19212 : CertTree := (.dual 30 [(1,p 0x2aaaa520e548314398834518828c2),(2,p 0x2aaaa520e44731431882c418820c2),(2,p 0x55529081e318a1c318818c2),(1,p 0x54a4a4318c),(9,p 0x5294)] [])
theorem t19212_ok : checkTreeNode 11 72 8 [1,2,0,6,4,0,5,0,0,0] [7] [] t19212 = true := by
  decide +kernel
def t6981 : CertTree := (.branch false t19236 [(2,t19237),(3,t19238),(5,t19239),(7,t19240),(8,t19241)])
theorem t6981_ok : checkTreeNode 11 72 7 [1,2,0,0,4,0,5,0,0,6] [] [] t6981 = true := by
  dsimp only [t6981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19236_ok,t19237_ok,t19238_ok,t19239_ok,t19240_ok,t19241_ok]
  decide +kernel
def t6980 : CertTree := (.branch false t19230 [(2,t19231),(3,t19232),(5,t19233),(7,t19234),(9,t19235)])
theorem t6980_ok : checkTreeNode 11 72 7 [1,2,0,0,4,0,5,0,6,0] [] [] t6980 = true := by
  dsimp only [t6980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19230_ok,t19231_ok,t19232_ok,t19233_ok,t19234_ok,t19235_ok]
  decide +kernel
def t6979 : CertTree := (.branch false t19224 [(2,t19225),(3,t19226),(5,t19227),(8,t19228),(9,t19229)])
theorem t6979_ok : checkTreeNode 11 72 7 [1,2,0,0,4,0,5,6,0,0] [] [] t6979 = true := by
  dsimp only [t6979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19224_ok,t19225_ok,t19226_ok,t19227_ok,t19228_ok,t19229_ok]
  decide +kernel
def t6978 : CertTree := (.branch false t19218 [(2,t19219),(3,t19220),(7,t19221),(8,t19222),(9,t19223)])
theorem t6978_ok : checkTreeNode 11 72 7 [1,2,0,0,4,6,5,0,0,0] [] [] t6978 = true := by
  dsimp only [t6978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19218_ok,t19219_ok,t19220_ok,t19221_ok,t19222_ok,t19223_ok]
  decide +kernel
def t6977 : CertTree := (.branch false t19212 [(2,t19213),(5,t19214),(7,t19215),(8,t19216),(9,t19217)])
theorem t6977_ok : checkTreeNode 11 72 7 [1,2,0,6,4,0,5,0,0,0] [] [] t6977 = true := by
  dsimp only [t6977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19212_ok,t19213_ok,t19214_ok,t19215_ok,t19216_ok,t19217_ok]
  decide +kernel
def t6976 : CertTree := (.dual 10000 [(1111,p 0x2aaaa4a0e44731468a41852082902),(3333,p 0x154c8420318c),(1112,p 0x2a4a52)] [])
theorem t6976_ok : checkTreeNode 11 72 7 [1,2,6,0,4,0,5,0,0,0] [] [] t6976 = true := by
  decide +kernel
def t6975 : CertTree := (.dual 30 [(1,p 0x55554a41ca90628f34518828c2),(2,p 0x55554a41c88e628d2c418820c2),(2,p 0x1554a42078c628b1c318818c2),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t6975_ok : checkTreeNode 11 72 7 [1,2,0,0,4,0,5,0,0,0] [6] [] t6975 = true := by
  decide +kernel
def t1987 : CertTree := (.branch false t6975 [(2,t6976),(3,t6977),(5,t6978),(7,t6979),(8,t6980),(9,t6981)])
theorem t1987_ok : checkTreeNode 11 72 6 [1,2,0,0,4,0,5,0,0,0] [] [] t1987 = true := by
  dsimp only [t1987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6975_ok,t6976_ok,t6977_ok,t6978_ok,t6979_ok,t6980_ok,t6981_ok]
  decide +kernel
end Pure11L72
