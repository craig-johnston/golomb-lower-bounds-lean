import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226051 : CertTree := (.conflictDup 1 4 7 10)
theorem t226051_ok : checkTreeNode 11 72 16 [1,3,6,15,2,12,7,11,5,8] [] [] t226051 = true := by
  decide +kernel
def t226050 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t226050_ok : checkTreeNode 11 72 16 [1,3,6,0,2,12,7,11,5,8] [15] [] t226050 = true := by
  decide +kernel
def t220778 : CertTree := (.conflictDup 1 5 7 10)
theorem t220778_ok : checkTreeNode 11 72 15 [1,3,14,6,2,9,10,13,5,7] [] [] t220778 = true := by
  decide +kernel
def t220777 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220777_ok : checkTreeNode 11 72 15 [1,3,0,6,2,9,10,13,5,7] [14] [] t220777 = true := by
  decide +kernel
def t220776 : CertTree := (.branch false t226050 [(3,t226051)])
theorem t220776_ok : checkTreeNode 11 72 15 [1,3,6,0,2,12,7,11,5,8] [] [] t220776 = true := by
  dsimp only [t220776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226050_ok,t226051_ok]
  decide +kernel
def t220775 : CertTree := (.conflictDup 3 6 6 8)
theorem t220775_ok : checkTreeNode 11 72 15 [1,3,0,9,2,8,14,5,7,6] [] [] t220775 = true := by
  decide +kernel
def t220774 : CertTree := (.conflictDup 0 3 7 10)
theorem t220774_ok : checkTreeNode 11 72 15 [1,3,14,9,2,8,0,5,7,6] [] [] t220774 = true := by
  decide +kernel
def t220773 : CertTree := (.dual 3 [(1,p 0x41ce1c318818c2)] [])
theorem t220773_ok : checkTreeNode 11 72 15 [1,3,0,9,2,8,0,5,7,6] [14] [] t220773 = true := by
  decide +kernel
def t220772 : CertTree := (.conflictDup 3 6 6 8)
theorem t220772_ok : checkTreeNode 11 72 15 [1,3,0,8,2,9,14,5,7,6] [] [] t220772 = true := by
  decide +kernel
def t220771 : CertTree := (.conflictDup 0 3 7 10)
theorem t220771_ok : checkTreeNode 11 72 15 [1,3,14,8,2,9,0,5,7,6] [] [] t220771 = true := by
  decide +kernel
def t220770 : CertTree := (.dual 3 [(1,p 0x41ce1c318818c2)] [])
theorem t220770_ok : checkTreeNode 11 72 15 [1,3,0,8,2,9,0,5,7,6] [14] [] t220770 = true := by
  decide +kernel
def t220769 : CertTree := (.conflictDup 3 5 8 10)
theorem t220769_ok : checkTreeNode 11 72 15 [1,3,8,14,2,7,13,5,10,6] [] [] t220769 = true := by
  decide +kernel
def t220768 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t220768_ok : checkTreeNode 11 72 15 [1,3,8,0,2,7,13,5,10,6] [14] [] t220768 = true := by
  decide +kernel
def t208767 : CertTree := (.conflictDup 5 7 7 10)
theorem t208767_ok : checkTreeNode 11 72 14 [1,3,0,6,2,9,13,10,5,7] [] [] t208767 = true := by
  decide +kernel
def t208766 : CertTree := (.conflictDup 1 4 7 10)
theorem t208766_ok : checkTreeNode 11 72 14 [1,3,13,6,2,9,0,10,5,7] [] [] t208766 = true := by
  decide +kernel
def t208765 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t208765_ok : checkTreeNode 11 72 14 [1,3,0,6,2,9,0,10,5,7] [13] [] t208765 = true := by
  decide +kernel
def t208764 : CertTree := (.branch false t220777 [(2,t220778)])
theorem t208764_ok : checkTreeNode 11 72 14 [1,3,0,6,2,9,10,13,5,7] [] [] t208764 = true := by
  dsimp only [t208764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220777_ok,t220778_ok]
  decide +kernel
def t208763 : CertTree := (.conflictDup 2 4 5 7)
theorem t208763_ok : checkTreeNode 11 72 14 [1,3,13,6,2,9,10,0,5,7] [] [] t208763 = true := by
  decide +kernel
def t208762 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t208762_ok : checkTreeNode 11 72 14 [1,3,0,6,2,9,10,0,5,7] [13] [] t208762 = true := by
  decide +kernel
def t208761 : CertTree := (.conflictDup 4 7 7 10)
theorem t208761_ok : checkTreeNode 11 72 14 [1,3,6,0,2,13,8,11,5,7] [] [] t208761 = true := by
  decide +kernel
def t208760 : CertTree := (.conflictDup 0 4 7 10)
theorem t208760_ok : checkTreeNode 11 72 14 [1,3,6,13,2,0,8,11,5,7] [] [] t208760 = true := by
  decide +kernel
def t208759 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t208759_ok : checkTreeNode 11 72 14 [1,3,6,0,2,0,8,11,5,7] [13] [] t208759 = true := by
  decide +kernel
def t208758 : CertTree := (.advance 4 6 t220776)
theorem t208758_ok : checkTreeNode 11 72 14 [1,3,6,0,2,12,7,11,5,8] [] [] t208758 = true := by
  dsimp only [t208758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220776_ok]
  decide +kernel
def t208757 : CertTree := (.branch false t220773 [(2,t220774),(6,t220775)])
theorem t208757_ok : checkTreeNode 11 72 14 [1,3,0,9,2,8,0,5,7,6] [] [] t208757 = true := by
  dsimp only [t208757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220773_ok,t220774_ok,t220775_ok]
  decide +kernel
def t208756 : CertTree := (.branch false t220770 [(2,t220771),(6,t220772)])
theorem t208756_ok : checkTreeNode 11 72 14 [1,3,0,8,2,9,0,5,7,6] [] [] t208756 = true := by
  dsimp only [t208756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220770_ok,t220771_ok,t220772_ok]
  decide +kernel
def t208755 : CertTree := (.branch false t220768 [(3,t220769)])
theorem t208755_ok : checkTreeNode 11 72 14 [1,3,8,0,2,7,13,5,10,6] [] [] t208755 = true := by
  dsimp only [t208755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220768_ok,t220769_ok]
  decide +kernel
def t208754 : CertTree := (.conflictDup 2 4 7 10)
theorem t208754_ok : checkTreeNode 11 72 14 [1,3,8,13,2,7,0,5,10,6] [] [] t208754 = true := by
  decide +kernel
def t208753 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t208753_ok : checkTreeNode 11 72 14 [1,3,8,0,2,7,0,5,10,6] [13] [] t208753 = true := by
  decide +kernel
def t208752 : CertTree := (.conflictDup 4 7 8 10)
theorem t208752_ok : checkTreeNode 11 72 14 [1,3,8,0,2,7,10,5,13,6] [] [] t208752 = true := by
  decide +kernel
def t208751 : CertTree := (.conflictDup 3 5 6 8)
theorem t208751_ok : checkTreeNode 11 72 14 [1,3,8,13,2,7,10,5,0,6] [] [] t208751 = true := by
  decide +kernel
def t208750 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t208750_ok : checkTreeNode 11 72 14 [1,3,8,0,2,7,10,5,0,6] [13] [] t208750 = true := by
  decide +kernel
def t185975 : CertTree := (.branch false t208765 [(2,t208766),(6,t208767)])
theorem t185975_ok : checkTreeNode 11 72 13 [1,3,0,6,2,9,0,10,5,7] [] [] t185975 = true := by
  dsimp only [t185975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208765_ok,t208766_ok,t208767_ok]
  decide +kernel
def t185974 : CertTree := (.branch false t208762 [(2,t208763),(7,t208764)])
theorem t185974_ok : checkTreeNode 11 72 13 [1,3,0,6,2,9,10,0,5,7] [] [] t185974 = true := by
  dsimp only [t185974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208762_ok,t208763_ok,t208764_ok]
  decide +kernel
def t185973 : CertTree := (.branch false t208759 [(3,t208760),(5,t208761)])
theorem t185973_ok : checkTreeNode 11 72 13 [1,3,6,0,2,0,8,11,5,7] [] [] t185973 = true := by
  dsimp only [t185973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208759_ok,t208760_ok,t208761_ok]
  decide +kernel
def t185972 : CertTree := (.advance 8 10 t208758)
theorem t185972_ok : checkTreeNode 11 72 13 [1,3,6,0,2,12,7,11,5,8] [] [] t185972 = true := by
  dsimp only [t185972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208758_ok]
  decide +kernel
def t185971 : CertTree := (.conflictDup 0 5 7 10)
theorem t185971_ok : checkTreeNode 11 72 13 [1,3,6,12,2,0,7,11,5,8] [] [] t185971 = true := by
  decide +kernel
def t185970 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t185970_ok : checkTreeNode 11 72 13 [1,3,6,0,2,0,7,11,5,8] [12] [] t185970 = true := by
  decide +kernel
def t185969 : CertTree := (.advance 8 10 t208757)
theorem t185969_ok : checkTreeNode 11 72 13 [1,3,0,9,2,8,0,5,7,6] [] [] t185969 = true := by
  dsimp only [t185969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208757_ok]
  decide +kernel
def t185968 : CertTree := (.advance 8 10 t208756)
theorem t185968_ok : checkTreeNode 11 72 13 [1,3,0,8,2,9,0,5,7,6] [] [] t185968 = true := by
  dsimp only [t185968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208756_ok]
  decide +kernel
def t185967 : CertTree := (.branch false t208753 [(3,t208754),(6,t208755)])
theorem t185967_ok : checkTreeNode 11 72 13 [1,3,8,0,2,7,0,5,10,6] [] [] t185967 = true := by
  dsimp only [t185967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208753_ok,t208754_ok,t208755_ok]
  decide +kernel
def t185966 : CertTree := (.branch false t208750 [(3,t208751),(8,t208752)])
theorem t185966_ok : checkTreeNode 11 72 13 [1,3,8,0,2,7,10,5,0,6] [] [] t185966 = true := by
  dsimp only [t185966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208750_ok,t208751_ok,t208752_ok]
  decide +kernel
def t185965 : CertTree := (.conflictDup 5 7 7 10)
theorem t185965_ok : checkTreeNode 11 72 13 [1,3,7,0,2,12,8,5,9,6] [] [] t185965 = true := by
  decide +kernel
def t185964 : CertTree := (.conflictDup 3 5 7 9)
theorem t185964_ok : checkTreeNode 11 72 13 [1,3,7,12,2,0,8,5,9,6] [] [] t185964 = true := by
  decide +kernel
def t185963 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t185963_ok : checkTreeNode 11 72 13 [1,3,7,0,2,0,8,5,9,6] [12] [] t185963 = true := by
  decide +kernel
def t185962 : CertTree := (.conflictDup 4 6 6 8)
theorem t185962_ok : checkTreeNode 11 72 13 [1,3,0,8,2,12,9,5,6,7] [] [] t185962 = true := by
  decide +kernel
def t185961 : CertTree := (.conflictDup 2 4 6 9)
theorem t185961_ok : checkTreeNode 11 72 13 [1,3,12,8,2,0,9,5,6,7] [] [] t185961 = true := by
  decide +kernel
def t185960 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t185960_ok : checkTreeNode 11 72 13 [1,3,0,8,2,0,9,5,6,7] [12] [] t185960 = true := by
  decide +kernel
def t185959 : CertTree := (.conflictDup 4 6 8 10)
theorem t185959_ok : checkTreeNode 11 72 13 [1,3,0,7,2,12,10,5,6,8] [] [] t185959 = true := by
  decide +kernel
def t185958 : CertTree := (.conflictDup 2 4 7 10)
theorem t185958_ok : checkTreeNode 11 72 13 [1,3,12,7,2,0,10,5,6,8] [] [] t185958 = true := by
  decide +kernel
def t185957 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t185957_ok : checkTreeNode 11 72 13 [1,3,0,7,2,0,10,5,6,8] [12] [] t185957 = true := by
  decide +kernel
def t154517 : CertTree := (.conflictDup 5 7 7 10)
theorem t154517_ok : checkTreeNode 11 72 12 [1,3,0,6,2,11,10,9,5,7] [] [] t154517 = true := by
  decide +kernel
def t154516 : CertTree := (.conflictDup 0 4 7 10)
theorem t154516_ok : checkTreeNode 11 72 12 [1,3,11,6,2,0,10,9,5,7] [] [] t154516 = true := by
  decide +kernel
def t154515 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t154515_ok : checkTreeNode 11 72 12 [1,3,0,6,2,0,10,9,5,7] [11] [] t154515 = true := by
  decide +kernel
def t154514 : CertTree := (.conflictDup 4 7 7 10)
theorem t154514_ok : checkTreeNode 11 72 12 [1,3,0,6,2,11,9,10,5,7] [] [] t154514 = true := by
  decide +kernel
def t154513 : CertTree := (.conflictDup 1 5 7 10)
theorem t154513_ok : checkTreeNode 11 72 12 [1,3,11,6,2,0,9,10,5,7] [] [] t154513 = true := by
  decide +kernel
def t154512 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t154512_ok : checkTreeNode 11 72 12 [1,3,0,6,2,0,9,10,5,7] [11] [] t154512 = true := by
  decide +kernel
def t154511 : CertTree := (.advance 8 10 t185975)
theorem t154511_ok : checkTreeNode 11 72 12 [1,3,0,6,2,9,0,10,5,7] [] [] t154511 = true := by
  dsimp only [t154511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185975_ok]
  decide +kernel
def t154510 : CertTree := (.advance 8 10 t185974)
theorem t154510_ok : checkTreeNode 11 72 12 [1,3,0,6,2,9,10,0,5,7] [] [] t154510 = true := by
  dsimp only [t154510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185974_ok]
  decide +kernel
def t154509 : CertTree := (.conflictDup 5 7 7 10)
theorem t154509_ok : checkTreeNode 11 72 12 [1,3,0,6,2,11,10,7,5,9] [] [] t154509 = true := by
  decide +kernel
def t154508 : CertTree := (.conflictDup 1 3 8 10)
theorem t154508_ok : checkTreeNode 11 72 12 [1,3,11,6,2,0,10,7,5,9] [] [] t154508 = true := by
  decide +kernel
def t154507 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t154507_ok : checkTreeNode 11 72 12 [1,3,0,6,2,0,10,7,5,9] [11] [] t154507 = true := by
  decide +kernel
def t154506 : CertTree := (.advance 8 10 t185973)
theorem t154506_ok : checkTreeNode 11 72 12 [1,3,6,0,2,0,8,11,5,7] [] [] t154506 = true := by
  dsimp only [t154506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185973_ok]
  decide +kernel
def t154505 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t154505_ok : checkTreeNode 11 72 12 [1,3,6,0,2,11,8,0,5,7] [] [] t154505 = true := by
  decide +kernel
def t154504 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t154504_ok : checkTreeNode 11 72 12 [1,3,6,11,2,0,8,0,5,7] [] [] t154504 = true := by
  decide +kernel
def t154503 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t154503_ok : checkTreeNode 11 72 12 [1,3,6,0,2,0,8,0,5,7] [11] [] t154503 = true := by
  decide +kernel
def t154502 : CertTree := (.branch false t185970 [(3,t185971),(5,t185972)])
theorem t154502_ok : checkTreeNode 11 72 12 [1,3,6,0,2,0,7,11,5,8] [] [] t154502 = true := by
  dsimp only [t154502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185970_ok,t185971_ok,t185972_ok]
  decide +kernel
def t154501 : CertTree := (.conflictDup 4 6 8 10)
theorem t154501_ok : checkTreeNode 11 72 12 [1,3,6,0,2,11,7,0,5,8] [] [] t154501 = true := by
  decide +kernel
def t154500 : CertTree := (.conflictDup 3 5 8 10)
theorem t154500_ok : checkTreeNode 11 72 12 [1,3,6,11,2,0,7,0,5,8] [] [] t154500 = true := by
  decide +kernel
def t154499 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t154499_ok : checkTreeNode 11 72 12 [1,3,6,0,2,0,7,0,5,8] [11] [] t154499 = true := by
  decide +kernel
def t154498 : CertTree := (.advance 7 9 t185969)
theorem t154498_ok : checkTreeNode 11 72 12 [1,3,0,9,2,8,0,5,7,6] [] [] t154498 = true := by
  dsimp only [t154498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185969_ok]
  decide +kernel
def t154497 : CertTree := (.conflictDup 4 6 8 10)
theorem t154497_ok : checkTreeNode 11 72 12 [1,3,0,8,2,11,9,5,7,6] [] [] t154497 = true := by
  decide +kernel
def t154496 : CertTree := (.conflictDup 2 5 6 9)
theorem t154496_ok : checkTreeNode 11 72 12 [1,3,11,8,2,0,9,5,7,6] [] [] t154496 = true := by
  decide +kernel
def t154495 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t154495_ok : checkTreeNode 11 72 12 [1,3,0,8,2,0,9,5,7,6] [11] [] t154495 = true := by
  decide +kernel
def t154494 : CertTree := (.advance 7 9 t185968)
theorem t154494_ok : checkTreeNode 11 72 12 [1,3,0,8,2,9,0,5,7,6] [] [] t154494 = true := by
  dsimp only [t154494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185968_ok]
  decide +kernel
def t154493 : CertTree := (.conflictDup 4 7 7 10)
theorem t154493_ok : checkTreeNode 11 72 12 [1,3,0,8,2,11,7,5,9,6] [] [] t154493 = true := by
  decide +kernel
def t154492 : CertTree := (.conflictDup 0 3 8 10)
theorem t154492_ok : checkTreeNode 11 72 12 [1,3,11,8,2,0,7,5,9,6] [] [] t154492 = true := by
  decide +kernel
def t154491 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t154491_ok : checkTreeNode 11 72 12 [1,3,0,8,2,0,7,5,9,6] [11] [] t154491 = true := by
  decide +kernel
def t154490 : CertTree := (.advance 0 3 t185967)
theorem t154490_ok : checkTreeNode 11 72 12 [1,3,8,0,2,7,0,5,10,6] [] [] t154490 = true := by
  dsimp only [t154490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185967_ok]
  decide +kernel
def t154489 : CertTree := (.advance 0 3 t185966)
theorem t154489_ok : checkTreeNode 11 72 12 [1,3,8,0,2,7,10,5,0,6] [] [] t154489 = true := by
  dsimp only [t154489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185966_ok]
  decide +kernel
def t154488 : CertTree := (.conflictDup 4 6 7 9)
theorem t154488_ok : checkTreeNode 11 72 12 [1,3,0,7,2,11,10,5,8,6] [] [] t154488 = true := by
  decide +kernel
def t154487 : CertTree := (.conflictDup 1 3 8 10)
theorem t154487_ok : checkTreeNode 11 72 12 [1,3,11,7,2,0,10,5,8,6] [] [] t154487 = true := by
  decide +kernel
def t154486 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t154486_ok : checkTreeNode 11 72 12 [1,3,0,7,2,0,10,5,8,6] [11] [] t154486 = true := by
  decide +kernel
def t154485 : CertTree := (.conflictDup 4 7 7 10)
theorem t154485_ok : checkTreeNode 11 72 12 [1,3,0,7,2,11,8,5,10,6] [] [] t154485 = true := by
  decide +kernel
def t154484 : CertTree := (.conflictDup 1 4 7 10)
theorem t154484_ok : checkTreeNode 11 72 12 [1,3,11,7,2,0,8,5,10,6] [] [] t154484 = true := by
  decide +kernel
def t154483 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t154483_ok : checkTreeNode 11 72 12 [1,3,0,7,2,0,8,5,10,6] [11] [] t154483 = true := by
  decide +kernel
def t154482 : CertTree := (.branch false t185963 [(3,t185964),(5,t185965)])
theorem t154482_ok : checkTreeNode 11 72 12 [1,3,7,0,2,0,8,5,9,6] [] [] t154482 = true := by
  dsimp only [t154482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185963_ok,t185964_ok,t185965_ok]
  decide +kernel
def t154481 : CertTree := (.branch false t185960 [(2,t185961),(5,t185962)])
theorem t154481_ok : checkTreeNode 11 72 12 [1,3,0,8,2,0,9,5,6,7] [] [] t154481 = true := by
  dsimp only [t154481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185960_ok,t185961_ok,t185962_ok]
  decide +kernel
def t154480 : CertTree := (.branch false t185957 [(2,t185958),(5,t185959)])
theorem t154480_ok : checkTreeNode 11 72 12 [1,3,0,7,2,0,10,5,6,8] [] [] t154480 = true := by
  dsimp only [t154480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185957_ok,t185958_ok,t185959_ok]
  decide +kernel
def t116868 : CertTree := (.branch false t154515 [(2,t154516),(5,t154517)])
theorem t116868_ok : checkTreeNode 11 72 11 [1,3,0,6,2,0,10,9,5,7] [] [] t116868 = true := by
  dsimp only [t116868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154515_ok,t154516_ok,t154517_ok]
  decide +kernel
def t116867 : CertTree := (.conflictDup 4 6 8 10)
theorem t116867_ok : checkTreeNode 11 72 11 [1,3,0,6,2,10,0,9,5,7] [] [] t116867 = true := by
  decide +kernel
def t116866 : CertTree := (.conflictDup 1 5 7 10)
theorem t116866_ok : checkTreeNode 11 72 11 [1,3,10,6,2,0,0,9,5,7] [] [] t116866 = true := by
  decide +kernel
def t116865 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t116865_ok : checkTreeNode 11 72 11 [1,3,0,6,2,0,0,9,5,7] [10] [] t116865 = true := by
  decide +kernel
def t116864 : CertTree := (.branch false t154512 [(2,t154513),(5,t154514)])
theorem t116864_ok : checkTreeNode 11 72 11 [1,3,0,6,2,0,9,10,5,7] [] [] t116864 = true := by
  dsimp only [t116864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154512_ok,t154513_ok,t154514_ok]
  decide +kernel
def t116863 : CertTree := (.conflictDup 4 6 8 10)
theorem t116863_ok : checkTreeNode 11 72 11 [1,3,0,6,2,10,9,0,5,7] [] [] t116863 = true := by
  decide +kernel
def t116862 : CertTree := (.dual 9 [(1,p 0x2a520e3c73143988),(3,p 0x8420318c)] [])
theorem t116862_ok : checkTreeNode 11 72 11 [1,3,10,6,2,0,9,0,5,7] [] [] t116862 = true := by
  decide +kernel
def t116861 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t116861_ok : checkTreeNode 11 72 11 [1,3,0,6,2,0,9,0,5,7] [10] [] t116861 = true := by
  decide +kernel
def t116860 : CertTree := (.advance 4 6 t154511)
theorem t116860_ok : checkTreeNode 11 72 11 [1,3,0,6,2,9,0,10,5,7] [] [] t116860 = true := by
  dsimp only [t116860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154511_ok]
  decide +kernel
def t116859 : CertTree := (.advance 4 6 t154510)
theorem t116859_ok : checkTreeNode 11 72 11 [1,3,0,6,2,9,10,0,5,7] [] [] t116859 = true := by
  dsimp only [t116859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154510_ok]
  decide +kernel
def t116858 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t116858_ok : checkTreeNode 11 72 11 [1,3,10,6,2,9,0,0,5,7] [] [] t116858 = true := by
  decide +kernel
def t116857 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t116857_ok : checkTreeNode 11 72 11 [1,3,0,6,2,9,0,0,5,7] [10] [] t116857 = true := by
  decide +kernel
def t116856 : CertTree := (.branch false t154507 [(2,t154508),(5,t154509)])
theorem t116856_ok : checkTreeNode 11 72 11 [1,3,0,6,2,0,10,7,5,9] [] [] t116856 = true := by
  dsimp only [t116856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154507_ok,t154508_ok,t154509_ok]
  decide +kernel
def t116855 : CertTree := (.conflictDup 4 6 7 9)
theorem t116855_ok : checkTreeNode 11 72 11 [1,3,0,6,2,10,0,7,5,9] [] [] t116855 = true := by
  decide +kernel
def t116854 : CertTree := (.conflictDup 0 3 8 10)
theorem t116854_ok : checkTreeNode 11 72 11 [1,3,10,6,2,0,0,7,5,9] [] [] t116854 = true := by
  decide +kernel
def t116853 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t116853_ok : checkTreeNode 11 72 11 [1,3,0,6,2,0,0,7,5,9] [10] [] t116853 = true := by
  decide +kernel
def t116852 : CertTree := (.branch false t154503 [(3,t154504),(5,t154505),(7,t154506)])
theorem t116852_ok : checkTreeNode 11 72 11 [1,3,6,0,2,0,8,0,5,7] [] [] t116852 = true := by
  dsimp only [t116852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154503_ok,t154504_ok,t154505_ok,t154506_ok]
  decide +kernel
def t116851 : CertTree := (.branch false t154499 [(3,t154500),(5,t154501),(7,t154502)])
theorem t116851_ok : checkTreeNode 11 72 11 [1,3,6,0,2,0,7,0,5,8] [] [] t116851 = true := by
  dsimp only [t116851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154499_ok,t154500_ok,t154501_ok,t154502_ok]
  decide +kernel
def t116850 : CertTree := (.advance 3 5 t154498)
theorem t116850_ok : checkTreeNode 11 72 11 [1,3,0,9,2,8,0,5,7,6] [] [] t116850 = true := by
  dsimp only [t116850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154498_ok]
  decide +kernel
def t116849 : CertTree := (.branch false t154495 [(2,t154496),(5,t154497)])
theorem t116849_ok : checkTreeNode 11 72 11 [1,3,0,8,2,0,9,5,7,6] [] [] t116849 = true := by
  dsimp only [t116849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154495_ok,t154496_ok,t154497_ok]
  decide +kernel
def t116848 : CertTree := (.advance 4 6 t154494)
theorem t116848_ok : checkTreeNode 11 72 11 [1,3,0,8,2,9,0,5,7,6] [] [] t116848 = true := by
  dsimp only [t116848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154494_ok]
  decide +kernel
def t116847 : CertTree := (.conflictDup 4 7 7 10)
theorem t116847_ok : checkTreeNode 11 72 11 [1,3,0,9,2,10,7,5,8,6] [] [] t116847 = true := by
  decide +kernel
def t116846 : CertTree := (.conflictDup 0 3 8 10)
theorem t116846_ok : checkTreeNode 11 72 11 [1,3,10,9,2,0,7,5,8,6] [] [] t116846 = true := by
  decide +kernel
def t116845 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t116845_ok : checkTreeNode 11 72 11 [1,3,0,9,2,0,7,5,8,6] [10] [] t116845 = true := by
  decide +kernel
def t116844 : CertTree := (.branch false t154491 [(2,t154492),(5,t154493)])
theorem t116844_ok : checkTreeNode 11 72 11 [1,3,0,8,2,0,7,5,9,6] [] [] t116844 = true := by
  dsimp only [t116844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154491_ok,t154492_ok,t154493_ok]
  decide +kernel
def t116843 : CertTree := (.conflictDup 4 7 7 10)
theorem t116843_ok : checkTreeNode 11 72 11 [1,3,0,0,2,7,10,5,8,6] [] [] t116843 = true := by
  decide +kernel
def t116842 : CertTree := (.conflictDup 3 6 7 10)
theorem t116842_ok : checkTreeNode 11 72 11 [1,3,0,10,2,7,0,5,8,6] [] [] t116842 = true := by
  decide +kernel
def t116841 : CertTree := (.conflictDup 0 3 8 10)
theorem t116841_ok : checkTreeNode 11 72 11 [1,3,10,0,2,7,0,5,8,6] [] [] t116841 = true := by
  decide +kernel
def t116840 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t116840_ok : checkTreeNode 11 72 11 [1,3,0,0,2,7,0,5,8,6] [10] [] t116840 = true := by
  decide +kernel
def t116839 : CertTree := (.conflictDup 5 7 7 9)
theorem t116839_ok : checkTreeNode 11 72 11 [1,3,0,0,2,7,8,5,10,6] [] [] t116839 = true := by
  decide +kernel
def t116838 : CertTree := (.dual 10 [(1,p 0x15292814938a4984a4a34518828c2)] [])
theorem t116838_ok : checkTreeNode 11 72 11 [1,3,0,10,2,7,8,5,0,6] [] [] t116838 = true := by
  decide +kernel
def t116837 : CertTree := (.conflictDup 1 3 6 8)
theorem t116837_ok : checkTreeNode 11 72 11 [1,3,10,0,2,7,8,5,0,6] [] [] t116837 = true := by
  decide +kernel
def t116836 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t116836_ok : checkTreeNode 11 72 11 [1,3,0,0,2,7,8,5,0,6] [10] [] t116836 = true := by
  decide +kernel
def t116835 : CertTree := (.advance 1 3 t154490)
theorem t116835_ok : checkTreeNode 11 72 11 [1,3,8,0,2,7,0,5,10,6] [] [] t116835 = true := by
  dsimp only [t116835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154490_ok]
  decide +kernel
def t116834 : CertTree := (.advance 1 3 t154489)
theorem t116834_ok : checkTreeNode 11 72 11 [1,3,8,0,2,7,10,5,0,6] [] [] t116834 = true := by
  dsimp only [t116834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154489_ok]
  decide +kernel
def t116833 : CertTree := (.conflictDup 0 3 3 5)
theorem t116833_ok : checkTreeNode 11 72 11 [1,3,8,10,2,7,0,5,0,6] [] [] t116833 = true := by
  decide +kernel
def t116832 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t116832_ok : checkTreeNode 11 72 11 [1,3,8,0,2,7,0,5,0,6] [10] [] t116832 = true := by
  decide +kernel
def t116831 : CertTree := (.branch false t154486 [(2,t154487),(5,t154488)])
theorem t116831_ok : checkTreeNode 11 72 11 [1,3,0,7,2,0,10,5,8,6] [] [] t116831 = true := by
  dsimp only [t116831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154486_ok,t154487_ok,t154488_ok]
  decide +kernel
def t116830 : CertTree := (.conflictDup 3 6 7 10)
theorem t116830_ok : checkTreeNode 11 72 11 [1,3,0,7,2,10,0,5,8,6] [] [] t116830 = true := by
  decide +kernel
def t116829 : CertTree := (.conflictDup 0 3 8 10)
theorem t116829_ok : checkTreeNode 11 72 11 [1,3,10,7,2,0,0,5,8,6] [] [] t116829 = true := by
  decide +kernel
def t116828 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t116828_ok : checkTreeNode 11 72 11 [1,3,0,7,2,0,0,5,8,6] [10] [] t116828 = true := by
  decide +kernel
def t116827 : CertTree := (.branch false t154483 [(2,t154484),(5,t154485)])
theorem t116827_ok : checkTreeNode 11 72 11 [1,3,0,7,2,0,8,5,10,6] [] [] t116827 = true := by
  dsimp only [t116827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154483_ok,t154484_ok,t154485_ok]
  decide +kernel
def t116826 : CertTree := (.dual 9 [(1,p 0xa94940a49c4a4c2c518828c2)] [])
theorem t116826_ok : checkTreeNode 11 72 11 [1,3,0,7,2,10,8,5,0,6] [] [] t116826 = true := by
  decide +kernel
def t116825 : CertTree := (.conflictDup 1 3 6 8)
theorem t116825_ok : checkTreeNode 11 72 11 [1,3,10,7,2,0,8,5,0,6] [] [] t116825 = true := by
  decide +kernel
def t116824 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t116824_ok : checkTreeNode 11 72 11 [1,3,0,7,2,0,8,5,0,6] [10] [] t116824 = true := by
  decide +kernel
def t116823 : CertTree := (.advance 0 3 t154482)
theorem t116823_ok : checkTreeNode 11 72 11 [1,3,7,0,2,0,8,5,9,6] [] [] t116823 = true := by
  dsimp only [t116823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154482_ok]
  decide +kernel
def t116822 : CertTree := (.advance 7 9 t154481)
theorem t116822_ok : checkTreeNode 11 72 11 [1,3,0,8,2,0,9,5,6,7] [] [] t116822 = true := by
  dsimp only [t116822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154481_ok]
  decide +kernel
def t116821 : CertTree := (.conflictDup 4 7 7 10)
theorem t116821_ok : checkTreeNode 11 72 11 [1,3,0,0,2,7,10,5,6,8] [] [] t116821 = true := by
  decide +kernel
def t116820 : CertTree := (.conflictDup 3 6 7 10)
theorem t116820_ok : checkTreeNode 11 72 11 [1,3,0,10,2,7,0,5,6,8] [] [] t116820 = true := by
  decide +kernel
def t116819 : CertTree := (.conflictDup 0 3 8 10)
theorem t116819_ok : checkTreeNode 11 72 11 [1,3,10,0,2,7,0,5,6,8] [] [] t116819 = true := by
  decide +kernel
def t116818 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t116818_ok : checkTreeNode 11 72 11 [1,3,0,0,2,7,0,5,6,8] [10] [] t116818 = true := by
  decide +kernel
def t116817 : CertTree := (.advance 7 9 t154480)
theorem t116817_ok : checkTreeNode 11 72 11 [1,3,0,7,2,0,10,5,6,8] [] [] t116817 = true := by
  dsimp only [t116817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154480_ok]
  decide +kernel
def t116816 : CertTree := (.conflictDup 3 6 7 10)
theorem t116816_ok : checkTreeNode 11 72 11 [1,3,0,7,2,10,0,5,6,8] [] [] t116816 = true := by
  decide +kernel
def t116815 : CertTree := (.conflictDup 0 3 8 10)
theorem t116815_ok : checkTreeNode 11 72 11 [1,3,10,7,2,0,0,5,6,8] [] [] t116815 = true := by
  decide +kernel
def t116814 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t116814_ok : checkTreeNode 11 72 11 [1,3,0,7,2,0,0,5,6,8] [10] [] t116814 = true := by
  decide +kernel
def t78354 : CertTree := (.branch false t116865 [(2,t116866),(5,t116867),(6,t116868)])
theorem t78354_ok : checkTreeNode 11 72 10 [1,3,0,6,2,0,0,9,5,7] [] [] t78354 = true := by
  dsimp only [t78354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116865_ok,t116866_ok,t116867_ok,t116868_ok]
  decide +kernel
def t78353 : CertTree := (.branch false t116861 [(2,t116862),(5,t116863),(7,t116864)])
theorem t78353_ok : checkTreeNode 11 72 10 [1,3,0,6,2,0,9,0,5,7] [] [] t78353 = true := by
  dsimp only [t78353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116861_ok,t116862_ok,t116863_ok,t116864_ok]
  decide +kernel
def t78352 : CertTree := (.branch false t116857 [(2,t116858),(6,t116859),(7,t116860)])
theorem t78352_ok : checkTreeNode 11 72 10 [1,3,0,6,2,9,0,0,5,7] [] [] t78352 = true := by
  dsimp only [t78352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116857_ok,t116858_ok,t116859_ok,t116860_ok]
  decide +kernel
def t78351 : CertTree := (.conflictDup 1 3 8 10)
theorem t78351_ok : checkTreeNode 11 72 10 [1,3,9,6,2,0,0,0,5,7] [] [] t78351 = true := by
  decide +kernel
def t78350 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t78350_ok : checkTreeNode 11 72 10 [1,3,0,6,2,0,0,0,5,7] [9] [] t78350 = true := by
  decide +kernel
def t78349 : CertTree := (.branch false t116853 [(2,t116854),(5,t116855),(6,t116856)])
theorem t78349_ok : checkTreeNode 11 72 10 [1,3,0,6,2,0,0,7,5,9] [] [] t78349 = true := by
  dsimp only [t78349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116853_ok,t116854_ok,t116855_ok,t116856_ok]
  decide +kernel
def t78348 : CertTree := (.dual 9 [(1,p 0xa94a48a520528e4c831439882c518828c2)] [])
theorem t78348_ok : checkTreeNode 11 72 10 [1,3,0,6,2,0,9,7,5,0] [] [] t78348 = true := by
  decide +kernel
def t78347 : CertTree := (.dual 10 [(1,p 0xa94a48a520a92730839439c834518828c2),(6,p 0x5294)] [])
theorem t78347_ok : checkTreeNode 11 72 10 [1,3,0,6,2,9,0,7,5,0] [] [] t78347 = true := by
  decide +kernel
def t78346 : CertTree := (.conflictDup 1 3 7 9)
theorem t78346_ok : checkTreeNode 11 72 10 [1,3,9,6,2,0,0,7,5,0] [] [] t78346 = true := by
  decide +kernel
def t78345 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t78345_ok : checkTreeNode 11 72 10 [1,3,0,6,2,0,0,7,5,0] [9] [] t78345 = true := by
  decide +kernel
def t78344 : CertTree := (.advance 0 3 t116852)
theorem t78344_ok : checkTreeNode 11 72 10 [1,3,6,0,2,0,8,0,5,7] [] [] t78344 = true := by
  dsimp only [t78344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116852_ok]
  decide +kernel
def t78343 : CertTree := (.advance 0 3 t116851)
theorem t78343_ok : checkTreeNode 11 72 10 [1,3,6,0,2,0,7,0,5,8] [] [] t78343 = true := by
  dsimp only [t78343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116851_ok]
  decide +kernel
def t78342 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t78342_ok : checkTreeNode 11 72 10 [1,3,0,0,2,8,9,5,7,6] [] [] t78342 = true := by
  decide +kernel
def t78341 : CertTree := (.advance 4 6 t116850)
theorem t78341_ok : checkTreeNode 11 72 10 [1,3,0,9,2,8,0,5,7,6] [] [] t78341 = true := by
  dsimp only [t78341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116850_ok]
  decide +kernel
def t78340 : CertTree := (.conflictDup 0 3 8 10)
theorem t78340_ok : checkTreeNode 11 72 10 [1,3,9,0,2,8,0,5,7,6] [] [] t78340 = true := by
  decide +kernel
def t78339 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t78339_ok : checkTreeNode 11 72 10 [1,3,0,0,2,8,0,5,7,6] [9] [] t78339 = true := by
  decide +kernel
def t78338 : CertTree := (.advance 3 5 t116849)
theorem t78338_ok : checkTreeNode 11 72 10 [1,3,0,8,2,0,9,5,7,6] [] [] t78338 = true := by
  dsimp only [t78338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116849_ok]
  decide +kernel
def t78337 : CertTree := (.advance 3 5 t116848)
theorem t78337_ok : checkTreeNode 11 72 10 [1,3,0,8,2,9,0,5,7,6] [] [] t78337 = true := by
  dsimp only [t78337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116848_ok]
  decide +kernel
def t78336 : CertTree := (.conflictDup 0 3 8 10)
theorem t78336_ok : checkTreeNode 11 72 10 [1,3,9,8,2,0,0,5,7,6] [] [] t78336 = true := by
  decide +kernel
def t78335 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t78335_ok : checkTreeNode 11 72 10 [1,3,0,8,2,0,0,5,7,6] [9] [] t78335 = true := by
  decide +kernel
def t78334 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t78334_ok : checkTreeNode 11 72 10 [1,3,0,0,2,9,7,5,8,6] [] [] t78334 = true := by
  decide +kernel
def t78333 : CertTree := (.branch false t116845 [(2,t116846),(5,t116847)])
theorem t78333_ok : checkTreeNode 11 72 10 [1,3,0,9,2,0,7,5,8,6] [] [] t78333 = true := by
  dsimp only [t78333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116845_ok,t116846_ok,t116847_ok]
  decide +kernel
def t78332 : CertTree := (.conflictDup 0 3 7 9)
theorem t78332_ok : checkTreeNode 11 72 10 [1,3,9,0,2,0,7,5,8,6] [] [] t78332 = true := by
  decide +kernel
def t78331 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t78331_ok : checkTreeNode 11 72 10 [1,3,0,0,2,0,7,5,8,6] [9] [] t78331 = true := by
  decide +kernel
def t78330 : CertTree := (.conflictDup 5 7 8 10)
theorem t78330_ok : checkTreeNode 11 72 10 [1,3,0,0,2,8,7,5,9,6] [] [] t78330 = true := by
  decide +kernel
def t78329 : CertTree := (.dual 9 [(1,p 0xa94940a49c4a4c2c518828c2),(2,p 0x4a52)] [])
theorem t78329_ok : checkTreeNode 11 72 10 [1,3,0,9,2,8,7,5,0,6] [] [] t78329 = true := by
  decide +kernel
def t78328 : CertTree := (.conflictDup 1 3 6 8)
theorem t78328_ok : checkTreeNode 11 72 10 [1,3,9,0,2,8,7,5,0,6] [] [] t78328 = true := by
  decide +kernel
def t78327 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t78327_ok : checkTreeNode 11 72 10 [1,3,0,0,2,8,7,5,0,6] [9] [] t78327 = true := by
  decide +kernel
def t78326 : CertTree := (.advance 3 5 t116844)
theorem t78326_ok : checkTreeNode 11 72 10 [1,3,0,8,2,0,7,5,9,6] [] [] t78326 = true := by
  dsimp only [t78326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116844_ok]
  decide +kernel
def t78325 : CertTree := (.dual 9 [(1,p 0xa94940a49c4a4c2c518828c2),(2,p 0x4a52)] [])
theorem t78325_ok : checkTreeNode 11 72 10 [1,3,0,8,2,9,7,5,0,6] [] [] t78325 = true := by
  decide +kernel
def t78324 : CertTree := (.conflictDup 1 3 6 8)
theorem t78324_ok : checkTreeNode 11 72 10 [1,3,9,8,2,0,7,5,0,6] [] [] t78324 = true := by
  decide +kernel
def t78323 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t78323_ok : checkTreeNode 11 72 10 [1,3,0,8,2,0,7,5,0,6] [9] [] t78323 = true := by
  decide +kernel
def t78322 : CertTree := (.branch false t116840 [(2,t116841),(3,t116842),(6,t116843)])
theorem t78322_ok : checkTreeNode 11 72 10 [1,3,0,0,2,7,0,5,8,6] [] [] t78322 = true := by
  dsimp only [t78322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116840_ok,t116841_ok,t116842_ok,t116843_ok]
  decide +kernel
def t78321 : CertTree := (.branch false t116836 [(2,t116837),(3,t116838),(8,t116839)])
theorem t78321_ok : checkTreeNode 11 72 10 [1,3,0,0,2,7,8,5,0,6] [] [] t78321 = true := by
  dsimp only [t78321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116836_ok,t116837_ok,t116838_ok,t116839_ok]
  decide +kernel
def t78320 : CertTree := (.branch false t116832 [(3,t116833),(6,t116834),(8,t116835)])
theorem t78320_ok : checkTreeNode 11 72 10 [1,3,8,0,2,7,0,5,0,6] [] [] t78320 = true := by
  dsimp only [t78320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116832_ok,t116833_ok,t116834_ok,t116835_ok]
  decide +kernel
def t78319 : CertTree := (.branch false t116828 [(2,t116829),(5,t116830),(6,t116831)])
theorem t78319_ok : checkTreeNode 11 72 10 [1,3,0,7,2,0,0,5,8,6] [] [] t78319 = true := by
  dsimp only [t78319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116828_ok,t116829_ok,t116830_ok,t116831_ok]
  decide +kernel
def t78318 : CertTree := (.branch false t116824 [(2,t116825),(5,t116826),(8,t116827)])
theorem t78318_ok : checkTreeNode 11 72 10 [1,3,0,7,2,0,8,5,0,6] [] [] t78318 = true := by
  dsimp only [t78318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116824_ok,t116825_ok,t116826_ok,t116827_ok]
  decide +kernel
def t78317 : CertTree := (.conflictDup 6 8 8 10)
theorem t78317_ok : checkTreeNode 11 72 10 [1,3,7,0,2,0,9,5,8,6] [] [] t78317 = true := by
  decide +kernel
def t78316 : CertTree := (.conflictDup 0 3 4 6)
theorem t78316_ok : checkTreeNode 11 72 10 [1,3,7,0,2,9,0,5,8,6] [] [] t78316 = true := by
  decide +kernel
def t78315 : CertTree := (.conflictDup 1 4 7 10)
theorem t78315_ok : checkTreeNode 11 72 10 [1,3,7,9,2,0,0,5,8,6] [] [] t78315 = true := by
  decide +kernel
def t78314 : CertTree := (.dual 30 [(1,p 0x1554831478c41852082902),(2,p 0x1544731468a41842082102),(2,p 0xf3c63142908),(1,p 0x3c63182108)] [])
theorem t78314_ok : checkTreeNode 11 72 10 [1,3,7,0,2,0,0,5,8,6] [9] [] t78314 = true := by
  decide +kernel
def t78313 : CertTree := (.advance 1 3 t116823)
theorem t78313_ok : checkTreeNode 11 72 10 [1,3,7,0,2,0,8,5,9,6] [] [] t78313 = true := by
  dsimp only [t78313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116823_ok]
  decide +kernel
def t78312 : CertTree := (.conflictDup 0 3 4 6)
theorem t78312_ok : checkTreeNode 11 72 10 [1,3,7,0,2,9,8,5,0,6] [] [] t78312 = true := by
  decide +kernel
def t78311 : CertTree := (.conflictDup 0 3 3 5)
theorem t78311_ok : checkTreeNode 11 72 10 [1,3,7,9,2,0,8,5,0,6] [] [] t78311 = true := by
  decide +kernel
def t78310 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t78310_ok : checkTreeNode 11 72 10 [1,3,7,0,2,0,8,5,0,6] [9] [] t78310 = true := by
  decide +kernel
def t78309 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t78309_ok : checkTreeNode 11 72 10 [1,3,0,0,2,8,9,5,6,7] [] [] t78309 = true := by
  decide +kernel
def t78308 : CertTree := (.conflictDup 3 5 7 9)
theorem t78308_ok : checkTreeNode 11 72 10 [1,3,0,9,2,8,0,5,6,7] [] [] t78308 = true := by
  decide +kernel
def t78307 : CertTree := (.conflictDup 0 3 8 10)
theorem t78307_ok : checkTreeNode 11 72 10 [1,3,9,0,2,8,0,5,6,7] [] [] t78307 = true := by
  decide +kernel
def t78306 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t78306_ok : checkTreeNode 11 72 10 [1,3,0,0,2,8,0,5,6,7] [9] [] t78306 = true := by
  decide +kernel
def t78305 : CertTree := (.advance 3 5 t116822)
theorem t78305_ok : checkTreeNode 11 72 10 [1,3,0,8,2,0,9,5,6,7] [] [] t78305 = true := by
  dsimp only [t78305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116822_ok]
  decide +kernel
def t78304 : CertTree := (.conflictDup 4 6 7 9)
theorem t78304_ok : checkTreeNode 11 72 10 [1,3,0,8,2,9,0,5,6,7] [] [] t78304 = true := by
  decide +kernel
def t78303 : CertTree := (.conflictDup 0 3 8 10)
theorem t78303_ok : checkTreeNode 11 72 10 [1,3,9,8,2,0,0,5,6,7] [] [] t78303 = true := by
  decide +kernel
def t78302 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t78302_ok : checkTreeNode 11 72 10 [1,3,0,8,2,0,0,5,6,7] [9] [] t78302 = true := by
  decide +kernel
def t78301 : CertTree := (.conflictDup 4 6 7 9)
theorem t78301_ok : checkTreeNode 11 72 10 [1,3,0,0,2,9,7,5,6,8] [] [] t78301 = true := by
  decide +kernel
def t78300 : CertTree := (.conflictDup 3 5 7 9)
theorem t78300_ok : checkTreeNode 11 72 10 [1,3,0,9,2,0,7,5,6,8] [] [] t78300 = true := by
  decide +kernel
def t78299 : CertTree := (.conflictDup 1 3 6 8)
theorem t78299_ok : checkTreeNode 11 72 10 [1,3,9,0,2,0,7,5,6,8] [] [] t78299 = true := by
  decide +kernel
def t78298 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t78298_ok : checkTreeNode 11 72 10 [1,3,0,0,2,0,7,5,6,8] [9] [] t78298 = true := by
  decide +kernel
def t78297 : CertTree := (.branch false t116818 [(2,t116819),(3,t116820),(6,t116821)])
theorem t78297_ok : checkTreeNode 11 72 10 [1,3,0,0,2,7,0,5,6,8] [] [] t78297 = true := by
  dsimp only [t78297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116818_ok,t116819_ok,t116820_ok,t116821_ok]
  decide +kernel
def t78296 : CertTree := (.branch false t116814 [(2,t116815),(5,t116816),(6,t116817)])
theorem t78296_ok : checkTreeNode 11 72 10 [1,3,0,7,2,0,0,5,6,8] [] [] t78296 = true := by
  dsimp only [t78296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116814_ok,t116815_ok,t116816_ok,t116817_ok]
  decide +kernel
def t44971 : CertTree := (.branch false t78350 [(2,t78351),(5,t78352),(6,t78353),(7,t78354)])
theorem t44971_ok : checkTreeNode 11 72 9 [1,3,0,6,2,0,0,0,5,7] [] [] t44971 = true := by
  dsimp only [t44971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78350_ok,t78351_ok,t78352_ok,t78353_ok,t78354_ok]
  decide +kernel
def t44970 : CertTree := (.branch false t78345 [(2,t78346),(5,t78347),(6,t78348),(9,t78349)])
theorem t44970_ok : checkTreeNode 11 72 9 [1,3,0,6,2,0,0,7,5,0] [] [] t44970 = true := by
  dsimp only [t44970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78345_ok,t78346_ok,t78347_ok,t78348_ok,t78349_ok]
  decide +kernel
def t44969 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t44969_ok : checkTreeNode 11 72 9 [1,3,6,0,2,0,0,8,5,7] [] [] t44969 = true := by
  decide +kernel
def t44968 : CertTree := (.advance 1 3 t78344)
theorem t44968_ok : checkTreeNode 11 72 9 [1,3,6,0,2,0,8,0,5,7] [] [] t44968 = true := by
  dsimp only [t44968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78344_ok]
  decide +kernel
def t44967 : CertTree := (.conflictDup 0 3 4 6)
theorem t44967_ok : checkTreeNode 11 72 9 [1,3,6,0,2,8,0,0,5,7] [] [] t44967 = true := by
  decide +kernel
def t44966 : CertTree := (.conflictDup 0 3 3 5)
theorem t44966_ok : checkTreeNode 11 72 9 [1,3,6,8,2,0,0,0,5,7] [] [] t44966 = true := by
  decide +kernel
def t44965 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t44965_ok : checkTreeNode 11 72 9 [1,3,6,0,2,0,0,0,5,7] [8] [] t44965 = true := by
  decide +kernel
def t44964 : CertTree := (.advance 1 3 t78343)
theorem t44964_ok : checkTreeNode 11 72 9 [1,3,6,0,2,0,7,0,5,8] [] [] t44964 = true := by
  dsimp only [t44964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78343_ok]
  decide +kernel
def t44963 : CertTree := (.dual 2 [(1,p 0x2a52923463142908)] [])
theorem t44963_ok : checkTreeNode 11 72 9 [1,3,6,0,2,0,7,8,5,0] [] [] t44963 = true := by
  decide +kernel
def t44962 : CertTree := (.conflictDup 0 3 4 6)
theorem t44962_ok : checkTreeNode 11 72 9 [1,3,6,0,2,8,7,0,5,0] [] [] t44962 = true := by
  decide +kernel
def t44961 : CertTree := (.conflictDup 0 3 3 5)
theorem t44961_ok : checkTreeNode 11 72 9 [1,3,6,8,2,0,7,0,5,0] [] [] t44961 = true := by
  decide +kernel
def t44960 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t44960_ok : checkTreeNode 11 72 9 [1,3,6,0,2,0,7,0,5,0] [8] [] t44960 = true := by
  decide +kernel
def t44959 : CertTree := (.conflictDup 6 8 8 10)
theorem t44959_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,8,5,7,6] [] [] t44959 = true := by
  decide +kernel
def t44958 : CertTree := (.branch false t78339 [(2,t78340),(3,t78341),(6,t78342)])
theorem t44958_ok : checkTreeNode 11 72 9 [1,3,0,0,2,8,0,5,7,6] [] [] t44958 = true := by
  dsimp only [t44958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78339_ok,t78340_ok,t78341_ok,t78342_ok]
  decide +kernel
def t44957 : CertTree := (.branch false t78335 [(2,t78336),(5,t78337),(6,t78338)])
theorem t44957_ok : checkTreeNode 11 72 9 [1,3,0,8,2,0,0,5,7,6] [] [] t44957 = true := by
  dsimp only [t44957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78335_ok,t78336_ok,t78337_ok,t78338_ok]
  decide +kernel
def t44956 : CertTree := (.conflictDup 0 3 7 9)
theorem t44956_ok : checkTreeNode 11 72 9 [1,3,8,0,2,0,0,5,7,6] [] [] t44956 = true := by
  decide +kernel
def t44955 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t44955_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,0,5,7,6] [8] [] t44955 = true := by
  decide +kernel
def t44954 : CertTree := (.branch false t78331 [(2,t78332),(3,t78333),(5,t78334)])
theorem t44954_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,7,5,8,6] [] [] t44954 = true := by
  dsimp only [t44954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78331_ok,t78332_ok,t78333_ok,t78334_ok]
  decide +kernel
def t44953 : CertTree := (.branch false t78327 [(2,t78328),(3,t78329),(8,t78330)])
theorem t44953_ok : checkTreeNode 11 72 9 [1,3,0,0,2,8,7,5,0,6] [] [] t44953 = true := by
  dsimp only [t44953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78327_ok,t78328_ok,t78329_ok,t78330_ok]
  decide +kernel
def t44952 : CertTree := (.branch false t78323 [(2,t78324),(5,t78325),(8,t78326)])
theorem t44952_ok : checkTreeNode 11 72 9 [1,3,0,8,2,0,7,5,0,6] [] [] t44952 = true := by
  dsimp only [t44952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78323_ok,t78324_ok,t78325_ok,t78326_ok]
  decide +kernel
def t44951 : CertTree := (.conflictDup 0 3 6 8)
theorem t44951_ok : checkTreeNode 11 72 9 [1,3,8,0,2,0,7,5,0,6] [] [] t44951 = true := by
  decide +kernel
def t44950 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t44950_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,7,5,0,6] [8] [] t44950 = true := by
  decide +kernel
def t44949 : CertTree := (.advance 4 6 t78322)
theorem t44949_ok : checkTreeNode 11 72 9 [1,3,0,0,2,7,0,5,8,6] [] [] t44949 = true := by
  dsimp only [t44949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78322_ok]
  decide +kernel
def t44948 : CertTree := (.advance 4 6 t78321)
theorem t44948_ok : checkTreeNode 11 72 9 [1,3,0,0,2,7,8,5,0,6] [] [] t44948 = true := by
  dsimp only [t44948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78321_ok]
  decide +kernel
def t44947 : CertTree := (.dual 9998 [(833,p 0x54a4a0a92730939441c834618830c2),(3334,p 0x4a52)] [])
theorem t44947_ok : checkTreeNode 11 72 9 [1,3,0,8,2,7,0,5,0,6] [] [] t44947 = true := by
  decide +kernel
def t44946 : CertTree := (.advance 4 6 t78320)
theorem t44946_ok : checkTreeNode 11 72 9 [1,3,8,0,2,7,0,5,0,6] [] [] t44946 = true := by
  dsimp only [t44946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78320_ok]
  decide +kernel
def t44945 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t44945_ok : checkTreeNode 11 72 9 [1,3,0,0,2,7,0,5,0,6] [8] [] t44945 = true := by
  decide +kernel
def t44944 : CertTree := (.advance 3 5 t78319)
theorem t44944_ok : checkTreeNode 11 72 9 [1,3,0,7,2,0,0,5,8,6] [] [] t44944 = true := by
  dsimp only [t44944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78319_ok]
  decide +kernel
def t44943 : CertTree := (.advance 3 5 t78318)
theorem t44943_ok : checkTreeNode 11 72 9 [1,3,0,7,2,0,8,5,0,6] [] [] t44943 = true := by
  dsimp only [t44943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78318_ok]
  decide +kernel
def t44942 : CertTree := (.dual 9998 [(833,p 0x54a4a0a92730939441c834618830c2),(3334,p 0x4a52)] [])
theorem t44942_ok : checkTreeNode 11 72 9 [1,3,0,7,2,8,0,5,0,6] [] [] t44942 = true := by
  decide +kernel
def t44941 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t44941_ok : checkTreeNode 11 72 9 [1,3,8,7,2,0,0,5,0,6] [] [] t44941 = true := by
  decide +kernel
def t44940 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t44940_ok : checkTreeNode 11 72 9 [1,3,0,7,2,0,0,5,0,6] [8] [] t44940 = true := by
  decide +kernel
def t44939 : CertTree := (.branch false t78314 [(3,t78315),(5,t78316),(6,t78317)])
theorem t44939_ok : checkTreeNode 11 72 9 [1,3,7,0,2,0,0,5,8,6] [] [] t44939 = true := by
  dsimp only [t44939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78314_ok,t78315_ok,t78316_ok,t78317_ok]
  decide +kernel
def t44938 : CertTree := (.branch false t78310 [(3,t78311),(5,t78312),(8,t78313)])
theorem t44938_ok : checkTreeNode 11 72 9 [1,3,7,0,2,0,8,5,0,6] [] [] t44938 = true := by
  dsimp only [t44938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78310_ok,t78311_ok,t78312_ok,t78313_ok]
  decide +kernel
def t44937 : CertTree := (.conflictDup 1 3 4 6)
theorem t44937_ok : checkTreeNode 11 72 9 [1,3,7,0,2,8,0,5,0,6] [] [] t44937 = true := by
  decide +kernel
def t44936 : CertTree := (.conflictDup 1 3 3 5)
theorem t44936_ok : checkTreeNode 11 72 9 [1,3,7,8,2,0,0,5,0,6] [] [] t44936 = true := by
  decide +kernel
def t44935 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t44935_ok : checkTreeNode 11 72 9 [1,3,7,0,2,0,0,5,0,6] [8] [] t44935 = true := by
  decide +kernel
def t44934 : CertTree := (.conflictDup 6 8 8 10)
theorem t44934_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,8,5,6,7] [] [] t44934 = true := by
  decide +kernel
def t44933 : CertTree := (.branch false t78306 [(2,t78307),(3,t78308),(6,t78309)])
theorem t44933_ok : checkTreeNode 11 72 9 [1,3,0,0,2,8,0,5,6,7] [] [] t44933 = true := by
  dsimp only [t44933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78306_ok,t78307_ok,t78308_ok,t78309_ok]
  decide +kernel
def t44932 : CertTree := (.branch false t78302 [(2,t78303),(5,t78304),(6,t78305)])
theorem t44932_ok : checkTreeNode 11 72 9 [1,3,0,8,2,0,0,5,6,7] [] [] t44932 = true := by
  dsimp only [t44932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78302_ok,t78303_ok,t78304_ok,t78305_ok]
  decide +kernel
def t44931 : CertTree := (.conflictDup 1 3 7 9)
theorem t44931_ok : checkTreeNode 11 72 9 [1,3,8,0,2,0,0,5,6,7] [] [] t44931 = true := by
  decide +kernel
def t44930 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t44930_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,0,5,6,7] [8] [] t44930 = true := by
  decide +kernel
def t44929 : CertTree := (.branch false t78298 [(2,t78299),(3,t78300),(5,t78301)])
theorem t44929_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,7,5,6,8] [] [] t44929 = true := by
  dsimp only [t44929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78298_ok,t78299_ok,t78300_ok,t78301_ok]
  decide +kernel
def t44928 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t44928_ok : checkTreeNode 11 72 9 [1,3,0,0,2,8,7,5,6,0] [] [] t44928 = true := by
  decide +kernel
def t44927 : CertTree := (.dual 10000 [(1111,p 0xa94a48a520528e4c831439882c518828c2),(5556,p 0x5294)] [])
theorem t44927_ok : checkTreeNode 11 72 9 [1,3,0,8,2,0,7,5,6,0] [] [] t44927 = true := by
  decide +kernel
def t44926 : CertTree := (.conflictDup 1 3 7 9)
theorem t44926_ok : checkTreeNode 11 72 9 [1,3,8,0,2,0,7,5,6,0] [] [] t44926 = true := by
  decide +kernel
def t44925 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t44925_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,7,5,6,0] [8] [] t44925 = true := by
  decide +kernel
def t44924 : CertTree := (.advance 4 6 t78297)
theorem t44924_ok : checkTreeNode 11 72 9 [1,3,0,0,2,7,0,5,6,8] [] [] t44924 = true := by
  dsimp only [t44924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78297_ok]
  decide +kernel
def t44923 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t44923_ok : checkTreeNode 11 72 9 [1,3,0,0,2,7,8,5,6,0] [] [] t44923 = true := by
  decide +kernel
def t44922 : CertTree := (.dual 12 [(1,p 0xa94a48a520a92730939441c834618830c2)] [])
theorem t44922_ok : checkTreeNode 11 72 9 [1,3,0,8,2,7,0,5,6,0] [] [] t44922 = true := by
  decide +kernel
def t44921 : CertTree := (.conflictDup 1 3 7 9)
theorem t44921_ok : checkTreeNode 11 72 9 [1,3,8,0,2,7,0,5,6,0] [] [] t44921 = true := by
  decide +kernel
def t44920 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t44920_ok : checkTreeNode 11 72 9 [1,3,0,0,2,7,0,5,6,0] [8] [] t44920 = true := by
  decide +kernel
def t44919 : CertTree := (.advance 3 5 t78296)
theorem t44919_ok : checkTreeNode 11 72 9 [1,3,0,7,2,0,0,5,6,8] [] [] t44919 = true := by
  dsimp only [t44919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78296_ok]
  decide +kernel
def t44918 : CertTree := (.dual 10000 [(1111,p 0xa94a48a520528e4c831439882c518828c2),(5556,p 0x5294)] [])
theorem t44918_ok : checkTreeNode 11 72 9 [1,3,0,7,2,0,8,5,6,0] [] [] t44918 = true := by
  decide +kernel
def t44917 : CertTree := (.dual 12 [(1,p 0xa94a48a520a92730939441c834618830c2)] [])
theorem t44917_ok : checkTreeNode 11 72 9 [1,3,0,7,2,8,0,5,6,0] [] [] t44917 = true := by
  decide +kernel
def t44916 : CertTree := (.conflictDup 1 3 7 9)
theorem t44916_ok : checkTreeNode 11 72 9 [1,3,8,7,2,0,0,5,6,0] [] [] t44916 = true := by
  decide +kernel
def t44915 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t44915_ok : checkTreeNode 11 72 9 [1,3,0,7,2,0,0,5,6,0] [8] [] t44915 = true := by
  decide +kernel
def t22077 : CertTree := (.advance 3 5 t44971)
theorem t22077_ok : checkTreeNode 11 72 8 [1,3,0,6,2,0,0,0,5,7] [] [] t22077 = true := by
  dsimp only [t22077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44971_ok]
  decide +kernel
def t22076 : CertTree := (.advance 3 5 t44970)
theorem t22076_ok : checkTreeNode 11 72 8 [1,3,0,6,2,0,0,7,5,0] [] [] t22076 = true := by
  dsimp only [t22076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44970_ok]
  decide +kernel
def t22075 : CertTree := (.dual 10000 [(1111,p 0x1529492a520e4c831439882c518828c2),(5556,p 0x5294)] [])
theorem t22075_ok : checkTreeNode 11 72 8 [1,3,0,6,2,0,7,0,5,0] [] [] t22075 = true := by
  decide +kernel
def t22074 : CertTree := (.dual 9999 [(833,p 0x1529492aa92730839441c834618830c2),(1667,p 0xa5284210),(5000,p 0x5294)] [])
theorem t22074_ok : checkTreeNode 11 72 8 [1,3,0,6,2,7,0,0,5,0] [] [] t22074 = true := by
  decide +kernel
def t22073 : CertTree := (.dual 30 [(1,p 0x54a524aaaa9062873103186),(2,p 0x2a52925554473143188),(2,p 0x1529492a79e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t22073_ok : checkTreeNode 11 72 8 [1,3,7,6,2,0,0,0,5,0] [] [] t22073 = true := by
  decide +kernel
def t22072 : CertTree := (.dual 30 [(1,p 0x2a5292555548314398834518828c2),(2,p 0x2a529255544731431882c418820c2),(2,p 0x1529492a79e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t22072_ok : checkTreeNode 11 72 8 [1,3,0,6,2,0,0,0,5,0] [7] [] t22072 = true := by
  decide +kernel
def t22071 : CertTree := (.branch false t44965 [(3,t44966),(5,t44967),(6,t44968),(7,t44969)])
theorem t22071_ok : checkTreeNode 11 72 8 [1,3,6,0,2,0,0,0,5,7] [] [] t22071 = true := by
  dsimp only [t22071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44965_ok,t44966_ok,t44967_ok,t44968_ok,t44969_ok]
  decide +kernel
def t22070 : CertTree := (.dual 2 [(1,p 0xa94a4913463142908)] [])
theorem t22070_ok : checkTreeNode 11 72 8 [1,3,6,0,2,0,0,7,5,0] [] [] t22070 = true := by
  decide +kernel
def t22069 : CertTree := (.branch false t44960 [(3,t44961),(5,t44962),(7,t44963),(9,t44964)])
theorem t22069_ok : checkTreeNode 11 72 8 [1,3,6,0,2,0,7,0,5,0] [] [] t22069 = true := by
  dsimp only [t22069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44960_ok,t44961_ok,t44962_ok,t44963_ok,t44964_ok]
  decide +kernel
def t22068 : CertTree := (.conflictDup 1 3 4 6)
theorem t22068_ok : checkTreeNode 11 72 8 [1,3,6,0,2,7,0,0,5,0] [] [] t22068 = true := by
  decide +kernel
def t22067 : CertTree := (.conflictDup 1 3 3 5)
theorem t22067_ok : checkTreeNode 11 72 8 [1,3,6,7,2,0,0,0,5,0] [] [] t22067 = true := by
  decide +kernel
def t22066 : CertTree := (.dual 30 [(1,p 0x2a529255554831478c41852082902),(2,p 0x2a529255544731468a41842082102),(2,p 0x2a529254f3c63142908),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t22066_ok : checkTreeNode 11 72 8 [1,3,6,0,2,0,0,0,5,0] [7] [] t22066 = true := by
  decide +kernel
def t22065 : CertTree := (.branch false t44955 [(2,t44956),(3,t44957),(5,t44958),(6,t44959)])
theorem t22065_ok : checkTreeNode 11 72 8 [1,3,0,0,2,0,0,5,7,6] [] [] t22065 = true := by
  dsimp only [t22065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44955_ok,t44956_ok,t44957_ok,t44958_ok,t44959_ok]
  decide +kernel
def t22064 : CertTree := (.branch false t44950 [(2,t44951),(3,t44952),(5,t44953),(8,t44954)])
theorem t22064_ok : checkTreeNode 11 72 8 [1,3,0,0,2,0,7,5,0,6] [] [] t22064 = true := by
  dsimp only [t22064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44950_ok,t44951_ok,t44952_ok,t44953_ok,t44954_ok]
  decide +kernel
def t22063 : CertTree := (.branch false t44945 [(2,t44946),(3,t44947),(6,t44948),(8,t44949)])
theorem t22063_ok : checkTreeNode 11 72 8 [1,3,0,0,2,7,0,5,0,6] [] [] t22063 = true := by
  dsimp only [t22063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44945_ok,t44946_ok,t44947_ok,t44948_ok,t44949_ok]
  decide +kernel
def t22062 : CertTree := (.branch false t44940 [(2,t44941),(5,t44942),(6,t44943),(8,t44944)])
theorem t22062_ok : checkTreeNode 11 72 8 [1,3,0,7,2,0,0,5,0,6] [] [] t22062 = true := by
  dsimp only [t22062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44940_ok,t44941_ok,t44942_ok,t44943_ok,t44944_ok]
  decide +kernel
def t22061 : CertTree := (.branch false t44935 [(3,t44936),(5,t44937),(6,t44938),(8,t44939)])
theorem t22061_ok : checkTreeNode 11 72 8 [1,3,7,0,2,0,0,5,0,6] [] [] t22061 = true := by
  dsimp only [t22061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44935_ok,t44936_ok,t44937_ok,t44938_ok,t44939_ok]
  decide +kernel
def t22060 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t22060_ok : checkTreeNode 11 72 8 [1,3,0,0,2,0,0,5,0,6] [7] [] t22060 = true := by
  decide +kernel
def t22059 : CertTree := (.branch false t44930 [(2,t44931),(3,t44932),(5,t44933),(6,t44934)])
theorem t22059_ok : checkTreeNode 11 72 8 [1,3,0,0,2,0,0,5,6,7] [] [] t22059 = true := by
  dsimp only [t22059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44930_ok,t44931_ok,t44932_ok,t44933_ok,t44934_ok]
  decide +kernel
def t22058 : CertTree := (.branch false t44925 [(2,t44926),(3,t44927),(5,t44928),(9,t44929)])
theorem t22058_ok : checkTreeNode 11 72 8 [1,3,0,0,2,0,7,5,6,0] [] [] t22058 = true := by
  dsimp only [t22058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44925_ok,t44926_ok,t44927_ok,t44928_ok,t44929_ok]
  decide +kernel
def t22057 : CertTree := (.branch false t44920 [(2,t44921),(3,t44922),(6,t44923),(9,t44924)])
theorem t22057_ok : checkTreeNode 11 72 8 [1,3,0,0,2,7,0,5,6,0] [] [] t22057 = true := by
  dsimp only [t22057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44920_ok,t44921_ok,t44922_ok,t44923_ok,t44924_ok]
  decide +kernel
def t22056 : CertTree := (.branch false t44915 [(2,t44916),(5,t44917),(6,t44918),(9,t44919)])
theorem t22056_ok : checkTreeNode 11 72 8 [1,3,0,7,2,0,0,5,6,0] [] [] t22056 = true := by
  dsimp only [t22056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44915_ok,t44916_ok,t44917_ok,t44918_ok,t44919_ok]
  decide +kernel
def t22055 : CertTree := (.conflictDup 0 3 7 9)
theorem t22055_ok : checkTreeNode 11 72 8 [1,3,7,0,2,0,0,5,6,0] [] [] t22055 = true := by
  decide +kernel
def t22054 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f34518828c2),(2,p 0x2a529229482a88e628d2c418820c2),(2,p 0x2a529229481e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t22054_ok : checkTreeNode 11 72 8 [1,3,0,0,2,0,0,5,6,0] [7] [] t22054 = true := by
  decide +kernel
def t8388 : CertTree := (.branch false t22072 [(2,t22073),(5,t22074),(6,t22075),(7,t22076),(9,t22077)])
theorem t8388_ok : checkTreeNode 11 72 7 [1,3,0,6,2,0,0,0,5,0] [] [] t8388 = true := by
  dsimp only [t8388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22072_ok,t22073_ok,t22074_ok,t22075_ok,t22076_ok,t22077_ok]
  decide +kernel
def t8387 : CertTree := (.branch false t22066 [(3,t22067),(5,t22068),(6,t22069),(7,t22070),(9,t22071)])
theorem t8387_ok : checkTreeNode 11 72 7 [1,3,6,0,2,0,0,0,5,0] [] [] t8387 = true := by
  dsimp only [t8387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22066_ok,t22067_ok,t22068_ok,t22069_ok,t22070_ok,t22071_ok]
  decide +kernel
def t8386 : CertTree := (.dual 30 [(1,p 0x54a524aaaa90628f34518828c2),(2,p 0x54a524aaa88e628d2c418820c2),(2,p 0x54a524a9e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t8386_ok : checkTreeNode 11 72 7 [1,3,0,0,2,0,0,0,5,0] [6] [] t8386 = true := by
  decide +kernel
def t8385 : CertTree := (.branch false t22060 [(2,t22061),(3,t22062),(5,t22063),(6,t22064),(8,t22065)])
theorem t8385_ok : checkTreeNode 11 72 7 [1,3,0,0,2,0,0,5,0,6] [] [] t8385 = true := by
  dsimp only [t8385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22060_ok,t22061_ok,t22062_ok,t22063_ok,t22064_ok,t22065_ok]
  decide +kernel
def t8384 : CertTree := (.branch false t22054 [(2,t22055),(3,t22056),(5,t22057),(6,t22058),(9,t22059)])
theorem t8384_ok : checkTreeNode 11 72 7 [1,3,0,0,2,0,0,5,6,0] [] [] t8384 = true := by
  dsimp only [t8384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22054_ok,t22055_ok,t22056_ok,t22057_ok,t22058_ok,t22059_ok]
  decide +kernel
end Pure11L72
